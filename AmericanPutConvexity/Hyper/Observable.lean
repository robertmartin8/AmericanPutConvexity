import AmericanPutConvexity.Hyper.Identification
import AmericanPutConvexity.Hyper.StockTaylor
import AmericanPutConvexity.Hyper.ExpError
import AmericanPutConvexity.Hyper.Interpolation

/-! # Transferring the jump to the stock price

At threshold n the Taylor error of degree n is too small to contribute.
The only transform assumption about the error is a general locality law
for functions dominated by the (n+1)-st power of the gap.
-/

namespace AmericanPutConvexity.Hyper
open Filter PowerSeries Asymptotics
open scoped Topology

variable {v γ : ℝ} {f g : ℝ → ℂ} {s : ℂ}

/-- Time-domain estimates used independently of the jump calculus. -/
structure LateRegularity (f : ℝ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℝ f (Set.Ioi 0)
  bounded : ∀ j : ℕ, ∃ A : ℝ, ∀ᶠ t in atTop, ‖iteratedDeriv j f t‖ ≤ A
  decay : ∃ R : ℝ, 0 < R ∧ f =O[atTop] (fun t : ℝ => Real.exp (-R*t))

theorem LateRegularity.tends (h : LateRegularity f) (j : ℕ) :
    Tendsto (iteratedDeriv j f) atTop (𝓝 0) := by
  obtain ⟨R,hR,hf⟩ := h.decay
  have hr := half_pos hR
  have reg : ∀ i : ℕ, ∀ᶠ t in atTop, DifferentiableAt ℝ (iteratedDeriv i f) t := by
    intro i
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [iteratedDeriv_eq_iterate]
    exact ((h.analytic t ht).iterated_deriv i).differentiableAt
  apply (interpolated_decay reg h.bounded hf hr (half_lt_self hR) j).trans_tendsto
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))

namespace LogTransform
variable (d : LogTransform f v γ)

def Locality : Prop :=
  ∀ n : ℕ, 0 < n → ∀ e : ℝ → ℂ, Measurable e → (∃ C : ℝ, ∀ᶠ t in atTop,
    ‖e t‖ ≤ C * ‖f t‖ ^ (n+1)) → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      d.base.J n (Real.sqrt t) e = 0

theorem stock_limit (hl : d.Locality) (hm : Measurable f) (hm' : Measurable g) (hf : Tendsto f atTop (𝓝 0))
    (hg : ∀ᶠ t in atTop, g t = s * (Complex.exp (f t) - 1)) (n : ℕ) (hn : 0 < n) :
    Tendsto (rayJump d.base.J d.base.A n g) (𝓝[>] 0)
      (𝓝 (coeff n (stockGapSeries s d.series))) := by
  rw [stockGapSeries, coeff_stockSeries_sub_one d.zero s hn]
  have hp : Tendsto (fun t => ∑ k ∈ Finset.Icc 1 n, (k.factorial : ℂ)⁻¹ *
      rayJump d.base.J d.base.A n (f^k) t) (𝓝[>] 0)
      (𝓝 (∑ k ∈ Finset.Icc 1 n, (k.factorial : ℂ)⁻¹ * coeff n (d.series ^ k))) := by
    apply tendsto_finsetSum
    intro k hk
    exact (d.cuts.power_lim one_pos n k (Finset.mem_Icc.mp hk).1).const_mul _
  apply (hp.const_mul s).congr'
  have hsum : Measurable (g - s • ∑ k ∈ Finset.Icc 1 n, (k.factorial : ℂ)⁻¹ • f ^ k) := by
    change Measurable (fun t => (g - s • ∑ k ∈ Finset.Icc 1 n, (k.factorial : ℂ)⁻¹ • f ^ k) t)
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Pi.pow_apply]
    fun_prop
  filter_upwards [hl n hn _ hsum (exp_gap_error hf hg n)] with t ht
  rw [map_sub, sub_eq_zero, map_smul, map_sum] at ht
  simp only [rayJump, if_neg hn.ne', ht, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]

theorem stock_hyper (hv : 0 < v) (hs : s ≠ 0) (hl : d.Locality) (hm : Measurable f) (hm' : Measurable g)
    (hf : Tendsto f atTop (𝓝 0))
    (hg : ∀ᶠ t in atTop, g t = s * (Complex.exp (f t) - 1))
    (ha : AnalyticOnNhd ℝ g (Set.Ioi 0))
    (hj : CompatibleJets d.base g) : LocallyHypertranscendental g := by
  have hzero : coeff 0 (stockGapSeries s d.series) = 0 := by
    rw [stockGapSeries, coeff_C_mul, map_sub, stockSeries_coeff_zero d.zero, coeff_one]
    simp
  intro m j
  exact hyper_of_germs ((d.recurrence hv).stock_gap_escapes hs)
    (neg_ne_zero.mpr (pow_ne_zero _ (d.recurrence hv).pos)) ha
    (hj.germs hzero (d.stock_limit hl hm hm' hf hg)) (m := m) (d := j)

end LogTransform
end AmericanPutConvexity.Hyper
