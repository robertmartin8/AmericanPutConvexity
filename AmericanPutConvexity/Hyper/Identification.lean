import AmericanPutConvexity.Hyper.Products
import AmericanPutConvexity.Hyper.Transfer

/-! # Identifying the series

The assumptions below do not specify any formal power series. Each
coefficient is recovered by taking the limit of a normalized trace.
The regular part of the two-sided transform identity then cancels.
-/

namespace AmericanPutConvexity.Hyper
open Filter PowerSeries
open scoped Topology
noncomputable section

variable {v γ : ℝ} {f g : ℝ → ℂ} {r : ℂ}

theorem ProductRules.limit_exists (d : ProductRules 1 f r) (n : ℕ) :
    ∃ c : ℂ, Tendsto (rayJump d.J d.A n f) (𝓝[>] 0) (𝓝 c) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨0, tendsto_const_nhds⟩
  obtain ⟨H,hH,hJ⟩ := d.germ n (Nat.pos_of_ne_zero hn) (Finsupp.single 0 1) (by simp)
  have hj : jetTerm 0 f (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1) 1) = f := by
    funext t
    change (t : ℂ)^0 * MvPolynomial.eval _ (MvPolynomial.X (0 : Fin 1)) = _
    simp
  rw [hj] at hJ
  refine ⟨H 0 / d.A n, ?_⟩
  apply ((hH.continuousAt.tendsto.comp (sqrt_ray.mono_right nhdsWithin_le_nhds)).div_const
    (d.A n)).congr'
  filter_upwards [sqrt_ray.eventually hJ, self_mem_nhdsWithin] with t he ht
  have hw : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ht)
  simp only [Function.comp_apply, rayJump, if_neg hn, he]
  exact (mul_div_mul_left _ _ (pow_ne_zero _ hw)).symm

/-- A family of product laws for each finite jet, agreeing on the
normalized trace of the given observable. -/
def CompatibleJets (base : ProductRules 1 f r) (g : ℝ → ℂ) : Prop :=
  ∀ m : ℕ, ∃ D : ProductRules m g r, ∀ n : ℕ, 0 < n →
    rayJump D.J D.A n g =ᶠ[𝓝[>] 0] rayJump base.J base.A n g

theorem CompatibleJets.germs {base : ProductRules 1 f r} (h : CompatibleJets base g)
    {a : PowerSeries ℂ} (hz : coeff 0 a = 0)
    (hs : ∀ n, 0 < n → Tendsto (rayJump base.J base.A n g) (𝓝[>] 0) (𝓝 (coeff n a))) :
    ∀ m : ℕ, CutGermData m g a r := by
  intro m
  obtain ⟨D,hD⟩ := h m
  let d : ProductCuts m g a r := ⟨D,hz, fun n hn => (hs n hn).congr' (hD n hn).symm⟩
  exact d.toCutGermData

/-- Analytic obligations for the log gap. The two equalities concern
the sides of the same transform identity. The power jump is supplied
only for positive powers. The rate is in the local displacement
coordinate after continuation of the jump germ. -/
structure LogTransform (f : ℝ → ℂ) (v γ : ℝ) where
  base : ProductRules 1 f (-((v : ℂ)^2))
  jets : CompatibleJets base f
  first : Tendsto (rayJump base.J base.A 1 f) (𝓝[>] 0) (𝓝 1)
  rate : ℕ → ℝ → ℂ
  left : ℕ → ℕ → ℝ → ℂ
  right : ℕ → ℕ → ℝ → ℂ
  regular : ℕ → ℝ → ℂ
  scale : ℕ → ℝ → ℂ
  endpoint : ∀ n, 2 ≤ n →
    Tendsto (rate n) (𝓝[>] 0) (𝓝 (-(v : ℂ) + v * canonicalRoot n))
  left_eq : ∀ n, 2 ≤ n → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    left n 1 t + ∑ m ∈ Finset.Icc 2 n, q γ (rate n t) m * left n m t = regular n t
  right_eq : ∀ n, 2 ≤ n → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    right n 1 t + ∑ m ∈ Finset.Icc 2 n, q γ (rate n t) m * right n m t = regular n t
  jump : ∀ n k, 1 ≤ k → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    scale n t * (left n k t - right n k t) = rayJump base.J base.A n (f ^ k) t

namespace LogTransform

variable (d : LogTransform f v γ)

/-- Defined solely from the normalized jump, with no assumed recurrence. -/
def series : PowerSeries ℂ := PowerSeries.mk (fun n => (d.base.limit_exists n).choose)

theorem lim (n : ℕ) :
    Tendsto (rayJump d.base.J d.base.A n f) (𝓝[>] 0) (𝓝 (coeff n d.series)) := by
  rw [series, coeff_mk]
  exact (d.base.limit_exists n).choose_spec

theorem zero : coeff 0 d.series = 0 :=
  tendsto_nhds_unique (d.lim 0) (show Tendsto (rayJump d.base.J d.base.A 0 f)
    (𝓝[>] 0) (𝓝 0) from tendsto_const_nhds)

def cuts : ProductCuts 1 f d.series (-((v : ℂ)^2)) :=
  ⟨d.base,d.zero,fun n _ => d.lim n⟩

theorem recurrence (hv : 0 < v) : CutRecurrence v γ canonicalRoot d.series := by
  let T : CutTraces v γ canonicalRoot d.series :=
    ⟨d.zero, tendsto_nhds_unique (d.lim 1) d.first, canonicalRoot_sq,
     Complex.ofReal_ne_zero.mpr hv.ne', by simp, by simp, d.rate, d.left, d.right,
     d.regular, d.scale, d.endpoint, d.left_eq, d.right_eq⟩
  exact d.cuts.recurrence one_pos T d.jump

theorem identify (hv : 0 < v) : d.series = cutSeries v γ canonicalRoot :=
  (d.recurrence hv).unique (cutSeries_recurrence (v : ℂ) γ canonicalRoot
    (Complex.ofReal_ne_zero.mpr hv.ne') (by simp) (by simp) canonicalRoot_sq)

include d in
theorem hyper (hv : 0 < v) (hf : AnalyticOnNhd ℝ f (Set.Ioi 0)) :
    LocallyHypertranscendental f :=
  hyper_of_germs (d.recurrence hv).escapes
    (neg_ne_zero.mpr (pow_ne_zero _ (d.recurrence hv).pos)) hf
    (d.jets.germs d.zero (fun n _ => d.lim n))

end LogTransform
end
end AmericanPutConvexity.Hyper
