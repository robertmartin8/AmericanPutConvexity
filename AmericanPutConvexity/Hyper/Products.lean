import AmericanPutConvexity.Hyper.Asymptotic
import AmericanPutConvexity.Hyper.CutTransfer

/-!
# From single jumps to arbitrary products of derivatives

The analytic input is a factorization with unspecified analytic factor,
a single limit for the original function at each positive cut, the
multiplier for each derivative, and convolution for products. Along the
ray z = t > 0 the square-root coordinate is w = √t. The integrability
needed for passage to the limit follows locally from analyticity.
-/

namespace AmericanPutConvexity.Hyper

open Filter MeasureTheory MvPolynomial
open scoped Topology
noncomputable section

variable {m n : ℕ} {f : ℝ → ℂ} {a : PowerSeries ℂ} {r : ℂ}

/-- The normalized trace of g, with no cut at index zero. -/
def rayJump (J : ℕ → ℂ → ((ℝ → ℂ) →ₗ[ℂ] ℂ)) (A : ℕ → ℂ)
    (n : ℕ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  if n = 0 then 0 else
    J n (Real.sqrt t) g / ((Real.sqrt t : ℂ) ^ cutExponent n 0 * A n)

/-- Products of jets on one ray. Only products with positive-degree
factors use convolution. The empty monomial is regular at positive cuts.
The kernels for zero indices can be any probability measures supported
inside (0,1), since the corresponding traces vanish identically. -/
structure ProductRules (m : ℕ) (f : ℝ → ℂ) (r : ℂ) where
  J : ℕ → ℂ → ((ℝ → ℂ) →ₗ[ℂ] ℂ)
  A : ℕ → ℂ
  amp_ne : ∀ n, 0 < n → A n ≠ 0
  tail_zero : ∀ n, 0 < n → ∀ g : ℝ → ℂ, (∀ᶠ t in atTop, g t = 0) → ∀ w, J n w g = 0
  time_deriv : ∀ n, 0 < n → ∀ (l : ℕ) (u : Fin m →₀ ℕ), ∀ᶠ w in 𝓝[≠] (0 : ℂ),
    HasDerivAt (fun z => J n z (jetTerm l f (monomial u 1)))
      (2 * w * J n w (jetTerm (l+1) f (monomial u 1))) w
  regular : ∀ n, 0 < n → ∀ᶠ w in 𝓝[≠] (0 : ℂ), J n w 1 = 0
  germ : ∀ n, 0 < n → ∀ u : Fin m →₀ ℕ, u ≠ 0 → ∃ H : ℂ → ℂ,
    AnalyticAt ℂ H 0 ∧
    (fun w => J n w (jetTerm 0 f (monomial u 1))) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun w => w ^ cutExponent n 0 * H w)
  multiplier : ∀ n, 0 < n → ∀ i : Fin m, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    rayJump J A n (iteratedDeriv i.val f) t = (r * n - t) ^ i.val * rayJump J A n f t
  μ : ℕ → ℕ → Measure ℝ
  prob : ∀ i j, IsProbabilityMeasure (μ i j)
  support : ∀ i j, ∀ᵐ s ∂(μ i j), s ∈ Set.Ioo (0 : ℝ) 1
  product : ∀ n, 0 < n → ∀ u : Fin m →₀ ℕ, u ≠ 0 → ∀ i : Fin m,
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      rayJump J A n (jetTerm 0 f (monomial (u + Finsupp.single i 1) 1)) t =
        ∑ ij ∈ Finset.antidiagonal n, normalizedConvolution (μ ij.1 ij.2)
          (rayJump J A ij.1 (jetTerm 0 f (monomial u 1)))
          (rayJump J A ij.2 (iteratedDeriv i.val f)) t

/-- Supply the single-function coefficients after the analytic product rules. -/
structure ProductCuts (m : ℕ) (f : ℝ → ℂ) (a : PowerSeries ℂ) (r : ℂ)
    extends ProductRules m f r where
  zero : PowerSeries.coeff 0 a = 0
  single : ∀ n, 0 < n → Tendsto (rayJump J A n f) (𝓝[>] 0) (𝓝 (PowerSeries.coeff n a))

theorem sqrt_ray :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa using ((Real.continuous_sqrt.tendsto 0).ofReal.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ht)

namespace ProductCuts

variable (d : ProductCuts m f a r)

private theorem ray_factor (hn : 0 < n) (g : ℝ → ℂ) {H : ℂ → ℂ}
    (h : (fun w => d.J n w g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun w => w ^ cutExponent n 0 * H w)) :
    rayJump d.J d.A n g =ᶠ[𝓝[>] 0] (fun t => H (Real.sqrt t) / d.A n) := by
  filter_upwards [sqrt_ray.eventually h, self_mem_nhdsWithin] with t he ht
  have hw : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ht)
  simp only [rayJump, if_neg hn.ne', he]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hw)

private theorem ray_continuous (n : ℕ) (u : Fin m →₀ ℕ) (hu : u ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousAt (rayJump d.J d.A n (jetTerm 0 f (monomial u 1))) t := by
  cases n with
  | zero => exact Eventually.of_forall fun _ => continuousAt_const
  | succ n =>
    obtain ⟨H, hH, hj⟩ := d.germ (n+1) (by omega) u hu
    have he := d.ray_factor (by omega) _ hj
    have basis := nhdsGT_basis_of_exists_gt (show ∃ b : ℝ, 0 < b from ⟨1, one_pos⟩)
    obtain ⟨b, hb, he'⟩ := basis.eventually_iff.mp he
    filter_upwards [basis.mem_of_mem hb, sqrt_ray.eventually
      (hH.eventually_analyticAt.filter_mono nhdsWithin_le_nhds)] with t ht h
    apply ((h.continuousAt.comp (f := fun t : ℝ => (Real.sqrt t : ℂ))
      (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt).div_const (d.A (n+1))
      ).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact he' hx

private theorem jet_single (i : Fin m) :
    jetTerm 0 f (monomial (Finsupp.single i 1) 1) = iteratedDeriv i.val f := by
  funext t
  change (t : ℂ)^0 * eval _ (X i) = _
  rw [pow_zero, one_mul, eval_X]

private theorem ray_measurable (j k : ℕ) (u : Fin m →₀ ℕ) (hu : u ≠ 0) (i : Fin m) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun s => rayJump d.J d.A j (jetTerm 0 f (monomial u 1)) (t*s) *
          rayJump d.J d.A k (iteratedDeriv i.val f) (t*(1-s))) (d.μ j k) := by
  have h1 := d.ray_continuous j u hu
  have h2 := d.ray_continuous k (Finsupp.single i 1) (by simp)
  rw [jet_single] at h2
  have basis := nhdsGT_basis_of_exists_gt (show ∃ b : ℝ, 0 < b from ⟨1, one_pos⟩)
  obtain ⟨b,hb,hb'⟩ := basis.eventually_iff.mp (h1.and h2)
  filter_upwards [basis.mem_of_mem hb] with t ht
  rw [← Measure.restrict_eq_self_of_ae_mem (d.support j k)]
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
  apply continuousOn_of_forall_continuousAt
  intro s hs
  have hx := (hb' (show t*s ∈ Set.Ioo (0 : ℝ) b from
    ⟨mul_pos ht.1 hs.1, lt_trans (mul_lt_of_lt_one_right ht.1 hs.2) ht.2⟩)).1
  have hy := (hb' (show t*(1-s) ∈ Set.Ioo (0 : ℝ) b from
    ⟨mul_pos ht.1 (sub_pos.mpr hs.2), lt_trans
      (mul_lt_of_lt_one_right ht.1 (sub_lt_self _ hs.1)) ht.2⟩)).2
  exact (hx.comp (f := fun x => t * x) (continuousAt_const.mul continuousAt_id)).mul
    (hy.comp (f := fun x => t * (1 - x))
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)))

private theorem derivative_lim (n : ℕ) (i : Fin m) :
    Tendsto (rayJump d.J d.A n (iteratedDeriv i.val f))
      (𝓝[>] 0) (𝓝 (PowerSeries.coeff n ((r ^ i.val) • eulerJet a i))) := by
  rw [PowerSeries.coeff_smul, eulerJet, PowerSeries.coeff_mk, smul_eq_mul, ← mul_assoc, ← mul_pow]
  by_cases hn : n = 0
  · subst n
    rw [d.zero, mul_zero]
    exact tendsto_const_nhds
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  have h := (tendsto_const_nhds (x := r * (n : ℂ))).sub ht
  rw [sub_zero] at h
  refine Tendsto.congr' (Filter.EventuallyEq.symm (d.multiplier n (Nat.pos_of_ne_zero hn) i)) ?_
  exact (h.pow _).mul (d.single n (Nat.pos_of_ne_zero hn))

/-- Every nonempty product has a normalized jump limit. The proof adds
one derivative at a time, matching convolution to Cauchy multiplication. -/
theorem monomial_lim (u : Fin m →₀ ℕ) (hu : u ≠ 0) (n : ℕ) :
    Tendsto (rayJump d.J d.A n (jetTerm 0 f (monomial u 1))) (𝓝[>] 0)
      (𝓝 (PowerSeries.coeff n
        (aeval (fun i : Fin m => (r ^ i.val) • eulerJet a i) (monomial u (1 : ℂ))))) := by
  induction u using Finsupp.induction₂ generalizing n with
  | zero => exact (hu rfl).elim
  | add_single i b u _ hb ih =>
    clear hb
    induction b generalizing n with
    | zero => simp only [Finsupp.single_zero, add_zero] at hu ⊢; exact ih hu n
    | succ b ib =>
      rw [Finsupp.single_add, ← add_assoc] at hu ⊢
      by_cases hv : u + Finsupp.single i b = 0
      · rw [hv, zero_add, jet_single]
        change Tendsto _ _ (𝓝 (PowerSeries.coeff n (aeval _ (X i))))
        rw [aeval_X]
        exact d.derivative_lim n i
      have hmul : monomial (u + Finsupp.single i b + Finsupp.single i 1) (1 : ℂ) =
          monomial (u + Finsupp.single i b) (1 : ℂ) * X i := by
        rw [X, monomial_mul, one_mul]
      conv_rhs => rw [hmul, map_mul, aeval_X, PowerSeries.coeff_mul]
      by_cases hn : n = 0
      · subst n
        simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_smul,
          eulerJet, PowerSeries.coeff_mk, d.zero, mul_zero, smul_zero]
        exact tendsto_const_nhds
      refine Tendsto.congr' (Filter.EventuallyEq.symm
        (d.product n (Nat.pos_of_ne_zero hn) _ hv i)) ?_
      apply tendsto_finsetSum
      intro jk _
      letI := d.prob jk.1 jk.2
      exact normalizedConvolution_lim (d.support jk.1 jk.2) (ib hv jk.1)
        (d.derivative_lim jk.2 i) (d.ray_measurable jk.1 jk.2 _ hv i)

/-- Normalization of each germ is a consequence of the single-cut
leading constants and the convolution identities. -/
def toCutGermAt (n : ℕ) (hn : 0 < n) : CutGermAt m f a r n where
  J := d.J n
  A := d.A n
  amp_ne := d.amp_ne n hn
  tail_zero := d.tail_zero n hn
  time_deriv := d.time_deriv n hn
  base := by
    intro u
    by_cases hu : u = 0
    · subst u
      refine ⟨fun _ => 0, analyticAt_const, ?_, ?_⟩
      · simp [monomial_zero', PowerSeries.coeff_one, hn.ne']
      · have he : jetTerm 0 f (monomial (0 : Fin m →₀ ℕ) 1) = 1 := by
          funext t
          simp [jetTerm, monomial_zero']
        rw [he]
        simpa only [mul_zero, Filter.EventuallyEq] using d.regular n hn
    obtain ⟨H,hH,hj⟩ := d.germ n hn u hu
    refine ⟨H,hH,?_,hj⟩
    have hh := hH.continuousAt.tendsto.comp (sqrt_ray.mono_right nhdsWithin_le_nhds)
    have he := tendsto_nhds_unique_of_eventuallyEq (d.monomial_lim u hu n)
      (hh.div_const (d.A n)) (d.ray_factor hn _ hj)
    exact ((eq_div_iff (d.amp_ne n hn)).mp he).symm.trans (mul_comm _ _)

include d in
theorem toCutGermData : CutGermData m f a r := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ⟨d.toCutGermAt n hn⟩

/-- The zeroth derivative recovers the powers in the transform identity. -/
theorem power_lim (hm : 0 < m) (n k : ℕ) (hk : 1 ≤ k) :
    Tendsto (rayJump d.J d.A n (f ^ k)) (𝓝[>] 0)
      (𝓝 (PowerSeries.coeff n (a ^ k))) := by
  let i : Fin m := ⟨0, hm⟩
  have hi : i.val = 0 := rfl
  have he : eulerJet a i = a := by
    apply PowerSeries.ext
    intro j
    simp [eulerJet, hi]
  have hj : jetTerm 0 f ((X i : MvPolynomial (Fin m) ℂ) ^ k) = f ^ k := by
    funext t
    simp [jetTerm, hi]
  have h := d.monomial_lim (Finsupp.single i k) (Finsupp.single_ne_zero.mpr (by omega)) n
  rw [← X_pow_eq_monomial, hj, map_pow, aeval_X, he, hi, pow_zero, one_smul] at h
  exact h

/-- The transform and the jet calculus can share a single family of
jumps. Only identification of the two normalized traces is needed. -/
theorem recurrence {v γ : ℂ} {u : ℕ → ℂ} (hm : 0 < m) (T : CutTraces v γ u a)
    (h : ∀ n k, 1 ≤ k → T.jump n k =ᶠ[𝓝[>] 0] rayJump d.J d.A n (f ^ k)) :
    CutRecurrence v γ u a := by
  apply CutTransferData.recurrence
  exact ⟨T, fun n k hk => (d.power_lim hm n k hk).congr' (h n k hk).symm⟩

end ProductCuts
end
end AmericanPutConvexity.Hyper
