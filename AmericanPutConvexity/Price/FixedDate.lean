import AmericanPutConvexity.Price.Transport

/-! # No linear differential equation in log spot at any positive date -/

namespace AmericanPutConvexity.Price
open Transport Set Filter Stopping Hyper StatementCheck
open Boundary (normalizedRate)
open scoped Topology
noncomputable section

variable {k h K r q σ t τ : ℝ} {m : ℕ}

def spatialFamily (k h : ℝ) (x t : ℝ) (i : ℕ) :=
  Complex.ofReal (branch k (k-h-1) (canonicalLogBoundary k h) i x t)

theorem spatial_solution (hk : 0 < k) (hh : 0 ≤ h) :
    Solution k (k-h-1) (spatialFamily k h) := by
  constructor
  · intro i x t ht
    obtain ⟨_,hb⟩ := canonical_chart hk hh ht
    exact (Complex.ofRealCLM.analyticAt _).comp (hb.time k (k-h-1) i x).real
  · intro i x t ht
    obtain ⟨_,hb⟩ := canonical_chart hk hh ht
    exact (hb.dx k (k-h-1) i x).ofReal_comp
  · intro i x t ht
    obtain ⟨_,hb⟩ := canonical_chart hk hh ht
    simpa only [spatialFamily,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_one] using (hb.dt k (k-h-1) i x).ofReal_comp

theorem spatial_derivative (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) (x : ℝ) (i : ℕ) :
    spatialFamily k h x t i = Complex.ofReal (iteratedDeriv i (extension k h t) x) := by
  obtain ⟨_,hb⟩ := canonical_chart hk hh ht
  unfold extension
  rw [hb.iter]
  rfl

theorem spatial_no_linear (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t)
    {A : Fin m → Polynomial ℂ} (hn : ∃ i, A i ≠ 0)
    (hz : ∀ x : ℝ, ∑ j, (A j).eval (x:ℂ) * spatialFamily k h x t j.val = 0) : False := by
  apply (spatial_solution hk hh).no_linear ht (boundary_exceptional hk hh) _ hn hz
  intro s hs he
  have hf : FreeAt (canonicalLogBoundary k h) s := by_contra fun h => he ⟨hs,h⟩
  refine ⟨extension k h s,?_,spatial_derivative hk hh hs⟩
  exact hyper_on_of_extension (U := univ) isOpen_univ isPreconnected_univ
    (fun y _ => extension_analytic hk hh hs y) (mem_univ _) (extension_infinite hk hh hs hf)
    (fun x _ => ⟨mem_univ _,EventuallyEq.rfl⟩)

theorem spatial_finite (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t)
    {A : Fin m → Polynomial ℂ} (hn : ∃ i, A i ≠ 0)
    {C : Set ℝ} (hc : IsCompact C) :
    {x ∈ C | ∑ j, (A j).eval (x:ℂ) * spatialFamily k h x t j.val = 0}.Finite := by
  let F := fun x : ℝ => ∑ j, (A j).eval (x:ℂ) * spatialFamily k h x t j.val
  have ha : AnalyticOnNhd ℝ F univ := by
    intro x _
    apply Finset.analyticAt_fun_sum
    intro j _
    apply AnalyticAt.fun_mul
    · simp_rw [Polynomial.eval_eq_sum_range]
      apply Finset.analyticAt_fun_sum
      intro d _
      exact analyticAt_const.fun_mul ((Complex.ofRealCLM.analyticAt _).fun_pow d)
    · obtain ⟨_,hb⟩ := canonical_chart hk hh ht
      exact (Complex.ofRealCLM.analyticAt _).comp (hb.space k (k-h-1) j.val x)
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hz|hz
  · exact (spatial_no_linear hk hh ht hn (fun x => hz (mem_univ x))).elim
  · have hs : {x | F x ≠ 0} ∈ codiscreteWithin C := codiscreteWithin_mono (subset_univ _) hz
    exact (hc.finite_sdiff_of_mem_codiscreteWithin hs).subset fun _ h => ⟨h.1,fun he => he h.2⟩

def linearValue (A : Fin m → Polynomial ℂ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ j, (A j).eval (x:ℂ) * Complex.ofReal (iteratedDeriv j.val f x)

theorem fixed_date (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (ht : 0 < τ) {A : Fin m → Polynomial ℂ} (hn : ∃ i, A i ≠ 0)
    {C : Set ℝ} (hc : IsCompact C) (hi : C ⊆ Ioi (Real.log (boundary K r q σ τ / K))) :
    {x ∈ C | linearValue A (fun y => value K r q σ (K * Real.exp y) τ) x = 0}.Finite := by
  let k := normalizedRate r σ
  let h := normalizedRate q σ
  let t := σ^2/2*τ
  have hk : 0 < k := by unfold k normalizedRate; positivity
  have hh : 0 ≤ h := by unfold h normalizedRate; positivity
  have ht' : 0 < t := by unfold t; positivity
  apply (spatial_finite hk hh ht' hn hc).subset
  rintro x ⟨hx,hz⟩
  have hl : canonicalLogBoundary k h t < x := by
    have hy := hi hx
    rwa [boundary_units hK hr hq hσ ht,mul_div_cancel_left₀ _ hK.ne',Real.log_exp,mem_Ioi] at hy
  have he : (fun y => value K r q σ (K * Real.exp y) τ) =ᶠ[𝓝 x]
      (fun y => K * extension k h t y) := by
    filter_upwards [eventually_gt_nhds hl] with y hy
    have hs : boundary K r q σ τ ≤ K * Real.exp y := by
      rw [boundary_units hK hr hq hσ ht]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy.le) hK.le
    rw [continuation_price hK hr hq hσ ht hs,mul_div_cancel_left₀ _ hK.ne',Real.log_exp]
  refine ⟨hx,?_⟩
  apply (mul_eq_zero.mp (show (K:ℂ) * _ = 0 from Eq.trans _ hz)).resolve_left
    (Complex.ofReal_ne_zero.mpr hK.ne')
  rw [Finset.mul_sum,linearValue]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he.iteratedDeriv_eq,iteratedDeriv_const_mul_field,Complex.ofReal_mul,
    spatial_derivative hk hh ht',mul_left_comm]

end
end AmericanPutConvexity.Price
