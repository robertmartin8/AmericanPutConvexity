import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AmericanPutConvexity.Geometry

open Filter Set
open scoped Topology

/-- A bound that feeds back at most half the size of a recent value yields
a uniform bound on the tail. If a maximum occurs after the initial unit
interval, its entire lookback interval is inside the compact domain. -/
theorem absorb_recent {f : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hc : ∀ᶠ t in atTop, ContinuousAt f t)
    (he : ∀ᶠ t in atTop, ∃ s ∈ Set.Icc (t-1) t, |f t| ≤ C + |f s| / 2) :
    ∃ B : ℝ, ∀ᶠ t in atTop, |f t| ≤ B := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hc.and he)
  have hcont (t : ℝ) : ContinuousOn (fun x => |f x|) (Icc T t) :=
    continuousOn_of_forall_continuousAt fun x hx => (hT x hx.1).1.abs
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : T ≤ T+1)) (hcont (T+1))
  refine ⟨|f a| + 2*C, ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  obtain ⟨u, hu, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) (hcont t)
  have htu : |f t| ≤ |f u| := hmax (right_mem_Icc.mpr ht)
  apply htu.trans
  by_cases h : u ≤ T+1
  · have hua : |f u| ≤ |f a| := ha (show u ∈ Icc T (T+1) from ⟨hu.1, h⟩)
    linarith
  · obtain ⟨s, hs, hf⟩ := (hT u hu.1).2
    have hsu : |f s| ≤ |f u| := hmax
      (show s ∈ Icc T t from ⟨by linarith [hs.1], hs.2.trans hu.2⟩)
    linarith [abs_nonneg (f a)]

/-- Matching leading asymptotics of a profile and its derivative give both
the logarithmic derivative and its first nonzero asymptotic coefficient. -/
theorem profile_ratio_limits {J : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hJ : Tendsto (fun t => t * Real.sqrt t * J t) atTop (𝓝 A))
    (hD : Tendsto (fun t => t^2 * Real.sqrt t * deriv J t) atTop (𝓝 (-(3/2)*A))) :
    Tendsto (fun t => deriv J t / J t) atTop (𝓝 0) ∧
    Tendsto (fun t => t * (deriv J t / J t)) atTop (𝓝 (-(3/2))) := by
  have hr : Tendsto (fun t => t * (deriv J t / J t)) atTop (𝓝 (-(3/2))) := by
    have h := hD.div hJ hA.ne'
    rw [mul_div_cancel_right₀ _ hA.ne'] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Pi.div_apply]
    rw [show t^2 * Real.sqrt t * deriv J t =
        (t * Real.sqrt t) * (t * deriv J t) by ring]
    rw [mul_div_mul_left _ _ (by positivity : t * Real.sqrt t ≠ 0), mul_div_assoc]
  refine ⟨(hr.div_atTop tendsto_id).congr' ?_, hr⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact mul_div_cancel_left₀ _ ht.ne'

end AmericanPutConvexity.Geometry
