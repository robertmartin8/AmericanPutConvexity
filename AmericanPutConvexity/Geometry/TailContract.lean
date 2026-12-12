import AmericanPutConvexity.Geometry.TailContinuity

namespace AmericanPutConvexity.Geometry

open Set Filter Stopping Boundary Hyper
open scoped Topology ContDiff

/-- The stopping solution with its positive-time boundary extended to the
right expiry limit, in the regime where the dividend exceeds the rate. -/
theorem canonical_tail_solution {k h : ℝ} (hk : 0 < k) (hkh : k < h) :
    TailSolution k h (canonicalPrice k h) (rightBoundary k h) := by
  have hh := (hk.trans hkh).le
  have hcontinue (x t : ℝ) (ht : 0 < t) (hx : rightBoundary k h t < x) :
      putPayoff x < canonicalPrice k h x t := by
    rw [rightBoundary_eq ht] at hx
    exact lt_of_le_of_ne (canonicalPrice_bounds hk.le x t).1
      (fun he => hx.not_ge ((weak_contact hk hh ht).mp he.symm))
  refine {
    rate_pos := hk
    dividend_nonneg := hh
    dividend_gt_rate := hkh
    boundary_initial := by simp [rightBoundary]
    wall_bound := rightBoundary_le_wall hk hkh
    boundary_continuous := rightBoundary_continuousOn hk hkh
    price_continuous := (canonicalPrice_continuous hk.le).continuousOn
    price_smooth := (canonicalPrice_contDiffOn hk.le).mono
      (fun z hz => ⟨hz.1, hcontinue z.1 z.2 hz.1 hz.2⟩)
    initial := canonicalPrice_initial hk.le
    dominates := fun x t _ => (canonicalPrice_bounds hk.le x t).1
    bounded := fun x t _ => (canonicalPrice_bounds hk.le x t).2
    exercise := ?_
    continuation := hcontinue
    equation := fun x t ht hx => canonicalPrice_continuation_pde hk.le
      ⟨ht, hcontinue x t ht hx⟩
    smooth_fit := ?_
    gradient_trace := ?_
    decay := fun t _ => canonicalPrice_decay hk.le t }
  · intro x t ht hx
    rw [rightBoundary_eq ht] at hx
    exact weak_exercise_value hk hh ht hx
  · intro t ht
    rw [rightBoundary_eq ht]
    exact (weak_smooth_fit hk hh ht).hasDerivWithinAt
  · intro t ht
    rw [rightBoundary_eq ht]
    have hd : Continuous (deriv (fun y => canonicalPrice k h y t)) := by
      have he : deriv (fun y => canonicalPrice k h y t) =
          (deriv (fun y => canonicalIntrinsicPremium k h y t) - Real.exp) := by
        funext x
        rw [Pi.sub_apply, weak_premium_deriv hk hh ht, add_sub_cancel_right]
      rw [he]
      exact (weak_gradient_cont hk hh ht).sub Real.continuous_exp
    have hl := hd.tendsto (canonicalLogBoundary k h t)
    rw [(weak_smooth_fit hk hh ht).deriv] at hl
    exact hl.mono_left nhdsWithin_le_nhds

end AmericanPutConvexity.Geometry
