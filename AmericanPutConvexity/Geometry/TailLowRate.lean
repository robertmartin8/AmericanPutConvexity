import AmericanPutConvexity.Stopping.ActualStockConvexity
import AmericanPutConvexity.Hyper.ExpiryGrowth

/-! # Strict negativity of log-boundary chord intercepts when h ≤ k -/

namespace AmericanPutConvexity.Geometry

open Filter Set Stopping Hyper
open scoped Topology

/-- A chord extended back to expiry lies strictly below the initial level.
Convexity bounds its extension by the boundary, whose fall near expiry
dominates every fixed multiple of maturity. -/
theorem low_rate_intercept {k h x z : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hx : 0 < x) (hxz : x < z) :
    canonicalLogBoundary k h z +
      ((canonicalLogBoundary k h x - canonicalLogBoundary k h z) / (z-x)) * z < 0 := by
  let b := canonicalLogBoundary k h
  let C := (b x - b z) / (z - x)
  have ht : Tendsto expiryTime atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hC : Tendsto (fun y : ℝ => C * Real.exp (-y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using!
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  have hg := (canonical_expiry_log_growth hk hh hhk).1
  obtain ⟨y, hy, hyC, hgy⟩ := ((ht.eventually_lt_const hx).and
    ((hC.eventually_lt_const zero_lt_one).and (hg.eventually (eventually_gt_atTop 1)))).exists
  have he : C * expiryTime y < -b (expiryTime y) := by
    apply lt_of_mul_lt_mul_left _ (Real.exp_pos y).le
    rw [mul_left_comm, expiryTime, ← Real.exp_add, show y + -2*y = -y by ring]
    exact hyC.trans hgy
  have hs : (b x - b (expiryTime y)) / (x - expiryTime y) ≤ -C := by
    rw [show -C = (b z - b x) / (z - x) by unfold C; rw [← neg_div, neg_sub]]
    exact (canonicalLogBoundary_convexOn hk hh hhk).slope_mono_adjacent
      (Real.exp_pos _) (hx.trans hxz) hy hxz
  have hline : C * (z - x) = b x - b z := div_mul_cancel₀ _ (sub_pos.mpr hxz).ne'
  change b z + C * z < 0
  linarith only [he, (div_le_iff₀ (sub_pos.mpr hy)).mp hs, hline]

end AmericanPutConvexity.Geometry
