import AmericanPutConvexity.Geometry.Returns

/-! # Equivalence of the stock and logarithmic perpetual gaps -/

namespace AmericanPutConvexity.Geometry
open Filter Hyper Stopping
open scoped Topology

theorem canonical_gap_ratio {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) :
    Tendsto (fun t => (canonicalStockBoundary k h t - floorPrice k h) /
      (canonicalLogBoundary k h t - Real.log (floorPrice k h))) atTop (𝓝 (floorPrice k h)) := by
  have ht : Tendsto (canonicalLogBoundary k h) atTop (𝓝[≠] (Real.log (floorPrice k h))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨canonical_log_limit hk hh,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (log_floor_strict hk hh ht).ne'
  have hd := (Real.hasDerivAt_exp _).tendsto_slope.comp ht
  rw [Real.exp_log (floor_pos hk h)] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  simp only [Function.comp_apply,slope_def_field,Real.exp_log (floor_pos hk h),
    canonicalLogBoundary,Real.exp_log ((floor_pos hk h).trans (stock_floor_strict hk hh ht'))]

end AmericanPutConvexity.Geometry
