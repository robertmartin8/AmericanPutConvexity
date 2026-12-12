import AmericanPutConvexity.Hyper.WallCore

/-! # Continuity of the inverse hitting time, including inactive levels -/

namespace AmericanPutConvexity.Hyper.Wall.Data

open Filter Set
open scoped Topology

theorem tau_continuousAt (D : Data) {y : ℝ} (hy : 0 < y) : ContinuousAt D.τ y := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with hn | hn
    · exact Eventually.of_forall fun x => hn.trans_le (D.nonneg x)
    obtain ⟨s, has, hs⟩ := exists_between ha
    have hsp := hn.trans_lt has
    have hF := (D.before hy hsp).mp hs
    filter_upwards [eventually_gt_nhds hy, eventually_lt_nhds hF] with x hx hfx
    exact has.trans ((D.before hx hsp).mpr hfx)
  · intro b hb
    have hbp := (D.nonneg y).trans_lt hb
    have hF := (D.east hy hbp).mp hb
    filter_upwards [eventually_gt_nhds hy, eventually_gt_nhds hF] with x hx hfx
    exact (D.east hx hbp).mpr hfx

end AmericanPutConvexity.Hyper.Wall.Data
