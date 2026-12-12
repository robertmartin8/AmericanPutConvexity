import AmericanPutConvexity.Geometry.TailIntervals
import AmericanPutConvexity.Geometry.TailExcess
import AmericanPutConvexity.Geometry.TailChords
import AmericanPutConvexity.Geometry.TailContract
import AmericanPutConvexity.Hyper.StrictFloor
import AmericanPutConvexity.Hyper.Put
import AmericanPutConvexity.Stopping.ActualStockConvexity

/-! # A recovery deadline from one observed exercise level -/
namespace AmericanPutConvexity.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

open Hyper
variable {k h c d T : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

/-- Below strike the initial put cannot create a second positive island. -/
theorem tail_bottom_nonpos (hp : TailSolution k h p b) (hc : 0 ≤ c)
    (hd : d ≤ chordCap k h) {x : ℝ} (hx : x ∈ Icc (expiryWall k h) 0) :
    straightDifference p k h c d x 0 ≤ 0 := by
  let f := profile (k-h-1-c) k
  let g := profile (k-h-1+2-c) h
  have hf : ProfileData (k-h-1-c) k f := profile_data hp.rate_pos.le
  have hg : ProfileData (k-h-1+2-c) h g := profile_data hp.dividend_nonneg
  have hxd : d ≤ x := hd.trans ((cap_le_wall k h).trans hx.1)
  have he := cap_excess_nonneg hp.rate_pos hp.dividend_gt_rate hc hd hf hg
    (sub_nonneg.mpr hxd) (by linarith [hx.2])
  have hp0 : p x 0 = 1 - Real.exp x := by
    rw [hp.initial,putPayoff,max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx.2))]
  change (p x 0 - price f g c d x 0) / f (x+c*0-d) ≤ 0
  apply div_nonpos_of_nonpos_of_nonneg _ (hf.pos _).le
  rw [hp0,price,mul_zero,add_zero]
  rw [excess, add_sub_cancel] at he
  linarith

/-- The interval theorem survives the dividend jump for every line of low intercept. -/
theorem canonical_below_cap_interval (hk : 0 < k) (hkh : k < h)
    (hc : 0 < c) (hd : d ≤ chordCap k h) :
    OrdConnected {t | 0 < t ∧ canonicalLogBoundary k h t < d-c*t} := by
  have hp := canonical_tail_solution hk hkh
  have ht := tail_below_line_interval hp hc (hd.trans (cap_le_wall k h))
    (fun _ hx => tail_bottom_nonpos hp hc.le hd hx)
  convert ht using 1
  ext t
  by_cases hpos : 0 < t
  · simp only [Set.mem_setOf_eq, rightBoundary_eq hpos]
  · simp [hpos]

theorem canonical_antitone (hk : 0 < k) (hh : 0 ≤ h) :
    AntitoneOn (canonicalLogBoundary k h) (Ioi 0) := by
  intro s hs t ht hst
  exact Real.log_le_log ((floor_pos hk h).trans_le (stock_floor hk hh ht))
    (canonicalStockBoundary_antitone hk.le hst)

/-- A single observation with log price below the cap suffices. -/
def chordDeadline (k h T : ℝ) :=
  T * (chordCap k h - Real.log (floorPrice k h)) / (chordCap k h - canonicalLogBoundary k h T)

theorem chordDeadline_gt_zero (hk : 0 < k) (hkh : k < h) (hT : 0 < T)
    (hB : canonicalLogBoundary k h T < chordCap k h) : 0 < chordDeadline k h T :=
  hT.trans_le (deadline_ge_start hT (log_floor_strict hk (hk.trans hkh).le hT).le hB)

theorem canonical_chord_recovery (hk : 0 < k) (hkh : k < h) (hT : 0 < T)
    (hB : canonicalLogBoundary k h T < chordCap k h) :
    ConvexOn ℝ (Ioi (chordDeadline k h T)) (canonicalLogBoundary k h) :=
  convexOn_of_low_intercepts (canonical_antitone hk (hk.trans hkh).le)
    (fun _ ht => (log_floor_strict hk (hk.trans hkh).le ht).le)
    (fun _ _ hc hd => canonical_below_cap_interval hk hkh hc hd) hT hB

/-- No flat segment on a convex tail, by the *strict* perpetual lower bound. -/
theorem canonical_strict_of_convex (hk : 0 < k) (hh : 0 ≤ h) (hT : 0 ≤ T)
    (hc : ConvexOn ℝ (Ioi T) (canonicalLogBoundary k h)) :
    StrictAntiOn (canonicalLogBoundary k h) (Ioi T) := by
  have ha := canonical_antitone hk hh
  intro s hs t ht hst
  have hs0 := hT.trans_lt hs
  have ht0 := hT.trans_lt ht
  apply lt_of_le_of_ne (ha hs0 ht0 hst.le)
  intro heq
  obtain ⟨u,hu,hlt⟩ := ((eventually_gt_atTop t).and
    ((canonical_log_limit hk hh).eventually (gt_mem_nhds (log_floor_strict hk hh ht0)))).exists
  have hslope := hc.slope_mono_adjacent hs (ht.trans hu) hst hu
  rw [heq,sub_self,zero_div] at hslope
  have hnonneg := (le_div_iff₀ (sub_pos.mpr hu)).mp hslope
  change canonicalLogBoundary k h u < canonicalLogBoundary k h t at hlt
  linarith

theorem canonical_strictStock_of_convex (hk : 0 < k) (hh : 0 ≤ h) (hT : 0 ≤ T)
    (hc : ConvexOn ℝ (Ioi T) (canonicalLogBoundary k h)) :
    StrictConvexOn ℝ (Ioi T) (canonicalStockBoundary k h) := by
  apply (strictConvexOn_exp_of_convex_injective hc
    (canonical_strict_of_convex hk hh hT hc).injOn).congr
  intro t ht
  exact weak_exp_boundary hk hh (hT.trans_lt ht)

theorem canonical_chord_stock_recovery (hk : 0 < k) (hkh : k < h) (hT : 0 < T)
    (hB : canonicalLogBoundary k h T < chordCap k h) :
    StrictConvexOn ℝ (Ioi (chordDeadline k h T)) (canonicalStockBoundary k h) :=
  canonical_strictStock_of_convex hk (hk.trans hkh).le (chordDeadline_gt_zero hk hkh hT hB).le
    (canonical_chord_recovery hk hkh hT hB)

end
end AmericanPutConvexity.Geometry
