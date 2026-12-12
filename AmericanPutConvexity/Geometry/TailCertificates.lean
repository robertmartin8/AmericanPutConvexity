import AmericanPutConvexity.Geometry.TailModel
import AmericanPutConvexity.Geometry.TailSinh
import AmericanPutConvexity.Geometry.TailTest
import AmericanPutConvexity.Geometry.TailBridge
import AmericanPutConvexity.Geometry.TailStrict

/-! # Stationary and elementary intercept tests -/
namespace AmericanPutConvexity.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

variable {k h c d D z t : ℝ} {f g : ℝ → ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

theorem simplePremium_nonnegative (hk : 0 < k) (hkh : k < h)
    (hd : d ≤ 3 * expiryWall k h / 2) (hz : 0 ≤ z) (hx : d+z ≤ 0) :
    0 ≤ simplePremium k h d z := by
  rw [simplePremium,sub_nonneg]
  apply le_trans (mul_le_mul_of_nonneg_right (wall_factor hk hkh hd hx) (exp_moment_nonneg hz))
  rw [mul_assoc,Real.exp_neg]
  apply mul_le_mul_of_nonneg_left _ hk.le
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  exact triple_exp_bound hz

/-- Three ways of checking an intercept. The elementary test uses only the yield ratio. -/
def HighCap (k h D : ℝ) : Prop :=
  D ≤ chordCap k h ∨ D ≤ 3 * expiryWall k h / 2 ∨ (D ≤ expiryWall k h ∧ 0 ≤ capTest k h D)

theorem HighCap.le_wall (hk : 0 < k) (hkh : k < h) (hD : HighCap k h D) :
    D ≤ expiryWall k h := by
  rcases hD with hD | hD | hD
  · exact hD.trans (cap_le_wall k h)
  · linarith [wall_neg hk hkh]
  · exact hD.1

theorem certified_excess (hk : 0 < k) (hkh : k < h) (hc : 0 ≤ c)
    (hD : HighCap k h D) (hd : d ≤ D)
    (hf : ProfileData (k-h-1-c) k f) (hg : ProfileData (k-h-1+2-c) h g)
    (hz : 0 ≤ z) (hx : d+z ≤ 0) : 0 ≤ excess f g d z := by
  rcases hD with hD | hD | ⟨hD, htest⟩
  · exact cap_excess_nonneg hk hkh hc (hd.trans hD) hf hg hz hx
  · obtain ⟨hr,h0,h1,he⟩ := simplePremium_data k h d
    have hpos (y : ℝ) (hy : y ∈ Icc (0 : ℝ) z) : 0 ≤ simplePremium k h d y :=
      simplePremium_nonnegative hk hkh (hd.trans hD) hy.1 ((add_le_add_right hy.2 d).trans hx)
    exact (hpos z ⟨hz,le_rfl⟩).trans (reference_excess hk hkh hc hf hg hz
      (a := 1) (j := 0) (by linarith) hk.le hr h0 h1 he hpos)
  · obtain ⟨hr,h0,h1,he⟩ := stationary_data hk hkh d
    have hend := stationary_endpoint hk hkh (capTest_down hk hkh
      (hD.trans_lt (wall_neg hk hkh)) htest hd)
    have hpos (y : ℝ) (hy : y ∈ Icc (0 : ℝ) z) : 0 ≤ stationary k h d y :=
      bridge_nonnegative hk hkh hr h0 h1 he hend hy.1 ((add_le_add_right hy.2 d).trans hx)
    exact (hpos z ⟨hz,le_rfl⟩).trans (reference_excess hk hkh hc hf hg hz
      (a := 1+h-k) (by linarith) le_rfl hr h0 h1 he hpos)

theorem certified_bottom (hp : TailSolution k h p b) (hc : 0 ≤ c)
    (hD : HighCap k h D) (hd : d ≤ D) {x : ℝ} (hx : x ∈ Icc (expiryWall k h) 0) :
    straightDifference p k h c d x 0 ≤ 0 := by
  let f := profile (k-h-1-c) k
  let g := profile (k-h-1+2-c) h
  have hf : ProfileData (k-h-1-c) k f := profile_data hp.rate_pos.le
  have hg : ProfileData (k-h-1+2-c) h g := profile_data hp.dividend_nonneg
  have hxd : d ≤ x := hd.trans ((HighCap.le_wall hp.rate_pos hp.dividend_gt_rate hD).trans hx.1)
  have he := certified_excess hp.rate_pos hp.dividend_gt_rate hc hD hd hf hg
    (sub_nonneg.mpr hxd) (by linarith [hx.2])
  have hp0 : p x 0 = 1 - Real.exp x := by
    rw [hp.initial,putPayoff,max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx.2))]
  change (p x 0 - price f g c d x 0) / f (x+c*0-d) ≤ 0
  apply div_nonpos_of_nonpos_of_nonneg _ (hf.pos _).le
  rw [hp0,price,mul_zero,add_zero]
  rw [excess, add_sub_cancel] at he
  linarith

def ValidIntercept (k h D : ℝ) : Prop := if h ≤ k then D ≤ 0 else HighCap k h D

theorem ValidIntercept.nonpos (hk : 0 < k) (hD : ValidIntercept k h D) : D ≤ 0 := by
  unfold ValidIntercept at hD
  split at hD
  · exact hD
  · next hkh =>
    exact (HighCap.le_wall hk (not_le.mp hkh) hD).trans (wall_neg hk (not_le.mp hkh)).le

theorem certified_spatial_interval (hk : 0 < k) (hh : 0 ≤ h)
    (hD : ValidIntercept k h D) (hc : 0 < c) (hd : d ≤ D) (ht : 0 < t) :
    OrdConnected {x | canonicalLogBoundary k h t < x ∧
      0 < straightDifference (canonicalPrice k h) k h c d x t} := by
  unfold ValidIntercept at hD
  split at hD
  · next hhk => exact canonicalStraightDifference_positive_interval hk hh hhk hc (hd.trans hD) ht
  · next hn =>
    have hkh := not_le.mp hn
    have hp := canonical_tail_solution hk hkh
    have hv := tail_positive_interval hp hc (hd.trans (HighCap.le_wall hk hkh hD))
      (fun _ hx => certified_bottom hp hc.le hD hd hx) ht
    rwa [rightBoundary_eq ht] at hv

theorem certified_time_interval (hk : 0 < k) (hh : 0 ≤ h)
    (hD : ValidIntercept k h D) (c d : ℝ) (hc : 0 < c) (hd : d ≤ D) :
    OrdConnected {t | 0 < t ∧ canonicalLogBoundary k h t < d-c*t} := by
  unfold ValidIntercept at hD
  split at hD
  · next hhk => exact canonicalLogBoundary_below_line_time_interval hk hh hhk hc (hd.trans hD)
  · next hn =>
    have hkh := not_le.mp hn
    have hp := canonical_tail_solution hk hkh
    have ht := tail_below_line_interval hp hc (hd.trans (HighCap.le_wall hk hkh hD))
      (fun _ hx => certified_bottom hp hc.le hD hd hx)
    convert ht using 1
    ext t
    by_cases hpos : 0 < t
    · simp only [Set.mem_setOf_eq, rightBoundary_eq hpos]
    · simp [hpos]

end
end AmericanPutConvexity.Geometry
