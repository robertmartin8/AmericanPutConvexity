import AmericanPutConvexity.Geometry.TailCertificates
import AmericanPutConvexity.Geometry.TailPerturb
import AmericanPutConvexity.Geometry.TailSignedHopf
import AmericanPutConvexity.Geometry.TailNoAffine
import AmericanPutConvexity.Geometry.TailLowRate

/-! # Strict convexity from a one-sided perturbation at a putative affine segment -/
namespace AmericanPutConvexity.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

variable {k h c d D a U : ℝ}

private theorem line_tail (hk : 0 < k) (hh : 0 ≤ h) (hc : 0 < c) (hd : d ≤ 0) :
    ∃ X : ℝ, 0 < X ∧ ∀ x, X ≤ x → ∀ t, 0 ≤ t →
      straightDifference (canonicalPrice k h) k h c d x t < 0 := by
  rcases le_or_gt h k with hhk | hkh
  · exact Boundary.Comparison.straightDifference_right_negative
      (canonicalPrice_continuousBoundaryPutSolution hk hh hhk) hc hd
  · exact straightDifference_right_negative (canonical_tail_solution hk hkh) hc hd

/-- At contact one of the two signs has a nonnegative interval from the wall,
with strictly positive data at its right endpoint. -/
private theorem line_signed_interval (hk : 0 < k) (hh : 0 ≤ h) (hD : D ≤ 0)
    (hi : ∀ e ∈ Ioc d D, OrdConnected {x | canonicalLogBoundary k h a < x ∧
      0 < straightDifference (canonicalPrice k h) k h c e x a})
    (hc : 0 < c) (hd : d < D) (ha : 0 < a) (hb : canonicalLogBoundary k h a = d-c*a) :
    ∃ L s : ℝ, 0 < L ∧ 0 < s * lineDifference (canonicalPrice k h) k h c d L a ∧
      ∀ y ∈ Icc 0 L, 0 ≤ s * lineDifference (canonicalPrice k h) k h c d y a := by
  by_cases hpos : ∃ L : ℝ, 0 < L ∧ 0 < lineDifference (canonicalPrice k h) k h c d L a
  · obtain ⟨L,hL,hpos⟩ := hpos
    refine ⟨L,1,hL,by simpa only [one_mul] using hpos,?_⟩
    simp only [one_mul]
    exact line_prefix_nonnegative hk hh hd ha hb hi hpos
  · push Not at hpos
    have hd0 := hd.trans_le hD
    obtain ⟨X,hX,hneg⟩ := line_tail hk hh hc hd0.le
    have hL : 0 < X - (d-c*a) := by linarith [mul_pos hc ha]
    refine ⟨X-(d-c*a),-1,hL,?_,?_⟩
    · simpa [lineDifference,movingLineTransform] using hneg X le_rfl a ha.le
    intro y hy
    rw [neg_one_mul,neg_nonneg]
    rcases hy.1.eq_or_lt with hy0 | hy0
    · rw [← hy0]
      rcases le_or_gt h k with hhk | hkh
      · exact (Boundary.Comparison.lineDifference_fit
          (canonicalPrice_continuousBoundaryPutSolution hk hh hhk) ha hb).1.le
      · exact (tail_lineDifference_fit (canonical_tail_solution hk hkh) ha
          ((rightBoundary_eq ha).trans hb)).1.le
    · exact hpos _ hy0

theorem no_affine_of_spatial_intervals (hk : 0 < k) (hh : 0 ≤ h) (hD : D ≤ 0)
    (hi : ∀ e ∈ Ioc d D, OrdConnected {x | canonicalLogBoundary k h a < x ∧
      0 < straightDifference (canonicalPrice k h) k h c e x a})
    (hc : 0 < c) (hd : d < D) (ha : 0 < a) (haU : a < U)
    (hseg : ∀ t ∈ Icc a U, canonicalLogBoundary k h t = d - c*t) : False := by
  obtain ⟨L,s,hL,hpos,hbottom⟩ :=
    line_signed_interval hk hh hD hi hc hd ha (hseg a ⟨le_rfl,haU.le⟩)
  have hct : ContinuousAt (fun t => s * lineDifference (canonicalPrice k h) k h c d L t) a := by
    have hcc := (canonical_line_continuous (c := c) (d := d) hk hh) (L,a) ha.le
    have hm : Tendsto (fun t : ℝ => (L,t)) (𝓝 a) (𝓝[{z : ℝ × ℝ | 0 ≤ z.2}] (L,a)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_const.prodMk continuousAt_id, Ici_mem_nhds ha⟩
    exact continuousAt_const.mul (Tendsto.comp
      (g := fun z : ℝ × ℝ => lineDifference (canonicalPrice k h) k h c d z.1 z.2)
      (f := fun t : ℝ => (L,t)) hcc hm)
  obtain ⟨l,r,⟨hl,hr⟩,hnear⟩ := (hct.eventually (Ioi_mem_nhds hpos)).exists_Ioo_subset
  obtain ⟨T,haT,hT⟩ := exists_between (lt_min haU hr)
  exact signed_line_hopf hk hh hL ha haT
    (fun t ht => hseg t ⟨ht.1,ht.2.trans ((lt_min_iff.mp hT).1.le)⟩)
    hbottom (fun t ht => hnear ⟨hl.trans_le ht.1,ht.2.trans_lt (lt_min_iff.mp hT).2⟩)

theorem no_low_affine_segment (hk : 0 < k) (hh : 0 ≤ h) (hD : ValidIntercept k h D)
    (hc : 0 < c) (hd : d < D) (ha : 0 < a) (haU : a < U)
    (hseg : ∀ t ∈ Icc a U, canonicalLogBoundary k h t = d - c*t) : False :=
  no_affine_of_spatial_intervals hk hh (ValidIntercept.nonpos hk hD)
    (fun _ he => certified_spatial_interval hk hh hD hc he.2 ha) hc hd ha haU hseg

theorem strict_log_of_intercepts {S : Set ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    (hD : ValidIntercept k h D) (hS : S ⊆ Ioi 0)
    (hcv : ConvexOn ℝ S (canonicalLogBoundary k h))
    (hint : ∀ x ∈ S, ∀ y ∈ S, x < y → canonicalLogBoundary k h y +
      ((canonicalLogBoundary k h x - canonicalLogBoundary k h y)/(y-x))*y < D) :
    StrictConvexOn ℝ S (canonicalLogBoundary k h) := by
  apply strictConvexOn_of_no_affine ((canonical_strict_all hk hh).mono hS) hcv
  intro x hx y hy hxy c d hc hseg
  have hd := hint x hx y hy hxy
  rw [hseg x ⟨le_rfl,hxy.le⟩,hseg y ⟨hxy.le,le_rfl⟩,
    show (d - c*x - (d - c*y)) / (y-x) = c from
      (div_eq_iff (sub_pos.mpr hxy).ne').mpr (by ring)] at hd
  exact no_low_affine_segment hk hh hD hc (by linarith) (hS hx) hxy hseg

/-- Strengthens the weak convexity statement in log price on the full low-yield range. -/
theorem canonical_strict_log_low (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) :
    StrictConvexOn ℝ (Ioi 0) (canonicalLogBoundary k h) := by
  have hD : ValidIntercept k h 0 := by simp [ValidIntercept,hhk]
  exact strict_log_of_intercepts hk hh hD Subset.rfl
    (canonicalLogBoundary_convexOn hk hh hhk)
    (fun _ hx _ _ hxy => low_rate_intercept hk hh hhk hx hxy)

end
end AmericanPutConvexity.Geometry
