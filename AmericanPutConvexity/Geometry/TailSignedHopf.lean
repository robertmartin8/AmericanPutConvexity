import AmericanPutConvexity.Geometry.TailStrongHopf
import AmericanPutConvexity.Geometry.TailHopf
import AmericanPutConvexity.Geometry.TailContract

namespace AmericanPutConvexity.Geometry

open Set Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff

/-! # Signed comparison along an affine segment of the exercise boundary

A rectangle whose bottom and right edge have the prescribed signs yields
a strict terminal derivative. On the line both the value and the right
derivative vanish by smooth fit, in either dividend regime.
-/

theorem canonical_line_continuous {k h c d : ℝ} (hk : 0 < k) (hh : 0 ≤ h) :
    ContinuousOn (fun z : ℝ × ℝ =>
      lineDifference (canonicalPrice k h) k h c d z.1 z.2) {z | 0 ≤ z.2} := by
  rcases le_or_gt h k with hhk | hkh
  · exact lineDifference_continuousOn (canonicalPrice_continuousBoundaryPutSolution hk hh hhk)
  · exact tail_lineDifference_continuousOn (canonical_tail_solution hk hkh)

/-- The comparison difference, with either sign, cannot have a nonnegative
bottom edge and strictly positive right edge along a straight boundary. -/
theorem signed_line_hopf {k h c d a T L s : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    (hL : 0 < L) (ha : 0 < a) (haT : a < T)
    (hline : ∀ t ∈ Icc a T, canonicalLogBoundary k h t = d - c * t)
    (hbottom : ∀ y ∈ Icc 0 L, 0 ≤ s * lineDifference (canonicalPrice k h) k h c d y a)
    (hright : ∀ t ∈ Icc a T, 0 < s * lineDifference (canonicalPrice k h) k h c d L t) :
    False := by
  let w := lineDifference (canonicalPrice k h) k h c d
  let u := fun y t => s * w y t
  let D : ℝ → ℝ → ℝ := fun y _ =>
    k - h - 1 - c + 2 * logSlope (profile (k - h - 1 - c) k) y
  have hfit (t : ℝ) (ht : t ∈ Icc a T) :
      u 0 t = 0 ∧ HasDerivWithinAt (fun y => u y t) 0 (Ici 0) 0 := by
    have ht0 := ha.trans_le ht.1
    have hw : w 0 t = 0 ∧ HasDerivWithinAt (fun y => w y t) 0 (Ici 0) 0 := by
      rcases le_or_gt h k with hhk | hkh
      · exact lineDifference_fit (canonicalPrice_continuousBoundaryPutSolution hk hh hhk)
          ht0 (hline t ht)
      · exact tail_lineDifference_fit (canonical_tail_solution hk hkh) ht0
          ((rightBoundary_eq ht0).trans (hline t ht))
    refine ⟨by simp [u, hw.1], ?_⟩
    simpa only [mul_zero] using hw.2.const_mul s
  have hint (y t : ℝ) (hy : 0 < y) (hat : a < t) (htT : t ≤ T) :
      ContDiffAt ℝ 2 (fun z : ℝ × ℝ => u z.1 z.2) (y,t) ∧
      deriv (deriv (fun z => u z t)) y + D y t * deriv (fun z => u z t) y = deriv (u y) t := by
    have ht := ha.trans hat
    have hx : canonicalLogBoundary k h t < y + (d - c*t) := by
      rw [hline t ⟨hat.le,htT⟩]
      exact lt_add_of_pos_left _ hy
    have hw : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => w z.1 z.2) (y,t) ∧
        deriv (w y) t =
          deriv (deriv (fun z => w z t)) y + D y t * deriv (fun z => w z t) y := by
      rcases le_or_gt h k with hhk | hkh
      · have hp := canonicalPrice_continuousBoundaryPutSolution hk hh hhk
        exact ⟨lineDifference_contDiffAt hp ht hx, lineDifference_equation hp ht hx⟩
      · have hp := canonical_tail_solution hk hkh
        have hx' := (rightBoundary_eq ht).trans_lt hx
        exact ⟨tail_lineDifference_contDiffAt hp ht hx', tail_lineDifference_equation hp ht hx'⟩
    refine ⟨contDiffAt_const.mul (hw.1.of_le (WithTop.coe_le_coe.mpr le_top)), ?_⟩
    simp only [u, deriv_const_mul_field']
    rw [hw.2]
    ring
  have hu : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) (movingStrip (fun _ => 0) L a T) :=
    ((canonical_line_continuous (c := c) (d := d) hk hh).const_mul s).mono
      (fun _ hz => ha.le.trans hz.1)
  have hux (y t : ℝ) (hy : 0 < y) (_ : y < L) (hat : a < t) (htT : t ≤ T) :
      ContDiffAt ℝ 2 (fun z => u z t) y :=
    (hint y t hy hat htT).1.comp (f := fun z : ℝ => (z,t)) y (by fun_prop)
  have hut (y t : ℝ) (hy : 0 < y) (_ : y < L) (hat : a < t) (htT : t ≤ T) :
      DifferentiableAt ℝ (u y) t :=
    ((hint y t hy hat htT).1.comp t
      (show ContDiffAt ℝ 2 (fun z : ℝ => (y,z)) t by fun_prop)).differentiableAt (by norm_num)
  obtain ⟨hzero,hd⟩ := hfit T ⟨haT.le, le_rfl⟩
  have hpos := terminal_hopf_weak_bottom (u := u) (D := D)
    (M := -(k - h - 1 - c + 2 * negativeRoot (k - h - 1 - c) k)) hL haT hu hux hut
    (fun y t hy _ hat htT => (hint y t hy hat htT).2.le)
    (fun y t _ _ _ _ => by
      have := (profile_slope_bounds (β := k - h - 1 - c) hk y).1
      dsimp [D]
      linarith)
    hbottom (fun t hat htT => (hfit t ⟨hat, htT⟩).1.ge) hright hzero hd
  exact (lt_irrefl 0) hpos

end AmericanPutConvexity.Geometry
