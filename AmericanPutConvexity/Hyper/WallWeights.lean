import AmericanPutConvexity.Hyper.WallCore
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Weights and the complex heat kernel on the open half-plane -/

namespace AmericanPutConvexity.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

def amp (r : ℝ) : ℝ := r * Real.sqrt r
def shape (r : ℝ) : ℝ := (amp (1+r))⁻¹
def fringe (r : ℝ) : ℝ := min r 1 / amp r
def small (r : ℝ) : ℝ := Real.sqrt (min r 1)

def kernel (d u : ℂ) : ℂ :=
  d / (2 * (Real.sqrt Real.pi : ℂ) * (u * u ^ (1/2:ℂ))) * Complex.exp (-(d^2) / (4*u))

theorem amp_pos {r : ℝ} (hr : 0 < r) : 0 < amp r := by unfold amp; positivity

theorem amp_mono {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) : amp r ≤ amp s :=
  mul_le_mul hs (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _) (hr.trans hs)

theorem shape_pos {r : ℝ} (hr : 0 ≤ r) : 0 < shape r := by
  exact inv_pos.mpr (amp_pos (by linarith : 0 < 1+r))

theorem shape_anti {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) : shape s ≤ shape r :=
  inv_anti₀ (amp_pos (by linarith : 0 < 1+r))
    (amp_mono (by linarith) (by linarith))

theorem shape_le {r : ℝ} (hr : 0 ≤ r) : shape r ≤ 1 := by
  simpa [shape,amp] using shape_anti le_rfl hr

theorem fringe_pos {r : ℝ} (hr : 0 < r) : 0 < fringe r := div_pos (lt_min hr one_pos) (amp_pos hr)

theorem small_pos {r : ℝ} (hr : 0 < r) : 0 < small r := Real.sqrt_pos.2 (lt_min hr one_pos)

end
end AmericanPutConvexity.Hyper.Wall
