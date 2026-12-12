import AmericanPutConvexity.Geometry.TailComparison

/-! # A rate-independent comparison equation for the expiry premium -/
namespace AmericanPutConvexity.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

variable {k h d : ℝ}

def simplePremium (k h d y : ℝ) :=
  k * (Real.exp y - 1 - y) - h * Real.exp d * ((y - 1) * Real.exp y + 1)

private theorem simplePremium_deriv (k h d : ℝ) :
    deriv (simplePremium k h d) =
      fun y => k * (Real.exp y - 1) - h * Real.exp d * (y * Real.exp y) := by
  funext y
  apply HasDerivAt.deriv
  unfold simplePremium
  convert! ((((Real.hasDerivAt_exp y).sub_const 1).sub (hasDerivAt_id' y)).const_mul k).sub
    (((((hasDerivAt_id' y).sub_const 1).mul (Real.hasDerivAt_exp y)).add_const 1).const_mul
      (h * Real.exp d)) using 1
  ring

theorem simplePremium_data (k h d : ℝ) :
    ContDiff ℝ ∞ (simplePremium k h d) ∧ simplePremium k h d 0 = 0 ∧
    deriv (simplePremium k h d) 0 = 0 ∧
    (∀ y, deriv (deriv (simplePremium k h d)) y - 1 * deriv (simplePremium k h d) y -
      0 * simplePremium k h d y = k - h * Real.exp (d+y)) := by
  refine ⟨by unfold simplePremium; fun_prop, by simp [simplePremium],
    by simp [simplePremium_deriv], ?_⟩
  intro y
  have hD := (((Real.hasDerivAt_exp y).sub_const 1).const_mul k).sub
    (((hasDerivAt_id' y).mul (Real.hasDerivAt_exp y)).const_mul (h * Real.exp d))
  have hd' : deriv (fun x => k * (Real.exp x - 1) - h * Real.exp d * (x * Real.exp x)) y =
      k * Real.exp y - h * Real.exp d * (1 * Real.exp y + y * Real.exp y) := hD.deriv
  rw [simplePremium_deriv,hd',Real.exp_add]
  ring

theorem wall_factor (hk : 0 < k) (hkh : k < h) {z : ℝ}
    (hd : d ≤ 3 * expiryWall k h / 2) (hx : d+z ≤ 0) :
    h * Real.exp d ≤ k * Real.exp (-(z/3)) := by
  have hh := hk.trans hkh
  have hdz : d ≤ expiryWall k h + -(z/3) := by linarith
  calc h * Real.exp d ≤ h * Real.exp (expiryWall k h + -(z/3)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdz) hh.le
    _ = _ := by
      rw [Real.exp_add,wall_exp hk hkh,← mul_assoc,mul_div_cancel₀ _ hh.ne']

end
end AmericanPutConvexity.Geometry
