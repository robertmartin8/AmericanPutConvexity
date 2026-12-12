import AmericanPutConvexity.Geometry.TailData

/-!
# A sharp exponential bound for the ratio of two moments

After rescaling by three, the derivative of the normalized difference factors
as a fourth power times a positive rational function of the exponential.
-/

namespace AmericanPutConvexity.Geometry

open Real

theorem exp_moment_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ (z-1)*Real.exp z + 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (zero_le_one.trans (Real.one_le_exp_iff.mpr hz))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith only [h]

private theorem exp_ratio_monotone :
    Monotone (fun x : ℝ =>
      exp x - (exp x)⁻¹ + (exp x ^ 2 - 1) / (exp x ^ 2 + 1) - 3 * x) := by
  apply monotone_of_hasDerivAt_nonneg (f' := fun x =>
    (exp x - 1)^4 * (exp x ^ 2 + exp x + 1) / (exp x * (exp x ^ 2 + 1)^2))
  · intro x
    have he := Real.hasDerivAt_exp x
    have he₂ := he.pow 2
    have hne : exp x ≠ 0 := (exp_pos _).ne'
    have hn₂ : exp x ^ 2 + 1 ≠ 0 := by positivity
    convert! (((he.sub (he.inv hne)).add
      ((he₂.sub_const 1).div (he₂.add_const 1) hn₂)).sub
        ((hasDerivAt_id' x).const_mul 3)) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  · intro x
    dsimp
    positivity

theorem triple_exp_bound {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (z/3) * (Real.exp z - 1 - z) ≥ (z-1)*Real.exp z + 1 := by
  let x := z/3
  have hx : 0 ≤ x := by unfold x; positivity
  have h := exp_ratio_monotone hx
  simp only [exp_zero, inv_one, one_pow, sub_self, zero_div, mul_zero, add_zero] at h
  have hz' : z = 3*x := by unfold x; ring
  have hexp : exp z = exp x ^ 3 := by
    rw [hz', show 3*x = x+x+x by ring, exp_add, exp_add]
    ring
  change exp x * (exp z - 1 - z) ≥ (z - 1) * exp z + 1
  rw [hexp, hz']
  have hp := exp_pos x
  have h' := mul_nonneg (show 0 ≤ exp x * (exp x ^ 2 + 1) by positivity) h
  field_simp at h'
  linarith only [h']

end AmericanPutConvexity.Geometry
