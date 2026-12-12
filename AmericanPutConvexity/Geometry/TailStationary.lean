import AmericanPutConvexity.Geometry.TailPrimitive

/-! # Exact stationary profile and its endpoint test -/

namespace AmericanPutConvexity.Geometry

open Hyper
open scoped ContDiff

noncomputable section

def stationary (k h d y : ℝ) : ℝ :=
  ((beta k h - (1+beta k h)*Real.exp d) * Real.exp (gamma k h*y) +
    (gamma k h - (gamma k h-1)*Real.exp d)*Real.exp (-(beta k h)*y)) /
    (gamma k h + beta k h) - 1 + Real.exp (d+y)

def capTest (k h D : ℝ) : ℝ :=
  beta k h - (1+beta k h)*Real.exp D +
    (gamma k h - (gamma k h-1)*Real.exp D) * Real.exp ((gamma k h + beta k h)*D)

private theorem characteristic_gap {k : ℝ} (hk : 0 < k) (h : ℝ) :
    0 < gamma k h + beta k h := by
  unfold gamma beta
  linarith [speed_pos hk h]

theorem stationary_endpoint {k h d : ℝ} (hk : 0 < k) (_hkh : k < h)
    (hd : 0 ≤ capTest k h d) : 0 ≤ stationary k h d (-d) := by
  have he : stationary k h d (-d) =
      capTest k h d * Real.exp (gamma k h * -d) / (gamma k h + beta k h) := by
    rw [stationary, capTest, add_neg_cancel, Real.exp_zero, sub_add_cancel,
      add_mul _ _ (Real.exp (gamma k h * -d)), mul_assoc, ← Real.exp_add,
      show (gamma k h + beta k h)*d + gamma k h * -d = -(beta k h) * -d by ring]
  rw [he]
  exact div_nonneg (mul_nonneg hd (Real.exp_pos _).le) (characteristic_gap hk h).le

/-- The two characteristic exponentials give zero Cauchy data and the
exact inhomogeneous equation throughout the depth axis. -/
theorem stationary_data {k h : ℝ} (hk : 0 < k) (_hkh : k < h) (d : ℝ) :
    ContDiff ℝ ∞ (stationary k h d) ∧ stationary k h d 0 = 0 ∧
    deriv (stationary k h d) 0 = 0 ∧
    (∀ y, deriv (deriv (stationary k h d)) y -
      (1+h-k) * deriv (stationary k h d) y - k * stationary k h d y =
      k - h * Real.exp (d+y)) := by
  let a := beta k h - (1+beta k h)*Real.exp d
  let b := gamma k h - (gamma k h-1)*Real.exp d
  let u := fun y : ℝ => a * Real.exp (gamma k h * y)
  let v := fun y : ℝ => b * Real.exp (-(beta k h) * y)
  have hr := (characteristic_gap hk h).ne'
  have hu (y : ℝ) : HasDerivAt u (gamma k h * u y) y := by
    convert! (((hasDerivAt_id' y).const_mul (gamma k h)).exp.const_mul a) using 1
    unfold u
    ring
  have hv (y : ℝ) : HasDerivAt v (-(beta k h) * v y) y := by
    convert! (((hasDerivAt_id' y).const_mul (-(beta k h))).exp.const_mul b) using 1
    unfold v
    ring
  have hw (y : ℝ) : HasDerivAt (fun z => Real.exp (d+z)) (Real.exp (d+y)) y := by
    simpa using ((hasDerivAt_id' y).const_add d).exp
  have hfirst : deriv (stationary k h d) = fun y =>
      (gamma k h * u y + -(beta k h) * v y) / (gamma k h + beta k h) +
        Real.exp (d+y) := by
    funext y
    exact (((((hu y).add (hv y)).div_const (gamma k h + beta k h)).sub_const 1).add
      (hw y)).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold stationary
    fun_prop
  · simp only [stationary, mul_zero, Real.exp_zero, mul_one, add_zero]
    field_simp
    ring
  · rw [hfirst]
    simp only [u, v, a, b, mul_zero, Real.exp_zero, mul_one, add_zero]
    field_simp
    ring
  · intro y
    have hsecond := (((((hu y).const_mul (gamma k h)).add
      ((hv y).const_mul (-(beta k h)))).div_const (gamma k h + beta k h)).add (hw y)).deriv
    have hb : beta k h ^ 2 + (1+h-k) * beta k h - k = 0 := by
      linarith [beta_eq hk h]
    have hg : gamma k h ^ 2 - (1+h-k) * gamma k h - k = 0 := by
      rw [show gamma k h = beta k h + (1+h-k) by unfold beta gamma; ring]
      linarith
    rw [hfirst]
    erw [hsecond]
    change _ - _ - k * ((u y + v y) / (gamma k h + beta k h) - 1 + Real.exp (d+y)) = _
    field_simp
    linear_combination u y * hg + v y * hb

end
end AmericanPutConvexity.Geometry
