import AmericanPutConvexity.Geometry.TailExcess

/-! # Comparison of the excess with a nonnegative reference solution -/
namespace AmericanPutConvexity.Geometry
open Set Boundary Boundary.Comparison
open scoped ContDiff
noncomputable section

/-- Positivity for a first-order differential inequality with zero initial value. -/
private theorem reference_first_order {F D : ℝ → ℝ} {z : ℝ} (a : ℝ)
    (hF : ∀ y, HasDerivAt F (D y) y) (h0 : F 0 = 0)
    (hD : ∀ y ∈ Icc (0 : ℝ) z, 0 ≤ D y - a * F y) :
    ∀ y ∈ Icc (0 : ℝ) z, 0 ≤ F y := by
  let W := fun y => Real.exp (-a * y) * F y
  have hd (y : ℝ) : HasDerivAt W (Real.exp (-a * y) * (D y - a * F y)) y := by
    convert! (((hasDerivAt_id' y).const_mul (-a)).exp.mul (hF y)) using 1
    ring
  have hc : Continuous W := (show Differentiable ℝ W from
    fun y => (hd y).differentiableAt).continuous
  have hm : MonotoneOn W (Icc 0 z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z) hc.continuousOn
      (fun y _ => (hd y).hasDerivWithinAt)
      (fun y hy => mul_nonneg (Real.exp_pos _).le (hD y (interior_subset hy)))
  intro y hy
  apply (mul_nonneg_iff_of_pos_left (Real.exp_pos (-a*y))).mp
  have hzero : W 0 = 0 := by simp [W, h0]
  exact hzero.ge.trans (hm ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1)

/-- A nonnegative solution with smaller drift and killing coefficients is a lower
bound for the line excess. The reference solution need not be increasing. -/
theorem reference_excess {k h c d z a j : ℝ} {f g R : ℝ → ℝ}
    (hk : 0 < k) (hkh : k < h) (hc : 0 ≤ c)
    (hf : ProfileData (k-h-1-c) k f) (hg : ProfileData (k-h-1+2-c) h g)
    (hz : 0 ≤ z) (ha : a ≤ 1+h-k+c) (hj : j ≤ k) (hR : ContDiff ℝ ∞ R)
    (hr : R 0 = 0) (hs : deriv R 0 = 0)
    (heq : ∀ y, deriv (deriv R) y - a * deriv R y - j * R y = k - h * Real.exp (d+y))
    (hp : ∀ y ∈ Icc (0:ℝ) z, 0 ≤ R y) : R z ≤ excess f g d z := by
  let u := positiveRoot (k-h-1-c) k
  let v := negativeRoot (k-h-1-c) k
  let H := excess f g d
  let M := 1+h-k+c-a
  have hM : 0 ≤ M := sub_nonneg.mpr ha
  have hu : 0 ≤ u := by
    have hb : 0 ≤ -(k-h-1-c) := by linarith
    exact div_nonneg (add_nonneg hb (Real.sqrt_nonneg _)) (by norm_num)
  have hfs := hf.smooth
  have hgs := hg.smooth
  have hH : ContDiff ℝ ∞ H := by unfold H excess; fun_prop
  have hD (y : ℝ) : HasDerivAt H (deriv H y) y :=
    (hH.differentiable (by simp)).differentiableAt.hasDerivAt
  have hdd (y : ℝ) : HasDerivAt (deriv H) (deriv (deriv H) y) y :=
    ((contDiff_infty_iff_deriv.mp hH).2.differentiable (by simp)).differentiableAt.hasDerivAt
  have hDR (y : ℝ) : HasDerivAt R (deriv R y) y :=
    (hR.differentiable (by simp)).differentiableAt.hasDerivAt
  have hddR (y : ℝ) : HasDerivAt (deriv R) (deriv (deriv R) y) y :=
    ((contDiff_infty_iff_deriv.mp hR).2.differentiable (by simp)).differentiableAt.hasDerivAt
  obtain ⟨hzero, hslope⟩ := excess_initial hf hg d
  have hI (y : ℝ) : HasDerivAt (fun t => H t - R t) (deriv H y - deriv R y) y :=
    (hD y).sub (hDR y)
  -- The correction M R cancels the derivative of R in the factored inequality.
  have hW (y : ℝ) : HasDerivAt
      (fun t => deriv H t - deriv R t - v * (H t - R t) - M * R t)
      (deriv (deriv H) y - deriv (deriv R) y - v * (deriv H y - deriv R y) -
        M * deriv R y) y :=
    (((hdd y).sub (hddR y)).sub ((hI y).const_mul v)).sub ((hDR y).const_mul M)
  have hWpos : ∀ y ∈ Icc (0 : ℝ) z,
      0 ≤ deriv H y - deriv R y - v * (H y - R y) - M * R y := by
    apply reference_first_order u hW (by simp [H, hzero, hslope, hr, hs])
    intro y hy
    have hsum : u + v = -(k-h-1-c) := (roots_sum_product hk.le).1
    have hprod : u * v = -k := (roots_sum_product hk.le).2
    have hode : deriv (deriv H) y + (k-h-1-c) * deriv H y - k * H y =
        k - h * Real.exp (d+y) + c * Real.exp (d+y) * (g y - 1) :=
      excess_equation rfl hf hg d y
    have hpos := add_nonneg (mul_nonneg (mul_nonneg hc (Real.exp_pos (d+y)).le)
      (sub_nonneg.mpr (hg.ge_one y)))
      (mul_nonneg (add_nonneg (sub_nonneg.mpr hj) (mul_nonneg hu hM)) (hp y hy))
    unfold M at hpos ⊢
    linear_combination hpos - hode + heq y + (deriv H y - deriv R y) * hsum -
      (H y - R y) * hprod
  apply sub_nonneg.mp
  apply reference_first_order v hI (by simp [H, hzero, hr]) _ z ⟨hz, le_rfl⟩
  intro y hy
  exact (mul_nonneg hM (hp y hy)).trans (sub_nonneg.mp (hWpos y hy))

end
end AmericanPutConvexity.Geometry
