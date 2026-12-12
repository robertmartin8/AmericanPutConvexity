import AmericanPutConvexity.Geometry.TailData

/-!
# Stationary comparison up to the strike

Two integrating factors transfer a hypothetical negative interior value
to a negative forcing value followed by a positive one. The forcing is
decreasing, so the endpoint inequality suffices throughout the interval.
-/

namespace AmericanPutConvexity.Geometry

open Set Boundary.Comparison
open scoped ContDiff

private theorem bridge_pair {F q : ℝ → ℝ} {a z r : ℝ}
    (hd : ∀ y, HasDerivAt F (Real.exp (-a*y) * q y) y)
    (hz : 0 ≤ z) (hr : z ≤ r) (h0 : F 0 = 0) (hn : F z < 0) (he : 0 ≤ F r) :
    ∃ x ∈ Ioo 0 z, ∃ y ∈ Ioo z r, q x < 0 ∧ 0 < q y := by
  have h₁ : 0 < z := hz.lt_of_ne fun e => hn.ne (e ▸ h0)
  have h₂ : z < r := hr.lt_of_ne fun e => hn.not_ge (e.symm ▸ he)
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope F _ h₁ hc.continuousOn (fun y _ => hd y)
  obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope F _ h₂ hc.continuousOn (fun y _ => hd y)
  refine ⟨x, hx, y, hy, ?_, ?_⟩
  · apply neg_of_mul_neg_right _ (Real.exp_pos (-a*x)).le
    rw [hx', h0, sub_zero]
    exact div_neg_of_neg_of_pos hn (sub_pos.mpr h₁)
  · apply (mul_pos_iff_of_pos_left (Real.exp_pos (-a*y))).mp
    rw [hy']
    exact div_pos (sub_pos.mpr (hn.trans_le he)) (sub_pos.mpr h₂)

/-- The stationary comparison excess cannot be negative between the
comparison line and the strike if it is nonnegative at the strike. -/
theorem bridge_nonnegative {k h d z : ℝ} {R : ℝ → ℝ}
    (hk : 0 < k) (hkh : k < h) (hR : ContDiff ℝ ∞ R)
    (hr : R 0 = 0) (hs : deriv R 0 = 0)
    (heq : ∀ y, deriv (deriv R) y - (1+h-k) * deriv R y - k * R y =
      k - h * Real.exp (d+y))
    (hend : 0 ≤ R (-d)) (hz : 0 ≤ z) (hx : d+z ≤ 0) : 0 ≤ R z := by
  by_contra! hn
  let u := positiveRoot (k-h-1) k
  let v := negativeRoot (k-h-1) k
  have hsum : u + v = 1+h-k := by
    rw [show u + v = -(k-h-1) from (roots_sum_product hk.le).1]
    ring
  have hprod : u * v = -k := (roots_sum_product hk.le).2
  have hR' := (contDiff_infty_iff_deriv.mp hR).2
  have hd (y : ℝ) : HasDerivAt R (deriv R y) y :=
    (hR.differentiable (by simp) y).hasDerivAt
  have hdd (y : ℝ) : HasDerivAt (deriv R) (deriv (deriv R) y) y :=
    (hR'.differentiable (by simp) y).hasDerivAt
  let F := fun y => Real.exp (-v*y) * R y
  let J := fun y => Real.exp (-u*y) * (deriv R y - v * R y)
  have hF (y : ℝ) : HasDerivAt F (Real.exp (-v*y) * (deriv R y - v * R y)) y := by
    unfold F
    convert! ((hasDerivAt_id' y).const_mul (-v)).exp.fun_mul (hd y) using 1
    ring
  have hJ (y : ℝ) : HasDerivAt J (Real.exp (-u*y) * (k - h * Real.exp (d+y))) y := by
    rw [← heq, ← hsum, sub_eq_add_neg (_ - _) (k * R y), ← neg_mul, ← hprod]
    unfold J
    convert! ((hasDerivAt_id' y).const_mul (-u)).exp.fun_mul
      ((hdd y).fun_sub ((hd y).const_mul v)) using 1
    ring
  have hF0 : F 0 = 0 := by simp [F, hr]
  have hJ0 : J 0 = 0 := by simp [J, hr, hs]
  have hFn : F z < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hn
  have hFe : 0 ≤ F (-d) := mul_nonneg (Real.exp_pos _).le hend
  obtain ⟨x, hx', y, hy, hnx, hpy⟩ :=
    bridge_pair hF hz (show z ≤ -d by linarith) hF0 hFn hFe
  have hJn : J x < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hnx
  have hJe : 0 ≤ J y := mul_nonneg (Real.exp_pos _).le hpy.le
  obtain ⟨s, hs', t, ht, hns, hpt⟩ :=
    bridge_pair hJ hx'.1.le (hx'.2.trans hy.1).le hJ0 hJn hJe
  have hst := Real.exp_lt_exp.mpr (add_lt_add_right (hs'.2.trans ht.1) d)
  linarith [mul_lt_mul_of_pos_left hst (hk.trans hkh)]

end AmericanPutConvexity.Geometry
