import AmericanPutConvexity.Hyper.Maturity
import AmericanPutConvexity.Boundary.ParabolicHopf

/-! # A linear lower bound on the perpetual deficit contradicts tangency

Only payoff domination is needed from the finite-maturity price. In
particular no smooth fit is assumed for the high-dividend problem.
-/
namespace AmericanPutConvexity.Hyper

open Stopping Boundary Set
variable {k h m d t c : ℝ}

theorem no_linear_deficit (hk : 0 < k) (hm : 0 < m)
    (hd : Real.exp d = m/(1+m)) (hc : 0 < c)
    (hl : ∀ y ∈ Icc (0 : ℝ) 1, c*y ≤ Real.exp (m*(d+y-d)) *
      (stationaryPutTail m d (d+y) - canonicalPrice k h (d+y) t)) : False := by
  let F := fun y : ℝ => (1-Real.exp d) - Real.exp (m*y) * (1-Real.exp (d+y))
  have hF : HasDerivAt F 0 0 := by
    have hdv := ((((hasDerivAt_id' (0:ℝ)).const_mul m).exp).mul
      (((hasDerivAt_id' (0:ℝ)).const_add d).exp.const_sub 1)).const_sub (1-Real.exp d)
    have he : m * (1 - Real.exp d) = Real.exp d := by
      rw [hd]; field_simp; ring
    simp only [mul_zero, add_zero, Real.exp_zero, one_mul, mul_one] at hdv
    rw [he, add_neg_cancel, neg_zero] at hdv
    exact hdv
  apply hc.not_ge
  apply right_deriv_ge_of_linear_lower (F := F) one_pos (by simp [F]) hF.hasDerivWithinAt
  intro y hy hy'
  apply (hl y ⟨hy.le,hy'⟩).trans
  have hb : 1 - Real.exp (d+y) ≤ canonicalPrice k h (d+y) t :=
    (le_max_left _ _).trans (canonicalPrice_bounds hk.le _ _).1
  rw [add_sub_cancel_left,stationaryPutTail,add_sub_cancel_left,
    mul_sub,mul_left_comm,← Real.exp_add,show m*y + -m*y = 0 by ring,Real.exp_zero,mul_one]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) _

end AmericanPutConvexity.Hyper
