import AmericanPutConvexity.Hyper.Perpetual

/-!
# Conjugating the gap to the perpetual put

After multiplication by the reciprocal spatial exponential of the
stationary tail, the pricing equation in continuation has no killing
term. The transformed deficit is nonnegative for all nonnegative times.
-/

namespace AmericanPutConvexity.Hyper

open Stopping

noncomputable def deficit (k h m d x t : ℝ) :=
  Real.exp (m*(x-d)) * (stationaryPutTail m d x - canonicalPrice k h x t)

theorem deficit_continuous {k h m d : ℝ} (hk : 0 < k) :
    Continuous (fun z : ℝ × ℝ => deficit k h m d z.1 z.2) := by
  unfold deficit stationaryPutTail
  exact Continuous.mul (by fun_prop) (Continuous.sub (by fun_prop) (canonicalPrice_continuous hk.le))

theorem deficit_nonneg {k h m d x t : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (hm : 0 < m)
    (he : k+(k-h-1)*m-m^2=0) (hd0 : d < 0) (hd : Real.exp d = m/(1+m)) (ht : 0 ≤ t) :
    0 ≤ deficit k h m d x t := by
  apply mul_nonneg (Real.exp_pos _).le
  exact sub_nonneg.mpr ((perpetual_cap hk hh hm he hd0 hd ht x).trans
    (stationaryPutCap_le_tail hm hd x))

theorem deficit_smooth {k h m d x t : ℝ} (hk : 0 < k)
    (hz : (x,t) ∈ canonicalContinuationRegion k h) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => deficit k h m d z.1 z.2) (x,t) := by
  have hp : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => canonicalPrice k h z.1 z.2) (x,t) :=
    (canonicalPrice_contDiffAt hk.le hz).of_le (WithTop.coe_le_coe.mpr le_top)
  unfold deficit stationaryPutTail
  exact ContDiffAt.mul (by fun_prop) (ContDiffAt.sub (by fun_prop) hp)

theorem deficit_eq (k h m d x t : ℝ) :
    deficit k h m d x t = (1-Real.exp d) - Real.exp (m*(x-d))*canonicalPrice k h x t := by
  unfold deficit stationaryPutTail
  rw [mul_sub, mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

private theorem second_product {E P : ℝ → ℝ} {x : ℝ}
    (hE : ContDiffAt ℝ 2 E x) (hP : ContDiffAt ℝ 2 P x) :
    deriv (deriv (fun y => E y * P y)) x =
      E x * deriv (deriv P) x + 2 * deriv E x * deriv P x + deriv (deriv E) x * P x := by
  have h := iteratedDeriv_fun_mul (n := 2) hE hP
  simpa [Finset.sum_range_succ, iteratedDeriv_succ, Nat.choose] using h

theorem deficit_pde {k h m d x t : ℝ} (hk : 0 < k) (he : k+(k-h-1)*m-m^2=0)
    (hz : (x,t) ∈ canonicalContinuationRegion k h) :
    deriv (deficit k h m d x) t = deriv (deriv (fun y => deficit k h m d y t)) x +
      (k-h-1-2*m) * deriv (fun y => deficit k h m d y t) x := by
  let E (y : ℝ) := Real.exp (m*(y-d))
  let P (y : ℝ) := canonicalPrice k h y t
  have hE : ContDiffAt ℝ 2 E x := by unfold E; fun_prop
  have hP : ContDiffAt ℝ 2 P x :=
    ((canonicalPrice_contDiffAt hk.le hz).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (f := fun y : ℝ => (y,t)) x (by fun_prop)
  have hd : deriv E = fun y => m * E y := by
    ext y
    simpa [E, mul_comm] using (((hasDerivAt_id' y).sub_const d).const_mul m).exp.deriv
  have hpde := canonicalPrice_pricingOperator hk.le hz
  unfold pricingOperator at hpde
  dsimp only at hpde
  rw [show deficit k h m d x = (fun s => (1-Real.exp d) - E x*canonicalPrice k h x s)
        from funext (deficit_eq k h m d x),
    show (fun y => deficit k h m d y t) = (fun y => (1-Real.exp d) - E y * P y)
        from funext (fun y => deficit_eq k h m d y t)]
  simp only [deriv_const_sub', deriv.fun_neg']
  rw [deriv_const_mul_field, second_product hE hP,
      deriv_fun_mul (hE.differentiableAt (by norm_num)) (hP.differentiableAt (by norm_num))]
  rw [hd, deriv_const_mul_field, hd]
  unfold P
  linear_combination -E x * hpde + (E x * canonicalPrice k h x t) * he

end AmericanPutConvexity.Hyper

