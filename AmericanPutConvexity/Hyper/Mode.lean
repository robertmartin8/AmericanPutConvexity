import AmericanPutConvexity.Stopping.StationaryPutCap

/-! # A decaying mode of the Black--Scholes pricing operator -/

namespace AmericanPutConvexity.Hyper

open Stopping

/-- The spatial factor vanishes at the stationary edge. -/
noncomputable def mode (a R d C : ℝ) (z : ℝ × ℝ) :=
  C * (z.1-d) * Real.exp (-a*(z.1-d) - R*z.2)

/-- A multiple of the decaying mode can be subtracted from the stationary
put tail without changing the pricing equation. -/
theorem mode_pricing {k h m a R : ℝ} (he : k+(k-h-1)*m-m^2=0)
    (ha : k-h-1=2*a) (hr : R=k+a^2) (d C : ℝ) (z : ℝ × ℝ) :
    pricingOperator k h (fun w => stationaryPutTail m d w.1 - mode a R d C w) z = 0 := by
  let E (x : ℝ) := Real.exp (-a * (x-d) - R * z.2)
  have hE (x : ℝ) : HasDerivAt E (-a * E x) x := by
    convert! ((((hasDerivAt_id' x).sub_const d).const_mul (-a)).sub_const (R*z.2)).exp
      using 1
    unfold E
    ring
  have hx (x : ℝ) := (((hasDerivAt_id' x).sub_const d).const_mul C).fun_mul (hE x)
  have hd : deriv (fun x => stationaryPutTail m d x - C*(x-d)*E x) =
      fun x => -m * stationaryPutTail m d x - (C*1 * E x + C*(x-d)*(-a*E x)) :=
    funext fun x => ((stationaryPutTail_hasDeriv m d x).fun_sub (hx x)).deriv
  have hdd := ((stationaryPutTail_hasDeriv m d z.1).const_mul (-m)).fun_sub
    (((hE z.1).const_mul (C*1)).fun_add
      ((((hasDerivAt_id' z.1).sub_const d).const_mul C).fun_mul ((hE z.1).const_mul (-a))))
  have ht := (hasDerivAt_const z.2 (stationaryPutTail m d z.1)).fun_sub
    ((((hasDerivAt_id' z.2).const_mul R).const_sub (-a*(z.1-d))).exp.const_mul (C*(z.1-d)))
  unfold pricingOperator mode
  dsimp only
  rw [ht.deriv, hd, hdd.deriv]
  rw [ha] at he ⊢
  unfold E
  rw [hr]
  linear_combination stationaryPutTail m d z.1 * he

end AmericanPutConvexity.Hyper

