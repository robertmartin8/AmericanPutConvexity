import AmericanPutConvexity.Hyper.BalanceData
import AmericanPutConvexity.Hyper.YanTransform

/-!
# The unit-rate zero-dividend transform from spatial balance
-/

namespace AmericanPutConvexity.Hyper

open Stopping MeasureTheory Set

/-- At unit rate with zero dividends the perpetual floor is one half.
Factoring its exponential weight out of the balance integral gives
Yan's identity for the log gap. -/
theorem yan_of_balance (hyp : SpatialBalance 1 0) : YanIdentity := by
  intro z hz
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hz1 : 0 < z - 1 := sub_pos.mpr hz
  have hr : balanceRate 1 0 z = z ^ 2 - 1 := by simp [balanceRate]
  have hp : 0 < z ^ 2 - 1 := by nlinarith
  have hb := hyp z hz (hr.symm ▸ hp)
  have hs : Real.sqrt 4 = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have hfloor : Real.log (floorPrice 1 0) = -Real.log 2 := by
    norm_num [floorPrice, beta, speed, hs, Real.log_div]
  have he (t : ℝ) :
      Real.exp (-(z ^ 2 - 1) * t) *
        Real.exp (-z * (canonicalLogBoundary 1 0 t - Real.log (floorPrice 1 0))) =
      (z * Real.exp (-z * Real.log 2)) *
        (Real.exp (-balanceRate 1 0 z * t) * balanceSource 1 0 z (canonicalLogBoundary 1 0 t)) := by
    rw [hfloor, sub_neg_eq_add, mul_add, Real.exp_add, hr, balanceSource]
    simp only [zero_div, zero_mul, sub_zero]
    field_simp
  simp_rw [he]
  rw [integral_const_mul, hb]
  field_simp
  ring

end AmericanPutConvexity.Hyper
