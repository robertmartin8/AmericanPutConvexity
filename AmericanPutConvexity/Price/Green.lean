import AmericanPutConvexity.Price.Flux

/-! # The transfer identity before Laplace inversion -/

namespace AmericanPutConvexity.Price
open Hyper
noncomputable section

variable {k h t : ℝ} {z : ℂ}

theorem integrate_time (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) (z : ℂ) (d : ℝ) :
    (∫ y in (0:ℝ)..d, changeRate k h z y t) +
      spectral k h z * (∫ y in (0:ℝ)..d, field k h z y t) =
      flux k h z d (deficit k h 0 d t) (deficit k h 1 d t) -
      flux k h z 0 (deficit k h 0 0 t) (deficit k h 1 0 t) := by
  have hc := right_slice (field_cont hk hh z) ht
  have hd := right_slice (change_cont hk hh z) ht
  have hx := (hd.add ((continuous_const (y := spectral k h z)).mul hc)).intervalIntegrable 0 d
    (μ := MeasureTheory.volume)
  have hi : Continuous (fun y => spectral k h z * field k h z y t) := continuous_const.mul hc
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
    (hd.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => flux_time hk hh ht z y) hx

theorem integrate_slab (hk : 0 < k) (hz : Regular k h z) (d : ℝ) :
    spectral k h z * (∫ y in (0:ℝ)..d, slab k h z y) =
      flux k h z d (contact k h d) (slope k h d) - (beta k h:ℂ)*source k h z d := by
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => flux_slab hk hz y)
      ((continuous_const.mul (slab_cont k h z)).intervalIntegrable _ _)]
  simp only [Complex.ofReal_zero,contact_zero,slope_zero hk,source,inc,mul_zero,
    Complex.exp_zero,sub_self,sub_zero]
  simp [flux]

/-- At a rate ξ with z² = ρ - ξ the entire integral on the left is
annihilated by passage to the density at ξ. -/
theorem green_formula (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) (hz : Regular k h z) (d : ℝ) :
    deriv (green k h d z) t + spectral k h z * green k h d z t =
      flux k h z d (deficit k h 0 d t) (deficit k h 1 d t) -
      (beta k h:ℂ)*source k h z (logGap k h t) := by
  have ha := integrate_time hk hh ht z d
  have hb := integrate_time hk hh ht z (realLogGap k h t)
  have hc := integrate_slab hk hz (realLogGap k h t)
  rw [(contacts hk h t).1,(contacts hk h t).2] at hb
  rw [(green_dt hk hh ht d z).deriv,green,intervalIntegral.integral_sub
    ((slab_cont k h z).intervalIntegrable _ _) ((right_slice (field_cont hk hh z) ht).intervalIntegrable _ _),
    show logGap k h t = (realLogGap k h t:ℂ) by rw [realLogGap,Complex.ofReal_sub];rfl]
  linear_combination ha - hb + hc

end
end AmericanPutConvexity.Price
