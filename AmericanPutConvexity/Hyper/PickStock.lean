import AmericanPutConvexity.Hyper.CanonicalMaster
import AmericanPutConvexity.Hyper.Regular

/-!
# Analytic stock correction below the second threshold

At positive maturity the error in linearizing the stock gap at the
perpetual floor is bounded by the square of the log gap. Its rate
transform is therefore analytic through the entire first band and is
real on the real axis in that domain.
-/

namespace AmericanPutConvexity.Hyper

open MeasureTheory Set Stopping

variable {k h t : ℝ}

/-- A global exponential remainder bound from two uses of the tangent
inequality at −x. -/
private theorem exp_quadratic {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp x - 1 - x| ≤ Real.exp x * x ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have h' : Real.exp x - 1 ≤ Real.exp x * x := by linarith
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x] : 0 ≤ Real.exp x - 1 - x)]
  linarith only [h', mul_le_mul_of_nonneg_right h' hx]

theorem stock_log_quadratic (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    ‖stockGap k h t - (floorPrice k h : ℂ) * logGap k h t‖ ≤ ‖(logGap k h ^ 2) t‖ := by
  let x := canonicalLogBoundary k h t - Real.log (floorPrice k h)
  have hs := floor_pos hk h
  have hf := stock_floor hk hh ht
  have hx : 0 ≤ x := sub_nonneg.mpr (Real.log_le_log hs hf)
  have he : floorPrice k h * Real.exp x = canonicalStockBoundary k h t := by
    unfold x canonicalLogBoundary
    rw [Real.exp_sub, Real.exp_log (hs.trans_le hf), Real.exp_log hs, mul_div_cancel₀ _ hs.ne']
  have hx' : logGap k h t = (x : ℂ) := by simp only [logGap, logPrice, x, Complex.ofReal_sub]
  rw [stock_gap_eq hk hh ht, ← mul_sub, Pi.pow_apply, norm_pow, hx', norm_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hs, abs_of_nonneg hx]
  calc
    _ ≤ floorPrice k h * (Real.exp x * x^2) :=
      mul_le_mul_of_nonneg_left (exp_quadratic hx) hs.le
    _ ≤ x^2 := by
      rw [← mul_assoc, he]
      exact mul_le_of_le_one_left (sq_nonneg _) (canonicalStockBoundary_lt_one hk.le ht).le

/-- Inside the common half-plane the stock transform splits into a positive
multiple of the log transform and a correction analytic up to the second
threshold. -/
theorem pick_stock_correction (hk : 0 < k) (hh : 0 ≤ h) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | z.re < 2 * speed k h ^ 2} ∧
      (∀ x : ℝ, x < 2 * speed k h ^ 2 → (H x).im = 0) ∧
      ∀ z : ℂ, z.re < 0 → rateTransform 0 (stockGap k h) z =
        (floorPrice k h : ℂ) * rateTransform 0 (logGap k h) z + H z := by
  let e := fun t => stockGap k h t - (floorPrice k h : ℂ) * logGap k h t
  have hm : Measurable e :=
    (measurable_stock_gap hk h).sub (measurable_const.mul (measurable_log_gap hk h))
  obtain ⟨B, hB, hb⟩ := power_decay hk hh 2
  have hbound : ∀ t > (0 : ℝ), ‖e t‖ ≤ B * Real.exp (-(2 * speed k h ^ 2)*t) := by
    intro t ht
    exact (stock_log_quadratic hk hh ht).trans (by simpa only [Nat.cast_ofNat] using hb t ht)
  refine ⟨rateTransform 0 e, rate_analytic hm le_rfl hB hbound, ?_, ?_⟩
  · intro x hx
    have hi := rate_integrable (z := (x : ℂ)) hm hbound hx
    change RCLike.im (∫ t in Ioi (0:ℝ), rateKernel e (x:ℂ) t) = (0:ℝ)
    rw [← integral_im hi]
    have he (t : ℝ) : RCLike.im (rateKernel e (x:ℂ) t) = 0 := by
      change (rateKernel e (x:ℂ) t).im = 0
      simp [rateKernel, e, stockGap, stockPrice, logGap, logPrice, Complex.mul_im, Complex.exp_im]
    simp only [he, integral_zero]
  · intro z hz
    have hpos := sq_pos_of_pos (speed_pos hk h)
    have hlog : IntegrableOn (rateKernel (logGap k h) z) (Ioi (0:ℝ)) := by
      simpa only [pow_one] using logGap_power_rate_integrable hk hh (hz.trans hpos)
        (m := 1) le_rfl
    have hi := rate_integrable (z := z) hm hbound (hz.trans (by positivity))
    have he : rateKernel (stockGap k h) z = fun t =>
        (floorPrice k h : ℂ) * rateKernel (logGap k h) z t + rateKernel e z t := by
      funext t
      unfold rateKernel e
      ring
    unfold rateTransform
    rw [he, integral_add (Integrable.const_mul hlog _) hi, integral_const_mul]

end AmericanPutConvexity.Hyper
