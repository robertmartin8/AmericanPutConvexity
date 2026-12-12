import AmericanPutConvexity.Hyper.CanonicalMaster
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform low-rate range for the imaginary-part obstruction

For nonnegative dividends and `0 < k ≤ a ≤ 1`, the threshold product is
bounded below by its dividend-free value at `a`. This reduces the whole
parameter range to one logarithmic inequality.
-/

namespace AmericanPutConvexity.Hyper

variable {k h a : ℝ}

/-- The dividend-free product decreases with the rate. The log tangent
inequality applied to the ratio of the two arguments avoids differentiation. -/
private theorem pick_log_decreasing (hk : 0 < k) (hka : k ≤ a) :
    (1 + a) * Real.log (1 + 1/a) ≤ (1 + k) * Real.log (1 + 1/k) := by
  have ha := hk.trans_le hka
  have hp : 0 < 1 + 1/k := by positivity
  have hq : 0 < 1 + 1/a := by positivity
  have ht := Real.one_sub_inv_le_log_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne', inv_div] at ht
  have hb := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+k by positivity)
  rw [show (1+k) * (1-(1+1/a)/(1+1/k)) = (a-k) * (1/a) by field_simp; ring] at hb
  have hc : Real.log (1 + 1/a) ≤ 1/a := by
    linarith [Real.log_le_sub_one_of_pos hq]
  linarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hka)]

/-- The lower bound is sharp when `h = 0` and `k = a`. -/
theorem pick_range_bound (hk : 0 < k) (hh : 0 ≤ h) (hka : k ≤ a) (ha : a ≤ 1) :
    (1 + a) / 2 * Real.log (1 + 1/a) ≤ speed k h * (-Real.log (floorPrice k h)) := by
  have hb := beta_pos hk h
  have hbg : beta k h * (gamma k h - 1) ≥ 0 := by
    rw [← balance_floor_gamma hk h]
    exact mul_nonneg hh (floor_pos hk h).le
  have hg : 0 ≤ gamma k h - 1 := nonneg_of_mul_nonneg_right hbg hb
  have hbk : beta k h ≤ k := by linarith [balance_beta_gamma hk h]
  have hv : (1+k)/2 ≤ speed k h := by
    have he : beta k h + gamma k h = 2 * speed k h := by unfold beta gamma; ring
    have hp := mul_nonneg (sub_nonneg.mpr (hbk.trans (hka.trans ha))) hg
    linarith [balance_beta_gamma hk h]
  have he : (floorPrice k h)⁻¹ = 1 + 1 / beta k h := by
    rw [floorPrice, inv_div]
    field_simp
    ring
  have hl : Real.log (1+1/k) ≤ -Real.log (floorPrice k h) := by
    rw [← Real.log_inv, he]
    exact Real.log_le_log (by positivity)
      (add_le_add_right (one_div_le_one_div_of_le hb hbk) _)
  have hu : 0 ≤ Real.log (1+1/k) := Real.log_nonneg (by simp [hk.le])
  calc
    _ ≤ (1+k)/2 * Real.log (1+1/k) := by linarith [pick_log_decreasing hk hka]
    _ ≤ _ := mul_le_mul hv hl hu (speed_pos hk h).le

theorem pick_range_zero_dividend (hk : 0 < k) :
    speed k 0 * (-Real.log (floorPrice k 0)) = (1+k)/2 * Real.log (1+1/k) := by
  have hg : gamma k 0 = 1 := by
    have hbg := balance_floor_gamma hk 0
    rw [zero_mul, eq_comm, mul_eq_zero] at hbg
    exact sub_eq_zero.mp (hbg.resolve_left (beta_pos hk 0).ne')
  have hb := balance_beta_gamma hk 0
  rw [hg, mul_one] at hb
  have hv : speed k 0 = (1+k)/2 := by unfold gamma at hg; linarith
  have he : (floorPrice k 0)⁻¹ = 1+1/k := by
    rw [floorPrice, hb, inv_div]
    field_simp
    ring
  rw [hv, ← Real.log_inv, he]

/-- A rational certificate at the endpoint, using `530 = 2^9 * (530/512)`. -/
private theorem pick_numeric :
    Real.pi < (1 + 1/529)/2 * Real.log (1 + 1/(1/529)) := by
  have he := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 530/512 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), show (512 : ℝ) = 2^9 by norm_num,
    Real.log_pow] at he
  rw [show (1:ℝ) + 1/(1/529) = 530 by norm_num]
  norm_num at he
  linarith [Real.pi_lt_d4, Real.log_two_gt_d9]

theorem pick_low_rate_uniform (hk : 0 < k) (hh : 0 ≤ h) (hsmall : k ≤ 1/529) :
    Real.pi < speed k h * (-Real.log (floorPrice k h)) :=
  pick_numeric.trans_le (pick_range_bound hk hh hsmall (by norm_num))

theorem pick_low_rate (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) (hsmall : k ≤ 1/1024) :
    Real.pi < speed k h * (-Real.log (floorPrice k h)) := by
  have _ := hhk
  exact pick_low_rate_uniform hk hh (hsmall.trans (by norm_num))

end AmericanPutConvexity.Hyper
