import AmericanPutConvexity.Hyper.BalanceKernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The phase inequality above the interest rate

The initial log gap is shorter than the distance to the strike. Their
sum still supplies a full sine period after multiplication by the speed.
-/

namespace AmericanPutConvexity.Hyper
noncomputable section

def weakA (k h : ℝ) := Real.log (k/h) - Real.log (floorPrice k h)
def weakT (k h : ℝ) := -Real.log (floorPrice k h)

variable {k h : ℝ}

theorem weak_carry_eq_at_expiry (hk : 0 < k) (hkh : k < h) :
    (gamma k h - 1) * Real.exp (weakA k h) = gamma k h := by
  have hh := hk.trans hkh
  have hf := floor_pos hk h
  have hb := beta_pos hk h
  rw [weakA,Real.exp_sub,Real.exp_log (div_pos hk hh),Real.exp_log hf]
  field_simp
  have he := balance_floor_gamma hk h
  have he' := balance_beta_gamma hk h
  linear_combination -(gamma k h) * he - (gamma k h - 1) * he'

theorem weak_parameters (hk : 0 < k) (hkh : k < h) (hu : h ≤ k+1) :
    1 ≤ gamma k h ∧ speed k h ≤ gamma k h ∧ gamma k h ≤ speed k h+1 ∧
    0 < weakA k h ∧ weakA k h ≤ weakT k h ∧
    (gamma k h-1)*Real.exp (weakA k h) ≤ gamma k h := by
  have hh := hk.trans hkh
  have hb := beta_pos hk h
  have he : gamma k h - 1 = h - k + beta k h := by unfold gamma beta; ring
  have hf : floorPrice k h < k/h := by
    rw [lt_div_iff₀ hh, mul_comm, balance_floor_gamma hk h]
    linarith [balance_beta_gamma hk h]
  refine ⟨by linarith, ?_, ?_, ?_, ?_, (weak_carry_eq_at_expiry hk hkh).le⟩
  · unfold gamma
    linarith
  · unfold gamma
    linarith
  · exact sub_pos.mpr (Real.log_lt_log (floor_pos hk h) hf)
  · unfold weakA weakT
    linarith [Real.log_neg (div_pos hk hh) ((div_lt_one hh).mpr hkh)]

private theorem weak_numeric (hsmall : k ≤ Real.exp (-10)) :
    4*Real.pi < 10*(1-k) + 1 + Real.log 10 := by
  have hlog : 2 < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num), show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_three]
  have hk : k ≤ 1/100 := by
    apply hsmall.trans
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have ht := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 10
    rw [← Real.exp_nat_mul] at ht
    norm_num at ht
    linarith
  linarith [Real.pi_lt_d2]

theorem weak_phase (hk : 0 < k) (hkh : k < h) (hu : h ≤ k+1)
    (hsmall : k ≤ Real.exp (-10)) :
    2*Real.pi < speed k h * (weakA k h + weakT k h) := by
  have hh := hk.trans hkh
  have hb := beta_pos hk h
  obtain ⟨hg,_,_,hA,_,_⟩ := weak_parameters hk hkh hu
  have hf : floorPrice k h ≤ k := by
    calc
      _ ≤ beta k h := div_le_self hb.le (by linarith)
      _ ≤ k := (le_mul_of_one_le_right hb.le hg).trans_eq (balance_beta_gamma hk h)
  have hlog := Real.log_le_log (floor_pos hk h) hf
  have hT : 10 ≤ weakT k h := by
    have hm := Real.log_le_log hk hsmall
    rw [Real.log_exp] at hm
    unfold weakT
    linarith
  have hA' : -Real.log h ≤ weakA k h := by
    rw [weakA, Real.log_div hk.ne' hh.ne']
    linarith
  have hv : 1 + (h-k) ≤ 2*speed k h := by
    unfold beta at hb
    linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < 10*h by positivity)
  rw [Real.log_mul (by norm_num) hh.ne'] at ht
  have h₁ := mul_le_mul_of_nonneg_right hv (add_pos hA (by linarith : 0 < weakT k h)).le
  have h₂ := mul_le_mul_of_nonneg_left hT (by linarith : 0 ≤ 1+(h-k))
  have h₃ := mul_nonneg (sub_nonneg.mpr hkh.le) hA.le
  linarith [weak_numeric hsmall]

end
end AmericanPutConvexity.Hyper
