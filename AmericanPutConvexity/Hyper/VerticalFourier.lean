import Mathlib.Analysis.Fourier.Inversion

/-!
# Fourier inversion at the origin in angular frequency
-/

namespace AmericanPutConvexity.Hyper

open MeasureTheory
open scoped FourierTransform

/-- Inverse Fourier integral with angular frequency. -/
noncomputable def inverseLine (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (∫ y : ℝ, Complex.exp (↑x * (↑y : ℂ) * Complex.I) * g y) / (2 * Real.pi)

variable {g : ℝ → ℂ}

private theorem inverseLine_eq_fourier (g : ℝ → ℂ) :
    inverseLine g = fun x : ℝ => 𝓕 g ((-2 * Real.pi)⁻¹ * x) / (2 * Real.pi) := by
  funext x
  rw [inverseLine, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have he : -2 * Real.pi * y * ((-2 * Real.pi)⁻¹ * x) = x * y := by
    field_simp
  rw [he, Complex.ofReal_mul, smul_eq_mul]

theorem inverseLine_continuous (hg : Integrable g) : Continuous (inverseLine g) := by
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg
  rw [inverseLine_eq_fourier]
  exact (hc.comp (continuous_const.mul continuous_id)).div_const _

theorem inverseLine_invert (hg : Integrable g) (hc : ContinuousAt g 0)
    (hi : Integrable (inverseLine g)) : (∫ x, inverseLine g x) = g 0 := by
  have hπ : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hn : (-2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  rw [inverseLine_eq_fourier] at hi ⊢
  have hf : Integrable (𝓕 g) := by
    apply (integrable_comp_mul_left_iff _ hn).mp
    simpa only [div_mul_cancel₀ _ hπ] using hi.mul_const (2 * Real.pi : ℂ)
  have h := hg.fourierInv_fourier_eq hf hc
  rw [Real.fourierInv_eq_fourier_neg, neg_zero, Real.fourier_real_eq_integral_exp_smul] at h
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_smul] at h
  rw [integral_div, Measure.integral_comp_mul_left, inv_inv, neg_mul, abs_neg,
    abs_of_pos (by positivity), Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_div_cancel_left₀ _ hπ]
  exact h

end AmericanPutConvexity.Hyper
