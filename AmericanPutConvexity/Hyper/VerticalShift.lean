import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Moving a vertical line of integration

A rectangle argument for analytic functions with uniform decay across a
strip. Integrability is required only at the two vertical endpoints.
-/

namespace AmericanPutConvexity.Hyper

open Set Filter MeasureTheory Complex
open scoped Topology

/-- The two vertical integrals agree when the horizontal contributions vanish
uniformly at both ends of the strip. -/
theorem vertical_shift {F : ℂ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (hd : ∀ z : ℂ, z.re ∈ Icc u v → DifferentiableAt ℂ F z)
    (hu : Integrable (fun y : ℝ => F (↑u + ↑y * Complex.I)))
    (hv : Integrable (fun y : ℝ => F (↑v + ↑y * Complex.I)))
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ Icc u v, ∀ y : ℝ,
      R ≤ |y| → ‖F (↑x + ↑y * Complex.I)‖ ≤ ε) :
    (∫ y : ℝ, F (↑u + ↑y * Complex.I)) = ∫ y : ℝ, F (↑v + ↑y * Complex.I) := by
  let H := fun y : ℝ => ∫ x : ℝ in u..v, F (↑x + ↑y * I)
  have hH (g : ℝ → ℝ) (hg : ∀ t, t ≤ |g t|) :
      Tendsto (fun t => H (g t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (|v - u| + 1)
    have hp : 0 < |v - u| + 1 := by positivity
    have hδ : 0 < δ := div_pos hε hp
    obtain ⟨R, hR⟩ := hdec δ hδ
    filter_upwards [eventually_ge_atTop R] with t ht
    rw [dist_zero_right]
    calc
      ‖H (g t)‖ ≤ δ * |v - u| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro x hx
        rw [uIoc_of_le huv] at hx
        exact hR x (Ioc_subset_Icc_self hx) _ (ht.trans (hg t))
      _ < δ * (|v - u| + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = ε := div_mul_cancel₀ ε hp.ne'
  have hbot := hH Neg.neg (by intro t; rw [abs_neg]; exact le_abs_self _)
  have htop := hH id le_abs_self
  have hleft := intervalIntegral_tendsto_integral hu tendsto_neg_atTop_atBot tendsto_id
  have hright := intervalIntegral_tendsto_integral hv tendsto_neg_atTop_atBot tendsto_id
  have hlim := (((hbot.sub htop).add (hright.const_smul I)).sub (hleft.const_smul I))
  have hzero : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop
      (𝓝 ((0 - 0 + I • (∫ y : ℝ, F (↑v + ↑y * I))) -
        I • (∫ y : ℝ, F (↑u + ↑y * I)))) := by
    apply hlim.congr'
    apply Eventually.of_forall
    intro t
    apply integral_boundary_rect_eq_zero_of_differentiableOn F ⟨u, -t⟩ ⟨v, t⟩
    intro z hz
    apply (hd z _).differentiableWithinAt
    have hz' : z.re ∈ uIcc u v := hz.1
    rwa [uIcc_of_le huv] at hz'
  have heq := tendsto_nhds_unique hzero tendsto_const_nhds
  rw [sub_self, zero_add, sub_eq_zero, smul_eq_mul, smul_eq_mul] at heq
  exact (mul_left_cancel₀ I_ne_zero heq).symm

end AmericanPutConvexity.Hyper
