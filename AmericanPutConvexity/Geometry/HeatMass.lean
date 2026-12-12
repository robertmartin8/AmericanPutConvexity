import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Flux mass bound from the first heat identity

Truncation at one turns the nonnegative wall kernel into a bounded family
with pointwise limit one. Its integral is controlled by the initial mass
without any uniform estimate near the moving upper endpoint.
-/

namespace AmericanPutConvexity.Geometry

open MeasureTheory Set Filter
open scoped Topology

theorem wall_kernel_tendsto {b : ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto b atTop (𝓝 L)) (s : ℝ) :
    Tendsto (fun t => Real.sqrt t / Real.sqrt (t - s) *
      Real.exp (-((b s - b t)^2) / (4 * (t - s)))) atTop (𝓝 1) := by
  have hd : Tendsto (fun t => t - s) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [eventually_ge_atTop (x + s)] with t ht
    exact le_sub_iff_add_le.mpr ht
  have hr : Tendsto (fun t => t / (t - s)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := s)).div_atTop hd)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop s] with t ht
    exact (eq_div_iff (sub_pos.mpr ht).ne').mpr (by
      rw [add_mul, one_mul, div_mul_cancel₀ _ (sub_pos.mpr ht).ne', sub_add_cancel])
  have hroot : Tendsto (fun t => Real.sqrt t / Real.sqrt (t - s)) atTop (𝓝 1) := by
    have h := hr.sqrt
    rw [Real.sqrt_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using Real.sqrt_div ht _
  have hexp := (((((tendsto_const_nhds (x := b s)).sub hlim).pow 2).neg).div_atTop
    (hd.const_mul_atTop (r := 4) (by norm_num))).rexp
  simpa only [Real.exp_zero, mul_one] using hroot.mul hexp

/-- The total wall flux cannot exceed the initial mass. -/
theorem heat_mass_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {b : ℝ → ℝ} {L : ℝ} (hb : Measurable b) (hlim : Tendsto b atTop (𝓝 L))
    (hint : ∀ᶠ t : ℝ in atTop, IntegrableOn
      (fun s => Real.sqrt t / Real.sqrt (t - s) * Real.exp (-((b s - b t)^2) / (4 * (t-s))))
      (Iio t) ν)
    (heq : ∀ᶠ t : ℝ in atTop, (∫ s in Iio t,
      Real.sqrt t / Real.sqrt (t - s) * Real.exp (-((b s - b t)^2) / (4 * (t-s))) ∂ν) =
      ∫ y, Real.exp (-((y - b t)^2) / (4*t)) ∂μ) :
    ν.real univ ≤ μ.real univ := by
  let K (t : ℝ) := (Iio t).indicator (fun s => Real.sqrt t / Real.sqrt (t - s) *
    Real.exp (-((b s - b t)^2) / (4 * (t-s))))
  let F (t s : ℝ) := min (K t s) 1
  have hK (t s : ℝ) : 0 ≤ K t s := by
    apply indicator_nonneg _ s
    intro y _
    positivity
  have hF (t s : ℝ) : 0 ≤ F t s := le_min (hK t s) zero_le_one
  have hmeas (t : ℝ) : Measurable (F t) := by
    unfold F K
    apply Measurable.min _ measurable_const
    apply Measurable.indicator _ measurableSet_Iio
    fun_prop
  have hconv (s : ℝ) : Tendsto (fun t => F t s) atTop (𝓝 1) := by
    have h := (wall_kernel_tendsto hlim s).min (tendsto_const_nhds (x := (1 : ℝ)))
    rw [min_self] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop s] with t ht
    simp only [F, K, indicator_of_mem (show s ∈ Iio t from ht)]
  have hintlim : Tendsto (fun t => ∫ s, F t s ∂ν) atTop (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun t => (hmeas t).aestronglyMeasurable
    · apply Eventually.of_forall
      intro t
      apply Eventually.of_forall
      intro s
      rw [Real.norm_of_nonneg (hF t s)]
      exact min_le_right _ _
    · exact integrable_const _
    · exact Eventually.of_forall hconv
  rw [integral_const, smul_eq_mul, mul_one] at hintlim
  apply le_of_tendsto hintlim
  filter_upwards [hint, heq, eventually_ge_atTop (0 : ℝ)] with t hi he ht
  calc
    _ ≤ ∫ s, K t s ∂ν := integral_mono_of_nonneg (Eventually.of_forall (hF t))
      ((integrable_indicator_iff measurableSet_Iio).mpr hi)
      (Eventually.of_forall fun _ => min_le_left _ _)
    _ = ∫ y, Real.exp (-((y - b t)^2) / (4*t)) ∂μ := by
      unfold K
      rw [integral_indicator measurableSet_Iio, he]
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (integrable_const _)
      apply Eventually.of_forall
      intro y
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    _ = μ.real univ := by rw [integral_const, smul_eq_mul, mul_one]

end AmericanPutConvexity.Geometry
