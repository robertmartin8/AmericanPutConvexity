import AmericanPutConvexity.Geometry.HeatMass

/-!
# Finiteness of the flux measure

Fatou's lemma applied to the wall kernel bounds the total mass in extended
nonnegative reals, before any finiteness assumption on the flux.
-/

namespace AmericanPutConvexity.Geometry

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Mass bound for a possibly infinite flux satisfying the first heat identity. -/
theorem heat_mass_le_ennreal {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    {b : ℝ → ℝ} {L : ℝ} (hb : Measurable b) (hlim : Tendsto b atTop (𝓝 L))
    (hint : ∀ᶠ t : ℝ in atTop, IntegrableOn
      (fun s => Real.sqrt t / Real.sqrt (t - s) * Real.exp (-((b s - b t)^2) / (4 * (t-s))))
      (Iio t) ν)
    (heq : ∀ᶠ t : ℝ in atTop, (∫ s in Iio t,
      Real.sqrt t / Real.sqrt (t - s) * Real.exp (-((b s - b t)^2) / (4 * (t-s))) ∂ν) =
      ∫ y, Real.exp (-((y - b t)^2) / (4*t)) ∂μ) :
    ν univ ≤ μ univ := by
  let K (t : ℝ) := (Iio t).indicator (fun s => Real.sqrt t / Real.sqrt (t - s) *
    Real.exp (-((b s - b t)^2) / (4 * (t-s))))
  have hK (t s : ℝ) : 0 ≤ K t s := by
    apply indicator_nonneg _ s
    intro y _
    positivity
  let F (t s : ℝ) := ENNReal.ofReal (K t s)
  have hmeas (t : ℝ) : Measurable (F t) := by
    unfold F K
    apply Measurable.ennreal_ofReal
    apply Measurable.indicator _ measurableSet_Iio
    fun_prop
  have hliminf (s : ℝ) : liminf (fun t => F t s) atTop = 1 := by
    have h := ENNReal.tendsto_ofReal (wall_kernel_tendsto hlim s)
    rw [ENNReal.ofReal_one] at h
    apply Tendsto.liminf_eq
    apply h.congr'
    filter_upwards [eventually_gt_atTop s] with t ht
    simp only [F, K, indicator_of_mem (show s ∈ Iio t from ht)]
  calc
    ν univ = ∫⁻ s, liminf (fun t => F t s) atTop ∂ν := by
      simp only [hliminf, lintegral_one]
    _ ≤ liminf (fun t => ∫⁻ s, F t s ∂ν) atTop := lintegral_liminf_le hmeas
    _ ≤ μ univ := by
      refine liminf_le_of_frequently_le ?_
      apply Eventually.frequently
      filter_upwards [hint, heq, eventually_ge_atTop (0 : ℝ)] with t hi he ht
      have hki : Integrable (K t) ν := (integrable_indicator_iff measurableSet_Iio).mpr hi
      unfold F
      rw [← ofReal_integral_eq_lintegral_ofReal hki (Eventually.of_forall (hK t))]
      have hle : (∫ s, K t s ∂ν) ≤ μ.real univ := by
        calc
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
      simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ univ)] using
        ENNReal.ofReal_le_ofReal hle

/-- The first heat identity forces the flux measure to be finite. -/
theorem heat_mass_finite {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    {b : ℝ → ℝ} {L : ℝ} (hb : Measurable b) (hlim : Tendsto b atTop (𝓝 L))
    (hint : ∀ᶠ t : ℝ in atTop, IntegrableOn
      (fun s => Real.sqrt t / Real.sqrt (t - s) * Real.exp (-((b s - b t)^2) / (4 * (t-s))))
      (Iio t) ν)
    (heq : ∀ᶠ t : ℝ in atTop, (∫ s in Iio t,
      Real.sqrt t / Real.sqrt (t - s) * Real.exp (-((b s - b t)^2) / (4 * (t-s))) ∂ν) =
      ∫ y, Real.exp (-((y - b t)^2) / (4*t)) ∂μ) :
    IsFiniteMeasure ν :=
  ⟨lt_of_le_of_lt (heat_mass_le_ennreal hb hlim hint heq) (measure_lt_top μ univ)⟩

end AmericanPutConvexity.Geometry
