import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

namespace AmericanPutConvexity.Geometry

open Filter Set MeasureTheory Asymptotics
open scoped Topology Interval

private theorem mass_difference_abs {ν : Measure ℝ} [IsFiniteMeasure ν] (a b : ℝ) :
    |ν.real (Iic b) - ν.real (Iic a)| = ν.real (Ι a b) := by
  have h := intervalIntegral.abs_integral_eq_abs_integral_uIoc
    (μ := ν) (a := a) (b := b) (fun _ => (1 : ℝ))
  simpa only [intervalIntegral.integral_const_of_cdf, setIntegral_const,
    smul_eq_mul, mul_one, abs_of_nonneg measureReal_nonneg] using h

private theorem cut_error_bound {ν : Measure ℝ} [IsFiniteMeasure ν] {a b k ε : ℝ}
    {f : ℝ → ℝ} (ha : IntegrableOn f (Iic a) ν) (hb : IntegrableOn f (Iic b) ν)
    (h : ∀ s ∈ Ι a b, ‖f s - k‖ ≤ ε) :
    ‖(∫ s in Iic b, f s ∂ν) - ((∫ s in Iic a, f s ∂ν) +
      k * (ν.real (Iic b) - ν.real (Iic a)))‖ ≤
      ε * ‖ν.real (Iic b) - ν.real (Iic a)‖ := by
  have hi : IntervalIntegrable f ν a b :=
    ⟨hb.mono_set Ioc_subset_Iic_self, ha.mono_set Ioc_subset_Iic_self⟩
  rw [← sub_sub, intervalIntegral.integral_Iic_sub_Iic ha hb,
    mul_comm k, ← smul_eq_mul, ← intervalIntegral.integral_const_of_cdf,
    ← intervalIntegral.integral_sub hi intervalIntegrable_const,
    Real.norm_eq_abs, Real.norm_eq_abs, mass_difference_abs,
    intervalIntegral.abs_integral_eq_abs_integral_uIoc]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top ν _) h

private theorem continuous_moving_interval {F : ℝ → ℝ → ℝ} {t ε : ℝ}
    (hc : ContinuousAt (Function.uncurry F) (t,t-1)) (he : 0 < ε) :
    ∀ᶠ x in 𝓝 t, ∀ s ∈ Ι (t-1) (x-1), ‖F x s - F t (t-1)‖ ≤ ε := by
  have ht : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,t-1), ‖F p.1 p.2 - F t (t-1)‖ ≤ ε := by
    filter_upwards [hc (Metric.ball_mem_nhds _ he)] with p hp
    have h := Metric.mem_ball.mp hp
    rw [dist_eq_norm] at h
    exact h.le
  rw [nhds_prod_eq] at ht
  obtain ⟨_, hx, _, hy, hxy⟩ := eventually_prod_iff.mp ht
  have hv : Tendsto (fun x : ℝ => x-1) (𝓝 t) (𝓝 (t-1)) :=
    tendsto_id.sub_const _
  have hu : Tendsto (fun _ : ℝ => t-1) (𝓝 t) (𝓝 (t-1)) := tendsto_const_nhds
  filter_upwards [hx, (hu.uIcc hv).eventually hy.smallSets] with x h₁ h₂ s hs
  exact hxy h₁ (h₂ s (uIoc_subset_uIcc hs))


/-- A local integral representation of cumulative increments supplies the
derivative required by the moving cutoff rule. -/
theorem cdf_deriv_of_local_integral {ν : Measure ℝ} {a : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousAt g a) (hm : StronglyMeasurableAtFilter g (𝓝 a) volume)
    (he : ∀ᶠ y in 𝓝 a, ν.real (Iic y) - ν.real (Iic a) = ∫ s in a..y, g s) :
    HasDerivAt (fun y => ν.real (Iic y)) (g a) a := by
  have h := intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hm hg
  apply (h.add_const (ν.real (Iic a))).congr_of_eventuallyEq
  filter_upwards [he] with y hy using (sub_eq_iff_eq_add).mp hy

/-- A moving upper cutoff adds the boundary value times the derivative
of the cumulative mass. Only joint continuity at the moving endpoint
is needed beyond differentiation with the cutoff held fixed. -/
theorem moving_cut_deriv {ν : Measure ℝ} [IsFiniteMeasure ν] {t d m : ℝ}
    {F : ℝ → ℝ → ℝ} (hm : HasDerivAt (fun y => ν.real (Iic y)) m (t-1))
    (hc : ContinuousAt (Function.uncurry F) (t,t-1))
    (hi : ∀ᶠ x in 𝓝 t, IntegrableOn (F x) (Iic (x-1)) ν ∧
      IntegrableOn (F x) (Iic (t-1)) ν)
    (hd : HasDerivAt (fun x => ∫ s in Iic (t-1), F x s ∂ν) d t) :
    HasDerivAt (fun x => ∫ s in Iic (x-1), F x s ∂ν) (d + F t (t-1)*m) t := by
  let M := fun x : ℝ => ν.real (Iic (x-1))
  let G := fun x : ℝ => ∫ s in Iic (x-1), F x s ∂ν
  let H := fun x : ℝ => (∫ s in Iic (t-1), F x s ∂ν) + F t (t-1) * (M x - M t)
  have hM : HasDerivAt M m t := by
    have h := hm.comp t ((hasDerivAt_id' t).sub_const 1)
    rw [mul_one] at h
    exact h
  have hH : HasDerivAt H (d + F t (t-1)*m) t :=
    hd.add ((hM.sub_const (M t)).const_mul (F t (t-1)))
  have herr : (fun x => G x - H x) =o[𝓝 t] (fun x => M x - M t) := by
    refine isLittleO_iff.mpr ?_
    intro ε hε
    filter_upwards [hi, continuous_moving_interval hc hε] with x hx h
    exact cut_error_bound hx.2 hx.1 h
  have ht : G t = H t := by simp only [G, H, sub_self, mul_zero, add_zero]
  rw [hasDerivAt_iff_isLittleO]
  apply ((herr.trans_isBigO hM.isBigO_sub).add
    (hasDerivAt_iff_isLittleO.mp hH)).congr_left
  intro x
  change G x - H x + (H x - H t - (x-t) • (d + F t (t-1)*m)) =
    G x - G t - (x-t) • (d + F t (t-1)*m)
  rw [ht]
  abel

end AmericanPutConvexity.Geometry
