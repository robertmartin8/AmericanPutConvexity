import AmericanPutConvexity.Hyper.Barrier
import AmericanPutConvexity.Geometry.OldHistory

/-! # Heat history between half the current time and one unit ago

The exponential estimate on the actual boundary controls the spatial gap
uniformly in this range. It makes the flux negligible even on the derivative
scale. The velocity hypothesis is used only for the differentiated kernel. -/

namespace AmericanPutConvexity.Geometry
open Set MeasureTheory Filter Hyper Stopping
open scoped Topology
noncomputable section

private theorem heat_prefactor_bound (r z : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    ‖z/(u*Real.sqrt u)*Real.exp (-(r^2)/(4*u))‖ ≤ |z| := by
  have hu0 : 0 < u := by linarith
  have h1 : 1 ≤ u*Real.sqrt u := one_le_mul_of_one_le_of_one_le hu (Real.one_le_sqrt.mpr hu)
  have he : Real.exp (-(r^2)/(4*u)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < u*Real.sqrt u)]
  exact (mul_le_of_le_one_right (by positivity) he).trans
    (div_le_self (abs_nonneg _) h1)

theorem oldHeatKernel_bound (r : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    ‖oldHeatKernel r u‖ ≤ |r| :=
  heat_prefactor_bound _ _ hu

theorem oldHeatKernelDt_bound {r u : ℝ} (v : ℝ) (hr : |r| ≤ 1) (hu : 1 ≤ u) :
    ‖oldHeatKernelDt r u v‖ ≤ 2*(|r|+|v|) := by
  apply (heat_prefactor_bound r _ hu).trans
  have hu0 : 0 < u := by linarith
  have h1 : |3*r/(2*u)| ≤ 3*|r|/2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2*u),
      abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h2 : |2*r*v| ≤ 2*|v| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
    linarith
  have h3 : |r^2/u| ≤ |r| := by
    rw [abs_div, abs_pow, abs_of_pos hu0, sq]
    exact (div_le_self (by positivity) hu).trans (mul_le_of_le_one_right (abs_nonneg _) hr)
  have h4 : |r*(2*r*v + r^2/u)/(4*u)| ≤ (2*|v| + |r|)/4 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4*u)]
    apply div_le_div₀ (by positivity) _ (by norm_num) (by linarith)
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans
      ((abs_add_le _ _).trans (add_le_add h2 h3))
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) h4).trans
  rw [abs_neg]
  linarith [abs_nonneg r, abs_nonneg v]

variable {k h : ℝ}

private theorem exp_weight_zero {a : ℝ} (ha : 0 < a) (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun t : ℝ => t^2*Real.sqrt t * (C*Real.exp (-a*t))) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => a*t) atTop atTop := tendsto_id.const_mul_atTop ha
  have hz := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp ht).const_mul (C/a^3)
  rw [mul_zero] at hz
  apply squeeze_zero' _ _ hz
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
    positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht0 : 0 < t := by linarith
  have hroot : Real.sqrt t ≤ t := by nlinarith [Real.sq_sqrt ht0.le]
  calc
    _ ≤ t^2*t * (C*Real.exp (-a*t)) := by gcongr
    _ = _ := by
      simp only [Function.comp_apply, neg_mul]
      field_simp

private theorem middle_envelope (hk : 0 < k) (hh : 0 ≤ h) :
    ∃ E : ℝ → ℝ, (∀ t, 0 ≤ E t) ∧ Tendsto E atTop (𝓝 0) ∧
      Tendsto (fun t => t^2*Real.sqrt t * E t) atTop (𝓝 0) ∧
      ∀ t, 0 < t → ∀ s, t/2 ≤ s →
        |canonicalLogBoundary k h s - canonicalLogBoundary k h t| ≤ E t := by
  let R := speed k h ^ 2 / 2
  let a := (k-h-1)/2
  let p := floorPrice k h
  let C := 4 * (Real.exp |a| * Real.exp (|a| * (-Real.log p))) / p
  have hp : 0 < p := floor_pos hk h
  have hR : 0 < R := by
    have hsp := speed_pos hk h
    unfold R
    positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨fun t => 2*C*Real.exp (-R*t), fun t => by positivity, ?_,
    exp_weight_zero hR (2*C) (by positivity), ?_⟩
  · have hneg : Tendsto (fun t : ℝ => -R*t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hR)
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp hneg).const_mul (2*C)
  intro t ht s hs
  have hb (u : ℝ) (hu : t/2 ≤ u) :
      |canonicalLogBoundary k h u - Real.log p| ≤ C*Real.exp (-R*t) := by
    have hg := log_gap_bound hk hh (show 0 < u by linarith)
    dsimp only at hg
    rw [logGap,logPrice,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hg
    apply hg.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    unfold R
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (speed k h))]
  rw [← sub_sub_sub_cancel_right (canonicalLogBoundary k h s)
    (canonicalLogBoundary k h t) (Real.log p)]
  apply (abs_sub _ _).trans
  linarith [hb s hs, hb t (by linarith)]

private theorem middle_integral_limit (ν : Measure ℝ) [IsFiniteMeasure ν]
    {f : ℝ → ℝ → ℝ} {E : ℝ → ℝ} (hE : ∀ t, 0 ≤ E t)
    (hz : Tendsto (fun t => t^2*Real.sqrt t * E t) atTop (𝓝 0))
    (hb : ∀ᶠ t in atTop, ∀ s ∈ Ioc (t/2) (t-1), ‖f t s‖ ≤ E t) :
    Tendsto (fun t => t^2*Real.sqrt t * ∫ s in Ioc (t/2) (t-1), f t s ∂ν) atTop (𝓝 0) := by
  have hh := hz.mul_const (ν.real univ)
  rw [zero_mul] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hh
  filter_upwards [hb] with t ht
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ t^2*Real.sqrt t), mul_assoc _ (E t)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_setIntegral_le_of_norm_le_const (measure_lt_top ν _) ht).trans
  exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (hE t)

theorem middle_limit (ν : Measure ℝ) [IsFiniteMeasure ν] (hk : 0 < k) (hh : 0 ≤ h) :
    Tendsto (fun t => t^2*Real.sqrt t * ∫ s in Ioc (t/2) (t-1),
      oldHeatKernel (canonicalLogBoundary k h s - canonicalLogBoundary k h t) (t-s) ∂ν)
      atTop (𝓝 0) := by
  obtain ⟨E,hE,_,hz,hb⟩ := middle_envelope hk hh
  apply middle_integral_limit ν hE hz
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  intro s hs
  exact (oldHeatKernel_bound _ (by linarith [hs.2])).trans (hb t ht s hs.1.le)

theorem middleDt_limit (ν : Measure ℝ) [IsFiniteMeasure ν] (hk : 0 < k) (hh : 0 ≤ h)
    (hv : Tendsto (fun t => t^2*Real.sqrt t * |deriv (canonicalLogBoundary k h) t|) atTop (𝓝 0)) :
    Tendsto (fun t => t^2*Real.sqrt t * ∫ s in Ioc (t/2) (t-1),
      oldHeatKernelDt (canonicalLogBoundary k h s - canonicalLogBoundary k h t) (t-s)
        (deriv (canonicalLogBoundary k h) t) ∂ν) atTop (𝓝 0) := by
  obtain ⟨E,hE,he,hz,hb⟩ := middle_envelope hk hh
  let D := fun t => 2*(E t + |deriv (canonicalLogBoundary k h) t|)
  have hD (t) : 0 ≤ D t := by
    unfold D
    have := hE t
    positivity
  have hdz : Tendsto (fun t => t^2*Real.sqrt t * D t) atTop (𝓝 0) := by
    have hh' := (hz.add hv).const_mul 2
    rw [zero_add, mul_zero] at hh'
    apply hh'.congr
    intro t
    unfold D
    ring
  apply middle_integral_limit ν hD hdz
  filter_upwards [eventually_gt_atTop (0 : ℝ), he.eventually_lt_const zero_lt_one] with t ht ht'
  intro s hs
  have hgap := hb t ht s hs.1.le
  apply (oldHeatKernelDt_bound _ (hgap.trans ht'.le) (by linarith [hs.2])).trans
  unfold D
  gcongr

theorem middleEndpoint_limit (hk : 0 < k) (hh : 0 ≤ h) :
    Tendsto (fun t => t^2*Real.sqrt t *
      oldHeatKernel (canonicalLogBoundary k h (t-1) - canonicalLogBoundary k h t) 1)
      atTop (𝓝 0) := by
  obtain ⟨E,_,_,hz,hb⟩ := middle_envelope hk hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hz
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ t^2*Real.sqrt t)]
  exact mul_le_mul_of_nonneg_left
    ((oldHeatKernel_bound _ le_rfl).trans (hb t (by linarith) (t-1) (by linarith))) (by positivity)

end
end AmericanPutConvexity.Geometry
