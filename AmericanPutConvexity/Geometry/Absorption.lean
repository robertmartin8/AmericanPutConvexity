import AmericanPutConvexity.Geometry.Feedback
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace AmericanPutConvexity.Geometry

open Filter Set
open scoped Topology

private theorem transfer_scaled_limit {p f g e : ℝ → ℝ} {a : ℝ}
    (hp : ∀ᶠ t in atTop, 0 ≤ p t)
    (hg : Tendsto (fun t => p t * g t) atTop (𝓝 a))
    (he : Tendsto (fun t => p t * e t) atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, |f t - g t| ≤ e t) :
    Tendsto (fun t => p t * f t) atTop (𝓝 a) := by
  have hl := hg.sub he
  have hu := hg.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hp, h] with t ht hb
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hb).1]) ht
  · filter_upwards [hp, h] with t ht hb
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hb).2]) ht

private theorem unscale_limit {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun t => t^2 * Real.sqrt t * f t) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => t^2 * Real.sqrt t) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_atTop₀ Real.tendsto_sqrt_atTop
  apply (h.div_atTop hp).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The recent-history error may involve the derivative itself. First a
compact-interval maximum argument bounds the derivative on the tail. The
scaled errors then vanish, leaving the logarithmic slope of the old history. -/
theorem history_limits {J V W E : ℝ → ℝ} {A : ℝ} (ha : 0 < A)
    (hc : ∀ᶠ t in atTop, ContinuousAt (deriv J) t)
    (hv : Tendsto (fun t => t * Real.sqrt t * V t) atTop (𝓝 A))
    (hw : Tendsto (fun t => t^2 * Real.sqrt t * W t) atTop (𝓝 (-(3/2)*A)))
    (he : Tendsto (fun t => t^2 * Real.sqrt t * E t) atTop (𝓝 0))
    (h0 : ∀ᶠ t in atTop, |J t - V t| ≤ E t)
    (h1 : ∀ᶠ t in atTop, ∃ s ∈ Set.Icc (t-1) t,
      |deriv J t - W t| ≤ E t * (1 + |deriv J s|)) :
    Tendsto (fun t => t * Real.sqrt t * J t) atTop (𝓝 A) ∧
      Tendsto (fun t => t * (deriv J t / J t)) atTop (𝓝 (-(3/2))) := by
  have hW := (unscale_limit hw).abs
  rw [abs_zero] at hW
  have hfeedback : ∀ᶠ t in atTop, ∃ s ∈ Icc (t-1) t,
      |deriv J t| ≤ 1 + |deriv J s| / 2 := by
    filter_upwards [h1, hW.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
      (unscale_limit he).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))]
      with t h ht hu
    obtain ⟨s, hs, hb⟩ := h
    refine ⟨s, hs, ?_⟩
    have hm := mul_le_mul_of_nonneg_right hu.le (by positivity : 0 ≤ 1 + |deriv J s|)
    linarith [abs_sub_abs_le_abs_sub (deriv J t) (W t)]
  obtain ⟨B, hB⟩ := absorb_recent zero_lt_one hc hfeedback
  obtain ⟨T, hT⟩ := eventually_atTop.mp hB
  have hD : ∀ᶠ t in atTop, |deriv J t - W t| ≤ E t * (1+B) := by
    filter_upwards [h0, h1, eventually_ge_atTop (T+1)] with t hj h ht
    obtain ⟨s, hs, hb⟩ := h
    have hp := (abs_nonneg _).trans hj
    exact hb.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (hT s (by linarith [hs.1])) 1) hp)
  have he₀ : Tendsto (fun t => t * Real.sqrt t * E t) atTop (𝓝 0) := by
    apply (he.div_atTop tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change t^2 * Real.sqrt t * E t / t = _
    rw [show t^2 * Real.sqrt t * E t = t * (t * Real.sqrt t * E t) by ring]
    exact mul_div_cancel_left₀ _ ht.ne'
  have he₁ : Tendsto (fun t => t^2 * Real.sqrt t * (E t * (1+B))) atTop (𝓝 0) := by
    simpa only [mul_assoc, zero_mul] using he.mul_const (1+B)
  have hj := transfer_scaled_limit (p := fun t => t * Real.sqrt t)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by positivity) hv he₀ h0
  have hd := transfer_scaled_limit (p := fun t => t^2 * Real.sqrt t)
    (Eventually.of_forall fun t => by positivity) hw he₁ hD
  exact ⟨hj,(profile_ratio_limits ha hj hd).2⟩

end AmericanPutConvexity.Geometry
