import AmericanPutConvexity.Hyper.PickGridData
import AmericanPutConvexity.Hyper.PickGridMoments

/-! # Concentration of the finite grid average

For a fixed positive maturity the centre of the binomial grid approaches
the target and the variance vanishes. Continuity at the target and boundedness
on nonnegative maturities suffice for convergence. -/

namespace AmericanPutConvexity.Hyper
open Filter
open scoped Topology

private theorem grid_center_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => n*(1-Real.exp (-t/n))) atTop (𝓝 t) := by
  have hu : Tendsto (fun n : ℕ => -t/(n:ℝ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_natCast_atTop_atTop.const_div_atTop _, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_ne_zero (neg_ne_zero.mpr ht.ne') (by positivity)
  have hx := ((Real.hasDerivAt_exp 0).tendsto_slope_zero.comp hu).const_mul t
  rw [Real.exp_zero, mul_one] at hx
  apply hx.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply, zero_add, smul_eq_mul]
  field_simp
  ring

private theorem grid_pointwise_error {f : ℝ → ℝ} {C t ε δ m x : ℝ}
    (hb : ∀ y : ℝ, 0 ≤ y → |f y| ≤ C) (ht : 0 < t) (hε : 0 < ε) (hδ : 0 < δ)
    (hf : ∀ ⦃y⦄, dist y t < δ → dist (f y) (f t) < ε/2)
    (hm : dist m t < δ/2) (hx : 0 ≤ x) :
    |f x - f t| ≤ ε/2 + (8*C/δ^2)*(x-m)^2 := by
  have hC := (abs_nonneg _).trans (hb t ht.le)
  by_cases h : dist x t < δ
  · have he := hf h
    rw [Real.dist_eq] at he
    exact he.le.trans (le_add_of_nonneg_right (by positivity))
  have hfar : δ/2 ≤ |x-m| := by
    rw [← Real.dist_eq]
    linarith [dist_triangle x m t]
  have hsq := pow_le_pow_left₀ (half_pos hδ).le hfar 2
  rw [sq_abs] at hsq
  have hbig : 2*C ≤ (8*C/δ^2)*(x-m)^2 := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < δ^2)).mpr
    linarith only [mul_le_mul_of_nonneg_left hsq hC]
  apply (abs_sub _ _).trans
  linarith [hb x hx, hb t ht.le]

private theorem grid_average_error {f : ℝ → ℝ} {C t ε δ m : ℝ}
    {w : ℕ → ℝ} {n : ℕ} (hw : ∀ r, 0 ≤ w r)
    (hs : ∑ r ∈ Finset.range (n^2+1), w r = 1)
    (hb : ∀ y : ℝ, 0 ≤ y → |f y| ≤ C) (ht : 0 < t) (hε : 0 < ε) (hδ : 0 < δ)
    (hf : ∀ ⦃y⦄, dist y t < δ → dist (f y) (f t) < ε/2) (hm : dist m t < δ/2) :
    |(∑ r ∈ Finset.range (n^2+1), w r * gridValues f n r) - f t| ≤
      ε/2 + 8*C/δ^2 * ∑ r ∈ Finset.range (n^2+1), w r * ((r:ℝ)/n-m)^2 := by
  let S := Finset.range (n^2+1)
  have he : (∑ r ∈ S, w r * (gridValues f n r - f t)) =
      (∑ r ∈ S, w r * gridValues f n r) - f t := by
    simp only [S, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  rw [← he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ S, (w r * (ε/2) + 8*C/δ^2 * (w r * ((r:ℝ)/n-m)^2)) := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul, abs_of_nonneg (hw r), mul_left_comm (8*C/δ^2), ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (grid_pointwise_error hb ht hε hδ hf hm (by positivity : 0 ≤ (r:ℝ)/n)) (hw r)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs, one_mul]

theorem grid_average_limit {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t)
    (hb : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |f x| ≤ C) (ht : 0 < t) :
    Tendsto (fun n => gridAverage f n t) atTop (𝓝 (f t)) := by
  obtain ⟨C,hC⟩ := hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hfδ⟩ := Metric.continuousAt_iff.mp hf (ε/2) (half_pos hε)
  let p := fun n : ℕ => 1-Real.exp (-t/n)
  have hp : Tendsto p atTop (𝓝 0) := by
    have he := (tendsto_natCast_atTop_atTop.const_div_atTop (-t)).rexp.const_sub 1
    simpa only [p, Real.exp_zero, sub_self] using he
  have hv : Tendsto (fun n => 8*C/δ^2 * (p n*(1-p n))) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (hp.mul (hp.const_sub 1)).const_mul (8*C/δ^2)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    Metric.tendsto_nhds.mp (grid_center_limit ht) (δ/2) (half_pos hδ),
    hv.eventually_lt_const (half_pos hε)] with n hn hm hvn
  have hp₀ : 0 ≤ p n := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (by positivity)))
  have hp₁ : p n ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have he := grid_average_error (w := fun r => binWeight (n^2) r (p n))
    (n := n) (m := n * p n) (bin_weight_nonneg hp₀ hp₁ _) (bin_weight_sum _ _)
    hC ht hε hδ hfδ hm
  rw [grid_variance hp₀ hp₁ hn] at he
  rw [Real.dist_eq]
  exact he.trans_lt (by linarith)

end AmericanPutConvexity.Hyper
