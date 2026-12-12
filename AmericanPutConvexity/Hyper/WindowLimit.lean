import Mathlib

/-! # A localization estimate for one-sided Fourier asymptotics

A decaying Fourier amplitude is assumed to have a limit after removing
the phase and multiplying by a power on the positive ray. No decay is
required on the negative ray. A cutoff acts by convolution with a test
kernel that has absorbed the phase. -/

namespace AmericanPutConvexity.Hyper
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

def rayWeight (p y : ℝ) : ℝ := (1 + max y 0) ^ p

private theorem weight_pos (p y : ℝ) : 0 < rayWeight p y := by
  unfold rayWeight
  exact Real.rpow_pos_of_pos (by linarith [le_max_right y (0 : ℝ)]) _

private theorem weight_shift {p : ℝ} (hp : 0 ≤ p) (y u : ℝ) :
    rayWeight p y ≤ rayWeight p u * rayWeight p (y-u) := by
  have hu := le_max_right u (0 : ℝ)
  have hz := le_max_right (y-u) (0 : ℝ)
  unfold rayWeight
  rw [← Real.mul_rpow (by linarith) (by linarith)]
  apply Real.rpow_le_rpow _ _ hp
  · linarith [le_max_right y (0 : ℝ)]
  have h : max y 0 ≤ max u 0 + max (y-u) 0 :=
    max_le (by linarith [le_max_left u (0:ℝ), le_max_left (y-u) (0:ℝ)]) (by linarith)
  nlinarith [mul_nonneg hu hz]

private theorem shift_atTop (u : ℝ) : Tendsto (fun y : ℝ => y-u) atTop atTop := by
  simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-u)
    (tendsto_id : Tendsto (fun y : ℝ => y) atTop atTop)

theorem rayWeight_ratio (p u : ℝ) :
    Tendsto (fun y : ℝ => rayWeight p y / rayWeight p (y-u)) atTop (𝓝 1) := by
  have h := (tendsto_atTop_add_const_left atTop 1 (shift_atTop u)).inv_tendsto_atTop
  have hh := ((h.const_mul u).const_add 1)
  rw [mul_zero,add_zero] at hh
  have he := hh.rpow_const (p := p) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop u] with y hy hyu
  unfold rayWeight
  rw [max_eq_left hy.le, max_eq_left (sub_nonneg.mpr hyu.le),
    ← Real.div_rpow (by linarith) (by linarith)]
  simp only [Pi.inv_apply]
  congr 1
  have hn : 1 + (y-u) ≠ 0 := by linarith
  field_simp
  ring

/-- Convolution by the transform of a smooth test preserves a leading
coefficient up to multiplication by the integral of the kernel. -/
theorem window_limit {p M : ℝ} {f g : ℝ → ℂ} {a : ℂ}
    (hp : 0 ≤ p) (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ y, rayWeight p y * ‖f y‖ ≤ M)
    (hi : Integrable (fun u => rayWeight p u * ‖g u‖))
    (hl : Tendsto (fun y => (rayWeight p y : ℂ) * f y) atTop (𝓝 a)) :
    Tendsto (fun y => (rayWeight p y : ℂ) * ∫ u, g u * f (y-u))
      atTop (𝓝 ((∫ u, g u) * a)) := by
  let H := fun y u : ℝ => (rayWeight p y : ℂ) * (g u * f (y-u))
  have hlim (u : ℝ) : Tendsto (fun y => H y u) atTop (𝓝 (g u * a)) := by
    have h := (((rayWeight_ratio p u).ofReal.mul (hl.comp (shift_atTop u))).const_mul (g u))
    rw [Complex.ofReal_one, one_mul] at h
    refine h.congr' (Eventually.of_forall fun y => ?_)
    have hn : (rayWeight p (y-u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos _ _).ne'
    simp only [H, Function.comp_apply, Complex.ofReal_div]
    field_simp
  have hbound (y u : ℝ) : ‖H y u‖ ≤ rayWeight p u * ‖g u‖ * M := by
    simp only [H, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ _).le]
    calc
      _ ≤ (rayWeight p u * rayWeight p (y-u)) * (‖g u‖ * ‖f (y-u)‖) :=
        mul_le_mul_of_nonneg_right (weight_shift hp y u) (by positivity)
      _ = (rayWeight p u * ‖g u‖) * (rayWeight p (y-u) * ‖f (y-u)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb _) (mul_nonneg (weight_pos _ _).le (norm_nonneg _))
  have hm (y : ℝ) : AEStronglyMeasurable (H y) volume := by
    unfold H
    exact (measurable_const.mul (hg.mul (hf.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
  have hv := tendsto_integral_filter_of_dominated_convergence (F := H) (f := fun u => g u * a)
    (l := atTop) (fun u => rayWeight p u * ‖g u‖ * M)
    (Eventually.of_forall hm) (Eventually.of_forall fun y => Eventually.of_forall (hbound y))
    (hi.mul_const M) (Eventually.of_forall hlim)
  simpa only [H, integral_const_mul, integral_mul_const] using hv

/-- Two compactly localized inputs of orders p and q, after removal of
their center phases. Testing the sum frequency multiplies the coefficients. -/
theorem window_product_limit {p q M N : ℝ} {f g χ : ℝ → ℂ} {a b : ℂ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : Measurable f) (hg : Measurable g) (hc : Measurable χ)
    (hb : ∀ y, rayWeight p y * ‖f y‖ ≤ M) (hd : ∀ y, rayWeight q y * ‖g y‖ ≤ N)
    (hi : Integrable (fun u => rayWeight (p+q) u * ‖χ u‖))
    (hl : Tendsto (fun y => (rayWeight p y : ℂ) * f y) atTop (𝓝 a))
    (hk : Tendsto (fun y => (rayWeight q y : ℂ) * g y) atTop (𝓝 b)) :
    Tendsto (fun y => (rayWeight (p+q) y : ℂ) * ∫ u, χ u * (f (y-u) * g (y-u)))
      atTop (𝓝 ((∫ u, χ u) * (a*b))) := by
  have he (y : ℝ) : rayWeight (p+q) y = rayWeight p y * rayWeight q y :=
    Real.rpow_add (by linarith [le_max_right y (0:ℝ)]) _ _
  apply window_limit (f := fun y => f y * g y) (M := M*N) (add_nonneg hp hq) (hf.mul hg) hc _ hi
  · refine (hl.mul hk).congr' (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [he, Complex.ofReal_mul]
    ring
  · intro y
    rw [he, norm_mul, mul_mul_mul_comm]
    exact mul_le_mul (hb y) (hd y) (mul_nonneg (weight_pos _ _).le (norm_nonneg _))
      ((mul_nonneg (weight_pos _ _).le (norm_nonneg _)).trans (hb y))

/-- The omitted half-line of the Cauchy projection is negligible to every
order having a finite absolute moment of the test transform. -/
theorem window_negative_tail {p M : ℝ} {f g : ℝ → ℂ}
    (hp : 0 ≤ p) (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ y, ‖f y‖ ≤ M) (hi : Integrable (fun u => rayWeight p u * ‖g u‖)) :
    Tendsto (fun y => (rayWeight p y : ℂ) *
      ∫ u, g u * (Iic (0 : ℝ)).indicator f (y-u)) atTop (𝓝 0) := by
  have ht : Tendsto (fun y => (rayWeight p y : ℂ) * (Iic (0 : ℝ)).indicator f y)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    simp [hy.not_ge]
  have hbd (y : ℝ) : rayWeight p y * ‖(Iic (0 : ℝ)).indicator f y‖ ≤ M := by
    by_cases hy : y ≤ 0
    · simpa [rayWeight, max_eq_right hy, hy] using hb y
    · simpa [hy] using (norm_nonneg (f y)).trans (hb y)
  simpa only [mul_zero] using window_limit hp (hf.indicator measurableSet_Iic) hg hbd hi ht

end
end AmericanPutConvexity.Hyper
