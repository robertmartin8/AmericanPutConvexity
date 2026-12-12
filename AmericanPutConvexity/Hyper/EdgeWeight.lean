import AmericanPutConvexity.Hyper.EdgeData

/-!
# Moving the edge weight through a Fourier smoothing integral

For bounded weighted signals, the difference between weighting the
convolution and convolving the weighted function tends to zero.
-/

namespace AmericanPutConvexity.Hyper

open Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff
noncomputable section

variable {g χ : ℝ → ℂ} {C : ℝ}

private lemma edge_pos (t : ℝ) : 0 < edgeWeight t :=
  Real.rpow_pos_of_pos (by linarith [le_max_right t (0 : ℝ)]) _

private lemma edge_shift (t u : ℝ) :
    edgeWeight t ≤ edgeWeight u * edgeWeight (t-u) := by
  have hu := le_max_right u (0 : ℝ)
  have hz := le_max_right (t-u) (0 : ℝ)
  unfold edgeWeight rayWeight
  rw [← Real.mul_rpow (by linarith) (by linarith)]
  apply Real.rpow_le_rpow _ _ (by norm_num)
  · linarith [le_max_right t (0 : ℝ)]
  have h : max t 0 ≤ max u 0 + max (t-u) 0 :=
    max_le (by linarith [le_max_left u (0:ℝ), le_max_left (t-u) (0:ℝ)]) (by linarith)
  nlinarith [mul_nonneg hu hz]

private lemma edge_meas : Measurable edgeWeight := by
  unfold edgeWeight rayWeight
  fun_prop

private lemma edge_le_poly (u : ℝ) : edgeWeight u ≤ 2 + 2 * ‖u‖ ^ 2 := by
  unfold edgeWeight rayWeight
  calc
    _ ≤ (1 + max u 0) ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le
      (by linarith [le_max_right u (0:ℝ)]) (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rcases le_total u 0 with hu | hu
      · rw [max_eq_right hu]
        nlinarith [sq_nonneg u]
      · rw [max_eq_left hu]
        nlinarith [sq_nonneg (u-1)]

private lemma weighted_envelope (hs : HasCompactSupport χ) (hd : ContDiff ℝ ∞ χ) :
    Integrable (fun u : ℝ => edgeWeight u * ‖(𝓕 χ) u‖) := by
  let ψ := 𝓕 (hs.toSchwartzMap hd)
  have hi : Integrable (fun u : ℝ => 2 * ‖ψ u‖ + 2 * (‖u‖ ^ 2 * ‖ψ u‖)) :=
    (ψ.integrable.norm.const_mul 2).add ((ψ.integrable_pow_mul volume 2).const_mul 2)
  change Integrable (fun u : ℝ => edgeWeight u * ‖ψ u‖)
  refine hi.mono' (edge_meas.mul ψ.continuous.measurable.norm).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (mul_nonneg (edge_pos _).le (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (edge_le_poly u) (norm_nonneg (ψ u))).trans_eq (by ring)

private lemma inner_weight_bound (hb : ∀ t, edgeWeight t * ‖g t‖ ≤ C) (t u : ℝ) :
    ‖(edgeWeight (t-u) : ℂ) * g (t-u) * (𝓕 χ) u‖ ≤ C * ‖(𝓕 χ) u‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (edge_pos _).le]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

/-- Convolution with the Fourier transform of a smooth compactly supported
test is absolutely integrable after weighting the input signal. -/
theorem edge_convolution_integrable (hg : Measurable g)
    (hb : ∀ t, edgeWeight t * ‖g t‖ ≤ C) (hs : HasCompactSupport χ)
    (hd : ContDiff ℝ ∞ χ) (t : ℝ) :
    Integrable (fun u : ℝ => (edgeWeight (t-u) : ℂ) * g (t-u) * (𝓕 χ) u) := by
  have hi : Integrable (𝓕 χ) := (𝓕 (hs.toSchwartzMap hd)).integrable
  have hm : Measurable (𝓕 χ) := (𝓕 (hs.toSchwartzMap hd)).continuous.measurable
  have hsub : Measurable (fun u : ℝ => t-u) := measurable_const.sub measurable_id
  refine (hi.norm.const_mul C).mono' ?_ (Eventually.of_forall (inner_weight_bound hb t))
  exact (((edge_meas.comp hsub).complex_ofReal.mul (hg.comp hsub)).mul hm).aestronglyMeasurable

/-- Moving the weight from outside the smoothing integral onto the
translated signal preserves a zero limit. -/
theorem edge_weighted (hg : Measurable g) (hb : ∀ t, edgeWeight t * ‖g t‖ ≤ C)
    (hs : HasCompactSupport χ) (hd : ContDiff ℝ ∞ χ)
    (h0 : Tendsto (fun t : ℝ => (edgeWeight t : ℂ) * ∫ u : ℝ, g (t-u) * (𝓕 χ) u)
      atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => ∫ u : ℝ, (edgeWeight (t-u) : ℂ) * g (t-u) * (𝓕 χ) u)
      atTop (𝓝 0) := by
  let A := fun t u : ℝ => (edgeWeight (t-u) : ℂ) * g (t-u) * (𝓕 χ) u
  let B := fun t u : ℝ => (edgeWeight t : ℂ) * (g (t-u) * (𝓕 χ) u)
  have hi : Integrable (𝓕 χ) := (𝓕 (hs.toSchwartzMap hd)).integrable
  have hm : Measurable (𝓕 χ) := (𝓕 (hs.toSchwartzMap hd)).continuous.measurable
  have hiA (t : ℝ) : Integrable (A t) := edge_convolution_integrable hg hb hs hd t
  have hB (t u : ℝ) : ‖B t u‖ ≤ C * (edgeWeight u * ‖(𝓕 χ) u‖) := by
    simp only [B, norm_mul, Complex.norm_real, Real.norm_of_nonneg (edge_pos _).le]
    calc
      _ ≤ (edgeWeight u * edgeWeight (t-u)) * (‖g (t-u)‖ * ‖(𝓕 χ) u‖) :=
        mul_le_mul_of_nonneg_right (edge_shift t u) (by positivity)
      _ = edgeWeight (t-u) * ‖g (t-u)‖ * (edgeWeight u * ‖(𝓕 χ) u‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb _) (mul_nonneg (edge_pos _).le (norm_nonneg _))
  have hiB (t : ℝ) : Integrable (B t) := by
    refine ((weighted_envelope hs hd).const_mul C).mono' ?_ (Eventually.of_forall (hB t))
    exact (measurable_const.mul
      ((hg.comp (measurable_const.sub measurable_id)).mul hm)).aestronglyMeasurable
  have hlim (u : ℝ) : Tendsto (fun t => A t u - B t u) atTop (𝓝 0) := by
    have hr : Tendsto (fun t : ℝ => (1:ℂ) - ((edgeWeight t / edgeWeight (t-u) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      simpa only [edgeWeight, Complex.ofReal_one, sub_self] using
        ((rayWeight_ratio (3/2) u).ofReal.const_sub (1:ℂ))
    have ha : IsBoundedUnder (· ≤ ·) atTop (fun t => ‖A t u‖) :=
      isBoundedUnder_of_eventually_le (a := C * ‖(𝓕 χ) u‖)
        (Eventually.of_forall fun t => inner_weight_bound (χ := χ) hb t u)
    refine (hr.zero_mul_isBoundedUnder_le (g := fun t => A t u) ha).congr' ?_
    filter_upwards with t
    have hn : (edgeWeight (t-u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (edge_pos _).ne'
    simp only [A, B, Complex.ofReal_div]
    field_simp
  have he := tendsto_integral_filter_of_dominated_convergence
    (F := fun t u => A t u - B t u) (f := fun _ => (0 : ℂ)) (l := atTop)
    (fun u => C * ‖(𝓕 χ) u‖ + C * (edgeWeight u * ‖(𝓕 χ) u‖))
    (Eventually.of_forall fun t => ((hiA t).sub (hiB t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun u =>
      (norm_sub_le _ _).trans (add_le_add (inner_weight_bound hb t u) (hB t u)))
    ((hi.norm.const_mul C).add ((weighted_envelope hs hd).const_mul C))
    (Eventually.of_forall hlim)
  simp only [integral_zero] at he
  have h := he.add h0
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards with t
  rw [integral_sub (hiA t) (hiB t)]
  simp only [A, B, integral_const_mul, sub_add_cancel]

end
end AmericanPutConvexity.Hyper
