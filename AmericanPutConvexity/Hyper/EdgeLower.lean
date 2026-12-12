import AmericanPutConvexity.Hyper.StrictFloor
import AmericanPutConvexity.Hyper.Rate

/-!
# Lower estimate for a difference of transforms near the first threshold

The two kernels at distances `w²` and `4w²` from the threshold differ
by a positive amount on the time interval `[1/w², 2/w²]` after removing
the common exponential. The assumed lower tail of the log gap therefore
forces at least linear variation in the square-root coordinate.
-/

namespace AmericanPutConvexity.Hyper

open MeasureTheory Stopping Set

variable {k h t c T w : ℝ}

private noncomputable def edgeIntegrand (k h w : ℝ) : ℝ → ℂ :=
  rateKernel (logGap k h) ((speed k h : ℂ) ^ 2 - (w : ℂ) ^ 2)

private theorem edge_integrable (hk : 0 < k) (hh : 0 ≤ h) (hw : 0 < w) :
    IntegrableOn (edgeIntegrand k h w) (Ioi 0) := by
  obtain ⟨B, _, hb⟩ := power_decay hk hh 1
  simp only [pow_one, Nat.cast_one, one_mul] at hb
  refine rate_integrable (measurable_log_gap hk h) hb ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re]
  exact sub_lt_self _ (by positivity)

private theorem edge_re (k h w t : ℝ) :
    (edgeIntegrand k h w t).re =
      Real.exp (-(w ^ 2) * t) * (Real.exp (speed k h ^ 2 * t) *
        (canonicalLogBoundary k h t - Real.log (floorPrice k h))) := by
  rw [edgeIntegrand, rateKernel, logGap, logPrice, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← mul_assoc, ← Real.exp_add, sub_mul, sub_eq_neg_add, neg_mul]

private theorem edge_diff_re (k h w t : ℝ) :
    ((edgeIntegrand k h w - edgeIntegrand k h (2 * w)) t).re =
      (Real.exp (-(w ^ 2) * t) - Real.exp (-((2 * w) ^ 2) * t)) *
        (Real.exp (speed k h ^ 2 * t) *
          (canonicalLogBoundary k h t - Real.log (floorPrice k h))) := by
  rw [Pi.sub_apply, Complex.sub_re, edge_re, edge_re, sub_mul]

private theorem edge_nonneg (hk : 0 < k) (hh : 0 ≤ h) (w : ℝ) (ht : 0 < t) :
    0 ≤ ((edgeIntegrand k h w - edgeIntegrand k h (2 * w)) t).re := by
  rw [edge_diff_re]
  refine mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (log_floor_strict hk hh ht).le))
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg w]) ht.le

private theorem edge_window (hk : 0 < k) (hh : 0 ≤ h) (hc : 0 < c)
    (hlo : c ≤ t * Real.sqrt t * Real.exp (speed k h ^ 2 * t) *
      (canonicalLogBoundary k h t - Real.log (floorPrice k h)))
    (hw : 0 < w) (ht : t ∈ Icc (1 / w ^ 2) (2 / w ^ 2)) :
    c / 4 * (Real.exp (-2) - Real.exp (-4)) * w ^ 3 ≤
      ((edgeIntegrand k h w - edgeIntegrand k h (2 * w)) t).re := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have h₁ := (div_le_iff₀ (by positivity : 0 < w ^ 2)).mp ht.1
  have h₂ := (le_div_iff₀ (by positivity : 0 < w ^ 2)).mp ht.2
  have hexp : Real.exp (-2) - Real.exp (-4) ≤
      Real.exp (-(w ^ 2) * t) - Real.exp (-((2 * w) ^ 2) * t) := by
    exact sub_le_sub (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_le_exp.mpr (by linarith))
  have hroot : Real.sqrt t ≤ 2 / w := by
    rw [Real.sqrt_le_left (by positivity), div_pow]
    exact ht.2.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  have hscale : t * Real.sqrt t ≤ 4 / w ^ 3 := by
    calc
      _ ≤ 2 / w ^ 2 * (2 / w) := mul_le_mul ht.2 hroot (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  let y := Real.exp (speed k h ^ 2 * t) *
    (canonicalLogBoundary k h t - Real.log (floorPrice k h))
  have hy : 0 ≤ y :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (log_floor_strict hk hh ht').le)
  have htail : c / 4 * w ^ 3 ≤ y := by
    have h : c ≤ 4 / w ^ 3 * y := by
      rw [mul_assoc (t * Real.sqrt t)] at hlo
      exact hlo.trans (mul_le_mul_of_nonneg_right hscale hy)
    field_simp at h ⊢
    linarith
  rw [edge_diff_re, show c / 4 * (Real.exp (-2) - Real.exp (-4)) * w ^ 3 =
    (Real.exp (-2) - Real.exp (-4)) * (c / 4 * w ^ 3) by ring]
  exact mul_le_mul hexp htail (by positivity)
    ((sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))).trans hexp)

/-- An eventual lower tail forces an order-`w` difference on the physical side
of the first threshold. -/
theorem edge_difference (hk : 0 < k) (hh : 0 ≤ h) (hc : 0 < c)
    (hlo : ∀ t : ℝ, T ≤ t → 0 < t → c ≤ t * Real.sqrt t * Real.exp (speed k h ^ 2 * t) *
      (canonicalLogBoundary k h t - Real.log (floorPrice k h)))
    (hw : 0 < w) (ht : T ≤ 1 / w ^ 2) :
    (c / 4 * (Real.exp (-2) - Real.exp (-4))) * w ≤
      ‖rateTransform 0 (logGap k h) ((speed k h : ℂ) ^ 2 - (w : ℂ) ^ 2) -
        rateTransform 0 (logGap k h) ((speed k h : ℂ) ^ 2 - ((2 * w : ℝ) : ℂ) ^ 2)‖ := by
  let d := edgeIntegrand k h w - edgeIntegrand k h (2 * w)
  let J := Icc (1 / w ^ 2) (2 / w ^ 2)
  let b := c / 4 * (Real.exp (-2) - Real.exp (-4))
  have hi := edge_integrable hk hh hw
  have hj := edge_integrable hk hh (show 0 < 2 * w by positivity)
  have hd : IntegrableOn d (Ioi 0) := Integrable.sub hi hj
  have hr : IntegrableOn (fun t => (d t).re) (Ioi 0) := Integrable.re hd
  have hsub : J ⊆ Ioi (0 : ℝ) := fun _ h => lt_of_lt_of_le (by positivity) h.1
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t => (d t).re) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact edge_nonneg hk hh w ht'
  calc
    b * w = ∫ _t in J, b * w ^ 3 := by
      rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul, max_eq_left
        (sub_nonneg.mpr (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)))]
      field_simp
      ring
    _ ≤ ∫ t in J, (d t).re := by
      apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        (hr.mono_set hsub) measurableSet_Icc
      intro t h
      exact edge_window hk hh hc (hlo t (ht.trans h.1) (hsub h)) hw h
    _ ≤ ∫ t in Ioi 0, (d t).re :=
      setIntegral_mono_set hr hpos (Filter.Eventually.of_forall hsub)
    _ = (∫ t in Ioi 0, d t).re := integral_re hd
    _ ≤ ‖∫ t in Ioi 0, d t‖ := Complex.re_le_norm _
    _ = _ := by
      unfold d
      simp only [Pi.sub_apply, integral_sub hi hj]
      rfl

end AmericanPutConvexity.Hyper
