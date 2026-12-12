import AmericanPutConvexity.Geometry.TailData

/-! # Positivity of a primitive up to the chord cap -/

namespace AmericanPutConvexity.Geometry

open Hyper Set

noncomputable section

def capPrimitive (k h d z : ℝ) : ℝ :=
  beta k h - (1 + beta k h) * Real.exp d +
    Real.exp (-(gamma k h) * z) * ((1 + beta k h) * Real.exp (d + z) - beta k h)

theorem capPrimitive_zero (k h d : ℝ) : capPrimitive k h d 0 = 0 := by
  simp only [capPrimitive, mul_zero, Real.exp_zero, one_mul, add_zero]
  ring

private theorem cap_beta_gamma {k : ℝ} (hk : 0 < k) (h : ℝ) :
    beta k h * gamma k h = k := by
  rw [show gamma k h = beta k h - (k-h-1) by unfold beta gamma; ring]
  linarith [beta_eq hk h]

theorem capPrimitive_deriv {k : ℝ} (hk : 0 < k) (h d z : ℝ) :
    HasDerivAt (capPrimitive k h d)
      (Real.exp (-(gamma k h)*z) * (k-h*Real.exp (d+z))) z := by
  have hg := cap_beta_gamma hk h
  have he : h = (gamma k h - 1) * (1 + beta k h) := by
    have hs : beta k h - gamma k h = k-h-1 := by unfold beta gamma; ring
    linarith
  have ha := ((hasDerivAt_id' z).const_mul (-(gamma k h))).exp
  have hb := (((hasDerivAt_id' z).const_add d).exp.const_mul (1 + beta k h)).sub_const
    (beta k h)
  convert! (ha.mul hb).const_add (beta k h - (1 + beta k h) * Real.exp d) using 1
  linear_combination -Real.exp (-(gamma k h)*z) * hg -
    Real.exp (-(gamma k h)*z) * Real.exp (d+z) * he

theorem floor_lt_cap {k h : ℝ} (hk : 0 < k) (hkh : k < h) :
    Real.log (floorPrice k h) < chordCap k h := by
  have hb := beta_pos hk h
  have hf := floor_pos hk h
  have hh := hk.trans hkh
  apply lt_min
  · apply Real.log_lt_log hf
    rw [floorPrice, div_lt_div_iff₀ (by positivity) hh]
    nlinarith [beta_eq hk h]
  · apply Real.log_lt_log hf
    exact lt_add_of_pos_right _ (by positivity)

private theorem capPrimitive_endpoint {k h d : ℝ} (hk : 0 < k) (hd : d ≤ chordCap k h) :
    0 ≤ capPrimitive k h d (-d) := by
  have hb := beta_pos hk h
  have hf := floor_pos hk h
  have hg : 0 < gamma k h := pos_of_mul_pos_right
    ((cap_beta_gamma hk h).symm ▸ hk) hb.le
  have hbound : Real.exp d ≤ floorPrice k h + Real.exp (gamma k h * d) / (1 + beta k h) := by
    rcases le_total d (Real.log (floorPrice k h)) with hle | hle
    · have hd' := Real.exp_le_exp.mpr hle
      rw [Real.exp_log hf] at hd'
      exact hd'.trans (le_add_of_nonneg_right (by positivity))
    · have hd' := Real.exp_le_exp.mpr (hd.trans (min_le_right _ _))
      rw [Real.exp_log (by positivity)] at hd'
      exact hd'.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hg.le)) (by positivity)))
  rw [floorPrice, ← add_div, le_div_iff₀ (by positivity)] at hbound
  rw [capPrimitive, add_neg_cancel, Real.exp_zero, neg_mul_neg]
  linarith

/-- The derivative changes sign at most once, from positive to negative.
Both endpoint values are nonnegative under the chord cap. -/
theorem capPrimitive_nonneg {k h d z : ℝ} (hk : 0 < k) (hkh : k < h)
    (hd : d ≤ chordCap k h) (hz : 0 ≤ z) (hx : d+z ≤ 0) :
    0 ≤ capPrimitive k h d z := by
  have hh := hk.trans hkh
  have hdv := capPrimitive_deriv hk h d
  rcases le_total (d+z) (expiryWall k h) with hleft | hright
  · have hmono : MonotoneOn (capPrimitive k h d) (Icc 0 z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (hdv x).continuousAt.continuousWithinAt)
        (fun x _ => (hdv x).differentiableAt.differentiableWithinAt)
      rw [interior_Icc]
      intro x hx'
      rw [(hdv x).deriv]
      have he := Real.exp_le_exp.mpr (show d+x ≤ expiryWall k h by linarith [hx'.2])
      rw [wall_exp hk hkh, le_div_iff₀ hh] at he
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (by rwa [mul_comm]))
    rw [← capPrimitive_zero k h d]
    exact hmono (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz
  · have hanti : AntitoneOn (capPrimitive k h d) (Icc z (-d)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ => (hdv x).continuousAt.continuousWithinAt)
        (fun x _ => (hdv x).differentiableAt.differentiableWithinAt)
      rw [interior_Icc]
      intro x hx'
      rw [(hdv x).deriv]
      have he := Real.exp_le_exp.mpr (show expiryWall k h ≤ d+x by linarith [hx'.1])
      rw [wall_exp hk hkh, div_le_iff₀ hh] at he
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (by rwa [mul_comm]))
    have hzd : z ≤ -d := by linarith
    exact (capPrimitive_endpoint hk hd).trans
      (hanti (left_mem_Icc.mpr hzd) (right_mem_Icc.mpr hzd) hzd)

end
end AmericanPutConvexity.Geometry
