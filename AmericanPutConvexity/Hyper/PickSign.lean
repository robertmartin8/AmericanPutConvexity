import AmericanPutConvexity.Hyper.CanonicalMaster
import AmericanPutConvexity.Hyper.WeakKernel
import AmericanPutConvexity.Hyper.WeakPhase
import AmericanPutConvexity.Hyper.WeakCarry

namespace AmericanPutConvexity.Hyper
open Stopping Set MeasureTheory

/-! # The sign of the first sheet at a purely imaginary argument

At the phase π the explicit exponential has zero imaginary part.
The source and the integrated Taylor remainder then contribute with
the same sign, strictly so for the source.
-/

variable {k h p : ℝ}

private theorem pick_parameters (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) :
    1 ≤ gamma k h ∧
      (gamma k h - 1) * Real.exp (-Real.log (floorPrice k h)) ≤ gamma k h := by
  have hb := beta_pos hk h
  have hf := floor_pos hk h
  constructor
  · have ht := mul_nonneg hh hf.le
    rw [balance_floor_gamma hk h] at ht
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht hb)
  · rw [Real.exp_neg, Real.exp_log hf, ← div_eq_mul_inv, div_le_iff₀ hf]
    apply le_of_mul_le_mul_left _ hb
    rw [← balance_floor_gamma hk h, ← mul_assoc, balance_beta_gamma hk h]
    exact mul_le_mul_of_nonneg_right hhk hf.le

private theorem pick_source_im
    (hpA : p*(-Real.log (floorPrice k h)) = Real.pi)
    (hs : (qKernel (gamma k h) ((p:ℂ)*Complex.I - speed k h)
      ((-Real.log (floorPrice k h) : ℝ) : ℂ)).im < 0) :
    0 < (balanceEntire k h ((p:ℂ)*Complex.I - speed k h)).im := by
  have he : p * Real.log (floorPrice k h) = -Real.pi := by linarith
  rw [Complex.ofReal_neg] at hs
  rw [balanceEntire, Complex.sub_im, Complex.div_ofReal_im, Complex.exp_im]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.sub_im, Complex.I_im, zero_mul, mul_zero, add_zero, zero_add, mul_one, sub_zero,
    he, Real.sin_neg, Real.sin_pi, neg_zero, zero_div]
  exact sub_pos.mpr hs

private theorem pick_remainder_im (hk : 0 < k) (hh : 0 ≤ h) {A : ℝ}
    (ha : ∀ t, 0 < t → (logGap k h t).re ≤ A)
    (hp : 0 < p) (hpv : p < speed k h)
    (hs : ∀ x : ℝ, 0 ≤ x → x ≤ A →
      (qKernel (gamma k h) ((p:ℂ)*Complex.I - speed k h) x).im ≤ 0) :
    (remainderTransform k h (gamma k h) 1 ((p:ℂ)*Complex.I - speed k h)
      ((speed k h ^ 2 + p ^ 2 : ℝ) : ℂ)).im ≤ 0 := by
  let ξ := speed k h ^ 2 + p ^ 2
  let r := (p:ℂ)*Complex.I - speed k h
  have hξ : (ξ:ℂ).re < ((1 + 1 : ℕ) : ℝ) * speed k h ^ 2 := by
    rw [Complex.ofReal_re]
    norm_num [ξ]
    nlinarith
  have hi := qRem_rate_integrable hk hh (gamma k h) r 1 hξ
  unfold remainderTransform rateTransform
  rw [show Complex.im = RCLike.im (K := ℂ) from rfl, ← integral_im hi]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  let x := canonicalLogBoundary k h t - Real.log (floorPrice k h)
  have hx : 0 ≤ x := sub_nonneg.mpr (log_floor_strict hk hh ht).le
  have hxA : x ≤ A := by
    simpa [x, logGap, logPrice] using ha t ht
  have he : logGap k h t = (x:ℂ) := (Complex.ofReal_sub _ _).symm
  have hq : q (gamma k h) r 1 = 1 := by simp [q, weight]
  change (rateKernel (fun y => qRem (gamma k h) r (logGap k h y) 1) ξ t).im ≤ 0
  rw [rateKernel, he, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  simp only [qRem, Finset.Icc_self, Finset.sum_singleton, hq, one_mul, pow_one,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.sub_im, sub_zero,
    zero_mul, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hs x hx hxA)

theorem pick_first_positive
    (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hp : 0 < p) (hpv : p < speed k h) (hpA : p*(-Real.log (floorPrice k h)) = Real.pi) :
    0 < (firstSheet k h (balanceEntire k h) ((p:ℂ)*Complex.I)).im := by
  obtain ⟨hg,hm⟩ := pick_parameters hk hh hhk
  have hA : 0 < -Real.log (floorPrice k h) :=
    pos_of_mul_pos_right (hpA.symm ▸ Real.pi_pos) hp.le
  have hs := pick_source_im hpA
    (pick_kernel_strict (v := speed k h) hg hp hA hpA hm)
  have hr := pick_remainder_im hk hh (A := -Real.log (floorPrice k h))
    (by
      intro t ht
      simp only [logGap, logPrice, Complex.sub_re, Complex.ofReal_re]
      linarith [weak_log_neg hk hh ht]) hp hpv
    (fun _ hx hxA => pick_kernel_im hg hp hA hpA hm hx hxA)
  have hξ : (speed k h : ℂ)^2 - ((p:ℂ)*Complex.I)^2 =
      ((speed k h ^ 2 + p ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [firstSheet, hξ, Complex.sub_im, Complex.div_ofReal_im]
  exact sub_pos.mpr (hr.trans_lt (div_pos hs (by positivity)))

/-- A frequency strictly inside the first cut where the imaginary part
has the sign forbidden to a nonnegative mixture. -/
def PickViolation (k h : ℝ) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p < speed k h ∧
    0 < (firstSheet k h (balanceEntire k h) ((p : ℂ)*Complex.I)).im

theorem pick_below (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k)
    (hphase : Real.pi < speed k h * (-Real.log (floorPrice k h))) :
    PickViolation k h := by
  let p := Real.pi / (-Real.log (floorPrice k h))
  have hA : 0 < -Real.log (floorPrice k h) := pos_of_mul_pos_right
    (Real.pi_pos.trans hphase) (speed_pos hk h).le
  have hp : 0 < p := div_pos Real.pi_pos hA
  have hv : p < speed k h := (div_lt_iff₀ hA).mpr hphase
  exact ⟨p, hp, hv, pick_first_positive hk hh hhk hp hv (div_mul_cancel₀ _ hA.ne')⟩

/-- Above the interest rate the effective starting distance A is smaller
than the full distance T. Opposite points in [A,T] contribute with
opposite signs and the more distant one has the greater weight. -/
theorem pick_above (hk : 0 < k) (hkh : k < h) (hu : h ≤ k+1)
    (hphase : 2*Real.pi < speed k h * (weakA k h + weakT k h)) :
    PickViolation k h := by
  have hh := (hk.trans hkh).le
  obtain ⟨hg, hvg, hgv, hA, hT, hm⟩ := weak_parameters hk hkh hu
  let p := 2*Real.pi / (weakA k h + weakT k h)
  have hsum := add_pos hA (hA.trans_le hT)
  have hp : 0 < p := div_pos (by positivity) hsum
  have hv : p < speed k h := (div_lt_iff₀ hsum).mpr hphase
  have he : p * (weakA k h + weakT k h) = 2*Real.pi := div_mul_cancel₀ _ hsum.ne'
  obtain ⟨hQ,hq⟩ := weak_kernel_pair hg hvg hgv hp hA hT he hm
  have hr := pick_remainder_im hk hh (fun _ ht => weak_gap_carry hk hh ht hkh) hp hv hq
  have hs : 0 < (balanceEntire k h ((p:ℂ)*Complex.I - speed k h)).im := by
    have hpA : p * weakA k h ≤ Real.pi := by
      linarith [mul_le_mul_of_nonneg_left hT hp.le, mul_add p (weakA k h) (weakT k h)]
    have hsin : 0 ≤ Real.sin (p*Real.log (floorPrice k h)) := by
      have hid : p*Real.log (floorPrice k h) = p*weakA k h - 2*Real.pi := by
        rw [mul_add,weakT,mul_neg] at he
        linarith
      rw [hid,Real.sin_sub_two_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos hp hA).le hpA
    rw [weakT,Complex.ofReal_neg] at hQ
    rw [balanceEntire,Complex.sub_im,Complex.div_ofReal_im,Complex.exp_im]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,
      Complex.sub_im,Complex.I_im,zero_mul,mul_zero,add_zero,zero_add,mul_one,sub_zero]
    exact sub_pos.mpr (hQ.trans_le (div_nonneg
      (mul_nonneg (Real.exp_pos _).le hsin) (beta_pos hk h).le))
  refine ⟨p,hp,hv,?_⟩
  have hξ : (speed k h : ℂ)^2 - ((p:ℂ)*Complex.I)^2 =
      ((speed k h ^ 2 + p ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [firstSheet,hξ,Complex.sub_im,Complex.div_ofReal_im]
  exact sub_pos.mpr (hr.trans_lt (div_pos hs (by positivity)))

end AmericanPutConvexity.Hyper
