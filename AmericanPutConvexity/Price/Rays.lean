import AmericanPutConvexity.Price.Divided

/-! # Evaluating the transfer identity on both sides of the cut -/

namespace AmericanPutConvexity.Price
open Hyper Hyper.Packet Filter
open Hyper.Wall (drift)
open scoped Topology
noncomputable section

/-- The positive imaginary square root above threshold. -/
def ray (k h x : ℝ) := Complex.I * (Real.sqrt (x-speed k h^2):ℂ)

def transfer (k h d : ℝ) (w : ℝ → ℂ) (x : ℝ) (z : ℂ) :=
  (beta k h:ℂ) * Complex.exp ((z-(drift k h:ℂ))*d) * sourceDensity k h z w x

variable {k h d x T U V : ℝ} {w u v : ℝ → ℂ} {z : ℂ}

theorem ray_sq (hx : speed k h^2 < x) :
    ray k h x ^ 2 = ((speed k h^2:ℝ):ℂ) - (x:ℂ) := by
  rw [ray,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (sub_pos.mpr hx).le,
    Complex.ofReal_sub]
  ring

theorem ray_level (hx : speed k h^2 < x) : spectral k h (ray k h x) = x := by
  rw [spectral,ray_sq hx,sub_sub_cancel]

theorem ray_positive (hx : speed k h^2 < x) : 0 < (ray k h x).im := by
  simpa [ray] using Real.sqrt_pos.mpr (sub_pos.mpr hx)

theorem ray_ne (hx : speed k h^2 < x) : ray k h x ≠ 0 :=
  fun e => (ray_positive hx).ne (by rw [e,Complex.zero_im])

theorem regular_of_im (k h : ℝ) (hz : z.im ≠ 0) : Regular k h z := by
  constructor
  · intro he
    apply hz
    simpa using congrArg Complex.im he
  · intro he
    apply hz
    simpa using congrArg Complex.im he

theorem ray_center (hk : 0 < k) (h : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ray k h (n*speed k h^2) = (speed k h:ℂ)*canonicalRoot n := by
  have hb : (1:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hx : 0 ≤ n*speed k h^2-speed k h^2 :=
    sub_nonneg.mpr (le_mul_of_one_le_left (sq_nonneg _) hb.le)
  have he := lower_center (h := h) hk hn
  open scoped ComplexOrder in
    rw [lowerRate,← Complex.ofReal_pow,← Complex.ofReal_sub,
      Complex.sqrt_of_nonneg (by exact_mod_cast hx),Complex.ofReal_re] at he
  exact add_left_cancel he

theorem density_green (hk : 0 < k) (hh : 0 ≤ h)
    (hw : Rep T (speed k h^2) (logGap k h) w)
    (hu : Rep U (speed k h^2) (deficit k h 0 d) u)
    (hv : Rep V (speed k h^2) (deficit k h 1 d) v)
    (hz : Regular k h z) (hx : spectral k h z = x) :
    v x + ((drift k h:ℂ)+z)*u x = transfer k h d w x z := by
  have hρ := pow_pos (speed_pos hk h) 2
  obtain ⟨_,_,hg⟩ := green_rep hk hh d z
  have hl := (hg.deriv hρ).plus (hg.scale (spectral k h z))
  have hr := ((hv.plus (hu.scale ((drift k h:ℂ)+z))).scale (multiplier k h z d)).minus
    ((source_rep hρ hw k h z).scale (beta k h:ℂ))
  have he := hl.unique hr ((eventually_gt_atTop (0:ℝ)).mono
    (fun t ht => green_formula hk hh ht hz d)) x
  rw [Packet.freq,hx,neg_mul,neg_add_cancel,eq_comm,sub_eq_zero] at he
  unfold transfer
  rw [mul_comm (beta k h:ℂ),mul_assoc,← he,multiplier,← mul_assoc,← Complex.exp_add,
    show (z-(drift k h:ℂ))*d + ((drift k h:ℂ)-z)*d = 0 by ring,Complex.exp_zero,one_mul]

theorem density_pair (hk : 0 < k) (hh : 0 ≤ h)
    (hw : Rep T (speed k h^2) (logGap k h) w)
    (hu : Rep U (speed k h^2) (deficit k h 0 d) u)
    (hv : Rep V (speed k h^2) (deficit k h 1 d) v)
    (hx : speed k h^2 < x) :
    let z := ray k h x
    (u x = (transfer k h d w x z - transfer k h d w x (-z))/(2*z)) ∧
    (v x = ((z-(drift k h:ℂ))*transfer k h d w x z -
      (-z-(drift k h:ℂ))*transfer k h d w x (-z))/(2*z)) := by
  intro z
  have hi : z.im ≠ 0 := (ray_positive hx).ne'
  have hi' : (-z).im ≠ 0 := by rw [Complex.neg_im];exact neg_ne_zero.mpr hi
  have ha := density_green hk hh hw hu hv (regular_of_im k h hi) (ray_level hx)
  have hb := density_green hk hh hw hu hv (regular_of_im k h hi')
    (x := x) (by rw [spectral,neg_sq];exact ray_level hx)
  have hz : 2*z ≠ 0 := mul_ne_zero two_ne_zero (ray_ne hx)
  rw [← ha,← hb]
  constructor <;> apply (eq_div_iff hz).mpr <;> ring

end
end AmericanPutConvexity.Price
