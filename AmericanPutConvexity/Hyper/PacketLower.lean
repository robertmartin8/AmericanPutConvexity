import AmericanPutConvexity.Hyper.PacketData
import AmericanPutConvexity.Hyper.TraceLaw
import AmericanPutConvexity.Hyper.CanonicalMaster
import AmericanPutConvexity.Hyper.EdgePut

/-!
# Continuation from below the rate cut

Rotation by i takes the principal square root of z minus the first
threshold to the lower-bank continuation. At every higher packet center
this choice gives the positive imaginary root used by the recurrence.
-/

namespace AmericanPutConvexity.Hyper.Packet
open Set
open scoped ComplexOrder
noncomputable section

def lowerRate (k h : ℝ) (z : ℂ) : ℂ :=
  -(speed k h : ℂ) + Complex.I * Complex.sqrt (z - (speed k h : ℂ)^2)

private theorem sqrt_rotate {w : ℂ} (hw : w.im < 0) :
    Complex.I * Complex.sqrt w = Complex.sqrt (-w) := by
  have hne : w ≠ 0 := by
    intro he
    rw [he,Complex.zero_im] at hw
    exact lt_irrefl _ hw
  have hlog : Complex.log (-w)/2 = (Real.pi : ℂ)/2 * Complex.I + Complex.log w/2 := by
    unfold Complex.log
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hw,norm_neg,Complex.ofReal_add]
    ring
  rw [sqrt_eq_exp hne,sqrt_eq_exp (neg_ne_zero.mpr hne),hlog,
    Complex.exp_add,Complex.exp_pi_div_two_mul_I]

theorem lower_eq (k h : ℝ) {z : ℂ} (hz : z.im < 0) :
    lowerRate k h z = principalRate k h z := by
  have him : (z - (speed k h : ℂ)^2).im < 0 := by
    rw [← Complex.ofReal_pow,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact hz
  rw [lowerRate,sqrt_rotate him,neg_sub,principalRate]

theorem lower_analytic (k h : ℝ) {x : ℝ} (hx : speed k h ^ 2 < x) :
    AnalyticAt ℂ (lowerRate k h) (x:ℂ) := by
  have hslit : (x:ℂ) - (speed k h : ℂ)^2 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re,Complex.ofReal_re]
    exact sub_pos.mpr hx
  have hs : AnalyticAt ℂ (fun z : ℂ => z - (speed k h : ℂ)^2) (x:ℂ) :=
    analyticAt_id.sub analyticAt_const
  exact analyticAt_const.add (analyticAt_const.mul (hs.cpow analyticAt_const hslit))

theorem lower_center {k h : ℝ} (hk : 0 < k) {n : ℕ} (hn : 2 ≤ n) :
    lowerRate k h (((n:ℝ)*speed k h ^ 2):ℝ) =
      -(speed k h:ℂ) + speed k h * canonicalRoot n := by
  cases n with
  | zero => omega
  | succ j =>
    have he : ((j+1 : ℕ):ℝ)*speed k h ^ 2 - speed k h ^ 2 = (j:ℝ) * speed k h ^ 2 := by
      push_cast
      ring
    have hn0 : 0 ≤ (j:ℝ) * speed k h ^ 2 := by positivity
    rw [lowerRate,← Complex.ofReal_pow, ← Complex.ofReal_sub,he,
      Complex.sqrt_of_nonneg (by exact_mod_cast hn0),Complex.ofReal_re,
      Real.sqrt_mul (Nat.cast_nonneg j), Real.sqrt_sq (speed_pos hk h).le,
      Complex.ofReal_mul,canonicalRoot]
    ring

def rhs (k h : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  balanceEntire k h (lowerRate k h z) / z -
    remainderTransform k h (gamma k h) n (lowerRate k h z) z

theorem rhs_analytic {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) {n : ℕ} {x : ℝ}
    (hx : speed k h ^ 2 < x) (hb : x < ((n+1:ℕ):ℝ)*speed k h^2) :
    AnalyticAt ℂ (rhs k h n) (x:ℂ) := by
  have hr := lower_analytic k h hx
  have hn : AnalyticAt ℂ (fun z => balanceEntire k h (lowerRate k h z)) (x:ℂ) :=
    (balanceEntire_analytic k h _ (mem_univ _)).comp hr
  have hne : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((sq_nonneg _).trans_lt hx).ne'
  exact (hn.div analyticAt_id hne).sub
    (canonical_remainder_analytic hk hh (gamma k h) n analyticAt_id hr hb)

end
end AmericanPutConvexity.Hyper.Packet
