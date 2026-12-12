import AmericanPutConvexity.Hyper.RealMaster
import AmericanPutConvexity.Hyper.YanKernel

namespace AmericanPutConvexity.Hyper
open Stopping MeasureTheory Set
open scoped ComplexOrder

/-- Real boundary transform at the unit-rate, zero-dividend parameters. -/
def YanIdentity : Prop :=
  ∀ z : ℝ, 1 < z →
    (∫ t in Ioi (0:ℝ), Real.exp (-(z^2-1)*t) *
      Real.exp (-z * (canonicalLogBoundary 1 0 t - Real.log (floorPrice 1 0)))) =
        (1+z) * Real.exp (-z*Real.log 2) / (z^2-1)

private theorem yan_real (d : YanIdentity) {a z : ℝ}
    (ha : a < 0) (hz : 1 < z) (haz : z^2-1 = -a) :
    rateTransform 0 (fun t => qKernel 1 (z-1) (logGap 1 0 t)) a =
      yanSource (Real.log 2) (z-1) / a := by
  let f := fun t => Real.exp (a*t) *
    Real.exp (-z*(canonicalLogBoundary 1 0 t - Real.log (floorPrice 1 0)))
  have he : (∫ t in Ioi (0:ℝ), f t) = (1+z)*Real.exp (-z*Real.log 2)/(-a) := by
    simpa only [f, haz, neg_neg] using d z hz
  have hz0 := zero_lt_one.trans hz
  have hi : IntegrableOn f (Ioi 0) := by
    by_contra hn
    have hp : 0 < (∫ t in Ioi (0:ℝ), f t) := he.symm ▸
      (div_pos (mul_pos (by linarith) (Real.exp_pos _)) (by linarith))
    exact hp.ne' (integral_undef hn)
  have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
  have hkernel (t : ℝ) :
      rateKernel (fun t => qKernel 1 (z-1) (logGap 1 0 t)) a t =
        (((Real.exp (a*t)-f t)/z : ℝ) : ℂ) := by
    unfold rateKernel logGap logPrice f
    dsimp only
    rw [yan_kernel _ _ hzc]
    push_cast
    ring
  have hsrc : (z : ℂ)-1+1 ≠ 0 := by simpa using hzc
  unfold rateTransform
  simp only [hkernel]
  rw [integral_complex_ofReal, integral_div, integral_sub (integrableOn_exp_mul_Ioi ha 0) hi,
    integral_exp_mul_Ioi ha, mul_zero, Real.exp_zero, he,
    yanSource_eq _ _ hsrc, sub_add_cancel]
  push_cast
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne
  field_simp
  ring

/-- The real boundary equation suffices to recover the whole analytic master identity. -/
theorem yan_master (d : YanIdentity) : MasterIdentity 1 0 (yanSource (Real.log 2)) := by
  apply masterIdentity_of_real zero_lt_one le_rfl (yanSource_entire _)
  intro a ha
  let z := Real.sqrt (1-a)
  have hz : 1 < z := by
    simpa [z] using Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)
      (show 1 < 1-a by linarith)
  have haz : z^2-1 = -a := by
    unfold z
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hspeed : speed 1 0 = 1 := by
    have hsq := speed_sq (show (0:ℝ) < 1 by norm_num) 0
    nlinarith [speed_pos (show (0:ℝ) < 1 by norm_num) 0]
  have hgamma : gamma 1 0 = 1 := by simp [gamma, hspeed]
  have hr : principalRate 1 0 a = (z : ℂ) - 1 := by
    rw [principalRate, hspeed, Complex.ofReal_one, one_pow,
      ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.sqrt_of_nonneg (by exact_mod_cast (show (0:ℝ) ≤ 1-a by linarith)),
      Complex.ofReal_re, Complex.ofReal_one]
    unfold z
    ring
  rw [hr, hgamma, Complex.ofReal_one]
  exact yan_real d ha hz haz

end AmericanPutConvexity.Hyper
