import AmericanPutConvexity.Hyper.BalanceKernel
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Imaginary part of the balance kernel on a half-period

On the interval `0 ≤ p*x ≤ π` the sine factor in the derivative has fixed
sign. The exponential bound at the right endpoint makes the remaining
factor strictly positive throughout the interior.
-/

namespace AmericanPutConvexity.Hyper
open Set
noncomputable section

variable {g v p A x : ℝ}

private theorem kernel_term_deriv (a z x : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun w => a/z * (1 - Complex.exp (-z*w))) (a * Complex.exp (-z*x)) x := by
  have hd := ((((hasDerivAt_id' x).const_mul (-z)).cexp).const_sub 1).const_mul (a/z)
  convert! hd using 1
  field_simp

private theorem kernel_deriv (g r x : ℂ) (h₀ : r+g ≠ 0) (h₁ : r+g-1 ≠ 0) :
    HasDerivAt (qKernel g r)
      (g * Complex.exp (-(r+g)*x) - (g-1) * Complex.exp (-(r+g-1)*x)) x := by
  apply ((kernel_term_deriv g _ x h₀).sub
    (kernel_term_deriv (g-1) _ x h₁)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun w => balance_kernel g r w h₀ h₁

private theorem kernel_off_poles (g v : ℝ) (hp : 0 < p) :
    (p : ℂ)*Complex.I - v + g ≠ 0 ∧ (p : ℂ)*Complex.I - v + g - 1 ≠ 0 := by
  constructor <;> intro he <;> have hi := congrArg Complex.im he <;> simp [hp.ne'] at hi

theorem pick_kernel_deriv (g v : ℝ) (hp : 0 < p) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (qKernel g ((p : ℂ)*Complex.I - v) t).im)
      (-Real.exp ((v-g)*x) * (g-(g-1)*Real.exp x) * Real.sin (p*x)) x := by
  obtain ⟨h₀,h₁⟩ := kernel_off_poles g v hp
  have hd := (kernel_deriv _ _ (x : ℂ) h₀ h₁).comp_ofReal
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
  convert! hi using 1
  simp only [Complex.imCLM_apply, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.exp_im,
    Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.neg_im, Complex.add_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, zero_sub,
    zero_add, mul_one, neg_mul, Real.sin_neg]
  rw [show -((-v + g - 1) * x) = (v-g)*x + x by ring, Real.exp_add,
    show -((-v + g)*x) = (v-g)*x by ring]
  ring

theorem pick_kernel_strictAntiOn (v : ℝ) (hg : 1 ≤ g) (hp : 0 < p)
    (hpA : p*A = Real.pi) (hm : (g-1)*Real.exp A ≤ g) :
    StrictAntiOn (fun t : ℝ => (qKernel g ((p : ℂ)*Complex.I - v) t).im) (Icc 0 A) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t _ => (pick_kernel_deriv g v hp t).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  intro t ht
  rw [(pick_kernel_deriv g v hp t).deriv]
  have hs : 0 < Real.sin (p*t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp ht.1)
    ((mul_lt_mul_of_pos_left ht.2 hp).trans_eq hpA)
  have hf : (g-1)*Real.exp t < g := by
    rcases hg.eq_or_lt with h | h
    · simp [← h]
    · exact (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ht.2) (sub_pos.mpr h)).trans_le hm
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) (sub_pos.mpr hf)) hs

private theorem kernel_im_zero (g v : ℝ) (hp : 0 < p) :
    (qKernel g ((p : ℂ)*Complex.I - v) 0).im = 0 := by
  obtain ⟨h₀,h₁⟩ := kernel_off_poles g v hp
  simp [balance_kernel _ _ _ h₀ h₁]

theorem pick_kernel_im (hg : 1 ≤ g) (hp : 0 < p) (hA : 0 < A) (hpA : p*A = Real.pi)
    (hm : (g-1)*Real.exp A ≤ g) (hx : 0 ≤ x) (hxA : x ≤ A) :
    (qKernel g ((p : ℂ)*Complex.I - v) x).im ≤ 0 := by
  simpa only [Complex.ofReal_zero, kernel_im_zero g v hp] using
    (pick_kernel_strictAntiOn v hg hp hpA hm).antitoneOn ⟨le_rfl,hA.le⟩ ⟨hx,hxA⟩ hx

theorem pick_kernel_strict (hg : 1 ≤ g) (hp : 0 < p) (hA : 0 < A) (hpA : p*A = Real.pi)
    (hm : (g-1)*Real.exp A ≤ g) :
    (qKernel g ((p : ℂ)*Complex.I - v) A).im < 0 := by
  simpa only [Complex.ofReal_zero, kernel_im_zero g v hp] using
    (pick_kernel_strictAntiOn v hg hp hpA hm) ⟨le_rfl,hA.le⟩ ⟨hA.le,le_rfl⟩ hA

end
end AmericanPutConvexity.Hyper
