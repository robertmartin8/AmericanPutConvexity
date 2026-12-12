import AmericanPutConvexity.Hyper.QKernel
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential kernel at unit gamma

The factorial series gives both the exponential quotient and its value
at the removable singularity. The same series defines the entire source.
-/

namespace AmericanPutConvexity.Hyper
noncomputable section

theorem yan_kernel_mul (z f : ℂ) :
    qKernel 1 (z-1) f * z = 1 - Complex.exp (-z*f) := by
  have hs := ((hasSum_nat_add_iff' 1).mpr
    (NormedSpace.expSeries_div_hasSum_exp (-z*f))).neg
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    neg_sub, ← Complex.exp_eq_exp_ℂ] at hs
  rw [qKernel, ← tsum_mul_right, ← hs.tsum_eq]
  apply tsum_congr
  intro n
  simp only [q, weight, Nat.add_sub_cancel, sub_add_cancel, sub_self, zero_mul, sub_zero,
    one_mul, mul_pow, pow_succ]
  rw [← mul_pow (-1 : ℂ) z n, neg_one_mul]
  ring

theorem yan_kernel (z f : ℂ) (hz : z ≠ 0) :
    qKernel 1 (z-1) f = (1 - Complex.exp (-z*f))/z :=
  (eq_div_iff hz).mpr (yan_kernel_mul z f)

theorem yan_kernel_zero (f : ℂ) : qKernel 1 (-1) f = f := by
  rw [qKernel, tsum_eq_single 0]
  · simp [q, weight]
  · intro n hn
    simp [q, weight, zero_pow hn]

/-- The series gives the analytic extension through `r = -1`. -/
def yanSource (μ r : ℂ) : ℂ :=
  Complex.exp (-(r+1)*μ) - qKernel 1 r μ

theorem yanSource_entire (μ : ℂ) : AnalyticOnNhd ℂ (yanSource μ) Set.univ := by
  have hq : AnalyticOnNhd ℂ (fun r => qKernel 1 r μ) Set.univ := by
    simpa [qRem] using qRem_analytic 1 μ 0
  intro r hr
  have he : AnalyticAt ℂ (fun z => Complex.exp (-(z+1)*μ)) r :=
    ((analyticAt_id.add analyticAt_const).neg.mul analyticAt_const).cexp
  exact he.sub (hq r hr)

theorem yanSource_eq (μ r : ℂ) (hr : r+1 ≠ 0) :
    yanSource μ r = Complex.exp (-(r+1)*μ) - (1 - Complex.exp (-(r+1)*μ))/(r+1) := by
  rw [yanSource, ← yan_kernel (r+1) μ hr, add_sub_cancel_right]

theorem yanSource_neg_one (μ : ℂ) : yanSource μ (-1) = 1 - μ := by
  simp [yanSource, yan_kernel_zero]

end
end AmericanPutConvexity.Hyper
