import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exponential remainder for a vanishing complex-valued function
-/

namespace AmericanPutConvexity.Hyper

open Filter Topology

/-- Along a gap tending to zero the Taylor remainder after degree `n` is
bounded by a constant times the gap norm to power `n + 1`. -/
theorem exp_gap_error {f g : ℝ → ℂ} {s : ℂ} (hf : Tendsto f atTop (𝓝 0))
    (hg : ∀ᶠ t in atTop, g t = s * (Complex.exp (f t) - 1)) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ t in atTop,
      ‖(g - s • ∑ k ∈ Finset.Icc 1 n, (k.factorial : ℂ)⁻¹ • f ^ k) t‖ ≤
        C * ‖f t‖ ^ (n + 1) := by
  refine ⟨‖s‖ * Real.exp 1, ?_⟩
  have hsmall : ∀ᶠ t in atTop, ‖f t‖ < 1 := hf.norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [hg, hsmall] with t ht hsmall
  have hRange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hTaylor := Complex.norm_exp_sub_sum_le_norm_mul_exp (f t) (n + 1)
  rw [hRange, Finset.sum_insert (by simp)] at hTaylor
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_eq_inv_mul, inv_one,
    one_mul] at hTaylor
  simp only [Pi.sub_apply, ht, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.pow_apply]
  rw [← mul_sub, sub_sub, norm_mul, mul_assoc, mul_comm (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left
    (hTaylor.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsmall.le)
      (pow_nonneg (norm_nonneg _) _))) (norm_nonneg _)

end AmericanPutConvexity.Hyper
