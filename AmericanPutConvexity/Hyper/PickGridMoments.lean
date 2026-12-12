import AmericanPutConvexity.Hyper.PickGridData

namespace AmericanPutConvexity.Hyper

theorem bin_weight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (N r : ℕ) :
    0 ≤ binWeight N r p := by
  unfold binWeight
  have hp := sub_nonneg.mpr h1
  positivity

theorem bin_weight_sum (N : ℕ) (p : ℝ) :
    (∑ r ∈ Finset.range (N+1), binWeight N r p) = 1 := by
  calc
    _ = (p + (1-p))^N := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold binWeight
      ring
    _ = 1 := by rw [add_sub_cancel, one_pow]

/-- The distribution of the binomial count divided by n has variance
p(1-p) when the number of trials is n squared. -/
theorem grid_variance {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n : ℕ} (hn : 0 < n) :
    (∑ r ∈ Finset.range (n^2+1), binWeight (n^2) r p * ((r:ℝ)/n - n*p)^2) = p*(1-p) := by
  let x : unitInterval := ⟨p, h0, h1⟩
  have hpow : (n:ℝ)^2 ≠ 0 := by positivity
  calc
    _ = (n:ℝ)^2 * ∑ r : Fin (n^2+1), ((x:ℝ) - bernstein.z r)^2 *
        bernstein (n^2) r x := by
      rw [Finset.sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [bernstein_apply, bernstein.z, x, binWeight, Nat.cast_pow]
      field_simp
      ring
    _ = p*(1-p) := by
      rw [bernstein.variance (pow_ne_zero _ hn.ne'), Nat.cast_pow, mul_div_cancel₀ _ hpow]

end AmericanPutConvexity.Hyper
