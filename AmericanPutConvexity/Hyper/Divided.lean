import AmericanPutConvexity.Hyper.Flip
import AmericanPutConvexity.Hyper.Odd

/-!
# The odd part of the cut recurrence

Subtracting the two conjugate identities cancels the coefficient of
degree p+1, leaving only earlier coefficients in the divided difference.
-/

namespace AmericanPutConvexity.Hyper

open PowerSeries

/-- Equation (H2), before the reduction in characteristic p. -/
theorem divided_step {v γ : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ}
    (h : CutRecurrence v γ u a) (K : IntermediateField ℚ ℂ)
    (hv : v ∈ K) (hg : γ ∈ K) (ha : ∀ n, coeff n a ∈ K) (p : ℕ)
    (hp : 1 ≤ p) (hfresh : u (p+1) ∉ K) :
    (∑ m ∈ Finset.Icc 2 (p+1),
      oddWeight γ v (u (p+1)) m / (m.factorial : ℂ) * coeff (p+1) (a ^ m)) = 0 := by
  have hpos := h.step (p+1) (Nat.succ_le_succ hp)
  have hneg := flip_step h K hv hg ha p hp hfresh
  have hsub := sub_eq_zero.mpr (add_left_cancel (hpos.trans hneg.symm))
  rw [← Finset.sum_sub_distrib] at hsub
  have hd := congrArg (fun x : ℂ => x / (2*v*u (p+1))) hsub
  rw [zero_div, div_eq_mul_inv, Finset.sum_mul] at hd
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) hd
  unfold oddWeight q
  simp only [div_eq_mul_inv]
  ring

end AmericanPutConvexity.Hyper

