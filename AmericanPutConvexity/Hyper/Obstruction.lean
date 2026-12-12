import AmericanPutConvexity.Hyper.Adjacent
import AmericanPutConvexity.Hyper.Fresh
import AmericanPutConvexity.Hyper.Reduction
import AmericanPutConvexity.Hyper.Place
import AmericanPutConvexity.Hyper.FiniteField
import AmericanPutConvexity.Hyper.Existence

/-!
# The normalized formal cut series escapes every finitely generated field

The argument does not specialize any parameters. Take a large prime avoiding
units in the coefficient ring, and for which the radical at the next index
is new. The reduction and sign comparison give contradictory residues.
-/

namespace AmericanPutConvexity.Hyper
open PowerSeries Filter

variable {v γ : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ}

theorem CutRecurrence.escapes (h : CutRecurrence v γ u a) (S : Finset ℂ) :
    ∃ j, coeff j a ∉ IntermediateField.adjoin ℚ (S : Set ℂ) := by
  classical
  by_contra! ha
  let T := insert v (insert γ S)
  let K := IntermediateField.adjoin ℚ (T : Set ℂ)
  have hincl : IntermediateField.adjoin ℚ (S : Set ℂ) ≤ K := by
    apply IntermediateField.adjoin.mono
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hv : v ∈ K := IntermediateField.subset_adjoin _ _ (Finset.mem_insert_self ..)
  have hg : γ ∈ K := IntermediateField.subset_adjoin _ _
    (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  obtain ⟨N,hN⟩ := eventually_fresh_neg_prime T
  obtain ⟨M,hM⟩ := eventually_not_isUnit v γ u h.root
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (N+M+3)
  obtain ⟨P⟩ := exists_primePlace v γ u h.root h.rv h.rg p hp (hM p hp (by omega))
  exact P.adjacent_contradiction h hp (by omega) K hv hg (fun n => hincl (ha n))
    (hN p hp (by omega) _ (by rw [h.root, Nat.cast_succ]; ring))

theorem CutRecurrence.euler_obstruction (h : CutRecurrence v γ u a)
    {m : ℕ} (Q : MvPolynomial (Fin m) ℂ) (hQ : Q.totalDegree ≠ 0) :
    ¬ (∀ᶠ n in atTop, coeff n (MvPolynomial.aeval (eulerJet a) Q) = 0) := by
  intro he
  obtain ⟨S,hS⟩ := finite_coeff_field Q a hQ he
  obtain ⟨j,hj⟩ := h.escapes S
  exact hj (hS j)

end AmericanPutConvexity.Hyper
