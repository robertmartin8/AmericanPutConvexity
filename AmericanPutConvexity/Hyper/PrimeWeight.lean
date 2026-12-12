import AmericanPutConvexity.Hyper.Definitions
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Prime.Basic

/-!
# The weight at index p

The chosen reduction sends the shifted radical to zero. The weight then
reduces to the difference of consecutive p-th powers, equal to one by
Frobenius in every field of characteristic p.
-/

namespace AmericanPutConvexity.Hyper

variable {γ v : ℂ} {u : ℕ → ℂ} {p : ℕ}

/-- The polynomial weight at index p has residue one. -/
theorem weight_residue (P : PrimePlace v γ u p) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ x : P.S, (x : ℂ) = weight γ (-v + v * u p) p ∧ P.f x = 1 := by
  let g : P.S := ⟨γ, P.hg⟩
  let w : P.S := ⟨v, P.hv⟩
  let t : P.S := ⟨u p, P.hu p⟩
  let r := -w + w * t
  refine ⟨(-1) ^ (p-1) * (g * (r + g) ^ (p-1) - (g-1) * (r + g - 1) ^ (p-1)), rfl, ?_⟩
  have hr : P.f r = 0 := by
    rw [show r = -w + w * t from rfl, map_add, map_neg, map_mul,
      show P.f t = 1 from P.hroot, mul_one, neg_add_cancel]
  have he : Even (p-1) := Nat.Odd.sub_odd (hp.odd_iff.mpr hp3) odd_one
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [map_mul, map_sub, map_pow, map_one, map_add, hr,
    zero_add, he.neg_one_pow, one_mul, mul_pow_sub_one hp.ne_zero]
  rw [sub_pow_char, one_pow, sub_sub_cancel]

end AmericanPutConvexity.Hyper
