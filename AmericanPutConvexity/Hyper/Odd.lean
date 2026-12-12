import AmericanPutConvexity.Hyper.Definitions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Symmetric divided differences of jump weights

The geometric sum removes the possible denominator at the new radical.
Reduction to the double node at the top index is then a geometric sum on
the diagonal, so vanishes in the residue characteristic.
-/

namespace AmericanPutConvexity.Hyper

variable {γ v z : ℂ} {u : ℕ → ℂ} {p : ℕ}

/-- Difference of the weights at the two signs of the radical, before
division by the factorial. -/
noncomputable def oddWeight (γ v z : ℂ) (m : ℕ) : ℂ :=
  (weight γ (-v + v * z) m - weight γ (-v + v * (-z)) m) / (2 * v * z)

theorem oddWeight_two (hz : z ≠ 0) (hv : v ≠ 0) : oddWeight γ v z 2 = -1 := by
  unfold oddWeight weight
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hv) hz)]
  norm_num
  ring

private def powerDiff {R : Type} [CommRing R] (a b : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)

private def polynomialWeight {R : Type} [CommRing R] (g x y : R) (m : ℕ) : R :=
  (-1 : R) ^ (m - 1) *
    (g * powerDiff (-x + x*y + g) (-x + x*(-y) + g) (m - 1) -
     (g - 1) * powerDiff (-x + x*y + g - 1) (-x + x*(-y) + g - 1) (m - 1))

private theorem polynomialWeight_map {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (g x y : R) (m : ℕ) :
    f (polynomialWeight g x y m) = polynomialWeight (f g) (f x) (f y) m := by
  simp only [polynomialWeight, powerDiff, map_mul, map_neg, map_one, map_sum, map_pow, map_add,
    map_sub]

private theorem powerDiff_mul (a b : ℂ) (n : ℕ) (h : a - b = 2 * v * z) :
    powerDiff a b n * (2 * v * z) = a ^ n - b ^ n := by
  rw [← h]
  exact geom_sum₂_mul a b n

private theorem oddWeight_eq (hv : v ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    oddWeight γ v z m = polynomialWeight γ v z m := by
  unfold oddWeight polynomialWeight weight
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hv) hz)]
  rw [mul_assoc, sub_mul _ _ (2*v*z), mul_assoc γ (powerDiff ..), mul_assoc (γ - 1) (powerDiff ..),
    powerDiff_mul _ _ _ (by ring), powerDiff_mul _ _ _ (by ring)]
  ring

theorem oddWeight_mem (S : Subring ℂ) (hg : γ ∈ S) (hv : v ∈ S) (hz : z ∈ S) (m : ℕ) :
    oddWeight γ v z m ∈ S := by
  by_cases h : v = 0
  · simp [oddWeight, h]
  by_cases k : z = 0
  · simp [oddWeight, k]
  rw [oddWeight_eq h k]
  have hmap := polynomialWeight_map S.subtype ⟨γ, hg⟩ ⟨v, hv⟩ ⟨z, hz⟩ m
  exact hmap ▸ (polynomialWeight (⟨γ, hg⟩ : S) ⟨v, hv⟩ ⟨z, hz⟩ m).property

private theorem polynomialWeight_zero {R : Type} [Field R] [CharP R p] (g x : R) :
    polynomialWeight g x 0 (p+1) = 0 := by
  simp [polynomialWeight, powerDiff, geom_sum₂_self]

theorem oddWeight_top (P : PrimePlace v γ u p) (hp : p.Prime) (_hp3 : 3 ≤ p)
    (hv : v ≠ 0) (hz : u (p+1)^2 = -(p : ℂ)) :
    P.f ⟨oddWeight γ v (u (p+1)) (p+1), oddWeight_mem P.S P.hg P.hv (P.hu _) _⟩ = 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hu : u (p+1) ≠ 0 := by
    intro h
    simp [h,hp0] at hz
  let g : P.S := ⟨γ,P.hg⟩
  let x : P.S := ⟨v,P.hv⟩
  let y : P.S := ⟨u (p+1),P.hu _⟩
  have hy : y ^ 2 = -(p : P.S) := by
    apply Subtype.ext
    simpa [y] using hz
  have hf : P.f y = 0 := by
    have ht := congrArg P.f hy
    rw [map_pow, map_neg, map_natCast, CharP.cast_eq_zero P.F p, neg_zero] at ht
    exact sq_eq_zero_iff.mp ht
  have he : (⟨oddWeight γ v (u (p+1)) (p+1), oddWeight_mem P.S P.hg P.hv (P.hu _) _⟩ : P.S)
      = polynomialWeight g x y (p+1) := by
    apply Subtype.ext
    exact (oddWeight_eq hv hu _).trans (polynomialWeight_map P.S.subtype g x y _).symm
  rw [he, polynomialWeight_map, hf]
  exact polynomialWeight_zero _ _

end AmericanPutConvexity.Hyper

