import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Fresh square roots in the growing radical tower

After adjoining the imaginary unit, descent through a quadratic extension
either keeps a negative radicand or multiplies its magnitude by the new
positive integer. Thus a putative square root of `-p` in the tower would
give the original finitely generated field a square root of `-(p*a)`,
where every prime divisor of `a` is smaller than `p`. Two such roots for
distinct primes generate distinct quadratic subextensions over a
transcendence basis, by comparing the larger prime.
-/

namespace AmericanPutConvexity.Hyper

open IntermediateField MvPolynomial

variable {E : Type*} [Field E] [CharZero E]

/-- An element of the base that becomes a square over independent
indeterminates was already a square over the base. -/
private theorem tower_rational_square {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent ℚ x) (a : ℚ) {z : E}
    (hz : z ∈ adjoin ℚ (Set.range x)) (hz2 : z ^ 2 = algebraMap ℚ E a) :
    IsSquare a := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_range_iff ℚ x z).mp hz
  by_cases hs : aeval x s = 0
  · have ha : a = 0 := by
      apply (algebraMap ℚ E).injective
      rw [← hz2, hs, div_zero, map_zero]
      norm_num
    rw [ha]
    exact ⟨0, by simp⟩
  have h : r ^ 2 = C a * s ^ 2 := by
    apply hx
    rw [map_pow, map_mul, aeval_C, map_pow]
    rw [div_pow] at hz2
    exact (div_eq_iff (pow_ne_zero _ hs)).mp hz2
  have he : ∃ u : ι → ℚ, eval u s ≠ 0 := by
    by_contra! hn
    have hz : s = 0 := MvPolynomial.funext fun u ↦ by rw [hn u, map_zero]
    exact hs (by rw [hz, map_zero])
  obtain ⟨u, hu⟩ := he
  have hu' := congrArg (eval u) h
  rw [map_pow, map_mul, eval_C, map_pow] at hu'
  refine (isSquare_iff_exists_sq a).mpr ⟨eval u r / eval u s, ?_⟩
  rw [div_pow]
  exact ((div_eq_iff (pow_ne_zero _ hu)).mpr hu').symm

private theorem tower_linear_form {F : IntermediateField ℚ E} {p : ℕ}
    {x y : E} (hx : x ^ 2 = -(p : E)) (hy : y ∈ F⟮x⟯) :
    ∃ a ∈ F, ∃ b ∈ F, y = a + b * x := by
  have hAlg : IsAlgebraic F x := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [hx]
    simpa using (isAlgebraic_algebraMap (A := E) (-(p : F)))
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hAlg] at hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    obtain rfl : z = x := Set.mem_singleton_iff.mp hz
    exact ⟨0, zero_mem _, 1, one_mem _, by ring⟩
  | algebraMap r =>
    exact ⟨r, r.property, 0, zero_mem _, by simp⟩
  | add u v _ _ ihu ihv =>
    obtain ⟨a, ha, b, hb, rfl⟩ := ihu
    obtain ⟨c, hc, d, hd, rfl⟩ := ihv
    exact ⟨a + c, add_mem ha hc, b + d, add_mem hb hd, by ring⟩
  | mul u v _ _ ihu ihv =>
    obtain ⟨a, ha, b, hb, rfl⟩ := ihu
    obtain ⟨c, hc, d, hd, rfl⟩ := ihv
    refine ⟨a * c + (b * d) * (-(p : E)), add_mem (mul_mem ha hc)
      (mul_mem (mul_mem hb hd) (neg_mem (IntermediateField.natCast_mem _ _))),
      a * d + b * c, add_mem (mul_mem ha hd) (mul_mem hb hc), ?_⟩
    rw [← hx]
    ring


private theorem tower_peel {F : IntermediateField ℚ E} {m n : ℕ}
    {x y : E} (hx : x ^ 2 = -(m : E)) (hy : y ^ 2 = -(n : E))
    (hmem : y ∈ F⟮x⟯) : y ∈ F ∨ x * y ∈ F := by
  obtain ⟨a, ha, b, hb, heq⟩ := tower_linear_form hx hmem
  by_cases h : a = 0
  · right
    have eq : x * y = b * (-(m : E)) := by rw [heq, h, ← hx]; ring
    rw [eq]
    exact mul_mem hb (neg_mem (IntermediateField.natCast_mem F m))
  · left
    have eq : y = (-(n : E) + a ^ 2 - b ^ 2 * (-(m : E))) / (2 * a) := by
      apply (eq_div_iff (mul_ne_zero (by norm_num) h)).mpr
      rw [← hx, ← hy, heq]
      ring
    rw [eq]
    exact div_mem (sub_mem
      (add_mem (neg_mem (IntermediateField.natCast_mem F n)) (pow_mem ha _))
      (mul_mem (pow_mem hb _) (neg_mem (IntermediateField.natCast_mem F m))))
      (mul_mem (by norm_cast; exact IntermediateField.natCast_mem F 2) ha)

private def LowerFactors (p a : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → p ≤ q → ¬ q ∣ a

private theorem tower_product_nonsquare {p q a b : ℕ}
    (hpq : p < q) (hq : q.Prime) (hp : p.Prime)
    (ha : LowerFactors p a) (hb : LowerFactors q b) :
    ¬ IsSquare (((p * a) * (q * b) : ℕ) : ℚ) := by
  intro hsq
  obtain ⟨n, hn⟩ := (Rat.isSquare_natCast_iff.mp hsq).exists_sq
  rw [sq] at hn
  have he : q * (p * a * b) = n * n := by rw [← hn]; ring
  have hqn : q ∣ n := by
    have hdiv : q ∣ n * n := by rw [← he]; exact dvd_mul_right _ _
    exact (hq.dvd_mul.mp hdiv).elim id id
  have hdiv : q ∣ p * a * b := Nat.dvd_of_mul_dvd_mul_left hq.pos (by
    rw [he]
    exact Nat.mul_dvd_mul hqn hqn)
  rcases hq.dvd_mul.mp hdiv with hpa | hqb
  · rcases hq.dvd_mul.mp hpa with hqp | hqa
    · exact Nat.not_dvd_of_pos_of_lt hp.pos hpq hqp
    · exact ha q hq hpq.le hqa
  · exact hb q hq le_rfl hqb

private theorem tower_distinct {ι : Type*} {t : ι → E}
    (ht : AlgebraicIndependent ℚ t) {p q a b : ℕ}
    (hpq : p < q) (hp : p.Prime) (hq : q.Prime)
    (ha : LowerFactors p a) (hb : LowerFactors q b)
    {x y : E} (hx : x ^ 2 = -((p * a : ℕ) : E)) (hy : y ^ 2 = -((q * b : ℕ) : E))
    (hmem : y ∈ (adjoin ℚ (Set.range t))⟮x⟯) : False := by
  rcases tower_peel hx hy hmem with h | h
  · have hn : IsSquare (-((q * b : ℕ) : ℚ)) :=
      tower_rational_square ht _ h (by simpa using hy)
    have hb0 : b ≠ 0 := fun he ↦ hb q hq le_rfl (by rw [he]; exact dvd_zero _)
    have hpos : 0 < ((q * b : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos hq.pos (Nat.pos_of_ne_zero hb0)
    exact (not_le_of_gt (neg_neg_of_pos hpos)) hn.nonneg
  · apply tower_product_nonsquare hpq hq hp ha hb
    refine tower_rational_square ht _ h ?_
    rw [mul_pow, hx, hy, neg_mul_neg]
    simp

private theorem finite_last_prime [Algebra.EssFiniteType ℚ E] :
    {p : ℕ | p.Prime ∧ ∃ a : ℕ, LowerFactors p a ∧
      ∃ z : E, z ^ 2 = -((p * a : ℕ) : E)}.Finite := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ E
  let t : s → E := Subtype.val
  let F := adjoin ℚ (Set.range t)
  letI : Algebra.IsAlgebraic F E := hs.isAlgebraic_field
  letI : Algebra.EssFiniteType F E := Algebra.EssFiniteType.of_comp ℚ F E
  letI : Module.Finite F E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  letI : Finite (IntermediateField F E) :=
    Field.finite_intermediateField_of_exists_primitive_element F E
      (Field.exists_primitive_element F E)
  let P := {p : ℕ | p.Prime ∧ ∃ a : ℕ, LowerFactors p a ∧
    ∃ z : E, z ^ 2 = -((p * a : ℕ) : E)}
  let a (p : P) : ℕ := p.property.2.choose
  let z (p : P) : E := p.property.2.choose_spec.2.choose
  have ha (p : P) : LowerFactors p.val (a p) := p.property.2.choose_spec.1
  have hz (p : P) : z p ^ 2 = -((p.val * a p : ℕ) : E) :=
    p.property.2.choose_spec.2.choose_spec
  have hne (p q : P) (h : p.val < q.val) (he : F⟮z p⟯ = F⟮z q⟯) : False := by
    have hm : z q ∈ F⟮z p⟯ := by rw [he]; exact mem_adjoin_simple_self F _
    exact tower_distinct hs.1 h p.property.1 q.property.1 (ha p) (ha q) (hz p) (hz q) hm
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (fun p : P ↦ F⟮z p⟯) ?_
  intro p q h
  apply Subtype.ext
  exact le_antisymm (le_of_not_gt fun hlt ↦ hne q p hlt h.symm)
    (le_of_not_gt fun hlt ↦ hne p q hlt h)

private theorem descend_tower (T : Set ℂ) (hI : Complex.I ∈ T)
    (u : ℕ → ℂ) (hu : ∀ n, u n ^ 2 = 1 - (n : ℂ)) (p : ℕ)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ p)
    (a : ℕ) (ha : LowerFactors p a) (z : ℂ) (hz : z ^ 2 = -((p * a : ℕ) : ℂ))
    (hm : z ∈ adjoin ℚ (T ∪ u '' (s : Set ℕ))) :
    ∃ b : ℕ, LowerFactors p b ∧ ∃ y ∈ adjoin ℚ T, y ^ 2 = -((p * b : ℕ) : ℂ) := by
  induction s using Finset.induction_on generalizing a z with
  | empty =>
    exact ⟨a, ha, z, by simpa using hm, hz⟩
  | @insert n s _ ih =>
    have hn := hs n (Finset.mem_insert_self _ _)
    have hs' : ∀ m ∈ s, 1 ≤ m ∧ m ≤ p := fun m h ↦ hs m (Finset.mem_insert_of_mem h)
    let F := adjoin ℚ (T ∪ u '' (s : Set ℕ))
    have hi : Complex.I ∈ F := subset_adjoin _ _ (Set.mem_union_left _ hI)
    have hx : u n ^ 2 = -((n - 1 : ℕ) : ℂ) := by
      rw [hu, Nat.cast_sub hn.1, Nat.cast_one]
      ring
    have hz' : z ∈ F⟮u n⟯ := by
      rw [Finset.coe_insert, Set.image_insert_eq, Set.union_insert,
        ← Set.union_singleton, ← adjoin_adjoin_left, mem_restrictScalars] at hm
      exact hm
    by_cases hn1 : n = 1
    · have hx0 : u n = 0 := by
        apply sq_eq_zero_iff.mp
        rw [hx, hn1]
        norm_num
      obtain ⟨c, hc, d, _, he⟩ := tower_linear_form hx hz'
      exact ih hs' a ha z hz (by rwa [he, hx0, mul_zero, add_zero])
    rcases tower_peel hx hz hz' with h | h
    · exact ih hs' a ha z hz h
    · have ha' : LowerFactors p (a * (n - 1)) := by
        intro q hq hpq hd
        rcases hq.dvd_mul.mp hd with hqa | hqn
        · exact ha q hq hpq hqa
        · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hqn
      refine ih hs' _ ha' (Complex.I * (u n * z)) ?_ (mul_mem hi h)
      rw [mul_pow, Complex.I_sq, mul_pow, hx, hz, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      ring

/-- For every fixed finite family of complex generators, the root with
radicand `-p` at every sufficiently large prime is outside the field
generated by the family and **all** the earlier radicals. -/
theorem eventually_fresh_tower (T : Finset ℂ) (u : ℕ → ℂ)
    (hu : ∀ n, u n ^ 2 = 1 - (n : ℂ)) :
    ∃ N : ℕ, ∀ p : ℕ, Nat.Prime p → N ≤ p →
      u (p+1) ∉ IntermediateField.adjoin ℚ ((T : Set ℂ) ∪ u '' Set.Icc 1 p) := by
  classical
  let T' := insert Complex.I T
  let K := adjoin ℚ (T' : Set ℂ)
  letI : Algebra.EssFiniteType ℚ K := IntermediateField.essFiniteType_iff.mpr ⟨T', rfl⟩
  obtain ⟨M, hM⟩ := (finite_last_prime (E := K)).bddAbove
  refine ⟨M + 1, ?_⟩
  intro p hp hNp hm
  have hm' : u (p + 1) ∈ adjoin ℚ ((T' : Set ℂ) ∪ u '' (Finset.Icc 1 p : Set ℕ)) := by
    rw [Finset.coe_Icc]
    exact adjoin.mono ℚ _ _ (Set.union_subset_union_left _ (by
      intro x hx
      exact Finset.mem_insert_of_mem hx)) hm
  have hi : Complex.I ∈ (T' : Set ℂ) := Finset.mem_insert_self _ _
  have ha : LowerFactors p 1 := by
    intro q hq _ hd
    exact hq.ne_one (Nat.eq_one_of_dvd_one hd)
  have hz : u (p + 1) ^ 2 = -((p * 1 : ℕ) : ℂ) := by
    rw [hu, Nat.cast_add, Nat.cast_one, mul_one]
    ring
  obtain ⟨a, hlt, y, hy, he⟩ := descend_tower _ hi u hu p (Finset.Icc 1 p)
    (fun _ h ↦ Finset.mem_Icc.mp h) 1 ha _ hz hm'
  have heq : (⟨y, hy⟩ : K) ^ 2 = -((p * a : ℕ) : K) := by
    apply K.val.injective
    simpa using he
  exact Nat.not_le_of_lt hNp (hM ⟨hp, a, hlt, _, heq⟩)

end AmericanPutConvexity.Hyper

