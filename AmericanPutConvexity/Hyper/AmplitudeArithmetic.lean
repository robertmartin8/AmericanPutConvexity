import AmericanPutConvexity.Hyper.DilationCanonical
import AmericanPutConvexity.Hyper.RadicalTower

/-!
# Arithmetic of the first continued amplitude

The sign difference at the next index is a nonzero multiple of the new
radical. After dividing out the radical, only lower radicals are needed.
These are the two separate ingredients of the coefficient-field obstruction
for the first continued density in the formal-amplitude theorem.
-/

namespace AmericanPutConvexity.Hyper

open PowerSeries

variable {v γ : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ} {p : ℕ}

/-- The signed difference in the amplitude formula, in the order
negative branch minus positive branch. -/
noncomputable def amplitudeDifference (v γ : ℂ) (u : ℕ → ℂ) (a : PowerSeries ℂ)
    (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 2 n,
    (q γ (-v + v * (-u n)) m - q γ (-v + v * u n) m) * coeff n (a ^ m)

/-- The normalized amplitude series has linear term one and all later
coefficients given by the signed difference. -/
noncomputable def amplitudeSeries (v γ : ℂ) (u : ℕ → ℂ) (a : PowerSeries ℂ) :
    PowerSeries ℂ :=
  PowerSeries.mk fun n => if n = 1 then 1 else amplitudeDifference v γ u a n

private noncomputable def dividedAmplitude (v γ : ℂ) (u : ℕ → ℂ) (a : PowerSeries ℂ)
    (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 2 n,
    oddWeight γ v (u n) m / (m.factorial : ℂ) * coeff n (a ^ m)

private lemma prime_root_ne_zero (h : CutRecurrence v γ u a) (hp : p.Prime) :
    u (p+1) ≠ 0 := by
  intro he
  have hs := h.root (p+1)
  rw [he, zero_pow (by decide : 2 ≠ 0), Nat.cast_succ] at hs
  have z : (p:ℂ) = 0 := by linear_combination hs
  exact hp.ne_zero (Nat.cast_eq_zero.mp z)

private lemma amplitude_eq (h : CutRecurrence v γ u a) (hp : p.Prime) :
    amplitudeDifference v γ u a (p+1) =
      -(2*v*u (p+1)) * dividedAmplitude v γ u a (p+1) := by
  have hz := prime_root_ne_zero h hp
  have hv := h.pos
  unfold amplitudeDifference dividedAmplitude
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold q oddWeight
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

private lemma dividedAmplitude_ne (h : CutRecurrence v γ u a) (P : PrimePlace v γ u p)
    (hp : p.Prime) (hp3 : 3 ≤ p) :
    dividedAmplitude v γ u a (p+1) ≠ 0 := by
  intro hz
  have he := congrArg (fun x : ℂ => ((p+1).factorial:ℂ) * x) hz
  have hi : 2 ∈ Finset.Icc 2 (p+1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  unfold dividedAmplitude at he
  rw [Finset.mul_sum, mul_zero, ← Finset.add_sum_erase _ _ hi] at he
  have hr := (P.adj_two h hp hp3).add (P.red_sum_zero _
    (PrimePlace.adjTerm a v γ (u (p+1)) p) (P.adj_other h hp hp3))
  unfold PrimePlace.adjTerm at hr
  rw [he, add_zero] at hr
  exact hr.false_of_one

/-- Even and odd components of a power in a quadratic extension. -/
theorem amplitude_power_pair (K : IntermediateField ℚ ℂ) (hv : v ∈ K)
    {z : ℂ} (hz : z ^ 2 ∈ K) (x : ℂ) (hx : x ∈ K) (n : ℕ) :
    ∃ A ∈ K, ∃ B ∈ K, (x + v*z)^n = A + B*z ∧ (x - v*z)^n = A - B*z := by
  induction n with
  | zero => exact ⟨1, K.one_mem, 0, K.zero_mem, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨A, hA, B, hB, h₁, h₂⟩ := ih
    exact ⟨A*x + B*v*z^2, K.add_mem (K.mul_mem hA hx) (K.mul_mem (K.mul_mem hB hv) hz),
      A*v + B*x, K.add_mem (K.mul_mem hA hv) (K.mul_mem hB hx),
      by rw [pow_succ, h₁]; ring, by rw [pow_succ, h₂]; ring⟩

/-- The new radical is not needed for the odd divided difference. -/
private lemma divided_weight_mem (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    {z : ℂ} (hz : z ^ 2 ∈ K) (hv0 : v ≠ 0) (hz0 : z ≠ 0) (m : ℕ) :
    oddWeight γ v z m ∈ K := by
  obtain ⟨A, _, B, hB, h₁, h₂⟩ := amplitude_power_pair K hv hz (γ-v) (K.sub_mem hg hv) (m-1)
  obtain ⟨C, _, D, hD, h₃, h₄⟩ := amplitude_power_pair K hv hz (γ-v-1) (K.sub_mem (K.sub_mem hg hv) K.one_mem) (m-1)
  have he : oddWeight γ v z m = (-1:ℂ)^(m-1) * (γ*B - (γ-1)*D) / v := by
    unfold oddWeight weight
    rw [show -v + v*z + γ - 1 = γ-v-1 + v*z by ring,
        show -v + v*(-z) + γ - 1 = γ-v-1 - v*z by ring,
        show -v + v*z + γ = γ-v + v*z by ring,
        show -v + v*(-z) + γ = γ-v - v*z by ring, h₁, h₂, h₃, h₄]
    field_simp
    ring
  rw [he]
  exact K.div_mem (K.mul_mem (pow_mem (K.neg_mem K.one_mem) _)
    (K.sub_mem (K.mul_mem hg hB) (K.mul_mem (K.sub_mem hg K.one_mem) hD))) hv

/-- Each jump weight lies in the field containing its two parameters. -/
theorem amplitude_q_mem (K : IntermediateField ℚ ℂ) {r : ℂ} (hg : γ ∈ K) (hr : r ∈ K)
    (m : ℕ) : q γ r m ∈ K :=
  K.div_mem (K.mul_mem (pow_mem (K.neg_mem K.one_mem) (m-1))
    (K.sub_mem (K.mul_mem hg (pow_mem (K.add_mem hr hg) (m-1)))
      (K.mul_mem (K.sub_mem hg K.one_mem)
        (pow_mem (K.sub_mem (K.add_mem hr hg) K.one_mem) (m-1))))) (K.natCast_mem _)

/-- Recover all cut coefficients through order p using only the radicals
through that order. -/
theorem CutRecurrence.coeff_mem_of_roots (h : CutRecurrence v γ u a)
    (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    (hu : ∀ n ∈ Set.Icc 1 p, u n ∈ K) (n : ℕ) (hn : n ≤ p) : coeff n a ∈ K := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · rw [h.zero]; exact K.zero_mem
    · rw [h.one]; exact K.one_mem
    rw [eq_neg_of_add_eq_zero_left (h.step (n+2) (by omega))]
    apply K.neg_mem
    apply K.sum_mem
    intro m hm
    obtain ⟨hm₂, hm'⟩ := Finset.mem_Icc.mp hm
    have hr := K.add_mem (K.neg_mem hv) (K.mul_mem hv (hu (n+2) ⟨by omega, hn⟩))
    apply K.mul_mem
    · exact amplitude_q_mem K hg hr m
    · exact coeff_pow_mem K.toSubfield.toSubring h.zero (by omega) hm'
        (fun j hj => ih _ (by omega) (by omega))

private lemma dividedAmplitude_mem (h : CutRecurrence v γ u a) (hp : p.Prime)
    (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    (hu : ∀ n ∈ Set.Icc 1 p, u n ∈ K) :
    dividedAmplitude v γ u a (p+1) ∈ K := by
  apply K.sum_mem
  intro m hm
  obtain ⟨hm₂, hm'⟩ := Finset.mem_Icc.mp hm
  have hz : u (p+1)^2 ∈ K := by rw [h.root]; exact K.sub_mem K.one_mem (K.natCast_mem _)
  exact K.mul_mem
    (K.div_mem (divided_weight_mem K hv hg hz h.pos (prime_root_ne_zero h hp) m)
      (K.natCast_mem _))
    (coeff_pow_mem K.toSubfield.toSubring h.zero (by omega) hm'
      (fun j hj => h.coeff_mem_of_roots K hv hg hu _ (by omega)))

/-- All sufficiently large primes give a nonzero signed amplitude at the
next index, independently of the choice of signs of the radicals. -/
theorem CutRecurrence.amplitude_ne_zero (h : CutRecurrence v γ u a) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → amplitudeDifference v γ u a (p+1) ≠ 0 := by
  obtain ⟨N, hN⟩ := eventually_not_isUnit v γ u h.root
  refine ⟨N + 3, fun p hp hNp => ?_⟩
  obtain ⟨P⟩ := exists_primePlace v γ u h.root h.rv h.rg p hp (hN p hp (by omega))
  rw [amplitude_eq h hp]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero h.pos)
    (prime_root_ne_zero h hp))) (dividedAmplitude_ne h P hp (by omega))

/-- Given the earlier radicals, adjoining the signed amplitude recovers
the next radical whenever the amplitude does not vanish. -/
theorem CutRecurrence.root_mem_of_amplitude (h : CutRecurrence v γ u a) (hp : p.Prime)
    (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    (hu : ∀ n ∈ Set.Icc 1 p, u n ∈ K) (hne : amplitudeDifference v γ u a (p+1) ≠ 0)
    (hm : amplitudeDifference v γ u a (p+1) ∈ K) :
    u (p+1) ∈ K := by
  let D := dividedAmplitude v γ u a (p+1)
  have hD : D ∈ K := dividedAmplitude_mem h hp K hv hg hu
  have he : amplitudeDifference v γ u a (p+1) = u (p+1) * (-(2*v) * D) := by
    rw [amplitude_eq h hp]
    dsimp only [D]
    ring
  have hn : -(2*v) * D ≠ 0 := by
    intro hz
    exact hne (by rw [he, hz, mul_zero])
  have hu' : u (p+1) = amplitudeDifference v γ u a (p+1) / (-(2*v) * D) :=
    (eq_div_iff hn).mpr he.symm
  rw [hu']
  exact K.div_mem hm (K.mul_mem (K.neg_mem (K.mul_mem (by norm_cast; exact K.natCast_mem 2) hv)) hD)

private theorem amplitude_escapes_of_fresh (h : CutRecurrence v γ u a)
    (S : Finset ℂ) (hp : p.Prime) (hne : amplitudeDifference v γ u a (p+1) ≠ 0)
    (hfresh : u (p+1) ∉ IntermediateField.adjoin ℚ
      (((insert v (insert γ S) : Finset ℂ) : Set ℂ) ∪ u '' Set.Icc 1 p)) :
    amplitudeDifference v γ u a (p+1) ∉ IntermediateField.adjoin ℚ (S : Set ℂ) := by
  classical
  let T := insert v (insert γ S)
  let K := IntermediateField.adjoin ℚ ((T : Set ℂ) ∪ u '' Set.Icc 1 p)
  have hincl : IntermediateField.adjoin ℚ (S : Set ℂ) ≤ K := by
    apply IntermediateField.adjoin.mono
    intro x hx
    exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
  have hv : v ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Finset.mem_insert_self ..))
  have hg : γ ∈ K := IntermediateField.subset_adjoin _ _
    (Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
  have hu (n) (hn : n ∈ Set.Icc 1 p) : u n ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨n, hn, rfl⟩)
  exact fun hm => hfresh (h.root_mem_of_amplitude hp K hv hg hu hne (hincl hm))

/-- In fact every sufficiently large prime gives a signed coefficient
outside any given finitely generated field. -/
theorem CutRecurrence.amplitude_eventually_not_mem (h : CutRecurrence v γ u a)
    {K : IntermediateField ℚ ℂ} (hK : K.FG) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → amplitudeDifference v γ u a (p+1) ∉ K := by
  classical
  obtain ⟨S, rfl⟩ := hK
  obtain ⟨M, hM⟩ := h.amplitude_ne_zero
  obtain ⟨N, hN⟩ := eventually_fresh_tower (insert v (insert γ S)) u h.root
  exact ⟨M+N, fun p hp hNp => amplitude_escapes_of_fresh h S hp
    (hM p hp (by omega)) (hN p hp (by omega))⟩

/-- Field obstruction for the whole normalized series. -/
theorem CutRecurrence.amplitude_escapes (h : CutRecurrence v γ u a) :
    EscapesFiniteFields (amplitudeSeries v γ u a) := by
  intro S
  obtain ⟨N, hN⟩ := h.amplitude_eventually_not_mem
    (K := IntermediateField.adjoin ℚ (S : Set ℂ)) ⟨S, rfl⟩
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  refine ⟨p+1, ?_⟩
  have hp0 := hp.pos
  rw [amplitudeSeries, coeff_mk, if_neg (by omega : p+1 ≠ 1)]
  exact hN p hp hNp

/-- Formal differential transcendence of the first continued amplitude. -/
theorem CutRecurrence.amplitude_formal (h : CutRecurrence v γ u a) :
    FormallyHypertranscendental (amplitudeSeries v γ u a) :=
  h.amplitude_escapes.formal

/-- All positive dilations of the normalized signed series, and all
their Euler derivatives, are independent over the rational functions. -/
theorem CutRecurrence.amplitude_dilations (h : CutRecurrence v γ u a) :
    AlgebraicIndependent seriesRationalField
      (seriesEmbedding ∘ allDilatedEulerJets (amplitudeSeries v γ u a)) :=
  h.amplitude_escapes.dilations

end AmericanPutConvexity.Hyper

