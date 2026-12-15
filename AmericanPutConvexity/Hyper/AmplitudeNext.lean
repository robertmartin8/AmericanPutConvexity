import AmericanPutConvexity.Hyper.AmplitudeArithmetic

/-!
# Recovering a radical from the following signed amplitude

Only the square of the cut series at degree p+2 can involve its coefficient
at degree p+1. Its multiplier is nonzero. Given the roots through p and the
one at p+2, the signed amplitude at p+2 therefore detects the root at p+1
whenever the signed amplitude at p+1 does not vanish.
-/

namespace AmericanPutConvexity.Hyper

open PowerSeries

variable {v γ : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ} {p : ℕ}

private lemma even_q_mem (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    {z : ℂ} (hz : z ^ 2 ∈ K) (m : ℕ) :
    q γ (-v + v * (-z)) m + q γ (-v + v*z) m ∈ K := by
  obtain ⟨A, hA, B, _, h₁, h₂⟩ :=
    amplitude_power_pair K hv hz (γ-v) (K.sub_mem hg hv) (m-1)
  obtain ⟨C, hC, D, _, h₃, h₄⟩ :=
    amplitude_power_pair K hv hz (γ-v-1) (K.sub_mem (K.sub_mem hg hv) K.one_mem) (m-1)
  have he : q γ (-v + v * (-z)) m + q γ (-v + v*z) m =
      (-1:ℂ)^(m-1) * (γ*(A+A) - (γ-1)*(C+C)) / (m.factorial : ℂ) := by
    unfold q weight
    rw [show -v + v*z + γ - 1 = γ-v-1 + v*z by ring,
        show -v + v*(-z) + γ - 1 = γ-v-1 - v*z by ring,
        show -v + v*z + γ = γ-v + v*z by ring,
        show -v + v*(-z) + γ = γ-v - v*z by ring, h₁, h₂, h₃, h₄]
    ring
  rw [he]
  exact K.div_mem (K.mul_mem (pow_mem (K.neg_mem K.one_mem) _)
    (K.sub_mem (K.mul_mem hg (K.add_mem hA hA))
      (K.mul_mem (K.sub_mem hg K.one_mem) (K.add_mem hC hC)))) (K.natCast_mem _)

/-- Subtracting twice the current coefficient from the signed amplitude
leaves only the even branch sum, determined by earlier roots. -/
theorem CutRecurrence.amplitude_sub_twice_coeff_mem (h : CutRecurrence v γ u a)
    (hp : 1 ≤ p) (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    (hu : ∀ n ∈ Set.Icc 1 p, u n ∈ K) :
    amplitudeDifference v γ u a (p+1) - 2 * coeff (p+1) a ∈ K := by
  have hz : u (p+1)^2 ∈ K := by
    rw [h.root]
    exact K.sub_mem K.one_mem (K.natCast_mem _)
  rw [eq_neg_of_add_eq_zero_left (h.step (p+1) (by omega)), amplitudeDifference,
    mul_neg (2:ℂ), sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply K.sum_mem
  intro m hm
  obtain ⟨hm₂, hm'⟩ := Finset.mem_Icc.mp hm
  have ha : coeff (p+1) (a^m) ∈ K := coeff_pow_mem K.toSubfield.toSubring h.zero
    (by omega) hm' (fun j hj => h.coeff_mem_of_roots K hv hg hu j (by omega))
  convert K.mul_mem (even_q_mem K hv hg hz m) ha using 1
  ring

/-- After removing the contribution linear in the preceding coefficient,
the signed amplitude uses only the lower roots and its own root. -/
theorem CutRecurrence.amplitude_next_remainder_mem (h : CutRecurrence v γ u a)
    (hp : 2 ≤ p) (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    (hu : ∀ n ∈ Set.Icc 1 p, u n ∈ K) (hu₂ : u (p+2) ∈ K) :
    amplitudeDifference v γ u a (p+2) - 2 * v * u (p+2) * coeff (p+1) a ∈ K := by
  let term (m : ℕ) := (q γ (-v + v * (-u (p+2))) m - q γ (-v + v * u (p+2)) m) *
    coeff (p+2) (a^m)
  let t := Finset.Icc 2 (p+2)
  have hi : 2 ∈ t := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have rest : ∑ m ∈ t.erase 2, term m ∈ K := by
    apply K.sum_mem
    intro m hm
    obtain ⟨hne, hi'⟩ := Finset.mem_erase.mp hm
    obtain ⟨hm₂, hm'⟩ := Finset.mem_Icc.mp hi'
    exact K.mul_mem (K.sub_mem
      (amplitude_q_mem K hg (K.add_mem (K.neg_mem hv) (K.mul_mem hv (K.neg_mem hu₂))) m)
      (amplitude_q_mem K hg (K.add_mem (K.neg_mem hv) (K.mul_mem hv hu₂)) m))
      (coeff_pow_mem K.toSubfield.toSubring h.zero (by omega) hm'
        (fun j hj => h.coeff_mem_of_roots K hv hg hu j (by omega)))
  have hsq : coeff (p+2) (a^2) - 2 * coeff (p+1) a ∈ K :=
    coeff_sq_sub_mem K.toSubfield.toSubring h.zero h.one (by omega : 3 ≤ p+1)
      (fun j hj => h.coeff_mem_of_roots K hv hg hu j (by omega))
  have htwo : term 2 = v * u (p+2) * coeff (p+2) (a^2) := by
    unfold term
    congr 1
    norm_num [q, weight, Nat.factorial]
    ring
  change (∑ m ∈ t, term m) - _ ∈ K
  rw [← Finset.add_sum_erase _ _ hi, htwo]
  convert K.add_mem (K.mul_mem (K.mul_mem hv hu₂) hsq) rest using 1
  ring

/-- The next signed amplitude is in the field exactly when the previous
cut coefficient is, provided we already have the next radical. -/
theorem CutRecurrence.amplitude_next_iff_coeff (h : CutRecurrence v γ u a)
    (hp : 2 ≤ p) (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    (hu : ∀ n ∈ Set.Icc 1 p, u n ∈ K) (hu₂ : u (p+2) ∈ K) :
    amplitudeDifference v γ u a (p+2) ∈ K ↔ coeff (p+1) a ∈ K := by
  have hrem := h.amplitude_next_remainder_mem hp K hv hg hu hu₂
  have hmul : 2 * v * u (p+2) ∈ K :=
    K.mul_mem (K.mul_mem (by norm_cast; exact K.natCast_mem 2) hv) hu₂
  have hz : u (p+2) ≠ 0 := by
    intro he
    have hs := h.root (p+2)
    rw [he, zero_pow (by decide : 2 ≠ 0), Nat.cast_add, Nat.cast_ofNat] at hs
    have hsucc : ((p+1:ℕ):ℂ) = 0 := by push_cast; linear_combination hs
    exact (Nat.succ_ne_zero p) (Nat.cast_eq_zero.mp hsucc)
  have hn := mul_ne_zero (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) h.pos) hz
  constructor
  · intro H
    have he := K.div_mem (K.sub_mem H hrem) hmul
    rwa [sub_sub_cancel, mul_div_cancel_left₀ _ hn] at he
  · intro H
    simpa only [sub_add_cancel] using K.add_mem hrem (K.mul_mem hmul H)

/-- At a prime where the signed amplitude is nonzero, membership of the
following amplitude recovers precisely the missing radical. -/
theorem CutRecurrence.amplitude_next_iff_root (h : CutRecurrence v γ u a) (hp : p.Prime)
    (hne : amplitudeDifference v γ u a (p+1) ≠ 0)
    (K : IntermediateField ℚ ℂ) (hv : v ∈ K) (hg : γ ∈ K)
    (hu : ∀ n ∈ Set.Icc 1 p, u n ∈ K) (hu₂ : u (p+2) ∈ K) :
    amplitudeDifference v γ u a (p+2) ∈ K ↔ u (p+1) ∈ K := by
  rw [h.amplitude_next_iff_coeff hp.two_le K hv hg hu hu₂]
  constructor
  · intro ha
    apply h.root_mem_of_amplitude hp K hv hg hu hne
    have hdiff := h.amplitude_sub_twice_coeff_mem hp.one_le K hv hg hu
    simpa only [sub_add_cancel] using
      K.add_mem hdiff (K.mul_mem (show (2:ℂ) ∈ K by norm_cast; exact K.natCast_mem 2) ha)
  · intro hu₁
    apply h.coeff_mem_of_roots (p := p+1) K hv hg _ _ le_rfl
    intro n hn
    rcases hn.2.eq_or_lt with he | hl
    · exact he.symm ▸ hu₁
    · exact hu _ ⟨hn.1, Nat.le_of_lt_succ hl⟩

/-- The bound on the prime is uniform in the intermediate field. -/
theorem CutRecurrence.amplitude_next_eventually (h : CutRecurrence v γ u a) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
      ∀ K : IntermediateField ℚ ℂ, v ∈ K → γ ∈ K →
        (∀ n ∈ Set.Icc 1 p, u n ∈ K) → u (p+2) ∈ K →
        (amplitudeDifference v γ u a (p+2) ∈ K ↔ u (p+1) ∈ K) := by
  obtain ⟨N, hN⟩ := h.amplitude_ne_zero
  exact ⟨N, fun p hp hNp => h.amplitude_next_iff_root hp (hN p hp hNp)⟩

/-- For odd p ≥ 3 the root at p+2 is already in the field generated by
the earlier roots. Indeed −(p+1) = (−1)(−2)(−(p+1)/2). -/
theorem CutRecurrence.next_root_mem_of_odd (h : CutRecurrence v γ u a)
    (hp : 3 ≤ p) (hodd : Odd p) (K : IntermediateField ℚ ℂ)
    (hu : ∀ n ∈ Set.Icc 1 p, u n ∈ K) : u (p+2) ∈ K := by
  obtain ⟨r, hr⟩ := hodd
  have hc : u 2 * u 3 * u (r+2) ∈ K := K.mul_mem
    (K.mul_mem (hu 2 ⟨by decide, by omega⟩) (hu 3 ⟨by decide, hp⟩))
    (hu _ ⟨by omega, by omega⟩)
  have hs : u (p+2)^2 = (u 2 * u 3 * u (r+2))^2 := by
    rw [mul_pow, mul_pow, h.root, h.root, h.root, h.root, hr]
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hpos | hneg
  · exact hpos.symm ▸ hc
  · exact hneg.symm ▸ K.neg_mem hc

/-- No extra radical hypothesis is needed at any sufficiently large prime.
The threshold depends only on the recurrence, not on the field. -/
theorem CutRecurrence.amplitude_next_eventually_iff_root (h : CutRecurrence v γ u a) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
      ∀ K : IntermediateField ℚ ℂ, v ∈ K → γ ∈ K →
        (∀ n ∈ Set.Icc 1 p, u n ∈ K) →
        (amplitudeDifference v γ u a (p+2) ∈ K ↔ u (p+1) ∈ K) := by
  obtain ⟨N, hN⟩ := h.amplitude_next_eventually
  refine ⟨N+3, fun p hp hNp K hv hg hu => hN p hp (by omega) K hv hg hu ?_⟩
  exact h.next_root_mem_of_odd (by omega) (hp.odd_of_ne_two (by omega)) K hu

/-- The subsequence of amplitudes at p+2 also escapes every fixed finitely
generated field at all sufficiently large primes. -/
theorem CutRecurrence.amplitude_next_eventually_not_mem (h : CutRecurrence v γ u a)
    {K : IntermediateField ℚ ℂ} (hK : K.FG) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → amplitudeDifference v γ u a (p+2) ∉ K := by
  classical
  obtain ⟨S, rfl⟩ := hK
  let T := insert v (insert γ S)
  obtain ⟨M, hM⟩ := h.amplitude_next_eventually_iff_root
  obtain ⟨N, hN⟩ := eventually_fresh_tower T u h.root
  refine ⟨M+N, fun p hp hNp hm => ?_⟩
  let E := IntermediateField.adjoin ℚ ((T : Set ℂ) ∪ u '' Set.Icc 1 p)
  have hincl : IntermediateField.adjoin ℚ (S : Set ℂ) ≤ E := by
    apply IntermediateField.adjoin.mono
    intro x hx
    exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
  have hv : v ∈ E := IntermediateField.subset_adjoin _ _ (Or.inl (Finset.mem_insert_self ..))
  have hg : γ ∈ E := IntermediateField.subset_adjoin _ _
    (Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
  have hu (n) (hn : n ∈ Set.Icc 1 p) : u n ∈ E :=
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨n, hn, rfl⟩)
  exact hN p hp (by omega) ((hM p hp (by omega) E hv hg hu).mp (hincl hm))

end AmericanPutConvexity.Hyper
