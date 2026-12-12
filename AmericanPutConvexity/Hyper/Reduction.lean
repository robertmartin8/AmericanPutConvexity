import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Reduction at large primes

A finite type domain of characteristic zero is flat over the integers.
Consequently its spectrum maps onto a nonempty open subscheme of Spec ℤ.
A basic open therein contains all sufficiently large prime ideals (p).
Adding arbitrary square roots of integers preserves noninvertibility
by integrality, including when the original parameters are transcendental.
-/

namespace AmericanPutConvexity.Hyper

open PrimeSpectrum

/-- All sufficiently large rational primes are nonunits in a finite type
    domain of characteristic zero. -/
theorem eventually_not_isUnit_finiteType (A : Type*) [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.FiniteType ℤ A] :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → ¬ IsUnit (p : A) := by
  let f := algebraMap ℤ A
  haveI : Algebra.FinitePresentation ℤ A := Algebra.FinitePresentation.of_finiteType.mp
    (inferInstance : Algebra.FiniteType ℤ A)
  have ho : IsOpen (Set.range (comap f)) :=
    isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range
  let z : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, hs⟩ :=
    isBasis_basic_opens.exists_subset_of_mem_open
      (show comap f z ∈ Set.range (comap f) from ⟨z, rfl⟩) ho
  have ha0 : a ≠ 0 := fun h ↦ (mem_basicOpen a _).mp ha (h ▸ Ideal.zero_mem _)
  refine ⟨a.natAbs + 1, ?_⟩
  intro p hp hn
  have hp' := Nat.prime_iff_prime_int.mp hp
  let P : PrimeSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'⟩
  have hP : P ∈ basicOpen a := by
    rw [mem_basicOpen]
    change a ∉ Ideal.span {(p : ℤ)}
    rw [Ideal.mem_span_singleton, Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha0) hn
  obtain ⟨Q, hQ⟩ := hs hP
  have hpQ : (p : ℤ) ∈ (comap f Q).asIdeal := by
    rw [hQ]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hpQA : (p : A) ∈ Q.asIdeal := by
    change f (p : ℤ) ∈ Q.asIdeal at hpQ
    simpa using hpQ
  exact fun h ↦ Q.isPrime.ne_top (Q.asIdeal.eq_top_of_isUnit_mem hpQA h)

/-- The case used by the hypertranscendence argument. -/
theorem eventually_not_isUnit (v γ : ℂ) (u : ℕ → ℂ) (hu : ∀ j, u j ^ 2 = 1 - (j : ℂ)) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
      ¬ IsUnit (p : Subring.closure ({v, γ} ∪ Set.range u)) := by
  let A := Algebra.adjoin ℤ ({v, γ} : Set ℂ)
  have hft : Algebra.FiniteType ℤ A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_singleton γ).insert v)
  obtain ⟨N, hN⟩ := @eventually_not_isUnit_finiteType A _ _ _ hft
  let B := integralClosure A ℂ
  have hAB : Subring.closure ({v, γ} ∪ Set.range u) ≤ B.toSubring := by
    apply Subring.closure_le.mpr
    intro x hx
    change x ∈ integralClosure A ℂ
    apply (mem_integralClosure_iff A ℂ).mpr
    rcases hx with hx | ⟨j, rfl⟩
    · let a : A := ⟨x, Algebra.subset_adjoin hx⟩
      exact isIntegral_algebraMap (R := A) (A := ℂ) (x := a)
    · apply IsIntegral.of_pow (show 0 < 2 from Nat.zero_lt_succ 1)
      rw [hu j]
      simpa using (isIntegral_algebraMap (R := A) (A := ℂ) (x := 1 - (j : A)))
  have hinj : Function.Injective (algebraMap A B) := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : B ↦ z.val) h)
  haveI : IsLocalHom (algebraMap A B) :=
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral A B)).isLocalHom hinj
  refine ⟨N, ?_⟩
  intro p hp hn hunit
  apply hN p hp hn
  apply IsUnit.of_map (algebraMap A B)
  rw [map_natCast]
  have h := hunit.map (Subring.inclusion hAB)
  rw [map_natCast] at h
  exact h

end AmericanPutConvexity.Hyper
