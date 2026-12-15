import AmericanPutConvexity.Price.WallJets
import AmericanPutConvexity.Hyper.Brownian
import AmericanPutConvexity.Hyper.TurnsField
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Lindelof

/-! # A single countable exceptional set for the spot problem

The exceptional times are fixed before any pricing formula, parameter
field or differential equation is chosen. The field in a proposed formula
can even depend on the selected time.
-/

namespace AmericanPutConvexity.Price
open MvPolynomial Set Filter Hyper Stopping
open scoped Topology
noncomputable section

variable {b : ℝ → ℝ} {k h : ℝ}

theorem countable_zeros {f : ℝ → ℂ} {U : Set ℝ} (hc : IsPreconnected U)
    (ha : AnalyticOnNhd ℝ f U) (hn : ¬ EqOn f 0 U) :
    {t ∈ U | f t = 0}.Countable := by
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected hc with he|he
  · exact (hn he).elim
  have hs : {x | f x = 0}ᶜ ∈ codiscreteWithin U := he
  rw [setOf_and, inter_comm]
  exact IsLindelof.of_coe.countable_of_isDiscrete (isDiscrete_of_codiscreteWithin hs)

/-- All finite lists of successive derivatives, including order zero,
are algebraically independent at this time over the rationals. -/
def FreeAt (b : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ n : ℕ, AlgebraicIndependent ℚ
    (fun i : Fin n => Complex.ofReal (iteratedDeriv i.val b t))

private theorem zeros_jet
    (ha : AnalyticOnNhd ℝ b (Ioi 0))
    (hh : LocallyHypertranscendental (fun t => (b t : ℂ)))
    {n : ℕ} (P : MvPolynomial (Fin n) ℚ) (hp : P ≠ 0) :
    {t ∈ Ioi (0:ℝ) | aeval
      (fun i : Fin n => Complex.ofReal (iteratedDeriv i.val b t)) P = 0}.Countable := by
  let Q := MvPolynomial.map (algebraMap ℚ ℂ) P
  have hq : Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective
    (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective)).mpr hp
  simp_rw [aeval_def, eval₂_eq_eval_map]
  apply countable_zeros isPreconnected_Ioi
  · intro t ht
    apply analytic_eval (v := fun t (i : Fin n) =>
      Complex.ofReal (iteratedDeriv i.val b t))
    exact fun i => (Complex.ofRealCLM.analyticAt _).comp (analytic_jet (ha t ht) _)
  · intro hz
    apply hh (d := 0) (fun _ => Q) ⟨0,le_rfl,hq⟩ (le_refl 0) zero_lt_one
    intro t ht
    simp only [odeValue_apply, zero_add, Finset.sum_range_one, pow_zero, one_mul,
      cast_jet (ha t ht.1)]
    exact hz ht.1

theorem countable_exceptional (ha : AnalyticOnNhd ℝ b (Ioi 0))
    (hh : LocallyHypertranscendental (fun t => (b t : ℂ))) :
    {t ∈ Ioi (0:ℝ) | ¬ FreeAt b t}.Countable := by
  let Z (n : ℕ) (P : {P : MvPolynomial (Fin n) ℚ // P ≠ 0}) :=
    {t ∈ Ioi (0:ℝ) | aeval
      (fun i : Fin n => Complex.ofReal (iteratedDeriv i.val b t)) P.val = 0}
  haveI (n : ℕ) : Countable (MvPolynomial (Fin n) ℚ) := by
    change Countable (AddMonoidAlgebra ℚ (Fin n →₀ ℕ))
    exact AddMonoidAlgebra.coeff_injective.countable
  have hc : (⋃ n, ⋃ P, Z n P).Countable :=
    countable_iUnion fun n => countable_iUnion fun P => zeros_jet ha hh P.val P.property
  apply hc.mono
  rintro t ⟨ht, hf⟩
  by_contra hn
  apply hf
  intro n
  refine algebraicIndependent_iff.mpr fun P hp => ?_
  by_contra hP
  exact hn (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨P,hP⟩,ht,hp⟩⟩)

theorem FreeAt.escape {t : ℝ} (hf : FreeAt b t) {E : IntermediateField ℚ ℂ}
    (he : E.FG) (h : ∀ j, Complex.ofReal (iteratedDeriv j b t) ∈ E) : False := by
  classical
  obtain ⟨S, rfl⟩ := he
  let y : Option (Option S) → ℂ := fun i => i.elim 0 (fun j => j.elim 0 (fun z => z.val))
  have hi : AlgebraicIndependent ℚ y := by
    apply Turns.transfer (x := fun i : Fin (S.card+2) =>
      Complex.ofReal (iteratedDeriv i.val b t)) (by simp) (hf _)
    intro i
    have hsub : IntermediateField.adjoin ℚ (S : Set ℂ) ≤
        IntermediateField.adjoin ℚ (range y) := by
      apply IntermediateField.adjoin.mono
      exact fun z hz => ⟨some (some ⟨z,hz⟩),rfl⟩
    exact hsub (h i.val)
  have hn := hi.injective (a₁ := none) (a₂ := some none) rfl
  contradiction

theorem boundary_analytic (hk : 0 < k) (hh : 0 ≤ h) :
    AnalyticOnNhd ℝ (canonicalLogBoundary k h) (Ioi 0) :=
  fun t ht => (Complex.reCLM.analyticAt _).comp ((canonical_analytic hk hh).1 t ht)

theorem boundary_exceptional (hk : 0 < k) (hh : 0 ≤ h) :
    {t ∈ Ioi (0:ℝ) | ¬ FreeAt (canonicalLogBoundary k h) t}.Countable :=
  countable_exceptional (boundary_analytic hk hh) (canonical_hypertranscendence hk hh).1

end
end AmericanPutConvexity.Price
