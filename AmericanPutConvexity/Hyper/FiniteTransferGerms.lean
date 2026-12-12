import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Complex.Basic

/-! # Realizing spectral germs as linear functionals on time tails

A spectral test may be defined only for a generating family of functions
and only locally in its parameter. It suffices to show that a finite linear
combination vanishing on a time tail has zero spectral germ. -/

namespace AmericanPutConvexity.Hyper.FiniteTransfer
open Filter
noncomputable section

variable {α ι : Type*}

def toGerm (l : Filter α) : (α → ℂ) →ₗ[ℂ] Germ l ℂ where
  toFun f := ↑f
  map_add' _ _ := Germ.coe_add _ _
  map_smul' c f := Germ.coe_smul c f

theorem toGerm_surjective (l : Filter α) : Function.Surjective (toGerm l) :=
  fun q => Germ.inductionOn q fun f => ⟨f,rfl⟩

theorem toGerm_zero {l : Filter α} {f : α → ℂ} :
    toGerm l f = 0 ↔ ∀ᶠ x in l, f x = 0 := by
  change (↑f : Germ l ℂ) = (↑(0 : α → ℂ) : Germ l ℂ) ↔ _
  exact Germ.coe_eq

/-- Algebraic extension when the only obstruction is an inconsistent relation. -/
private theorem through_range {X Y Z : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (A : X →ₗ[ℂ] Y) (B : X →ₗ[ℂ] Z) (h : ∀ x, A x = 0 → B x = 0) :
    ∃ S : Y →ₗ[ℂ] Z, ∀ x, S (A x) = B x := by
  obtain ⟨P,hP⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨S,hS⟩ := (B.comp P).exists_extend
  refine ⟨S,fun x => ?_⟩
  have hp : A (P (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (LinearMap.congr_fun hP (A.rangeRestrict x))
  have hs : S (A x) = B (P (A.rangeRestrict x)) := LinearMap.congr_fun hS (A.rangeRestrict x)
  rw [hs, ← sub_eq_zero, ← map_sub]
  exact h _ (by rw [map_sub,hp,sub_self])

/-- Lift a compatible family of germs to linear maps with a pointwise zero
law on every function which vanishes eventually. For local identities the
neighborhood may depend on the chosen generator. -/
theorem lift_germs (l : Filter α) (u : ι → ℝ → ℂ) (v : ι → α → ℂ)
    (h : ∀ c : ι →₀ ℂ,
      (∀ᶠ t in atTop, Finsupp.linearCombination ℂ u c t = 0) →
      ∀ᶠ z in l, Finsupp.linearCombination ℂ v c z = 0) :
    ∃ J : α → ((ℝ → ℂ) →ₗ[ℂ] ℂ),
      (∀ f : ℝ → ℂ, (∀ᶠ t in atTop, f t = 0) → ∀ z, J z f = 0) ∧
      ∀ i, (fun z => J z (u i)) =ᶠ[l] v i := by
  let A := (toGerm atTop).comp (Finsupp.linearCombination ℂ u)
  let B := (toGerm l).comp (Finsupp.linearCombination ℂ v)
  obtain ⟨S,hS⟩ := through_range A B
    (fun c hc => toGerm_zero.mpr (h c (toGerm_zero.mp hc)))
  obtain ⟨P,hP⟩ := (toGerm l).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (toGerm_surjective l))
  let L := P.comp (S.comp (toGerm atTop))
  refine ⟨fun z => (LinearMap.proj z).comp L, ?_, ?_⟩
  · intro f hf z
    have hz : toGerm atTop f = 0 := toGerm_zero.mpr hf
    change L f z = 0
    simp [L,hz]
  · intro i
    have hi := hS (Finsupp.single i 1)
    simp only [A,B,LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul] at hi
    have hr : toGerm l (L (u i)) = toGerm l (v i) := by
      change toGerm l (P (S (toGerm atTop (u i)))) = _
      rw [hi]
      exact LinearMap.congr_fun hP _
    exact Germ.coe_eq.mp hr

/-- With the top filter the lift agrees at every test point. This version
suits the split Fourier windows and exact integration-by-parts identities. -/
theorem lift_tests (u : ι → ℝ → ℂ) (v : ι → α → ℂ)
    (h : ∀ c : ι →₀ ℂ,
      (∀ᶠ t in atTop, Finsupp.linearCombination ℂ u c t = 0) →
      ∀ z, Finsupp.linearCombination ℂ v c z = 0) :
    ∃ J : α → ((ℝ → ℂ) →ₗ[ℂ] ℂ),
      (∀ f : ℝ → ℂ, (∀ᶠ t in atTop, f t = 0) → ∀ z, J z f = 0) ∧
      ∀ i z, J z (u i) = v i z := by
  obtain ⟨J,hJ,he⟩ := lift_germs ⊤ u v (fun c hc => eventually_top.mpr (h c hc))
  exact ⟨J,hJ,fun i => eventually_top.mp (he i)⟩

end
end AmericanPutConvexity.Hyper.FiniteTransfer
