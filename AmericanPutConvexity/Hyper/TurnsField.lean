import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Transferring algebraic independence between equally sized families -/

namespace AmericanPutConvexity.Hyper.Turns
open MvPolynomial IntermediateField

/-- A finite generating family is algebraically independent if the field
it generates contains an equally large algebraically independent family. -/
theorem transfer {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → L} {y : κ → L}
    (hc : Fintype.card ι = Fintype.card κ) (hx : AlgebraicIndependent K x)
    (hm : ∀ i, x i ∈ IntermediateField.adjoin K (Set.range y)) :
    AlgebraicIndependent K y := by
  let E := IntermediateField.adjoin K (Set.range y)
  let x' : ι → E := fun i => ⟨x i, hm i⟩
  let y' : κ → E := fun i => ⟨y i, subset_adjoin K _ ⟨i, rfl⟩⟩
  have hx' : AlgebraicIndependent K x' := AlgebraicIndependent.of_comp E.val hx
  have hev : E.val.comp (aeval y') = aeval y := by
    ext i
    simp [y']
  let A := Algebra.adjoin K (Set.range y')
  have ha (p : MvPolynomial κ K) : IsAlgebraic A (aeval y' p) := by
    have hp : aeval y' p ∈ A := by
      unfold A
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p,rfl⟩
    exact isAlgebraic_algebraMap (⟨_,hp⟩ : A)
  haveI : Algebra.IsAlgebraic A E := by
    constructor
    intro z
    obtain ⟨p,q,hpq⟩ := (mem_adjoin_range_iff K y (z:L)).mp z.property
    have hz : z = aeval y' p / aeval y' q := by
      apply E.val.injective
      rw [← hev] at hpq
      exact hpq
    rw [hz, div_eq_mul_inv]
    exact (ha p).mul (ha q).inv
  let e := Fintype.equivOfCardEq hc.symm
  have hy := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K y'
    (hx'.comp e e.injective).lift_cardinalMk_le_trdeg
  exact hy.1.map' (f := E.val) E.val.injective

end AmericanPutConvexity.Hyper.Turns
