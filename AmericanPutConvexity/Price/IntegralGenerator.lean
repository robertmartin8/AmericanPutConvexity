import AmericanPutConvexity.Price.Specialize
import AmericanPutConvexity.Price.ThreeModFour

/-! # Integral generators and reduction of real algebraic parameters -/

namespace AmericanPutConvexity.Price.Reduction
open Polynomial IntermediateField
open scoped nonZeroDivisors
noncomputable section

/-- Every element in a finite real number field is an integer polynomial
in one real integral element divided by a nonzero integer. -/
theorem integral_generator (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] :
    ∃ α : ℝ, IsIntegral ℤ α ∧ ∀ x ∈ K, ∃ m : ℤ, m ≠ 0 ∧
      ∃ P : ℤ[X], aeval α P = (m:ℝ) * x := by
  obtain ⟨z,hz⟩ := Field.exists_primitive_element ℚ K
  haveI : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ ℤ⁰
  obtain ⟨d,hd,hb⟩ := ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z).restrictScalars ℤ
    ).exists_integral_multiple
  let b := d • z
  have hK : ℚ⟮b⟯ = ⊤ := by
    apply top_unique
    rw [← hz]
    apply adjoin_simple_le_iff.mpr
    have h := (ℚ⟮b⟯).div_mem (mem_adjoin_simple_self ℚ b) ((ℚ⟮b⟯).intCast_mem d)
    have hd' : (d:K) ≠ 0 := Int.cast_ne_zero.mpr hd
    have he : b / (d:K) = z := by rw [show b = (d:K)*z from zsmul_eq_mul z d,
      mul_div_cancel_left₀ _ hd']
    rwa [he] at h
  have hq : (aeval (R := ℚ) b).range = ⊤ := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval,
      ← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic b),hK]
    rfl
  refine ⟨K.val b,hb.map K.val,?_⟩
  intro x hx
  obtain ⟨Q,hQ⟩ : (⟨x,hx⟩ : K) ∈ (aeval (R := ℚ) b).range := by rw [hq]; trivial
  obtain ⟨d',hd₀,hd'⟩ := IsLocalization.integerNormalization_spec ℤ⁰ Q
  change aeval b Q = (⟨x,hx⟩ : K) at hQ
  refine ⟨d',mem_nonZeroDivisors_iff_ne_zero.mp hd₀,IsLocalization.integerNormalization ℤ⁰ Q,?_⟩
  rw [← aeval_map_algebraMap ℚ,hd',map_zsmul,aeval_algHom_apply,hQ,zsmul_eq_mul]
  rfl

/-- Clear integer denominators that are nonzero in the target field.
Using the graph of the map keeps all choices of denominators interchangeable. -/
private def fractionGraph {R F : Type*} [Field R] [Field F]
    (S : Subring R) (φ : S →+* F) : Subring (R × F) where
  carrier := {z | ∃ n : ℤ, (n:F) ≠ 0 ∧ ∃ a : S,
    (a:R) = (n:R)*z.1 ∧ φ a = (n:F)*z.2}
  zero_mem' := ⟨1,by simp,0,by simp,by simp⟩
  one_mem' := ⟨1,by simp,1,by simp,by simp⟩
  neg_mem' := by
    rintro z ⟨n,h,a,he,hf⟩
    exact ⟨n,h,-a,by simp [he],by simp [hf]⟩
  add_mem' := by
    rintro z w ⟨m,hm,a,he,hf⟩ ⟨n,hn,b,hg,hh⟩
    refine ⟨m*n,by rw [Int.cast_mul]; exact mul_ne_zero hm hn,n*a + m*b,?_,?_⟩
    · simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_intCast,he,hg,Int.cast_mul,Prod.fst_add]
      ring
    · simp only [map_add,map_mul,map_intCast,hf,hh,Int.cast_mul,Prod.snd_add]
      ring
  mul_mem' := by
    rintro z w ⟨m,hm,a,he,hf⟩ ⟨n,hn,b,hg,hh⟩
    refine ⟨m*n,by rw [Int.cast_mul]; exact mul_ne_zero hm hn,a*b,?_,?_⟩
    · simp only [Subring.coe_mul,he,hg,Int.cast_mul,Prod.fst_mul]
      ring
    · simp only [map_mul,hf,hh,Int.cast_mul,Prod.snd_mul]
      ring

theorem fractions {R F : Type*} [Field R] [Field F]
    (S : Subring R) (φ : S →+* F) :
    ∃ (T : Subring R) (ψ : T →+* F), S ≤ T ∧
      (∀ x : T, ∀ h : (x:R) ∈ S, ψ x = φ ⟨_,h⟩) ∧
      ∀ (x : R) (n : ℤ), (n:F) ≠ 0 → (n:R)*x ∈ S → x ∈ T := by
  let G := fractionGraph S φ
  let f := (RingHom.fst R F).comp G.subtype
  let g := (RingHom.snd R F).comp G.subtype
  have hker (z : G) (hz : f z = 0) : g z = 0 := by
    obtain ⟨n,hn,a,ha,hb⟩ := z.property
    change (a:R) = (n:R) * f z at ha
    have he : a = 0 := Subtype.ext (ha.trans (by rw [hz,mul_zero];rfl))
    rw [he,map_zero] at hb
    exact (mul_eq_zero.mp hb.symm).resolve_left hn
  obtain ⟨ψ,hψ⟩ := on_range f g hker
  have hinc (a : S) : ((a:R),φ a) ∈ G := ⟨1,by simp,a,by simp,by simp⟩
  refine ⟨f.range,ψ,fun x hx => ⟨⟨_,hinc ⟨x,hx⟩⟩,rfl⟩,?_,?_⟩
  · intro x hx
    exact hψ ⟨_,hinc ⟨_,hx⟩⟩
  · intro x n hn h
    let a : S := ⟨_,h⟩
    have hg : (x,φ a / n) ∈ G :=
      ⟨n,hn,a,rfl,(mul_div_cancel₀ _ hn).symm⟩
    exact ⟨⟨_,hg⟩,rfl⟩

end
end AmericanPutConvexity.Price.Reduction
