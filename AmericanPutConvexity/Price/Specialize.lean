import AmericanPutConvexity.Price.RealRoot
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.PrimitiveElement

/-! # Simultaneous real algebraic specialization of two parameters

For transcendental x we work over ℤ[X] with X evaluated at x. Multiplying
the second parameter by a nonzero polynomial makes it integral. Specialize
the monic minimal polynomial near a simple real root. Divisibility over
ℤ[X] ensures that all relations, including ones not chosen in advance,
survive specialization.
-/

namespace AmericanPutConvexity.Price.Reduction
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem on_range {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : A →+* C) (h : ∀ a, f a = 0 → g a = 0) :
    ∃ φ : f.range →+* C, ∀ a : A, φ (f.rangeRestrict a) = g a := by
  have hk : RingHom.ker f.rangeRestrict ≤ RingHom.ker g := by
    intro a ha
    exact h a (congrArg Subtype.val (RingHom.mem_ker.mp ha))
  exact ⟨f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g,hk⟩,
    fun a => f.rangeRestrict.liftOfSurjective_comp_apply f.rangeRestrict_surjective
      ⟨g,hk⟩ a⟩

def atReal (x : ℝ) : ℤ[X] →+* ℝ := (aeval x).toRingHom

theorem atReal_cont (p : ℤ[X]) : Continuous (fun x => atReal x p) := p.continuous_aeval

theorem atReal_rat (a : ℚ) (p : ℤ[X]) : atReal a p = (algebraMap ℚ ℝ) (aeval a p) :=
  aeval_algebraMap_apply ℝ a p

theorem param_cont (P : ℤ[X][X]) (y : ℝ) :
    Continuous (fun x => P.eval₂ (atReal x) y) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [eval₂_add]; exact hp.add hq
  | monomial n a => simp_rw [eval₂_monomial]; exact (atReal_cont a).mul continuous_const

theorem alg_root {P : ℤ[X][X]} (hp : P.Monic) (a : ℚ) {t : ℝ}
    (ht : P.eval₂ (atReal a) t = 0) : IsAlgebraic ℚ t := by
  let e : ℤ[X] →+* ℚ := (aeval a).toRingHom
  refine ⟨P.map e,(hp.map _).ne_zero,?_⟩
  rw [aeval_def,eval₂_map,show (algebraMap ℚ ℝ).comp e = atReal a from
    RingHom.ext (fun p => (atReal_rat a p).symm)]
  exact ht

theorem specialize_root {x y : ℝ} [Algebra ℤ[X] ℝ] [Module.IsTorsionFree ℤ[X] ℝ]
    (he : algebraMap ℤ[X] ℝ = atReal x) {d : ℤ[X]} (hd : d ≠ 0)
    (hy : IsIntegral ℤ[X] (d • y)) {V : Set (ℝ × ℝ)} (hv : V ∈ 𝓝 (x,y)) :
    ∃ (a : ℚ) (b : ℝ), IsAlgebraic ℚ b ∧ ((a:ℝ),b) ∈ V ∧
      ∀ Q : ℤ[X][X], Q.eval₂ (atReal x) y = 0 → Q.eval₂ (atReal a) b = 0 := by
  let P := minpoly ℤ[X] (d • y)
  have hx : atReal x d ≠ 0 := by
    rw [← he]
    exact (map_ne_zero_iff (algebraMap ℤ[X] ℝ) (Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance)).mpr hd
  have hz : P.eval₂ (atReal x) (d • y) = 0 := by
    rw [← he,← aeval_def]
    exact minpoly.aeval _ _
  have hn := minpoly_simple hy
  rw [he] at hn
  let W := {p : ℝ × ℝ | atReal p.1 d ≠ 0 ∧ (p.1,p.2 / atReal p.1 d) ∈ V}
  have hw : W ∈ 𝓝 (x,d • y) := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => atReal p.1 d) (x,d • y) :=
      ((atReal_cont d).comp continuous_fst).continuousAt
    have hh : ContinuousAt (fun p : ℝ × ℝ => (p.1,p.2 / atReal p.1 d)) (x,d • y) :=
      continuousAt_fst.prodMk_nhds (continuousAt_snd.div hc hx)
    have hu : Tendsto (fun p : ℝ × ℝ => (p.1,p.2 / atReal p.1 d)) (𝓝 (x,d • y)) (𝓝 (x,y)) := by
      have he' : (d • y) / atReal x d = y := by
        rw [Algebra.smul_def,he,mul_div_cancel_left₀ _ hx]
      simpa only [he'] using hh.tendsto
    exact inter_mem (hc.eventually (eventually_ne_nhds hx)) (hu hv)
  have hh := simple_real_root (f := fun s t => P.eval₂ (atReal s) t)
    (fun s => P.continuous_eval₂ _) (param_cont P) hz hn hw
  obtain ⟨a,t,⟨ha,hv'⟩,ht⟩ := Rat.denseRange_cast.mem_nhds hh
  refine ⟨a,t / atReal a d,?_,hv',?_⟩
  · rw [div_eq_mul_inv,atReal_rat,← map_inv₀]
    exact (alg_root (minpoly.monic hy) a ht).mul (isAlgebraic_algebraMap _)
  intro Q hQ
  have hq : (aeval (d • y)) (Q.scaleRoots d) = 0 := by
    rw [aeval_def,Algebra.smul_def,scaleRoots_eval₂_mul,he,hQ,mul_zero]
  obtain ⟨R,hr⟩ : P ∣ Q.scaleRoots d := minpoly.isIntegrallyClosed_dvd hy hq
  apply (mul_eq_zero.mp (show (atReal a d)^Q.natDegree * Q.eval₂ (atReal a) (t/atReal a d) = 0
    by rw [← scaleRoots_eval₂_mul,mul_div_cancel₀ _ ha,hr,eval₂_mul,ht,zero_mul])).resolve_left
  exact pow_ne_zero _ ha


/-- Every prescribed neighborhood can be used to retain real inequalities. -/
def RealImage (x y : ℝ) (V : Set (ℝ × ℝ)) : Prop :=
  ∃ (S : Subring ℝ) (φ : S →+* ℝ) (a b : S),
    (a:ℝ) = x ∧ (b:ℝ) = y ∧ IsAlgebraic ℚ (φ a) ∧ IsAlgebraic ℚ (φ b) ∧ (φ a,φ b) ∈ V

private theorem transcendental_first {x y : ℝ} (hx : Transcendental ℤ x)
    {V : Set (ℝ × ℝ)} (hv : V ∈ 𝓝 (x,y)) : RealImage x y V := by
  letI : Algebra ℤ[X] ℝ := (atReal x).toAlgebra
  haveI : Module.IsTorsionFree ℤ[X] ℝ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (transcendental_iff_injective.mp hx)
  obtain ⟨a,b,hb,hab,he⟩ : ∃ (a : ℚ) (b : ℝ), IsAlgebraic ℚ b ∧ ((a:ℝ),b) ∈ V ∧
      ∀ Q : ℤ[X][X], Q.eval₂ (atReal x) y = 0 → Q.eval₂ (atReal a) b = 0 := by
    by_cases ha : IsAlgebraic ℤ[X] y
    · obtain ⟨d,hd,hy⟩ := ha.exists_integral_multiple
      exact specialize_root rfl hd hy hv
    · obtain ⟨U,hu,W,hw,hs⟩ := mem_nhds_prod_iff.mp hv
      obtain ⟨a,ha⟩ := Rat.denseRange_cast.mem_nhds hu
      obtain ⟨b,hb⟩ := Rat.denseRange_cast.mem_nhds hw
      refine ⟨a,b,isAlgebraic_algebraMap b,hs ⟨ha,hb⟩,?_⟩
      intro Q hQ
      have hzero : Q = 0 := by_contra fun hn => ‹¬ IsAlgebraic ℤ[X] y› ⟨Q,hn,hQ⟩
      rw [hzero,eval₂_zero]
  let f := eval₂RingHom (atReal x) y
  let g := eval₂RingHom (atReal a) b
  obtain ⟨φ,hφ⟩ := on_range f g he
  have hf (s t : ℝ) : eval₂RingHom (atReal s) t (C X) = s :=
    (eval₂_C _ _).trans (aeval_X _)
  have hg (s t : ℝ) : eval₂RingHom (atReal s) t X = t := eval₂_X _ _
  refine ⟨f.range,φ,f.rangeRestrict (C X),f.rangeRestrict X,hf x y,hg x y,?_⟩
  rw [hφ,hφ]
  unfold g
  rw [hf,hg]
  exact ⟨isAlgebraic_algebraMap a,hb,hab⟩

theorem real_image {x y : ℝ} {V : Set (ℝ × ℝ)} (hv : V ∈ 𝓝 (x,y)) :
    RealImage x y V := by
  by_cases hx : IsAlgebraic ℤ x
  · by_cases hy : IsAlgebraic ℤ y
    · have hi : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
      exact ⟨⊤, (⊤ : Subring ℝ).subtype, ⟨x,trivial⟩, ⟨y,trivial⟩, rfl, rfl,
        hx.extendScalars hi,hy.extendScalars hi,mem_of_mem_nhds hv⟩
    · have hc : ContinuousAt Prod.swap (y,x) := continuous_swap.continuousAt
      obtain ⟨S,φ,b,a,hb,ha,hb',ha',hV⟩ := transcendental_first (x := y) (y := x) hy
        (V := Prod.swap ⁻¹' V) (hc.preimage_mem_nhds hv)
      exact ⟨S,φ,a,b,ha,hb,ha',hb',hV⟩
  · exact transcendental_first hx hv

end
end AmericanPutConvexity.Price.Reduction
