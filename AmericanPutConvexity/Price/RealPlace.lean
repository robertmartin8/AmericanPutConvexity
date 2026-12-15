import AmericanPutConvexity.Price.IntegralGenerator

/-! # A simultaneous reduction to the prime field for arbitrary real parameters -/

namespace AmericanPutConvexity.Price.Reduction
open Polynomial Filter Set
open scoped Topology
noncomputable section

def denominator {A : Type*} [CommRing A] (x y : A) : A := x * (2*x-y) * (2*x-y+1)

theorem map_denominator {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (x y : A) :
    φ (denominator x y) = denominator (φ x) (φ y) := by
  simp [denominator,map_ofNat]

def PairPlace (K L : Type*) [Field K] [CommRing L] (x y : K) : Prop :=
  ∃ (S : Subring K) (φ : S →+* L) (a b : S), (a:K) = x ∧ (b:K) = y ∧
    denominator (φ a) (φ b) ≠ 0

private theorem at_generator {α : ℝ} (hα : IsIntegral ℤ α) {p : ℕ} {t : ZMod p}
    (ht : (minpoly ℤ α).eval₂ (algebraMap ℤ (ZMod p)) t = 0) :
    ∃ (S : Subring ℝ) (_ : S →+* ZMod p), ∀ P : ℤ[X], aeval α P ∈ S := by
  let f : ℤ[X] →+* ℝ := (aeval α).toRingHom
  let g := eval₂RingHom (algebraMap ℤ (ZMod p)) t
  have hk : ∀ P : ℤ[X], f P = 0 → g P = 0 := by
    intro P hP
    obtain ⟨Q,rfl⟩ := minpoly.isIntegrallyClosed_dvd hα hP
    exact (map_mul g _ _).trans ((congrArg (· * g Q) ht).trans (zero_mul _))
  obtain ⟨φ,_⟩ := on_range f g hk
  exact ⟨f.range,φ,fun P => ⟨P,rfl⟩⟩

private theorem bound_integer {p : ℕ} {m : ℤ} (hm : m ≠ 0) (hp : m.natAbs < p) :
    (m : ZMod p) ≠ 0 := fun hz =>
  Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hm) hp
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))

theorem algebraic_pair {x y : ℝ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (hd : denominator x y ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ N < p ∧ PairPlace ℝ (ZMod p) x y := by
  let K := IntermediateField.adjoin ℚ ({x,y} : Set ℝ)
  haveI : FiniteDimensional ℚ K := by
    haveI : Finite (↥({x,y} : Set ℝ)) := ((finite_singleton y).insert x).to_subtype
    apply IntermediateField.finiteDimensional_adjoin
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro _ (rfl|rfl)
    · exact hx.isIntegral
    · exact hy.isIntegral
  have hx' : x ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hy' : y ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hd' : (denominator x y)⁻¹ ∈ K := by
    unfold denominator
    exact K.inv_mem (K.mul_mem (K.mul_mem hx' (K.sub_mem
      (K.mul_mem (by norm_num) hx') hy')) (K.add_mem (K.sub_mem
        (K.mul_mem (by norm_num) hx') hy') K.one_mem))
  obtain ⟨α,hα,h⟩ := integral_generator K
  obtain ⟨m,hm,P,hP⟩ := h x hx'
  obtain ⟨n,hn,Q,hQ⟩ := h y hy'
  obtain ⟨l,hl,R,hR⟩ := h _ hd'
  obtain ⟨p,hp,h₃,hN,t,ht⟩ := large_split_prime (minpoly.monic hα) (x := α)
    (minpoly.aeval _ _) (minpoly_simple hα) (N+m.natAbs+n.natAbs+l.natAbs)
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨S,φ,hφ⟩ := at_generator hα ht
  obtain ⟨T,ψ,_,_,hψ⟩ := fractions S φ
  have hxT : x ∈ T := hψ x m (bound_integer hm (by omega)) (hP ▸ hφ P)
  have hyT : y ∈ T := hψ y n (bound_integer hn (by omega)) (hQ ▸ hφ Q)
  have hdT : (denominator x y)⁻¹ ∈ T :=
    hψ _ l (bound_integer hl (by omega)) (hR ▸ hφ R)
  let a : T := ⟨x,hxT⟩
  let b : T := ⟨y,hyT⟩
  let c : T := ⟨_,hdT⟩
  have he : denominator a b * c = 1 := by
    apply Subtype.ext
    rw [Subring.coe_mul,Subring.coe_one]
    change T.subtype (denominator a b) * (denominator x y)⁻¹ = 1
    rw [map_denominator]
    exact mul_inv_cancel₀ hd
  have hne := congrArg ψ he
  rw [map_mul,map_denominator,map_one] at hne
  exact ⟨p,hp,h₃,by omega,T,ψ,a,b,rfl,rfl,left_ne_zero_of_mul_eq_one hne⟩

theorem real_pair {x y : ℝ} (hd : denominator x y ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ N < p ∧ PairPlace ℝ (ZMod p) x y := by
  have hc : ContinuousAt (fun z : ℝ × ℝ => denominator z.1 z.2) (x,y) := by
    unfold denominator; fun_prop
  obtain ⟨S,φ,a,b,ha,hb,ha',hb',hne⟩ := real_image (x := x) (y := y)
    (V := {z | denominator z.1 z.2 ≠ 0}) (hc.eventually (eventually_ne_nhds hd))
  obtain ⟨p,hp,h₃,hN,T,ψ,c,d,hc',hd',hh⟩ := algebraic_pair ha' hb' hne N
  let R := T.comap φ
  let f := S.subtype.comp R.subtype
  let g := ψ.comp ((φ.comp R.subtype).codRestrict T (fun z => z.property))
  obtain ⟨π,hπ⟩ := on_range f g (by
    intro w hw
    have h : w = 0 := Subtype.ext (Subtype.ext hw)
    rw [h,map_zero])
  let u : R := ⟨a,show φ a ∈ T from hc' ▸ c.property⟩
  let v : R := ⟨b,show φ b ∈ T from hd' ▸ d.property⟩
  refine ⟨p,hp,h₃,hN,_,π,f.rangeRestrict u,f.rangeRestrict v,ha,hb,?_⟩
  rw [hπ,hπ]
  have h₁ : g u = ψ c := congrArg ψ (Subtype.ext hc'.symm)
  have h₂ : g v = ψ d := congrArg ψ (Subtype.ext hd'.symm)
  rwa [h₁,h₂]

end
end AmericanPutConvexity.Price.Reduction
