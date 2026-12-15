import AmericanPutConvexity.Price.RealPlace
import AmericanPutConvexity.Hyper.Residue
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! # Extension of a real reduction to the imaginary square roots -/

namespace AmericanPutConvexity.Price.Reduction
open Hyper
noncomputable section

variable {v γ : ℂ} {u : ℕ → ℂ} {p : ℕ}

def Good {F : Type*} [Field F] (p : ℕ) (x y : F) : Prop :=
  x^p = x ∧ y^p = y ∧ denominator x y ≠ 0

def Split (P : PrimePlace v γ u p) : Prop :=
  Good p (P.f ⟨v,P.hv⟩) (P.f ⟨γ,P.hg⟩)

theorem imaginary {z : ℂ} {n : ℕ} (hn : 1 < n) (hz : z^2 = 1 - (n:ℂ)) :
    star z = -z := by
  have h : (star z)^2 = z^2 := by rw [← star_pow,hz,star_sub,star_one,star_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he|he
  · obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp he
    rw [hr] at hz
    have hh : r^2 = 1 - (n:ℝ) := by exact_mod_cast hz
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    exact False.elim ((sq_nonneg r).not_gt (hh.trans_lt (sub_neg.mpr hn')))
  · exact he

private theorem choose_sign (hp : p.Prime) (hu : ∀ n, u n ^ 2 = 1 - (n:ℂ))
    (hv : star v = v) (hg : star γ = γ) {S : Subring ℂ} {F : Type} [Field F] [CharP F p]
    (φ : S →+* F) (hs : v ∈ S) (ht : γ ∈ S) (hroot : ∀ n, u n ∈ S)
    (hi : ∀ j : ℕ, 0 < j → j < p → (j:ℂ)⁻¹ ∈ S)
    (h : Good p (φ ⟨v,hs⟩) (φ ⟨γ,ht⟩)) : ∃ P : PrimePlace v γ u p, Split P := by
  let x : S := ⟨u p,hroot p⟩
  have he : x^2 = 1 - (p:S) := Subtype.ext (hu p)
  have hx : (φ x)^2 = 1 := by
    rw [← map_pow,he,map_sub,map_one,map_natCast,CharP.cast_eq_zero F p,sub_zero]
  rcases sq_eq_one_iff.mp hx with h₁|h₁
  · exact ⟨{ S := S,F := F,f := φ,hv := hs,hg := ht,hu := hroot,hinv := hi,hroot := h₁ },h⟩
  let D := S.comap (starRingEnd ℂ)
  let ψ : D →+* S :=
    ((starRingEnd ℂ).domRestrict D).codRestrict S (fun z => z.property)
  have hs' : v ∈ D := show star v ∈ S from hv.symm ▸ hs
  have ht' : γ ∈ D := show star γ ∈ S from hg.symm ▸ ht
  have hu' (n : ℕ) : u n ∈ D := by
    change star (u n) ∈ S
    have hh : star (u n)^2 = u n^2 := by
      rw [← star_pow,hu,star_sub,star_one,star_natCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he|he
    · rw [he]; exact hroot _
    · rw [he]; exact S.neg_mem (hroot _)
  have hi' (j : ℕ) (hj : 0 < j) (hj' : j < p) : (j:ℂ)⁻¹ ∈ D := by
    change star ((j:ℂ)⁻¹) ∈ S
    rw [star_inv₀,star_natCast]
    exact hi j hj hj'
  have hj : ψ ⟨u p,hu' p⟩ = -x := Subtype.ext (imaginary hp.one_lt (hu p))
  have h₀ : (φ.comp ψ) ⟨u p,hu' p⟩ = 1 := by
    rw [RingHom.comp_apply,hj,map_neg,h₁,neg_neg]
  refine ⟨{S := D,F := F,f := φ.comp ψ,hv := hs',hg := ht',hu := hu',hinv := hi',hroot := h₀},?_⟩
  change Good p (φ (ψ ⟨v,hs'⟩)) (φ (ψ ⟨γ,ht'⟩))
  rwa [show ψ ⟨v,hs'⟩ = ⟨v,hs⟩ from Subtype.ext hv,
       show ψ ⟨γ,ht'⟩ = ⟨γ,ht⟩ from Subtype.ext hg]

private theorem extend_integral {S : Subring ℝ} (hp : p.Prime) (π : S →+* ZMod p)
    (a b : S) (hd : denominator (π a) (π b) ≠ 0)
    (hu : ∀ n, u n^2 = 1 - (n:ℂ)) :
    ∃ P : PrimePlace (a:ℝ) (b:ℝ) u p, Split P := by
  haveI : Fact p.Prime := ⟨hp⟩
  letI := (Complex.ofRealHom.comp S.subtype).toAlgebra
  let B := integralClosure S ℂ
  let i := algebraMap S B
  have hinj : Function.Injective i := fun _ _ h =>
    Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))
  haveI : (RingHom.ker π).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective π (ZMod.ringHom_surjective π)
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B)
    (RingHom.ker π) (show RingHom.ker i ≤ _ by
      intro x hx
      have hx' := hinj ((RingHom.mem_ker.mp hx).trans (map_zero i).symm)
      rw [hx'];exact Ideal.zero_mem _)
  let F := B ⧸ Q
  letI : Field F := Ideal.Quotient.field Q
  let f : B →+* F := Ideal.Quotient.mk Q
  have he (x : S) : f (i x) = 0 ↔ π x = 0 := by
    rw [← RingHom.mem_ker (f := π),← hq]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hz : (p:F) = 0 := by
    rw [← map_natCast f p,← map_natCast i p,he,map_natCast,CharP.cast_eq_zero (ZMod p) p]
  haveI : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  have hpow (x : S) : f (i x)^p = f (i x) := by
    rw [← sub_eq_zero,← map_pow,← map_sub,← map_pow,← map_sub,he,map_sub,map_pow,
      ZMod.pow_card,sub_self]
  have hne : denominator (f (i a)) (f (i b)) ≠ 0 := by
    rw [← map_denominator,← map_denominator,Ne,he,map_denominator]
    exact hd
  have hroots (n : ℕ) : u n ∈ B.toSubring := by
    apply (mem_integralClosure_iff S ℂ).mpr
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [hu n]
    simpa using isIntegral_algebraMap (R := S) (A := ℂ) (x := 1-(n:S))
  obtain ⟨T,ψ,hT,hψ,hfrac⟩ := fractions B.toSubring f
  have hs : ((a:ℝ):ℂ) ∈ T := hT (i a).property
  have ht : ((b:ℝ):ℂ) ∈ T := hT (i b).property
  refine choose_sign hp hu (by simp) (by simp) ψ hs ht (fun n => hT (hroots n)) ?_ ?_
  · intro j hj hj'
    have hj₀ : (j:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    apply hfrac _ (j:ℤ)
    · rw [Int.cast_natCast]
      exact fun h => Nat.not_dvd_of_pos_of_lt hj hj' ((CharP.cast_eq_zero_iff F p j).mp h)
    · rw [Int.cast_natCast,mul_inv_cancel₀ hj₀]
      exact B.one_mem
  · rw [hψ _ (i a).property,hψ _ (i b).property]
    exact ⟨hpow a,hpow b,hne⟩

theorem split_primes (hv : star v = v) (hg : star γ = γ) (hd : denominator v γ ≠ 0)
    (hu : ∀ n, u n^2 = 1 - (n:ℂ)) (N : ℕ) :
    ∃ p, Nat.Prime p ∧ p % 4 = 3 ∧ N < p ∧ ∃ P : PrimePlace v γ u p, Split P := by
  obtain ⟨x,rfl⟩ := Complex.conj_eq_iff_real.mp hv
  obtain ⟨y,rfl⟩ := Complex.conj_eq_iff_real.mp hg
  have h : denominator x y ≠ 0 := fun he => hd (by
    change denominator (Complex.ofRealHom x) (Complex.ofRealHom y) = 0
    rw [← map_denominator,he,map_zero])
  obtain ⟨p,hp,h₃,hN,S,π,a,b,ha,hb,he⟩ := real_pair h N
  subst x y
  exact ⟨p,hp,h₃,hN,extend_integral hp π a b he hu⟩

end
end AmericanPutConvexity.Price.Reduction
