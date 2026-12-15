import AmericanPutConvexity.Price.RealRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-! # Large primes congruent to 3 modulo 4 with a prescribed real-field root

We use an elementary sign argument. At a negative value of a monic
homogeneous polynomial chosen to be 1 modulo small primes, negation
produces a prime divisor congruent to 3 modulo 4. The denominator is
chosen coprime to the numerator.
-/

namespace AmericanPutConvexity.Price.Reduction
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem prime_three {n : ℕ} (hn : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases h : p % 4 = 3
    · exact ⟨p,hp,h,hd⟩
    obtain ⟨m,rfl⟩ := hd
    have hx : p*m/p < p*m := Nat.div_lt_self (by omega) hp.one_lt
    rw [Nat.mul_div_cancel_left _ hp.pos] at hx
    have hm : m % 4 = 3 := by
      rw [Nat.mul_mod] at hn
      have hp' := Nat.mod_lt p (by decide : 0 < 4)
      interval_cases p % 4 <;> omega
    obtain ⟨q,hq,hq',hqm⟩ := ih m hx hm
    exact ⟨q,hq,hq',dvd_mul_of_dvd_right hqm _⟩

private def form (P : ℤ[X]) (s w : ℤ) := (P.scaleRoots (w^2)).eval (1+s*w)

private theorem form_mod {P : ℤ[X]} (hp : P.Monic) (s w : ℤ)
    {A : Type*} [CommRing A] [Nontrivial A] (φ : ℤ →+* A) (hw : φ w = 0) :
    φ (form P s w) = 1 := by
  rw [form,← eval₂_at_apply,← eval_map,map_scaleRoots _ _ _ (by rw [hp.leadingCoeff,map_one]; exact one_ne_zero),
    map_pow,hw,sq,zero_mul,scaleRoots_zero,(hp.map φ).leadingCoeff,one_smul,
    map_add,map_one,map_mul,hw,mul_zero,add_zero,eval_pow,eval_X,one_pow]

private theorem form_root {P : ℤ[X]} (hp : P.Monic) (s w : ℤ)
    {F : Type*} [Field F] (φ : ℤ →+* F) (hf : φ (form P s w) = 0) :
    φ w ≠ 0 ∧ P.eval₂ φ (φ (1+s*w) / φ (w^2)) = 0 := by
  have hw : φ w ≠ 0 := fun h => zero_ne_one (hf.symm.trans (form_mod hp s w φ h))
  have hn : φ (w^2) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hw
  refine ⟨hw,?_⟩
  apply (mul_eq_zero.mp (show φ (w^2)^P.natDegree *
    P.eval₂ φ (φ (1+s*w) / φ (w^2)) = 0 by
      rw [← scaleRoots_eval₂_mul,mul_div_cancel₀ _ hn,eval₂_at_apply]
      exact hf)).resolve_left (pow_ne_zero _ hn)

private theorem form_neg {P : ℤ[X]} {q : ℚ} (hq : P.eval₂ (algebraMap ℤ ℝ) q < 0)
    {M : ℕ} (hM : 0 < M) : ∃ s w : ℤ, (M:ℤ) ∣ w ∧ form P s w < 0 := by
  let r (n : ℕ) : ℝ := q.den * ((M:ℝ)*n)
  have hd := q.den_pos
  have ht : Tendsto r atTop atTop := Tendsto.const_mul_atTop (by positivity)
    (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun n => (q:ℝ) + (r n ^ 2)⁻¹) atTop (𝓝 (q:ℝ)) := by
    simpa only [Pi.inv_apply,add_zero] using
      (tendsto_const_nhds (x := (q:ℝ))).add
        ((show Tendsto (fun n => r n ^ 2) atTop atTop by
          simp only [sq]; exact ht.atTop_mul_atTop₀ ht).inv_tendsto_atTop)
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and
    (((P.continuous_eval₂ (algebraMap ℤ ℝ)).continuousAt.tendsto.comp hu).eventually
      (gt_mem_nhds hq))).exists
  let s := q.num * ((M:ℤ)*n)
  let w := (q.den:ℤ) * ((M:ℤ)*n)
  refine ⟨s,w,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,?_⟩
  have hw : (algebraMap ℤ ℝ) (w^2) = r n ^ 2 := by simp [w,r]
  have hr : 0 < r n := by unfold r; positivity
  have he : (algebraMap ℤ ℝ) (1+s*w) = (algebraMap ℤ ℝ) (w^2) *
      ((q:ℝ) + (r n ^ 2)⁻¹) := by
    rw [hw,mul_add,mul_inv_cancel₀ (by positivity)]
    simp [s,w,r,Rat.cast_def]
    field_simp
    ring
  have hh : (algebraMap ℤ ℝ) (form P s w) < 0 := by
    rw [form,← eval₂_at_apply,he,scaleRoots_eval₂_mul,hw]
    exact mul_neg_of_pos_of_neg (by positivity) h
  change (form P s w : ℝ) < 0 at hh
  exact_mod_cast hh

theorem large_split_prime {P : ℤ[X]} (hp : P.Monic) {x : ℝ}
    (hx : P.eval₂ (algebraMap ℤ ℝ) x = 0)
    (hs : deriv (fun y => P.eval₂ (algebraMap ℤ ℝ) y) x ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ N < p ∧ ∃ t : ZMod p, P.eval₂ (algebraMap ℤ (ZMod p)) t = 0 := by
  obtain ⟨l,r,_,_,_,h⟩ := bracket (sub_lt_self x zero_lt_one) (lt_add_one x) hx hs
  obtain ⟨y,hy⟩ : ∃ y, P.eval₂ (algebraMap ℤ ℝ) y < 0 :=
    h.elim (fun h => ⟨l,h.1⟩) (fun h => ⟨r,h.1⟩)
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.mem_nhds
    ((P.continuous_eval₂ _).continuousAt.preimage_mem_nhds (Iio_mem_nhds hy))
  obtain ⟨s,w,hd,hf⟩ := form_neg (P := P) (q := q) hq (Nat.factorial_pos (N+4))
  let m := (form P s w).natAbs
  have he : (m:ℤ) = -form P s w := Int.ofNat_natAbs_of_nonpos hf.le
  have hw {a : ℕ} (ha : 0 < a) (h : a ≤ N+4) : (algebraMap ℤ (ZMod a)) w = 0 := by
    obtain ⟨k,hk⟩ := (show (a:ℤ) ∣ w from dvd_trans
      (by exact_mod_cast Nat.dvd_factorial ha h) hd)
    rw [hk,map_mul,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _),zero_mul]
  have hcast (a : ℕ) : (m : ZMod a) = -(algebraMap ℤ (ZMod a)) (form P s w) := by
    rw [← map_neg,← he,map_natCast]
  have hm : m % 4 = 3 := by
    haveI : Fact (1 < (4:ℕ)) := ⟨by decide⟩
    have ht : (m : ZMod 4) = 3 := by
      rw [hcast,form_mod hp _ _ _ (hw (by norm_num) (by omega))]
      decide
    rw [← ZMod.val_natCast,ht]
    rfl
  obtain ⟨p,hp',h₃,hd'⟩ := prime_three hm
  haveI : Fact p.Prime := ⟨hp'⟩
  have hzero : (algebraMap ℤ (ZMod p)) (form P s w) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd'
    rwa [hcast,neg_eq_zero] at hz
  obtain ⟨hn,hr⟩ := form_root hp s w (algebraMap ℤ (ZMod p)) hzero
  exact ⟨p,hp',h₃,lt_of_not_ge (fun h => hn (hw hp'.pos (by omega))),_,hr⟩

end
end AmericanPutConvexity.Price.Reduction
