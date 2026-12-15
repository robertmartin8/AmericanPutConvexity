import AmericanPutConvexity.Price.Residues

/-! # The high-degree weights in residue characteristic p -/

namespace AmericanPutConvexity.Price.Reduction
open Hyper PowerSeries
noncomputable section
variable {v γ : ℂ} {u w : ℕ → ℂ} {a : PowerSeries ℂ} {p : ℕ}
  {P : PrimePlace v γ u p}

namespace Frame
variable (H : Frame P w a)
include H
local notation "V" => P.f (Subtype.mk v P.hv)
local notation "G" => P.f (Subtype.mk γ P.hg)

omit H in
private theorem weight_form (g x s : ℂ) (n : ℕ) :
    weight g (-x+s) (n+1) = g*(x-g-s)^n - (g-1)*(x-g+1-s)^n := by
  rw [weight,Nat.add_sub_cancel,mul_sub,mul_left_comm _ g,mul_left_comm _ (g-1),
    ← mul_pow,← mul_pow]
  ring_nf

omit H in
private theorem weighted {z : ℂ} {s : P.F} (hz : P.Red z s) (n : ℕ) :
    P.Red (weight γ (-v+z) (n+1))
      (G*(V-G-s)^n - (G-1)*(V-G+1-s)^n) := by
  rw [weight_form]
  have hr := P.red_v.sub P.red_gamma
  exact (P.red_gamma.mul ((hr.sub hz).pow _)).sub
    ((P.red_gamma.sub P.red_one).mul (((hr.add P.red_one).sub hz).pow _))

theorem V_ne : V ≠ 0 := by
  intro h
  have hn := H.split.2.2
  simp [denominator,h] at hn

theorem weight_p : P.Red (weight γ (-v+v*w p) p) 1 := by
  haveI : Fact p.Prime := ⟨H.prime⟩
  have h := weighted (P.red_v.mul (H.red p)) (p-1)
  rw [Nat.sub_add_cancel H.prime.one_lt.le] at h
  have hv := H.split.1
  have hg := H.split.2.1
  have hl : ∀ x : P.F, x^p = x → x ≠ 0 → x^(p-1) = 1 := by
    intro x he hn
    exact mul_left_cancel₀ hn (by rw [← pow_succ',Nat.sub_add_cancel H.prime.one_lt.le,he,mul_one])
  convert! h using 1
  rcases H.sign with h'|h'
  · rw [h',mul_one,show V-G-V = -G by ring,show V-G+1-V = -(G-1) by ring]
    have hsign : (-1:P.F)^(p-1) = 1 := by
      have h3 := H.three
      rw [show p-1=2*(p/2) by omega,pow_mul,neg_one_sq,one_pow]
    rw [show -G = (-1)*G by ring,show -(G-1) = (-1)*(G-1) by ring,mul_pow,
      mul_pow,hsign,one_mul,one_mul,← pow_succ',← pow_succ',Nat.sub_add_cancel
      H.prime.one_lt.le,hg,sub_pow_char,hg,one_pow]
    ring
  · have hne := H.split.2.2
    unfold denominator at hne
    have h₁ : 2*V-G ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have h₂ : 2*V-G+1 ≠ 0 := right_ne_zero_of_mul hne
    have h₃ : (2*V-G)^p = 2*V-G := by
      rw [two_mul,sub_pow_char,add_pow_char,hv,hg]
    rw [h',show V-G-V*(-1) = 2*V-G by ring,show V-G+1-V*(-1) = 2*V-G+1 by ring,
      hl _ h₃ h₁,hl _ (by rw [add_pow_char,h₃,one_pow]) h₂]
    ring

theorem weight_succ : P.Red (weight γ (-v+v*w (p+1)) (p+1)) (lin V G) := by
  haveI : Fact p.Prime := ⟨H.prime⟩
  convert! weighted (P.red_v.mul (H.red (p+1))) p using 1
  rw [H.double_node,mul_zero,sub_zero,sub_zero,add_pow_char,sub_pow_char,H.split.1,
    H.split.2.1,one_pow]
  unfold lin
  ring

theorem diff_succ : P.Red
    (weight γ (-v+v*(-w (p+2))) (p+1) - weight γ (-v+v*w (p+2)) (p+1))
    (-2*(V*H.W (p+2))) := by
  haveI : Fact p.Prime := ⟨H.prime⟩
  convert! (weighted (P.red_v.mul (H.red (p+2)).neg) p).sub
    (weighted (P.red_v.mul (H.red (p+2))) p) using 1
  simp only [mul_neg,sub_neg_eq_add,add_pow_char,sub_pow_char,mul_pow,H.pow_next,H.split.1,
    H.split.2.1,one_pow]
  ring

theorem diff_next : P.Red
    (weight γ (-v+v*(-w (p+2))) (p+2) - weight γ (-v+v*w (p+2)) (p+2)) 0 := by
  haveI : Fact p.Prime := ⟨H.prime⟩
  convert! (weighted (P.red_v.mul (H.red (p+2)).neg) (p+1)).sub
    (weighted (P.red_v.mul (H.red (p+2))) (p+1)) using 1
  simp only [pow_succ,mul_neg,sub_neg_eq_add,add_pow_char,sub_pow_char,mul_pow,H.pow_next,
    H.split.1,H.split.2.1,one_pow]
  ring

theorem red_cp : P.Red ((p.factorial:ℂ)*coeff p a) (-1) := by
  have hp := H.large
  let T (m : ℕ) := (p.factorial:ℂ) * (q γ (-v+v*w p) m * coeff p (a^m))
  have ht : P.Red (T p) 1 := by
    unfold T q
    rw [coeff_diag H.cut.zero H.cut.one,mul_one,mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    exact H.weight_p
  let I := Finset.Icc 2 p
  have hs : P.Red (∑ m ∈ I.erase p, T m) 0 := by
    apply P.red_sum_zero
    intro m hm
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hm
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    apply (P.red_factorial H.prime.pos).mul_mem_zero
    rw [q,div_eq_mul_inv]
    exact P.S.mul_mem (P.S.mul_mem
      (P.weight_mem (P.S.add_mem (P.S.neg_mem P.hv) (P.S.mul_mem P.hv (H.mem _))) _)
      (P.inv_fact_mem (by omega))) (coeff_pow_mem _ H.cut.zero (by omega) hu
        (fun j hj => H.low j (by omega)))
  have he := congrArg (fun z : ℂ => (p.factorial:ℂ) * z) (H.cut.step p (by omega))
  rw [mul_add,mul_zero,Finset.mul_sum,← Finset.add_sum_erase _ _
    (show p ∈ I from Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)] at he
  rw [eq_neg_of_add_eq_zero_left he]
  simpa only [add_zero] using (ht.add hs).neg

end Frame
end
end AmericanPutConvexity.Price.Reduction
