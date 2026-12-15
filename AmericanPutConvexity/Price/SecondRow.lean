import AmericanPutConvexity.Price.Weights

/-! # Factorial clearing at degree p+1

A common computation treats the ordinary weight and its odd divided
difference. Only the quadratic and the final terms survive.
-/

namespace AmericanPutConvexity.Price.Reduction
open Hyper PowerSeries
noncomputable section
variable {v γ : ℂ} {u w : ℕ → ℂ} {a : PowerSeries ℂ} {p : ℕ}
  {P : PrimePlace v γ u p}


def divided (v γ : ℂ) (w : ℕ → ℂ) (a : PowerSeries ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 2 n, oddWeight γ v (w n) m / (m.factorial:ℂ) * coeff n (a^m)

theorem amp_divided (h : CutRecurrence v γ w a) {n : ℕ} (hn : 1 < n) :
    amplitudeDifference v γ w a n = -(2*v*w n) * divided v γ w a n := by
  have hn' : (1:ℂ) ≠ n := by exact_mod_cast hn.ne
  have hz : w n ≠ 0 := fun he => hn' (sub_eq_zero.mp (by rw [← h.root,he];norm_num))
  have hv := h.pos
  unfold amplitudeDifference divided
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold q oddWeight
  field_simp
  ring

namespace Frame
variable (H : Frame P w a)
include H
local notation "V" => P.f (Subtype.mk v P.hv)
local notation "G" => P.f (Subtype.mk γ P.hg)

theorem square_succ : P.Red (((p+1).factorial:ℂ)*coeff (p+1) (a^2)) (-2) := by
  have hp := H.large
  have ht := coeff_sq_sub_mem P.S H.cut.zero H.cut.one (by omega : 3 ≤ p) H.low
  have h := (P.red_large_factorial H.prime.pos).mul_mem_zero ht
  convert! h.add (P.red_two.mul (P.red_succ.mul H.red_cp)) using 1
  · rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ];ring
  · ring

private theorem second_row (W : ℕ → ℂ) (hm : ∀ m, W m ∈ P.S) {x y : P.F}
    (hx : P.Red (W 2) x) (hy : P.Red (W (p+1)) y) :
    P.Red (((p+1).factorial:ℂ) * ∑ m ∈ Finset.Icc 2 (p+1),
      W m / (m.factorial:ℂ) * coeff (p+1) (a^m)) (y-x) := by
  have hp := H.large
  let T (m : ℕ) := ((p+1).factorial:ℂ) * (W m / (m.factorial:ℂ) * coeff (p+1) (a^m))
  have h₂ : P.Red (T 2) (-x) := by
    have hi : (2:ℂ)⁻¹ ∈ P.S := by simpa using P.hinv 2 (by omega) (by omega)
    have hn : (2:P.F) ≠ 0 := by
      simpa using (show ((2:ℕ):P.F) ≠ 0 from fun he =>
        Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff P.F p 2).mp he))
    apply P.red_two.of_mul _ hn hi
    convert! hx.mul H.square_succ using 1
    · unfold T;norm_num [Nat.factorial];ring
    · ring
  have htop : P.Red (T (p+1)) y := by
    unfold T
    rw [coeff_diag H.cut.zero H.cut.one,mul_one,mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    exact hy
  let I := Finset.Icc 2 (p+1)
  have hh : P.Red (∑ m ∈ (I.erase 2).erase (p+1), T m) 0 := by
    apply P.red_sum_zero
    intro m hm'
    simp only [I,Finset.mem_erase,Finset.mem_Icc] at hm'
    by_cases he : m = p
    · subst m
      have eq : T p = p * (((p:ℂ)+1) * W p * coeff 2 a) := by
        unfold T
        rw [coeff_next H.cut.zero H.cut.one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        have hz : (p.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
      rw [eq]
      exact P.red_p.mul_mem_zero (P.S.mul_mem (P.S.mul_mem P.red_succ.mem (hm p))
        (H.low _ (by omega)))
    · apply (P.red_large_factorial H.prime.pos).mul_mem_zero
      rw [div_eq_mul_inv]
      exact P.S.mul_mem (P.S.mul_mem (hm _) (P.inv_fact_mem (by omega)))
        (coeff_pow_mem _ H.cut.zero (by omega) (by omega)
          (fun j hj => H.low j (by omega)))
  have hi : 2 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hj : p+1 ∈ I.erase 2 :=
    Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  rw [Finset.mul_sum,← Finset.add_sum_erase _ _ hi,← Finset.add_sum_erase _ _ hj]
  rw [show y-x = -x+(y+0) by ring]
  exact h₂.add (htop.add hh)

omit H in
theorem weight_two (v γ z : ℂ) : weight γ (-v+z) 2 = lin v γ - z := by
  unfold weight lin
  norm_num
  ring

theorem red_cnext : P.Red (((p+1).factorial:ℂ)*coeff (p+1) a) 0 := by
  have hp := H.large
  let z := v*w (p+1)
  have hz : P.Red z 0 := by simpa only [H.double_node,mul_zero] using P.red_v.mul (H.red (p+1))
  have h₂ : P.Red (weight γ (-v+z) 2) (lin V G) := by
    rw [weight_two]
    have h := ((P.red_v.sub (P.red_two.mul P.red_gamma)).add P.red_one).sub hz
    rwa [sub_zero] at h
  have hs := H.second_row (weight γ (-v+z)) (P.weight_mem
    (P.S.add_mem (P.S.neg_mem P.hv) hz.mem)) h₂ H.weight_succ
  rw [sub_self] at hs
  rw [eq_neg_of_add_eq_zero_left (H.cut.step (p+1) (by omega)),mul_neg]
  simpa only [neg_zero] using! hs.neg

theorem red_divided :
    P.Red (((p+1).factorial:ℂ)*divided v γ w a (p+1)) 1 := by
  have hp := H.large
  have hz : w (p+1) ≠ 0 := by
    intro h
    have hh := H.cut.root (p+1)
    rw [h,zero_pow (by decide : 2 ≠ 0),Nat.cast_succ] at hh
    exact H.prime.ne_zero (Nat.cast_eq_zero.mp (show (p:ℂ) = 0 by linear_combination hh))
  have h₂ : P.Red (oddWeight γ v (w (p+1)) 2) (-1) := by
    rw [oddWeight_two hz H.cut.pos]
    exact P.red_one.neg
  have ht : P.Red (oddWeight γ v (w (p+1)) (p+1)) 0 := by
    have he : oddWeight γ v (w (p+1)) (p+1) = oddWeight γ v (u (p+1)) (p+1) := by
      rcases H.root_sign (p+1) with h|h
      · rw [h]
      · rw [h]
        unfold oddWeight
        rw [neg_neg,mul_neg (2*v),div_neg,← neg_div,neg_sub]
    rw [he]
    exact ⟨_,rfl,oddWeight_top P H.prime (by omega) H.cut.pos
      (by rw [H.roots,Nat.cast_succ];ring)⟩
  simpa only [sub_neg_eq_add,zero_add] using! H.second_row (oddWeight γ v (w (p+1)))
    (oddWeight_mem P.S P.hg P.hv (H.mem _)) h₂ ht

end Frame
end
end AmericanPutConvexity.Price.Reduction
