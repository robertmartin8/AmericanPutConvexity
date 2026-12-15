import AmericanPutConvexity.Price.ThirdPowers

/-! # The signed amplitude at degree p+2

After multiplication by (p+2)!, its image is -4 times the product of
the roots at 2 and p+2, each scaled by v. Conjugating before reduction
negates both roots and hence leaves this nonzero product unchanged.
-/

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
private def summand (v γ z : ℂ) (a : PowerSeries ℂ) (p m : ℕ) : ℂ :=
  ((p+2).factorial:ℂ) *
    ((q γ (-v+v*(-z)) m - q γ (-v+v*z) m) * coeff (p+2) (a^m))

private theorem term_two :
    P.Red (summand v γ (w (p+2)) a p 2) ((V*H.W (p+2)) * (-2*(V*H.W 2-lin V G))) := by
  convert! (P.red_v.mul (H.red (p+2))).mul H.red_square using 1
  unfold summand q
  rw [weight_two,weight_two]
  norm_num [Nat.factorial]
  ring

private theorem term_three :
    P.Red (summand v γ (w (p+2)) a p 3) (-4*(V*H.W (p+2))*lin V G) := by
  have hp := H.large
  have hn : (3:P.F) ≠ 0 := by
    simpa using (show ((3:ℕ):P.F) ≠ 0 from fun he =>
      Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff P.F p 3).mp he))
  have hi : (3:ℂ)⁻¹ ∈ P.S := by simpa using P.hinv 3 (by omega) (by omega)
  have hl := (P.red_v.sub (P.red_two.mul P.red_gamma)).add P.red_one
  apply P.red_three.of_mul _ hn hi
  convert! ((P.red_two.mul (P.red_v.mul (H.red (p+2)))).mul hl).mul H.red_cube using 1
  · unfold summand q weight
    norm_num [Nat.factorial]
    ring
  · unfold lin
    ring

private theorem term_penultimate : P.Red (summand v γ (w (p+2)) a p (p+1))
    (-2*(V*H.W (p+2)) * (V*H.W 2-lin V G)) := by
  have hp := H.large
  have hn : (2:P.F) ≠ 0 := by
    simpa using (show ((2:ℕ):P.F) ≠ 0 from fun he =>
      Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff P.F p 2).mp he))
  have hi : (2:ℂ)⁻¹ ∈ P.S := by simpa using P.hinv 2 (by omega) (by omega)
  apply P.red_two.of_mul _ hn hi
  convert! (red_plus_two P).mul (P.red_succ.mul (H.diff_succ.mul H.red_c2)) using 1
  · unfold summand q
    rw [coeff_next H.cut.zero H.cut.one,Nat.factorial_succ (p+1),Nat.cast_mul,Nat.cast_succ p]
    have hz : ((p+1).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  · ring

private theorem term_last : P.Red (summand v γ (w (p+2)) a p (p+2)) 0 := by
  unfold summand q
  rw [coeff_diag H.cut.zero H.cut.one,mul_one,← sub_div,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  exact H.diff_next

private theorem term_middle {m : ℕ} (hm : 4 ≤ m) (hm' : m ≤ p) :
    P.Red (summand v γ (w (p+2)) a p m) 0 := by
  have hz := P.S.mul_mem P.hv (H.mem (p+2))
  have hz' := P.S.mul_mem P.hv (P.S.neg_mem (H.mem (p+2)))
  have hd := P.S.sub_mem (P.weight_mem (P.S.add_mem (P.S.neg_mem P.hv) hz') m)
    (P.weight_mem (P.S.add_mem (P.S.neg_mem P.hv) hz) m)
  unfold summand q
  rw [← sub_div]
  rcases hm'.eq_or_lt with he|h
  · subst m
    rw [← mul_assoc,Nat.factorial_succ (p+1),Nat.factorial_succ p,Nat.cast_mul,Nat.cast_mul,
      mul_assoc _ _ (_ / (p.factorial:ℂ)),mul_assoc _ _ (_ / (p.factorial:ℂ)),mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    exact H.red_power.right (P.S.mul_mem (natCast_mem _ _) (P.S.mul_mem (natCast_mem _ _) hd))
  · apply H.red_factorial_next.mul_mem_zero
    rw [div_eq_mul_inv]
    exact P.S.mul_mem (P.S.mul_mem hd (P.inv_fact_mem h))
      (coeff_pow_mem _ H.cut.zero (by omega) (by omega) (fun j hj => H.low j (by omega)))

theorem red_amplitude :
    P.Red (((p+2).factorial:ℂ)*amplitudeDifference v γ w a (p+2))
      (-4*(V*H.W (p+2))*(V*H.W 2)) := by
  have hp := H.large
  let D := Finset.Icc 2 (p+2)
  let I := (((D.erase 2).erase 3).erase (p+1)).erase (p+2)
  have hm : P.Red (∑ m ∈ I, summand v γ (w (p+2)) a p m) 0 := by
    apply P.red_sum_zero
    intro m h
    simp only [I,D,Finset.mem_erase,Finset.mem_Icc] at h
    exact H.term_middle (by omega) (by omega)
  have h₂ : 2 ∈ D := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have h₃ : 3 ∈ D.erase 2 := by simp only [D,Finset.mem_erase,Finset.mem_Icc];omega
  have h₁ : p+1 ∈ (D.erase 2).erase 3 := by simp only [D,Finset.mem_erase,Finset.mem_Icc];omega
  have h₀ : p+2 ∈ ((D.erase 2).erase 3).erase (p+1) := by
    simp only [D,Finset.mem_erase,Finset.mem_Icc];omega
  rw [amplitudeDifference,Finset.mul_sum,← Finset.add_sum_erase _ _ h₂,← Finset.add_sum_erase _ _ h₃,
    ← Finset.add_sum_erase _ _ h₁,← Finset.add_sum_erase _ _ h₀]
  convert! H.term_two.add (H.term_three.add (H.term_penultimate.add (H.term_last.add hm))) using 1
  ring

end Frame
end
end AmericanPutConvexity.Price.Reduction
