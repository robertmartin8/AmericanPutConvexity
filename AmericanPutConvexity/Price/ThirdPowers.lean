import AmericanPutConvexity.Price.SecondRow

/-! # The low powers in the coefficient of degree p+2 -/

namespace AmericanPutConvexity.Price.Reduction
open Hyper PowerSeries
noncomputable section
variable {v γ : ℂ} {u w : ℕ → ℂ} {a : PowerSeries ℂ} {p : ℕ}
  {P : PrimePlace v γ u p}


private theorem near_diagonal (h₀ : coeff 0 a = 0) (h₁ : coeff 1 a = 1) (n : ℕ) :
    coeff (n+2) (a^n) = n * (coeff 3 a + ((n:ℂ)-1) * (coeff 2 a)^2 / 2) := by
  let b : PowerSeries ℂ := mk fun j => coeff (j+1) a
  have hb (j : ℕ) : coeff j b = coeff (j+1) a := coeff_mk _ _
  have hc : constantCoeff b = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,hb,h₁]
  have he : a = b*X := by
    have h := eq_shift_mul_X_add_const a
    rw [← coeff_zero_eq_constantCoeff_apply,h₀,map_zero,add_zero] at h
    exact h
  have htwo (x y : PowerSeries ℂ) : coeff 2 (x*y) =
      constantCoeff x * coeff 2 y + coeff 1 x * coeff 1 y + coeff 2 x * constantCoeff y := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ]
    simp [add_assoc]
  have hall (i : ℕ) : coeff 2 (b^i) =
      i * (coeff 3 a + ((i:ℂ)-1)*(coeff 2 a)^2/2) := by
    induction i with
    | zero => simp [coeff_one]
    | succ n ih =>
      rw [pow_succ,htwo,ih,coeff_one_pow,map_pow,hc,one_pow,one_pow,hb,hb,Nat.cast_succ]
      ring
  conv_lhs => rw [he,mul_pow,Nat.add_comm,coeff_mul_X_pow]
  exact hall _

private theorem square_tail (S : Subring ℂ) (h₀ : coeff 0 a = 0) (h₁ : coeff 1 a = 1)
    (hp : 5 < p) (hl : ∀ j, j < p → coeff j a ∈ S) :
    coeff (p+2) (a^2) - 2 * coeff (p+1) a - 2 * coeff 2 a * coeff p a ∈ S := by
  obtain ⟨k,rfl⟩ : ∃ k, p = k+6 := ⟨p-6,by omega⟩
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ']
  simp only [h₀,h₁,mul_zero,zero_mul,mul_one,one_mul,zero_add,Nat.reduceAdd]
  have hm : ∑ ij ∈ Finset.antidiagonal (k+2),
      coeff (ij.1+3) a * coeff (ij.2+3) a ∈ S := by
    apply S.sum_mem
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    exact S.mul_mem (hl _ (by omega)) (hl _ (by omega))
  convert! hm using 1
  ring

private theorem cube_tail (S : Subring ℂ) (h₀ : coeff 0 a = 0) (h₁ : coeff 1 a = 1)
    (hp : 5 < p) (hl : ∀ j, j < p → coeff j a ∈ S) :
    coeff (p+2) (a^3) - coeff (p+1) (a^2) - coeff p a ∈ S := by
  have hz : coeff 0 (a^2) = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply,map_pow,← coeff_zero_eq_constantCoeff_apply,h₀]
    norm_num
  have ho : coeff 1 (a^2) = 0 := by
    rw [coeff_one_pow,← coeff_zero_eq_constantCoeff_apply,h₀]
    norm_num
  obtain ⟨k,rfl⟩ : ∃ k, p = k+6 := ⟨p-6,by omega⟩
  rw [pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ',
    Finset.Nat.sum_antidiagonal_succ]
  simp only [h₀,h₁,hz,ho,mul_zero,zero_mul,mul_one,one_mul,zero_add,Nat.reduceAdd,
    coeff_diag h₀ h₁]
  have hm : ∑ ij ∈ Finset.antidiagonal (k+3),
      coeff (ij.1+3) (a^2) * coeff (ij.2+2) a ∈ S := by
    apply S.sum_mem
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    exact S.mul_mem (coeff_pow_mem _ h₀ (by decide) (by omega)
      (fun j hj => hl j (by omega))) (hl _ (by omega))
  convert! hm using 1
  ring

namespace Frame
variable (H : Frame P w a)
include H
local notation "V" => P.f (Subtype.mk v P.hv)
local notation "G" => P.f (Subtype.mk γ P.hg)

theorem red_power : P.Red (coeff (p+2) (a^p)) 0 := by
  have hp := H.large
  rw [near_diagonal H.cut.zero H.cut.one]
  apply P.red_p.mul_mem_zero
  rw [div_eq_mul_inv]
  exact P.S.add_mem (H.low _ (by omega)) (P.S.mul_mem
    (P.S.mul_mem (P.S.sub_mem (natCast_mem _ _) P.S.one_mem)
      (P.S.pow_mem (H.low _ (by omega)) _)) (by simpa using P.hinv 2 (by decide) (by omega)))

theorem red_factorial_next : P.Red ((p+2).factorial:ℂ) 0 := by
  rw [Nat.factorial_succ (p+1),Nat.cast_mul]
  exact (P.red_large_factorial H.prime.pos).right (natCast_mem _ _)

omit H in
theorem red_plus_two (P : PrimePlace v γ u p) : P.Red ((↑(p+2:ℕ)):ℂ) 2 := by
  rw [Nat.cast_add,Nat.cast_ofNat]
  simpa only [zero_add] using P.red_p.add P.red_two

theorem red_c2 : P.Red (2*coeff 2 a) (V*H.W 2 - lin V G) := by
  have h₂ : 2*coeff 2 a = v*w 2 - lin v γ := by
    have he := H.cut.step 2 le_rfl
    rw [Finset.Icc_self,Finset.sum_singleton,coeff_diag H.cut.zero H.cut.one,q,weight_two] at he
    norm_num [Nat.factorial] at he
    linear_combination 2 * he
  have hl := (P.red_v.sub (P.red_two.mul P.red_gamma)).add P.red_one
  rw [h₂]; exact (P.red_v.mul (H.red 2)).sub hl

theorem red_square : P.Red (((p+2).factorial:ℂ)*coeff (p+2) (a^2))
    (-2*(V*H.W 2 - lin V G)) := by
  have hp := H.large
  have ht := H.red_factorial_next.mul_mem_zero (square_tail P.S H.cut.zero H.cut.one hp H.low)
  have h := H.red_c2
  convert! ht.add ((red_plus_two P).mul ((P.red_two.mul H.red_cnext).add
    (P.red_succ.mul (h.mul H.red_cp)))) using 1
  · rw [Nat.factorial_succ (p+1),Nat.factorial_succ p,Nat.cast_mul,Nat.cast_mul,Nat.cast_succ p]
    ring
  · ring

theorem red_cube : P.Red (((p+2).factorial:ℂ)*coeff (p+2) (a^3)) (-6) := by
  have hp := H.large
  have ht := H.red_factorial_next.mul_mem_zero (cube_tail P.S H.cut.zero H.cut.one hp H.low)
  convert! ht.add ((red_plus_two P).mul (H.square_succ.add (P.red_succ.mul H.red_cp))) using 1
  · rw [Nat.factorial_succ (p+1),Nat.factorial_succ p,Nat.cast_mul,Nat.cast_mul,Nat.cast_succ p]
    ring
  · ring

end Frame
end
end AmericanPutConvexity.Price.Reduction
