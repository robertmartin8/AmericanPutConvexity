import AmericanPutConvexity.Price.Shifts

/-! # Equally spaced maturities do not satisfy a polynomial recurrence -/

namespace AmericanPutConvexity.Price
open Hyper Set Filter StatementCheck MvPolynomial
noncomputable section

variable {K r q σ S Δ : ℝ} {m d : ℕ}

theorem no_price_recurrence (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (hS : perpetualBoundary K r q σ < S) (hΔ : 0 < Δ) (b : ℝ)
    (Q : ℕ → MvPolynomial (Fin m) ℂ) (hQ : ∃ j ≤ d, Q j ≠ 0) :
    ∃ᶠ n : ℕ in atTop, (∑ j ∈ Finset.range (d+1), (n:ℂ)^j *
      eval (fun i => (value K r q σ S (b+Δ*((n:ℝ)+i.val)) : ℂ)) (Q j)) ≠ 0 := by
  let s := fun i : Fin m => b + Δ*i.val
  have hi : Function.Injective s := by
    intro i j he
    have hij : (i.val:ℝ) = j.val := mul_left_cancel₀ hΔ.ne' (add_left_cancel he)
    exact Fin.ext (by exact_mod_cast hij)
  let φ := fun i : Fin m => (i,(0:Fin 1))
  have hφ : Function.Injective φ := fun _ _ he => congrArg Prod.fst he
  let P := fun j : ℕ => C ((Δ:ℂ)⁻¹ ^ j) * rename φ (Q j)
  have hd := Complex.ofReal_ne_zero.mpr hΔ.ne'
  have hP : ∃ j ≤ d, P j ≠ 0 := by
    obtain ⟨j,hj,hne⟩ := hQ
    exact ⟨j,hj,mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hd)))
      ((map_ne_zero_iff _ (rename_injective φ hφ)).mpr hne)⟩
  apply (shift_grid hK hr hq hσ hS (H := 1) one_ne_zero hi P hP (Shift.grid_linear (b:=0) hΔ)).mono
  intro n hn he
  apply hn
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro j _
  simp only [P,add_zero,Complex.ofReal_mul,Complex.ofReal_natCast,mul_pow,map_mul,
    eval_C,eval_rename,inv_pow]
  rw [← mul_assoc,mul_right_comm ((Δ:ℂ)^j),mul_inv_cancel₀ (pow_ne_zero j hd),one_mul]
  congr 3
  funext i
  simp [Function.comp_apply,Shift.jets,φ,s,logSpotObservable,
    show Δ*n+(b+Δ*(i.val:ℝ)) = b+Δ*((n:ℝ)+i.val) by ring]

end
end AmericanPutConvexity.Price
