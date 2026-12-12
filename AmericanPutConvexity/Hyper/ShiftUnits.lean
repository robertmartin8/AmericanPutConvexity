import AmericanPutConvexity.Hyper.ShiftCore

/-!
# Changes of units for shifted observations

Positive rescaling of time and separate invertible affine changes of the
observations preserve the absence of polynomial relations on a tail.
-/

namespace AmericanPutConvexity.Hyper.Shift

open Filter MvPolynomial
open scoped Topology
noncomputable section

variable {ι : Type}

private def affineVars (c d : ι → ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval (fun i => C (c i) * X i + C (d i))

private theorem affineVars_ne_zero {c d : ι → ℂ} (hc : ∀ i, c i ≠ 0)
    {P : MvPolynomial ι ℂ} (hP : P ≠ 0) : affineVars c d P ≠ 0 := by
  let R : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
    aeval (fun i => C ((c i)⁻¹) * (X i - C (d i)))
  have hleft : R (affineVars c d P) = P := by
    unfold R affineVars
    rw [comp_aeval_apply]
    refine Eq.trans ?_ (aeval_X_left_apply P)
    congr 2
    funext i
    rw [map_add, map_mul, aeval_X, aeval_C, aeval_C]
    change C (c i) * (C ((c i)⁻¹) * (X i - C (d i))) + C (d i) = X i
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc i), map_one, one_mul, sub_add_cancel]
  intro he
  apply hP
  rw [← hleft, he, map_zero]

private theorem eval_affineVars {Y Z c d : ι → ℂ} (h : ∀ i, Z i = c i * Y i + d i)
    (P : MvPolynomial ι ℂ) : eval Y (affineVars c d P) = eval Z P := by
  rw [← aeval_eq_eval, ← aeval_eq_eval, affineVars, comp_aeval_apply]
  congr 2
  funext i
  rw [map_add, map_mul, aeval_X, aeval_C, aeval_C]
  exact (h i).symm

theorem Free.units {Y Z : ι → ℝ → ℂ} {a : ℝ} {c d : ι → ℂ} (hy : Free Y)
    (ha : 0 < a) (hc : ∀ i, c i ≠ 0)
    (he : ∀ᶠ t in atTop, ∀ i, Z i t = c i * Y i (a*t) + d i) : Free Z := by
  intro n P hP hp
  let R := fun j : ℕ => C ((a:ℂ)⁻¹ ^ j) * affineVars c d (P j)
  have hR : ∃ j ≤ n, R j ≠ 0 := by
    obtain ⟨j,hj,hn⟩ := hP
    exact ⟨j,hj,mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')))) (affineVars_ne_zero hc hn)⟩
  apply hy R hR
  have hu : Tendsto (fun t : ℝ => t/a) atTop atTop := tendsto_id.atTop_div_const ha
  filter_upwards [hu.eventually he, hu.eventually hp] with t ht hzero
  rw [mul_div_cancel₀ _ ha.ne'] at ht
  refine Eq.trans ?_ hzero
  unfold expr
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [R]
  rw [map_mul, eval_C, eval_affineVars ht, ← mul_assoc, ← mul_pow, Complex.ofReal_div,
    div_eq_mul_inv (t:ℂ)]

private theorem unit_deriv (a : ℝ) (f : ℝ → ℂ) (i : ℕ) (t : ℝ) :
    iteratedDeriv i (fun x => f (a*x)) t = (a:ℂ)^i * iteratedDeriv i f (a*t) := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ',
      show deriv (fun x => f (a*x)) = fun x => (a:ℂ) * deriv f (a*x) by
        funext x; rw [deriv_comp_mul_left, Complex.real_smul],
      iteratedDeriv_const_mul_field, ih, pow_succ]
    ring

theorem units_jet {f g : ℝ → ℂ} {a : ℝ} {c b : ℂ}
    (he : ∀ t, 0 < t → g t = c * f (a*t) + b) {m : ℕ}
    (s : Fin m → ℝ) (q : ℕ) {t : ℝ} (ht : ∀ i, 0 < t + s i) (i : Fin m × Fin q) :
    jets g s q i t = (c*(a:ℂ)^i.2.val) * jets f (fun j => a*s j) q i (a*t) +
      (if i.2.val = 0 then b else 0) := by
  let F := fun u => f (u + a*s i.1)
  have hloc : (fun x => g (x + s i.1)) =ᶠ[𝓝 t] (fun x => b + c * F (a*x)) := by
    have hn : ∀ᶠ x in 𝓝 t, 0 < x + s i.1 :=
      (continuousAt_id.add continuousAt_const).eventually (lt_mem_nhds (ht i.1))
    filter_upwards [hn] with x hx
    rw [he _ hx, mul_add, add_comm]
  unfold jets
  rw [hloc.iteratedDeriv_eq]
  by_cases hi : i.2.val = 0
  · simp [hi, F, add_comm]
  · rw [if_neg hi, add_zero, iteratedDeriv_const_add (Nat.pos_of_ne_zero hi),
      iteratedDeriv_const_mul_field, unit_deriv a F, mul_assoc]

end
end AmericanPutConvexity.Hyper.Shift
