import AmericanPutConvexity.Hyper.ShiftPhysical

/-! # Algebraic differential independence and impossibility of polynomial recurrences -/

namespace AmericanPutConvexity.Hyper
open Filter Set MeasureTheory PowerSeries Packet
open scoped Topology ContDiff
noncomputable section

open Stopping Boundary Geometry MvPolynomial
variable {m l d : ℕ} {K r q σ : ℝ}

/-- A polynomial test of mixed stock and log observations, with any finite
number of derivatives at each distinct shift, has only finitely many zeros
on each compact set inside the common maturity domain. -/
theorem physical_shift_finite_zeros (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    {v : Fin m → ℝ → ℝ} (hv : Shift.Choice K r q σ v)
    {s : Fin m → ℝ} (hs : Function.Injective s)
    (P : ℕ → MvPolynomial (Fin m × Fin l) ℂ) (hp : ∃ j ≤ d, P j ≠ 0)
    {S : Set ℝ} (hS : IsCompact S) (hu : ∀ t ∈ S, ∀ i, 0 < t + s i) :
    {t ∈ S | Shift.expr (Shift.vector (fun i t => (v i t : ℂ)) s l) d P t = 0}.Finite := by
  have han : ∀ i, AnalyticOnNhd ℝ (fun t => (v i t : ℂ)) (Ioi 0) := by
    intro i
    rcases hv i with he|he
    · rw [he]; exact (physical_analytic hK hr hq hσ).1
    · rw [he]; exact (physical_analytic hK hr hq hσ).2
  exact Shift.finite_zeros_mixed han (hv.regular hK hr hq hσ hs l).1 P hp hS hu

/-- Sampling on a grid with divergent reciprocal sum preserves independence. -/
theorem physical_shift_grid (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    {v : Fin m → ℝ → ℝ} (hv : Shift.Choice K r q σ v)
    {s : Fin m → ℝ} (hs : Function.Injective s)
    (P : ℕ → MvPolynomial (Fin m × Fin l) ℂ) (hp : ∃ j ≤ d, P j ≠ 0)
    {t : ℕ → ℝ} (hg : Shift.Grid t) :
    ∃ᶠ n in atTop, Shift.expr (Shift.vector (fun i t => (v i t : ℂ)) s l) d P (t n) ≠ 0 :=
  (hv.regular hK hr hq hσ hs l).grid hg P hp

/-- Take any fixed number of consecutive observations in an arithmetic
progression of maturities. A nonzero polynomial in the index and those
observations fails to vanish at arbitrarily large indices. At each offset
one may use the exercise price or its log relative to the strike. -/
theorem physical_no_recurrence (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    {v : Fin m → ℝ → ℝ} (hv : Shift.Choice K r q σ v)
    {Δ : ℝ} (hΔ : 0 < Δ) (b : ℝ)
    (Q : ℕ → MvPolynomial (Fin m) ℂ) (hQ : ∃ j ≤ d, Q j ≠ 0) :
    ∃ᶠ n : ℕ in atTop, (∑ j ∈ Finset.range (d+1), (n:ℂ)^j *
      MvPolynomial.eval (fun i => (v i (b+Δ*((n:ℝ)+i.val)) : ℂ)) (Q j)) ≠ 0 := by
  let s := fun i : Fin m => b + Δ*i.val
  have hi : Function.Injective s := by
    intro i j he
    have hij : (i.val:ℝ) = j.val := mul_left_cancel₀ hΔ.ne' (add_left_cancel he)
    exact Fin.ext (by exact_mod_cast hij)
  let φ := fun i : Fin m => (i, (0:Fin 1))
  have hφ : Function.Injective φ := fun _ _ he => congrArg Prod.fst he
  let P := fun j : ℕ => MvPolynomial.C ((Δ:ℂ)⁻¹ ^ j) * MvPolynomial.rename φ (Q j)
  have hd := Complex.ofReal_ne_zero.mpr hΔ.ne'
  have hP : ∃ j ≤ d, P j ≠ 0 := by
    obtain ⟨j,hj,hne⟩ := hQ
    refine ⟨j,hj,mul_ne_zero (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hd))) ?_⟩
    intro he
    exact hne (MvPolynomial.rename_injective φ hφ (he.trans (map_zero _).symm))
  apply (physical_shift_grid hK hr hq hσ hv hi P hP (Shift.grid_linear (b:=0) hΔ)).mono
  intro n hn he
  apply hn
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro j _
  simp only [P, add_zero, Complex.ofReal_mul, Complex.ofReal_natCast, mul_pow,
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_rename, inv_pow]
  rw [← mul_assoc,mul_right_comm ((Δ:ℂ)^j),mul_inv_cancel₀ (pow_ne_zero j hd),one_mul]
  congr 3
  funext i
  simp only [Function.comp_apply, Shift.vector, Shift.jets, φ,Fin.val_zero,iteratedDeriv_zero,s]
  congr 2
  ring

end
end AmericanPutConvexity.Hyper
