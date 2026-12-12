import AmericanPutConvexity.Hyper.ShiftCore

/-! # Algebraic independence of the formal shifted time derivatives -/

namespace AmericanPutConvexity.Hyper.Shift
open MvPolynomial

private theorem independent_smul {ι : Type} {x : ι → PowerSeries ℂ}
    (hx : AlgebraicIndependent ℂ x) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent ℂ (fun i => c i • x i) := by
  let S : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ := aeval (fun i => c i • X i)
  let T : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ := aeval (fun i => (c i)⁻¹ • X i)
  have hi : T.comp S = AlgHom.id ℂ _ := by
    ext i
    simp [S, T, smul_smul, hc]
  have hinj : Function.Injective S := by
    apply Function.LeftInverse.injective (g := T)
    intro p
    exact DFunLike.congr_fun hi p
  have he : (aeval (R := ℂ) x).comp S = aeval (fun i => c i • x i) := by
    ext i
    simp [S]
  rw [AlgebraicIndependent, ← he, AlgHom.coe_comp]
  exact Function.Injective.comp hx hinj

/-- Distinct time shifts induce distinct positive dilations. The factors converting
Euler derivatives to time derivatives are all nonzero. -/
theorem independent {a : PowerSeries ℂ} (he : EscapesFiniteFields a) {ρ : ℝ}
    (hr : 0 < ρ) {m : ℕ} {s : Fin m → ℝ} (hs : Function.Injective s) (q : ℕ) :
    AlgebraicIndependent ℂ (fun i : Fin m × Fin q => ((-(ρ:ℂ)) ^ i.2.val) •
      eulerJet (PowerSeries.rescale (scale ρ (s i.1) : ℂ) a) i.2) := by
  let b := scale ρ ∘ s
  have hb : ∀ i, 0 < b i := fun _ => Real.exp_pos _
  have hi : Function.Injective b := by
    intro i j hij
    exact hs (neg_injective (mul_right_cancel₀ hr.ne' (Real.exp_injective hij)))
  let ι : Fin m × Fin q → Fin (m*q + 1) := Fin.succ ∘ finProdFinEquiv
  have hj : Function.Injective ι :=
    (Fin.succ_injective _).comp finProdFinEquiv.injective
  have h := (dilation_independent he b hb hi q).comp ι hj
  have h' : AlgebraicIndependent ℂ (dilatedEulerJets a b q) := by
    have heq : dilationJets a b q ∘ ι = dilatedEulerJets a b q := by
      funext i
      simp [ι, dilationJets]
    rwa [heq] at h
  exact independent_smul h' (fun i => (-(ρ:ℂ)) ^ i.2.val)
    (fun _ => pow_ne_zero _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')))

theorem mixed_independent {a : PowerSeries ℂ} (he : EscapesFiniteFields a) {ρ : ℝ}
    (hr : 0 < ρ) {m : ℕ} {s : Fin m → ℝ} (hs : Function.Injective s) (q : ℕ)
    (g : Fin m → PowerSeries ℂ)
    (hg : ∀ (i : Fin m) (K : IntermediateField ℚ ℂ) (n : ℕ),
      (∀ j < n, PowerSeries.coeff j a ∈ K) →
        PowerSeries.coeff n (g i) - PowerSeries.coeff n a ∈ K) :
    AlgebraicIndependent ℂ (fun i : Fin m × Fin q => ((-(ρ:ℂ)) ^ i.2.val) •
      eulerJet (PowerSeries.rescale (scale ρ (s i.1) : ℂ) (g i.1)) i.2) := by
  let b := scale ρ ∘ s
  have hb : ∀ i, 0 < b i := fun _ => Real.exp_pos _
  have hi : Function.Injective b := by
    intro i j hij
    exact hs (neg_injective (mul_right_cancel₀ hr.ne' (Real.exp_injective hij)))
  exact independent_smul (triangular_dilations he b hb hi q g hg)
    (fun i => (-(ρ:ℂ)) ^ i.2.val)
    (fun _ => pow_ne_zero _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')))

end AmericanPutConvexity.Hyper.Shift
