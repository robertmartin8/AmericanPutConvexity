import AmericanPutConvexity.Hyper.JetTransfer
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Translation from the gap to the logarithmic boundary

Only the order-zero jet changes when a constant is added. The corresponding
substitution on jet polynomials has an inverse, so a nontrivial equation
for the translated function gives a nontrivial equation for the original.
-/

namespace AmericanPutConvexity.Hyper

open MvPolynomial

variable {m d : ℕ} {f : ℝ → ℂ} {Q : ℕ → MvPolynomial (Fin m) ℂ}
variable {a b : ℝ} {c : ℂ}

/-- Substitute X₀+c at the zeroth jet, fixing the positive-order jets. -/
noncomputable def jetTranslate (c : ℂ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  aeval fun i : Fin m => if i.val = 0 then X i + C c else X i

theorem jetTranslate_inverse (c : ℂ) (P : MvPolynomial (Fin m) ℂ) :
    jetTranslate (-c) (jetTranslate c P) = P := by
  unfold jetTranslate
  rw [comp_aeval_apply]
  refine Eq.trans ?_ (aeval_X_left_apply P)
  congr 2
  funext i
  by_cases h : i.val = 0
  · simp only [h, ↓reduceIte, map_add, aeval_X, aeval_C]
    change X i + C (-c) + C c = (X i : MvPolynomial (Fin m) ℂ)
    rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
  · simp only [h, ↓reduceIte, aeval_X]

theorem jetTranslate_ne_zero (c : ℂ) {P : MvPolynomial (Fin m) ℂ} (h : P ≠ 0) :
    jetTranslate c P ≠ 0 := by
  intro he
  apply h
  rw [← jetTranslate_inverse c P, he, map_zero]

theorem eval_jetTranslate (c : ℂ) (f : ℝ → ℂ) (P : MvPolynomial (Fin m) ℂ) (t : ℝ) :
    eval (fun i : Fin m => iteratedDeriv i.val f t) (jetTranslate c P) =
      eval (fun i : Fin m => iteratedDeriv i.val (fun x => f x + c) t) P := by
  rw [← aeval_eq_eval, ← aeval_eq_eval, jetTranslate, comp_aeval_apply]
  congr 2
  funext i
  by_cases h : i.val = 0
  · simp only [h, ↓reduceIte, map_add, aeval_X, aeval_C, iteratedDeriv_zero]
    rfl
  · simp only [h, ↓reduceIte, aeval_X]
    rw [show (fun x => f x + c) = (fun x => c + f x) from funext fun x => add_comm _ _,
      iteratedDeriv_const_add (Nat.pos_of_ne_zero h)]

theorem odeValue_translate (d : ℕ) (c : ℂ) (f : ℝ → ℂ)
    (Q : ℕ → MvPolynomial (Fin m) ℂ) (t : ℝ) :
    odeValue d f (fun l => jetTranslate c (Q l)) t =
      odeValue d (fun x => f x + c) Q t := by
  simp only [odeValue_apply, eval_jetTranslate]

theorem translate_ode (hne : ∃ j ≤ d, Q j ≠ 0)
    (hz : ∀ t ∈ Set.Ioo a b, odeValue d (fun t => f t + c) Q t = 0) :
    ∃ R : ℕ → MvPolynomial (Fin m) ℂ, (∃ j ≤ d, R j ≠ 0) ∧
      ∀ t ∈ Set.Ioo a b, odeValue d f R t = 0 := by
  obtain ⟨j, hj, hne⟩ := hne
  refine ⟨fun l => jetTranslate c (Q l), ⟨j, hj, jetTranslate_ne_zero c hne⟩, ?_⟩
  intro t ht
  rw [odeValue_translate, hz t ht]

/-- A constant cannot create a polynomial differential equation on an interval. -/
theorem no_ode_add_const (c : ℂ)
    (h : ∀ R : ℕ → MvPolynomial (Fin m) ℂ, (∃ j ≤ d, R j ≠ 0) →
      ¬ ∀ t ∈ Set.Ioo a b, odeValue d f R t = 0)
    (Q : ℕ → MvPolynomial (Fin m) ℂ) (hne : ∃ j ≤ d, Q j ≠ 0) :
    ¬ ∀ t ∈ Set.Ioo a b, odeValue d (fun t => f t + c) Q t = 0 := by
  intro hz
  obtain ⟨R, hR, hzero⟩ := translate_ode hne hz
  exact h R hR hzero

end AmericanPutConvexity.Hyper
