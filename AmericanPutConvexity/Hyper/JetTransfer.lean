import AmericanPutConvexity.Hyper.Jets
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From leading jumps on monomials to a formal differential relation

Part III, Section 4 of the proof distinguishes two jobs. Obtaining a
normalized jump expansion for individual products of derivatives is
analytic. Once those expansions hold, extracting the term of largest
time degree from a polynomial ODE is a finite algebraic and limit
argument. This file verifies the latter, including invertibility of the
Euler-jet rescaling.
-/

namespace AmericanPutConvexity.Hyper

open Filter MvPolynomial
open scoped Topology
noncomputable section

variable {m d : ℕ}

/-- A single time degree of a polynomial in ordinary derivatives. -/
def jetTerm (l : ℕ) (f : ℝ → ℂ) (Q : MvPolynomial (Fin m) ℂ) : ℝ → ℂ :=
  fun t => (t : ℂ)^l * eval (fun i : Fin m => iteratedDeriv i.val f t) Q

/-- The polynomial equation with time coefficients up to degree d. -/
def odeValue (d : ℕ) (f : ℝ → ℂ) (Q : ℕ → MvPolynomial (Fin m) ℂ) : ℝ → ℂ :=
  ∑ l ∈ Finset.range (d+1), jetTerm l f (Q l)

theorem odeValue_apply (f : ℝ → ℂ) (Q : ℕ → MvPolynomial (Fin m) ℂ) (t : ℝ) :
    odeValue d f Q t = ∑ l ∈ Finset.range (d+1),
      (t : ℂ)^l * eval (fun i : Fin m => iteratedDeriv i.val f t) (Q l) := by
  rw [odeValue, Finset.sum_apply]
  rfl

/-- Scale jet i by r^i. In the rate transform, r is minus the first threshold. -/
def jetScale (r : ℂ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  aeval (fun i : Fin m => C (r ^ i.val) * X i)

theorem jetScale_unscale (r : ℂ) (hr : r ≠ 0) (Q : MvPolynomial (Fin m) ℂ) :
    jetScale r⁻¹ (jetScale r Q) = Q := by
  unfold jetScale
  rw [comp_aeval_apply]
  have h : (fun i : Fin m =>
      aeval (fun j : Fin m => C (r⁻¹ ^ j.val) * X j)
        (C (r ^ i.val) * X i : MvPolynomial (Fin m) ℂ)) = X := by
    funext i
    rw [map_mul, aeval_C, aeval_X]
    change C (r ^ i.val) * (C (r⁻¹ ^ i.val) * X i) = X i
    rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ hr, one_pow, map_one, one_mul]
  rw [h, aeval_X_left_apply]

theorem jetScale_nonconstant {r : ℂ} (hr : r ≠ 0) {Q : MvPolynomial (Fin m) ℂ}
    (hQ : Q.totalDegree ≠ 0) : (jetScale r Q).totalDegree ≠ 0 := by
  intro he
  have h := congrArg (jetScale (m := m) r⁻¹) (totalDegree_eq_zero_iff_eq_C.mp he)
  rw [jetScale_unscale r hr] at h
  have h' : ∃ c : ℂ, Q = C c := by
    refine ⟨(jetScale r Q).coeff 0, ?_⟩
    unfold jetScale at h
    rw [aeval_C] at h
    exact h
  obtain ⟨c, rfl⟩ := h'
  exact hQ (totalDegree_C c)

theorem aeval_scale (a : PowerSeries ℂ) (r : ℂ) (Q : MvPolynomial (Fin m) ℂ) :
    aeval (eulerJet a) (jetScale r Q) =
      aeval (fun i : Fin m => (r ^ i.val) • eulerJet a i) Q := by
  unfold jetScale
  rw [comp_aeval_apply]
  simp only [map_mul, aeval_C, aeval_X, Algebra.smul_def]

/-- One normalized cut at index n. The common functionals J k are the jump
at displacements z k, normalized for the highest time degree d. They
are required to vanish on functions supported away from late times.
The leading coefficient identity is specified only on unit monomials.
The power z^(d−l) accounts for the different orders of time differentiation
on the transform side. -/
structure JumpAt (m d : ℕ) (f : ℝ → ℂ) (a : PowerSeries ℂ) (r : ℂ) (n : ℕ) where
  J : ℕ → ((ℝ → ℂ) →ₗ[ℂ] ℂ)
  z : ℕ → ℂ
  z_ne : ∀ k, z k ≠ 0
  z_lim : Tendsto z atTop (𝓝 0)
  amp : ℕ → ℂ
  top_ne : amp d ≠ 0
  tail_zero : ∀ g : ℝ → ℂ, (∀ᶠ t in atTop, g t = 0) → ∀ k, J k g = 0
  monomial_lim : ∀ l ≤ d, ∀ u : Fin m →₀ ℕ,
    Tendsto (fun k => J k (jetTerm l f (monomial u 1)) / z k ^ (d-l)) atTop
      (𝓝 (amp l * PowerSeries.coeff n
        (aeval (fun i : Fin m => (r ^ i.val) • eulerJet a i) (monomial u (1 : ℂ)))))

/-- Analytic input for transferring equations of order below m and time
degree at most d. No formal equation or coefficient vanishing is assumed. -/
def LeadingJumpData (m d : ℕ) (f : ℝ → ℂ) (a : PowerSeries ℂ) (r : ℂ) : Prop :=
  ∀ᶠ n in atTop, Nonempty (JumpAt m d f a r n)

variable {f : ℝ → ℂ} {a : PowerSeries ℂ} {r : ℂ} {n : ℕ}

/-- Linearity upgrades the unit-monomial limits to polynomials with
arbitrary complex coefficients. -/
theorem JumpAt.polynomial_lim (j : JumpAt m d f a r n) (l : ℕ) (hl : l ≤ d)
    (Q : MvPolynomial (Fin m) ℂ) :
    Tendsto (fun k => j.J k (jetTerm l f Q) / j.z k ^ (d-l)) atTop
      (𝓝 (j.amp l * PowerSeries.coeff n (aeval (eulerJet a) (jetScale r Q)))) := by
  rw [aeval_scale]
  induction Q using MvPolynomial.induction_on' with
  | monomial u c =>
    have ht : jetTerm l f (monomial u c) = c • jetTerm l f (monomial u 1) := by
      funext t
      simp only [jetTerm, eval_monomial, Pi.smul_apply, smul_eq_mul, one_mul]
      exact mul_left_comm _ _ _
    have he : monomial u c = c • monomial u (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [ht, he, map_smul, PowerSeries.coeff_smul, smul_eq_mul, mul_left_comm]
    simpa only [map_smul, smul_eq_mul, mul_div_assoc] using (j.monomial_lim l hl u).const_mul c
  | add p q hp hq =>
    have ht : jetTerm l f (p + q) = jetTerm l f p + jetTerm l f q := by
      funext t
      simp only [jetTerm, map_add, Pi.add_apply, mul_add]
    simpa only [ht, map_add, add_div, mul_add] using hp.add hq

/-- At the common normalization all lower time degrees vanish. -/
theorem JumpAt.term_lim (j : JumpAt m d f a r n) (l : ℕ) (hl : l ≤ d)
    (Q : MvPolynomial (Fin m) ℂ) :
    Tendsto (fun k => j.J k (jetTerm l f Q)) atTop
      (𝓝 (if l = d then j.amp d * PowerSeries.coeff n (aeval (eulerJet a) (jetScale r Q))
          else 0)) := by
  by_cases he : l = d
  · subst l
    simpa using j.polynomial_lim d le_rfl Q
  · have he' : d - l ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hl he)
    have ht := (j.polynomial_lim l hl Q).mul (j.z_lim.pow (d-l))
    rw [if_neg he]
    simpa only [div_mul_cancel₀ _ (pow_ne_zero _ (j.z_ne _)), zero_pow he', mul_zero] using ht

/-- The time leading term is isolated by uniqueness of limits. -/
theorem JumpAt.coeff_zero (j : JumpAt m d f a r n)
    (Q : ℕ → MvPolynomial (Fin m) ℂ) (heq : ∀ᶠ t in atTop, odeValue d f Q t = 0) :
    PowerSeries.coeff n (aeval (eulerJet a) (jetScale r (Q d))) = 0 := by
  have tsum := tendsto_finsetSum (Finset.range (d+1))
    (fun l hl => j.term_lim l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) (Q l))
  have htop : d ∈ Finset.range (d+1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have ht : Tendsto (fun k => j.J k (odeValue d f Q)) atTop
      (𝓝 (j.amp d * PowerSeries.coeff n (aeval (eulerJet a) (jetScale r (Q d))))) := by
    rw [Finset.sum_eq_single_of_mem d htop (fun l _ hld => if_neg hld), if_pos rfl] at tsum
    simpa only [odeValue, map_sum] using tsum
  have hz : Tendsto (fun k => j.J k (odeValue d f Q)) atTop (𝓝 0) := by
    simp only [j.tail_zero _ heq]
    exact tendsto_const_nhds
  exact (mul_eq_zero.mp (tendsto_nhds_unique ht hz)).resolve_left j.top_ne

/-- The jump assumptions and an ordinary differential equation produce
a nonconstant relation in unscaled Euler jets with polynomial output. -/
theorem jet_transfer (h : LeadingJumpData m d f a r) (hr : r ≠ 0)
    (Q : ℕ → MvPolynomial (Fin m) ℂ) (hQ : (Q d).totalDegree ≠ 0)
    (heq : ∀ᶠ t in atTop, odeValue d f Q t = 0) :
    ∃ R : MvPolynomial (Fin m) ℂ, R.totalDegree ≠ 0 ∧
      ∀ᶠ n in atTop, PowerSeries.coeff n (aeval (eulerJet a) R) = 0 := by
  refine ⟨jetScale r (Q d), jetScale_nonconstant hr hQ, ?_⟩
  filter_upwards [h] with n hn
  exact hn.elim (fun j => j.coeff_zero Q heq)

end
end AmericanPutConvexity.Hyper

