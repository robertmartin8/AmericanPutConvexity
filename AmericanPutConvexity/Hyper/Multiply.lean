import AmericanPutConvexity.Hyper.ODE
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename

/-! # A reduction independent of jet decay

Multiply a putative equation by its dependent variable. This makes the
highest nonzero polynomial nonconstant, even if the original equation
only involved time. The fresh jet slot also covers an empty jet list.
-/

namespace AmericanPutConvexity.Hyper
open Filter MvPolynomial
open scoped Topology

variable {f : ℝ → ℂ} {m d : ℕ} {Q : ℕ → MvPolynomial (Fin m) ℂ}

theorem ode_multiply_tail (hne : ∃ j ≤ d, Q j ≠ 0)
    (hz : ∀ᶠ t in atTop, odeValue d f Q t = 0) :
    ∃ e : ℕ, ∃ P : ℕ → MvPolynomial (Fin (m+1)) ℂ,
      (P e).totalDegree ≠ 0 ∧ ∀ᶠ t in atTop, odeValue e f P t = 0 := by
  classical
  obtain ⟨j,hj,hQ⟩ := hne
  let e := Nat.findGreatest (fun i => Q i ≠ 0) d
  have htop : Q e ≠ 0 := Nat.findGreatest_spec (P := fun i => Q i ≠ 0) hj hQ
  have htrunc : odeValue e f Q = odeValue d f Q := by
    unfold odeValue
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.findGreatest_le d)))
    intro i hi hi'
    have hi₁ : e < i := by simp only [Finset.mem_range] at *; omega
    have hi₂ : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hz' := not_not.mp (Nat.findGreatest_is_greatest (P := fun i => Q i ≠ 0) hi₁ hi₂)
    funext t
    simp [jetTerm,hz']
  let P : ℕ → MvPolynomial (Fin (m+1)) ℂ :=
    fun i => X 0 * rename Fin.castSucc (Q i)
  refine ⟨e,P,?_,?_⟩
  · have hi : rename Fin.castSucc (Q e) ≠ 0 := by
      exact (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective m))).mpr htop
    unfold P
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) hi,totalDegree_X]
    omega
  filter_upwards [hz] with t ht
  have hval : odeValue e f P t = f t * odeValue e f Q t := by
    rw [odeValue_apply,odeValue_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [P,map_mul,eval_X,eval_rename,Function.comp_def,Fin.val_castSucc,Fin.val_zero,
      iteratedDeriv_zero]
    ring
  rw [hval,htrunc,ht,mul_zero]

theorem ode_multiply (hf : AnalyticOnNhd ℝ f (Set.Ioi 0))
    (hne : ∃ j ≤ d, Q j ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hz : ∀ t ∈ Set.Ioo a b, odeValue d f Q t = 0) :
    ∃ e : ℕ, ∃ P : ℕ → MvPolynomial (Fin (m+1)) ℂ,
      (P e).totalDegree ≠ 0 ∧ ∀ᶠ t in atTop, odeValue e f P t = 0 := by
  classical
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  have hloc : odeValue d f Q =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hax hxb] with t ht using hz t ht
  have he := (analytic_odeValue hf d Q).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_Ioi (ha.trans_lt hax) hloc
  exact ode_multiply_tail hne ((eventually_gt_atTop (0:ℝ)).mono fun t ht => he ht)

end AmericanPutConvexity.Hyper
