import AmericanPutConvexity.Hyper.JetTransfer
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# From a local polynomial ODE to a nonconstant leading jet polynomial

Real analyticity propagates a local identity to all positive times. At
infinity, division by the largest time power isolates the value of the
top polynomial at the zero jet. Consequently this polynomial cannot be
a nonzero constant if the solution and its derivatives decay.
-/

namespace AmericanPutConvexity.Hyper

open Filter MvPolynomial
open scoped Topology

variable {m d : ℕ} {f : ℝ → ℂ} {Q : ℕ → MvPolynomial (Fin m) ℂ}

private theorem analytic_jet_eval {x : ℝ} (hf : AnalyticAt ℝ f x)
    (P : MvPolynomial (Fin m) ℂ) :
    AnalyticAt ℝ (fun t => eval (fun i : Fin m => iteratedDeriv i.val f t) P) x := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    have hi : AnalyticAt ℝ (iteratedDeriv i.val f) x := by
      rw [iteratedDeriv_eq_iterate]
      exact hf.iterated_deriv i.val
    exact hp.mul hi

/-- Jet polynomial identities extend analytically on the maturity axis. -/
theorem analytic_odeValue (hf : AnalyticOnNhd ℝ f (Set.Ioi 0)) (d : ℕ)
    (Q : ℕ → MvPolynomial (Fin m) ℂ) :
    AnalyticOnNhd ℝ (odeValue d f Q) (Set.Ioi 0) := by
  intro t ht
  unfold odeValue
  apply Finset.analyticAt_sum
  intro i _
  exact ((Complex.ofRealCLM.analyticAt t).pow i).mul (analytic_jet_eval (hf t ht) (Q i))

private theorem jet_eval_lim (hdecay : ∀ j : ℕ, Tendsto (iteratedDeriv j f) atTop (𝓝 0))
    (P : MvPolynomial (Fin m) ℂ) :
    Tendsto (fun t => eval (fun i : Fin m => iteratedDeriv i.val f t) P)
      atTop (𝓝 (eval (fun _ : Fin m => (0 : ℂ)) P)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact tendsto_const_nhds
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hdecay i.val)

/-- Normalize by the highest power of time, then let the solution's jet decay. -/
theorem odeValue_normalized_lim (hdecay : ∀ j : ℕ, Tendsto (iteratedDeriv j f) atTop (𝓝 0))
    (d : ℕ) (Q : ℕ → MvPolynomial (Fin m) ℂ) :
    Tendsto (fun t => odeValue d f Q t / (t : ℂ)^d)
      atTop (𝓝 (eval (fun _ : Fin m => (0 : ℂ)) (Q d))) := by
  have hlow :
      Tendsto (fun t : ℝ => ∑ l ∈ Finset.range d,
        ((t : ℂ)^l / (t : ℂ)^d) * eval (fun i : Fin m => iteratedDeriv i.val f t) (Q l))
        atTop (𝓝 0) := by
    have hterm : ∀ l ∈ Finset.range d,
        Tendsto (fun t : ℝ => ((t : ℂ)^l / (t : ℂ)^d) *
          eval (fun i : Fin m => iteratedDeriv i.val f t) (Q l)) atTop (𝓝 (0 : ℂ)) := by
      intro l hl
      have ht : Tendsto (fun t : ℝ => t^l / t^d) atTop (𝓝 0) :=
        tendsto_pow_div_pow_atTop_zero (Finset.mem_range.mp hl)
      simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_zero, zero_mul]
        using ht.ofReal.mul (jet_eval_lim hdecay (Q l))
    simpa using tendsto_finsetSum (Finset.range d) hterm
  have h := hlow.add (jet_eval_lim hdecay (Q d))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht0 : (t : ℂ)^d ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')
  rw [odeValue_apply, Finset.sum_range_succ, add_div, mul_comm ((t : ℂ)^d),
      mul_div_cancel_right₀ _ ht0]
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem reduce_tail (d : ℕ)
    (hdecay : ∀ j : ℕ, Tendsto (iteratedDeriv j f) atTop (𝓝 0))
    (hne : ∃ j ≤ d, Q j ≠ 0) (hz : ∀ᶠ t in atTop, odeValue d f Q t = 0) :
    ∃ e ≤ d, (Q e).totalDegree ≠ 0 ∧ ∀ᶠ t in atTop, odeValue e f Q t = 0 := by
  by_cases hd : Q d = 0
  · obtain ⟨j, hj, hj'⟩ := hne
    have hjd : j < d := lt_of_le_of_ne hj (by rintro rfl; exact hj' hd)
    cases d with
    | zero => omega
    | succ d =>
      have he : odeValue (d+1) f Q = odeValue d f Q := by
        ext t
        simp only [odeValue_apply, Finset.sum_range_succ _ (d+1), hd, map_zero,
          mul_zero, add_zero]
      rw [he] at hz
      obtain ⟨e, he', ht⟩ := reduce_tail d hdecay ⟨j, by omega, hj'⟩ hz
      exact ⟨e, by omega, ht⟩
  · refine ⟨d, le_rfl, ?_, hz⟩
    intro hc
    have hlim := odeValue_normalized_lim hdecay d Q
    have hzlim : Tendsto (fun t => odeValue d f Q t / (t : ℂ)^d) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hz] with t ht
      simp [ht]
    have he := tendsto_nhds_unique hlim hzlim
    have hc' := totalDegree_eq_zero_iff_eq_C.mp hc
    rw [hc', eval_C] at he
    exact hd (hc'.trans (by rw [he, C_0]))
termination_by d

/-- A nontrivial polynomial ODE on any open positive interval reduces to
an eventual relation whose highest time coefficient depends on the jet. -/
theorem ode_reduction (hf : AnalyticOnNhd ℝ f (Set.Ioi 0))
    (hdecay : ∀ j : ℕ, Tendsto (iteratedDeriv j f) atTop (𝓝 0))
    (hne : ∃ j ≤ d, Q j ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hz : ∀ t ∈ Set.Ioo a b, odeValue d f Q t = 0) :
    ∃ e ≤ d, (Q e).totalDegree ≠ 0 ∧ ∀ᶠ t in atTop, odeValue e f Q t = 0 := by
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  have hloc : odeValue d f Q =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hax hxb] with t ht
    exact hz t ht
  have he := (analytic_odeValue hf d Q).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_Ioi (ha.trans_lt hax) hloc
  apply reduce_tail d hdecay hne
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact he ht

end AmericanPutConvexity.Hyper
