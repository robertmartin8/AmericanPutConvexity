import AmericanPutConvexity.Price.FiniteSpan
import AmericanPutConvexity.Price.Standard

/-! # The Gaussian closed forms excluded at every fixed maturity

The coordinate is x = log(S/K). Gaussian CDFs and exponentials may take
arbitrary real polynomial arguments. Coefficients may be supplied after
the maturity and market parameters have been fixed.
-/

namespace AmericanPutConvexity.Price
open Filter Set Metric Polynomial StatementCheck
open scoped Topology ContDiff
noncomputable section

theorem FiniteSpan.normal_poly (P : Polynomial ℝ) :
    FiniteSpan (fun x => normalCDF (P.eval x)) := by
  let Q : Polynomial ℝ := -(P*P) * C (2:ℝ)⁻¹
  let R : Polynomial ℝ := C (Real.sqrt (2*Real.pi))⁻¹ * derivative P
  apply ((FiniteSpan.exp_poly Q).mul (FiniteSpan.poly R)).primitive
  intro x
  convert (normalCDF_deriv (P.eval x)).comp x (P.hasDerivAt x) using 1
  all_goals try rfl
  simp only [Q,R,eval_mul,eval_neg,eval_C,gaussian,div_eq_mul_inv,mul_assoc]

inductive GaussianFormula : (ℝ → ℝ) → Prop
  | poly (P : Polynomial ℝ) : GaussianFormula (fun x => P.eval x)
  | exp (P : Polynomial ℝ) : GaussianFormula (fun x => Real.exp (P.eval x))
  | normal (P : Polynomial ℝ) : GaussianFormula (fun x => normalCDF (P.eval x))
  | add {f g} (hf : GaussianFormula f) (hg : GaussianFormula g) :
      GaussianFormula (fun x => f x + g x)
  | sub {f g} (hf : GaussianFormula f) (hg : GaussianFormula g) :
      GaussianFormula (fun x => f x - g x)
  | mul {f g} (hf : GaussianFormula f) (hg : GaussianFormula g) :
      GaussianFormula (fun x => f x * g x)
  | diff {f} (hf : GaussianFormula f) : GaussianFormula (deriv f)
  | primitive {f g} (hf : GaussianFormula f) (hd : ∀ x, HasDerivAt g (f x) x) :
      GaussianFormula g

theorem GaussianFormula.span {g : ℝ → ℝ} (hg : GaussianFormula g) : FiniteSpan g := by
  induction hg with
  | poly P => exact FiniteSpan.poly P
  | exp P => exact FiniteSpan.exp_poly P
  | normal P => exact FiniteSpan.normal_poly P
  | add _ _ hf hg => exact hf.add hg
  | sub _ _ hf hg =>
    simpa only [eval_C,neg_one_mul,sub_eq_add_neg] using
      hf.add ((FiniteSpan.poly (C (-1))).mul hg)
  | mul _ _ hf hg => exact hf.mul hg
  | diff _ hf => exact hf.diff
  | primitive _ hd hf => exact hf.primitive hd

variable {K r q σ τ : ℝ}

theorem fixed_date_hits (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (ht : 0 < τ) {g : ℝ → ℝ} (hg : FiniteSpan g) :
    {x ∈ Ioi (Real.log (boundary K r q σ τ / K)) |
      g x = value K r q σ (K * Real.exp x) τ}.Countable := by
  let f := fun y => value K r q σ (K * Real.exp y) τ
  obtain ⟨m,A,hn,hA⟩ := hg.equation
  have hz : {x ∈ Ioi (Real.log (boundary K r q σ τ / K)) | linearValue A f x = 0}.Countable :=
    countable_of_finite_compacts isOpen_Ioi (fun _ hc hi => fixed_date hK hr hq hσ ht hn hc hi)
  have hc := countable_iUnion fun j => countable_simple (iteratedDeriv j f) (iteratedDeriv j g)
  apply (hz.union hc).mono
  rintro x ⟨hx,he⟩
  have hs : boundary K r q σ τ < K * Real.exp x := by
    rw [mul_comm,← div_lt_iff₀ hK]
    exact (Real.log_lt_iff_lt_exp (div_pos (boundary_bounds hK hr hq hσ ht).1 hK)).mp hx
  have hf : AnalyticAt ℝ f x :=
    (spot_analytic hK hr hq hσ ht hs).comp (f := fun y => K * Real.exp y)
      (analyticAt_const.fun_mul analyticAt_id.rexp)
  by_cases hb : x ∈ ⋃ j, {y | DifferentiableAt ℝ (iteratedDeriv j f) y ∧
      DifferentiableAt ℝ (iteratedDeriv j g) y ∧ iteratedDeriv j f y = iteratedDeriv j g y ∧
      deriv (iteratedDeriv j f) y ≠ deriv (iteratedDeriv j g) y}
  · exact Or.inr hb
  have hj (n : ℕ) : iteratedDeriv n f x = iteratedDeriv n g x := by
    induction n with
    | zero => exact he.symm
    | succ n ih =>
      rw [iteratedDeriv_succ,iteratedDeriv_succ]
      by_contra hne
      exact hb (mem_iUnion.mpr ⟨n,(analytic_jet hf n).differentiableAt,
        (smooth_jet hg.1.contDiffAt n).differentiableAt (by simp),ih,hne⟩)
  left
  refine ⟨hx,?_⟩
  simpa only [linearValue,hj] using hA x

theorem no_gaussian (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (ht : 0 < τ) (F : ℕ → ℝ → ℝ) (hF : ∀ i, GaussianFormula (F i)) :
    {x ∈ Ioi (Real.log (boundary K r q σ τ / K)) |
      ∃ i, F i x = value K r q σ (K * Real.exp x) τ}.Countable := by
  apply (countable_iUnion fun i => fixed_date_hits hK hr hq hσ ht (hF i).span).mono
  rintro x ⟨hx,i,hi⟩
  exact mem_iUnion.mpr ⟨i,hx,hi⟩

end
end AmericanPutConvexity.Price
