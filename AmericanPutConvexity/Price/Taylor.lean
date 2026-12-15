import AmericanPutConvexity.Hyper.SeriesDA
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.MvPolynomial.Monad

/-! # A differential equation controls the Taylor coefficients even at a singular point

This is the analytic version of `Hyper.finite_coeff_field_ordinary`.
No nonvanishing of the leading coefficient or separant at the expansion
point is required. The independent variable is coordinate zero.
-/

namespace AmericanPutConvexity.Price
open MvPolynomial Filter
open scoped Topology ContDiff
noncomputable section

variable {m : ℕ} {s : ℝ} {f g : ℝ → ℂ}

def args (m : ℕ) (v : ℝ → ℝ) (x : ℝ) : Fin (m+1) → ℂ :=
  Fin.cases (x : ℂ) (fun i : Fin m => Complex.ofReal (iteratedDeriv i.val v x))

theorem analytic_jet {v : ℝ → ℝ} (h : AnalyticAt ℝ v s) (j : ℕ) :
    AnalyticAt ℝ (iteratedDeriv j v) s := by
  rw [iteratedDeriv_eq_iterate]
  exact h.iterated_deriv j

theorem analytic_args {v : ℝ → ℝ} (h : AnalyticAt ℝ v s) (i : Fin (m+1)) :
    AnalyticAt ℝ (fun x => args m v x i) s := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [args, Fin.cases_zero]
    exact Complex.ofRealCLM.analyticAt _
  · simp only [args, Fin.cases_succ]
    exact (Complex.ofRealCLM.analyticAt _).comp (analytic_jet h _)

theorem analytic_eval {ι : Type} {v : ℝ → ι → ℂ}
    (h : ∀ i, AnalyticAt ℝ (fun x => v x i) s) (P : MvPolynomial ι ℂ) :
    AnalyticAt ℝ (fun x => eval (v x) P) s := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (h i)

private def series (s : ℝ) (f : ℝ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => iteratedDeriv n f s / n.factorial)

private theorem series_const (c : ℂ) :
    series s (fun _ => c) = PowerSeries.C c := by
  ext n
  simp only [series, PowerSeries.coeff_mk, iteratedDeriv_const, PowerSeries.coeff_C]
  split
  · subst n; simp
  · simp

private theorem series_add (hf : AnalyticAt ℝ f s) (hg : AnalyticAt ℝ g s) :
    series s (fun t => f t + g t) = series s f + series s g := by
  ext n
  simp only [series, PowerSeries.coeff_mk, map_add, iteratedDeriv_fun_add
    hf.contDiffAt hg.contDiffAt, add_div]

private theorem series_mul (hf : AnalyticAt ℝ f s) (hg : AnalyticAt ℝ g s) :
    series s (fun t => f t * g t) = series s f * series s g := by
  ext n
  change PowerSeries.coeff n (series s (f*g)) = _
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (series s f) * PowerSeries.coeff j (series s g))]
  simp only [series, PowerSeries.coeff_mk, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have hn := Nat.cast_ne_zero (R := ℂ) |>.mpr (Nat.factorial_ne_zero n)
  field_simp

private theorem series_deriv (s : ℝ) (f : ℝ → ℂ) :
    series s (deriv f) = PowerSeries.derivative ℂ (series s f) := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [series, PowerSeries.coeff_mk, iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem cast_jet {v : ℝ → ℝ} (h : AnalyticAt ℝ v s) (n : ℕ) :
    iteratedDeriv n (fun x => (v x : ℂ)) s = Complex.ofReal (iteratedDeriv n v s) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have he : deriv (fun x => (v x : ℂ)) =ᶠ[𝓝 s] (fun x => Complex.ofReal (deriv v x)) := by
      filter_upwards [h.eventually_analyticAt] with x hx using
        hx.differentiableAt.hasDerivAt.ofReal_comp.deriv
    rw [he.iteratedDeriv_eq, ih h.deriv]

private theorem series_arg :
    series s (fun x => (x : ℂ)) = PowerSeries.C (s : ℂ) + PowerSeries.X := by
  ext n
  rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  change PowerSeries.coeff _ (series s (fun x => Complex.ofReal (id x))) = _
  rw [series, PowerSeries.coeff_mk, cast_jet analyticAt_id, iteratedDeriv_id]
  split_ifs <;> simp_all

private theorem series_eval {ι : Type} {v : ℝ → ι → ℂ}
    (h : ∀ i, AnalyticAt ℝ (fun x => v x i) s) (P : MvPolynomial ι ℂ) :
    series s (fun x => eval (v x) P) = aeval (fun i => series s (fun x => v x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C, aeval_C, PowerSeries.algebraMap_apply, series_const, Algebra.algebraMap_self_apply]
  | add p q hp hq =>
    simp only [map_add]
    rw [series_add (analytic_eval h p) (analytic_eval h q), hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, eval_X, aeval_X]
    rw [series_mul (analytic_eval h p) (h i), hp]

private def shift (m : ℕ) (c : ℂ) : Fin (m+1) → MvPolynomial (Fin (m+1)) ℂ :=
  Fin.cases (C c + X 0) (fun i : Fin m => X i.succ)

private theorem shift_ne (c : ℂ) {P : MvPolynomial (Fin (m+1)) ℂ} (hp : P ≠ 0) :
    bind₁ (shift m c) P ≠ 0 := by
  have he : (bind₁ (shift m (-c))).comp (bind₁ (shift m c)) = AlgHom.id ℂ _ := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [shift, ← add_assoc]
  exact fun h => hp (by
    have ht := DFunLike.congr_fun he P
    simpa only [AlgHom.comp_apply, h, map_zero, AlgHom.id_apply] using ht.symm)

/-- The univariate analytic germ may satisfy the equation only in a
neighborhood of the target point. The polynomial has arbitrary complex
coefficients and can involve the independent variable. -/
theorem finite_field_at {v : ℝ → ℝ} (h : AnalyticAt ℝ v s)
    {P : MvPolynomial (Fin (m+1)) ℂ} (hp : P ≠ 0)
    (hz : ∀ᶠ x in 𝓝 s, eval (args m v x) P = 0) :
    ∃ S : Finset ℂ, ∀ j, Complex.ofReal (iteratedDeriv j v s) ∈
      IntermediateField.adjoin ℚ (S : Set ℂ) := by
  let a := series s (fun x => (v x : ℂ))
  have hzero : aeval (Hyper.ordinaryJets a) (bind₁ (shift m s) P) = 0 := by
    rw [aeval_bind₁]
    have he : (fun i => aeval (Hyper.ordinaryJets a) (shift m s i)) =
        fun i => series s (fun x => args m v x i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [shift, args, Hyper.ordinaryJets, series_arg]
      · simp only [shift, args, Fin.cases_succ, aeval_X, Hyper.ordinaryJets]
        suffices hh : ∀ n, (PowerSeries.derivative ℂ)^[n] a =
            series s (fun x => Complex.ofReal (iteratedDeriv n v x)) from hh j.val
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih, ← series_deriv, iteratedDeriv_succ]
          have hnear : deriv (fun x => Complex.ofReal (iteratedDeriv n v x)) =ᶠ[𝓝 s]
              (fun x => Complex.ofReal (deriv (iteratedDeriv n v) x)) := by
            filter_upwards [(analytic_jet h n).eventually_analyticAt] with x hx using
              hx.differentiableAt.hasDerivAt.ofReal_comp.deriv
          ext l
          rw [series, series, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hnear.iteratedDeriv_eq]
    rw [he, ← series_eval (analytic_args h)]
    have ez : (fun x => eval (args m v x) P) =ᶠ[𝓝 s] (fun _ => 0) := hz
    ext n
    rw [series, PowerSeries.coeff_mk, ez.iteratedDeriv_eq, iteratedDeriv_const]
    simp
  obtain ⟨S,hS⟩ := Hyper.finite_coeff_field_ordinary _ a (shift_ne _ hp) hzero
  refine ⟨S,fun j => ?_⟩
  have hm := hS j
  rw [show a = series s (fun x => (v x : ℂ)) from rfl, series,
    PowerSeries.coeff_mk, cast_jet h] at hm
  have hn := Nat.cast_ne_zero (R := ℂ) |>.mpr (Nat.factorial_ne_zero j)
  simpa only [div_mul_cancel₀ _ hn] using
    (IntermediateField.adjoin ℚ (S : Set ℂ)).mul_mem hm
      ((IntermediateField.adjoin ℚ (S : Set ℂ)).natCast_mem j.factorial)

end
end AmericanPutConvexity.Price
