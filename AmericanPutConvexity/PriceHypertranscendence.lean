import AmericanPutConvexity.Price.Grid
import AmericanPutConvexity.Price.Expressions
import AmericanPutConvexity.Price.Gaussian

/-! # No differentially algebraic formula for the American put price

The value, exercise threshold, filtration, payoff and derivative indexing
are precisely those of `AmericanPutConvexity.Hypertranscendence`.
In `arguments n f x` the coordinate `none` is x and `some i` is the ith
derivative, with i = 0 giving the value itself.

Build with `lake build AmericanPutConvexity.PriceHypertranscendence`.
-/

namespace AmericanPutConvexity.StatementCheck
open MvPolynomial Set Price Filter
open scoped Topology
noncomputable section

theorem finite_price_zeros {f : ℝ → ℝ} {I : Set ℝ} (hf : HyperOn f I)
    (n : ℕ) (P : MvPolynomial (Option (Fin (n+1))) ℂ) (hp : P ≠ 0)
    (C : Set ℝ) (hc : IsCompact C) (hi : C ⊆ I) :
    {x ∈ C | eval (arguments n f x) P = 0}.Finite := by
  let e := (_root_.finSuccEquiv (n+1)).symm
  have hq := (map_ne_zero_iff _ (rename_injective e e.injective)).mpr hp
  apply (hf.2 (n+1) _ hq C hc hi).subset
  rintro x ⟨hx,hz⟩
  refine ⟨hx,?_⟩
  have he : args (n+1) f x ∘ e = arguments n f x := by
    funext i
    cases i with
    | none => rfl
    | some j => rfl
  rwa [eval_rename,he]

/-- Spot hypertranscendence, with a single countable exceptional set fixed
before the strike, derivative order, compact set and complex coefficients.
The price is analytic on the open continuation interval at *all* dates. -/
theorem price_spot {r q σ : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    ∃ E : Set ℝ, E.Countable ∧ E ⊆ Ioi 0 ∧
    ∀ K > 0, ∀ τ > 0,
      (0 < boundary K r q σ τ ∧ boundary K r q σ τ < K) ∧
      AnalyticOnNhd ℝ (fun S => value K r q σ S τ) (Ioi (boundary K r q σ τ)) ∧
      (τ ∉ E → ∀ (n : ℕ) (P : MvPolynomial (Option (Fin (n+1))) ℂ), P ≠ 0 →
        ∀ C : Set ℝ, IsCompact C → C ⊆ Ioi (boundary K r q σ τ) →
          {S ∈ C | eval (arguments n (fun y => value K r q σ y τ) S) P = 0}.Finite) := by
  refine ⟨exceptional r q σ,countable_exceptional_dates hr hq hσ,fun _ ht => ht.1,?_⟩
  intro K hK τ ht
  exact ⟨boundary_bounds hK hr hq hσ ht,fun _ hs => spot_analytic hK hr hq hσ ht hs,
    fun he => finite_price_zeros (spot hK hr hq hσ ht he)⟩

/-- No countable collection of branches from the finite expression grammar in
spot can give the value on an open continuation patch, even if the entire
collection can depend arbitrarily on time. The branch selection is pointwise. -/
theorem price_no_closed_form {K r q σ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ) {U : Set (ℝ × ℝ)} (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ p ∈ U, 0 < p.2 ∧ boundary K r q σ p.2 < p.1) :
    ¬ ∀ τ : ℝ, 0 < τ → ∃ F : ℕ → ℝ → ℝ,
      ∀ S : ℝ, (S,τ) ∈ U → ∃ n, FormulaAt (F n) S ∧ F n S = value K r q σ S τ := by
  intro he
  have hd := (countable_exceptional_dates hr hq hσ).dense_compl ℝ
  obtain ⟨_,ht,⟨S,τ⟩,hp,rfl⟩ := hd.exists_mem_open (isOpenMap_snd U ho) (hn.image Prod.snd)
  have hτ := (hu _ hp).1
  apply (spot hK hr hq hσ hτ ht).no_expression isOpen_Ioi (D := {y | (y,τ) ∈ U})
    (fun _ hy => (hu _ hy).2) _ ⟨S,hp⟩ (he τ hτ)
  exact ho.preimage (show Continuous (fun y => (y,τ)) by fun_prop)

/-- There are no exceptional spots. At a prescribed spot, continuation is
nonempty exactly above the perpetual threshold, and every nonzero differential
polynomial in time and the price has only finitely many zeros on compact
subsets of the continuation dates. -/
theorem price_maturity {K r q σ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ) (S : ℝ) :
    IsOpen (continuationTimes K r q σ S) ∧
    ((continuationTimes K r q σ S).Nonempty ↔ perpetualBoundary K r q σ < S) ∧
    AnalyticOnNhd ℝ (value K r q σ S) (continuationTimes K r q σ S) ∧
    ∀ (n : ℕ) (P : MvPolynomial (Option (Fin (n+1))) ℂ), P ≠ 0 →
      ∀ C : Set ℝ, IsCompact C → C ⊆ continuationTimes K r q σ S →
        {τ ∈ C | eval (arguments n (value K r q σ S) τ) P = 0}.Finite :=
  ⟨open_dates hK hr hq hσ S,dates_iff hK hr hq hσ S,(maturity hK hr hq hσ S).1,
    finite_price_zeros (maturity hK hr hq hσ S)⟩

/-- Even a countable menu of branches from the finite expression grammar in
maturity can hit the correct price at only countably many continuation dates. -/
theorem price_no_maturity_formula {K r q σ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ) (S : ℝ) (F : ℕ → ℝ → ℝ) :
    {τ ∈ continuationTimes K r q σ S |
      ∃ n, FormulaAt (F n) τ ∧ F n τ = value K r q σ S τ}.Countable :=
  (maturity hK hr hq hσ S).formula_hits (open_dates hK hr hq hσ S) F

/-- In particular the price of an at-the-money put is hypertranscendental in
remaining time on the entire positive ray. This statement needs no boundary
or continuation-region restriction and applies also when S > K. -/
theorem price_at_or_above_strike {K r q σ S : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ) (hS : K ≤ S) :
    AnalyticOnNhd ℝ (value K r q σ S) (Ioi 0) ∧
    (∀ (n : ℕ) (P : MvPolynomial (Option (Fin (n+1))) ℂ), P ≠ 0 →
      ∀ C : Set ℝ, IsCompact C → C ⊆ Ioi 0 →
        {τ ∈ C | eval (arguments n (value K r q σ S) τ) P = 0}.Finite) ∧
    ∀ F : ℕ → ℝ → ℝ, {τ ∈ Ioi (0:ℝ) |
      ∃ i, FormulaAt (F i) τ ∧ F i τ = value K r q σ S τ}.Countable := by
  have he : continuationTimes K r q σ S = Ioi 0 :=
    Set.ext fun _ => ⟨fun ht => ht.1,
      fun ht => ⟨ht,(boundary_bounds hK hr hq hσ ht).2.trans_le hS⟩⟩
  rw [← he]
  have hh := (price_maturity hK hr hq hσ S).2.2
  exact ⟨hh.1,hh.2,price_no_maturity_formula hK hr hq hσ S⟩

/-- The maturity conclusion is stable under any nonzero polynomial in
S ∂/∂S before fixing the spot. For example H = X gives S times delta,
and H = X² - X gives S² times gamma. -/
theorem price_observable {K r q σ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ) (S : ℝ) {H : Polynomial ℂ} (hH : H ≠ 0) :
    AnalyticOnNhd ℝ (logSpotObservable K r q σ S H) (continuationTimes K r q σ S) ∧
    ∀ (m : ℕ) (P : MvPolynomial (Option (Fin m)) ℂ), P ≠ 0 →
      ∀ C : Set ℝ, IsCompact C → C ⊆ continuationTimes K r q σ S →
        {τ ∈ C | eval (complexArguments m (logSpotObservable K r q σ S H) τ) P = 0}.Finite :=
  observable_on hK hr hq hσ S hH

/-- The explicitly excluded exercise region and the limit of its threshold. -/
theorem price_regimes {K r q σ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ) :
    Filter.Tendsto (boundary K r q σ) Filter.atTop (𝓝 (perpetualBoundary K r q σ)) ∧
    ∀ S > 0, ∀ τ > 0, (value K r q σ S τ = K-S ↔ S ≤ boundary K r q σ τ) ∧
      (S ≤ perpetualBoundary K r q σ → value K r q σ S τ = K-S) := by
  refine ⟨perpetual_limit hK hr hq hσ,?_⟩
  intro S hS τ ht
  have he := exercise_iff hK hr hq hσ hS ht
  exact ⟨he,fun hs => he.mpr (hs.trans (above_floor hK hr hq hσ ht))⟩

/-- The log-spot coordinate is log(S/K). The exceptional set can be
taken to be exactly the one used in the proof of `price_spot`. -/
theorem price_log_spot {r q σ : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    ∃ E : Set ℝ, E.Countable ∧ E ⊆ Ioi 0 ∧
    ∀ K > 0, ∀ τ > 0, τ ∉ E →
      HyperOn (fun x => value K r q σ (K * Real.exp x) τ)
        (Ioi (Real.log (boundary K r q σ τ / K))) :=
  ⟨exceptional r q σ,countable_exceptional_dates hr hq hσ,fun _ ht => ht.1,
    fun _ hK _ ht => log_spot hK hr hq hσ ht⟩

/-- No nonzero homogeneous linear ODE in x = log(S/K) at ANY positive
maturity. The coefficients may be arbitrary complex polynomials in x. -/
theorem price_fixed_date {K r q σ τ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ) (ht : 0 < τ) {m : ℕ}
    {A : Fin m → Polynomial ℂ} (hn : ∃ i, A i ≠ 0)
    {C : Set ℝ} (hc : IsCompact C) (hi : C ⊆ Ioi (Real.log (boundary K r q σ τ / K))) :
    {x ∈ C | ∑ j, (A j).eval (x:ℂ) * Complex.ofReal
      (iteratedDeriv j.val (fun y => value K r q σ (K * Real.exp y) τ) x) = 0}.Finite :=
  fixed_date hK hr hq hσ ht hn hc hi

/-- No countable menu of Gaussian formulas in log spot, even for one
prescribed positive maturity. Polynomial arguments of exp and of the
standard normal CDF, sums, products, derivatives and primitives are allowed. -/
theorem price_no_gaussian_formula {K r q σ τ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ) (ht : 0 < τ)
    (F : ℕ → ℝ → ℝ) (hF : ∀ i, GaussianFormula (F i)) :
    {x ∈ Ioi (Real.log (boundary K r q σ τ / K)) |
      ∃ i, F i x = value K r q σ (K * Real.exp x) τ}.Countable :=
  no_gaussian hK hr hq hσ ht F hF

/-- Joint algebraic independence of time derivatives at distinct maturity
shifts of any one of the spatial observables. H = 1 is the price. -/
theorem price_shift_independence {K r q σ S : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ) {H : Polynomial ℂ} (hH : H ≠ 0)
    {m l d : ℕ} {s : Fin m → ℝ} (hs : Function.Injective s)
    (P : ℕ → MvPolynomial (Fin m × Fin l) ℂ) (hp : ∃ j ≤ d, P j ≠ 0)
    {C : Set ℝ} (hc : IsCompact C) (ht : ∀ t ∈ C, ∀ i, t+s i ∈ continuationTimes K r q σ S) :
    {t ∈ C | (∑ j ∈ Finset.range (d+1), (t:ℂ)^j * eval (fun i : Fin m × Fin l =>
      iteratedDeriv i.2.val (fun u => logSpotObservable K r q σ S H (u+s i.1)) t)
        (P j)) = 0}.Finite :=
  shift_finite hK hr hq hσ hH hs P hp hc ht

/-- Sampling the price at equally spaced maturities cannot produce an
eventual polynomial recurrence of any finite order, even with the index
itself as an additional variable. -/
theorem price_no_recurrence {K r q σ S Δ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hq : 0 ≤ q) (hσ : 0 < σ) (hS : perpetualBoundary K r q σ < S)
    (hΔ : 0 < Δ) (b : ℝ) {m : ℕ} (P : MvPolynomial (Option (Fin m)) ℂ) (hp : P ≠ 0) :
    ∃ᶠ n : ℕ in Filter.atTop, eval (fun i => Option.elim i (n:ℂ) (fun j : Fin m =>
      (value K r q σ S (b+Δ*((n:ℝ)+j.val)):ℂ))) P ≠ 0 := by
  let Q := optionEquivLeft ℂ (Fin m) P
  have hQ := (map_ne_zero_iff _ (optionEquivLeft ℂ (Fin m)).injective).mpr hp
  have hn : ∃ j ≤ Q.natDegree, Q.coeff j ≠ 0 :=
    ⟨_,le_rfl,by rw [Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hQ⟩
  apply (no_price_recurrence hK hr hq hσ hS hΔ b Q.coeff hn).mono
  intro n h he
  rw [optionEquivLeft_elim_eval,Polynomial.eval_map,Polynomial.eval₂_eq_sum_range] at he
  exact h (Eq.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)) he)

end
end AmericanPutConvexity.StatementCheck

/-- info: 'AmericanPutConvexity.StatementCheck.price_spot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.price_spot

/-- info: 'AmericanPutConvexity.StatementCheck.price_no_closed_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.price_no_closed_form

/-- info: 'AmericanPutConvexity.StatementCheck.price_maturity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.price_maturity

/-- info: 'AmericanPutConvexity.StatementCheck.price_no_maturity_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.price_no_maturity_formula

/-- info: 'AmericanPutConvexity.StatementCheck.price_observable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.price_observable

/-- info: 'AmericanPutConvexity.StatementCheck.price_regimes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.price_regimes

/-- info: 'AmericanPutConvexity.StatementCheck.price_log_spot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.price_log_spot

/-- info: 'AmericanPutConvexity.StatementCheck.price_shift_independence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.price_shift_independence

/-- info: 'AmericanPutConvexity.StatementCheck.price_no_recurrence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.price_no_recurrence

/-- info: 'AmericanPutConvexity.StatementCheck.price_fixed_date' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.price_fixed_date

/-- info: 'AmericanPutConvexity.StatementCheck.price_no_gaussian_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.price_no_gaussian_formula

/-- info: 'AmericanPutConvexity.StatementCheck.price_at_or_above_strike' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.price_at_or_above_strike
