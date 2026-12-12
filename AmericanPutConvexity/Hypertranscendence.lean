import AmericanPutConvexity.Hyper.PhysicalHyper
import AmericanPutConvexity.Stopping.PricePositivity
import AmericanPutConvexity.Hyper.ShiftMain

/-! # Hypertranscendence of the American put exercise boundary

The theorem `audited_statement` gives the finite-zero form for a single
polynomial in time and the derivatives of the exercise level or its logarithm.
It includes positivity and analyticity. The price below is the stopping value
under the completed, right-continuous natural Brownian filtration. We use the
full positive-part payoff and identify its contact threshold at positive times.

Build with `lake build AmericanPutConvexity.Hypertranscendence`.
See `docs/hypertranscendence.md` for the statement and proof outline.
-/

namespace AmericanPutConvexity.StatementCheck

open Stopping Geometry Hyper Set MeasureTheory ProbabilityTheory MvPolynomial
open scoped NNReal
noncomputable section

abbrev Ω := ℝ≥0 → ℝ

def law := completedMeasure gaussianLimit

def value (K r q σ S t : ℝ) : ℝ :=
  letI : MeasurableSpace Ω := completedMeasurableSpace gaussianLimit
  sSup {v : ℝ | ∃ θ : Ω → ℝ≥0,
    (∀ u : ℝ≥0, MeasurableSet[brownianUsualFiltration u] {ω | θ ω ≤ u}) ∧
    (∀ ω, θ ω ≤ t.toNNReal) ∧
    (∫ ω, Real.exp (-r * (θ ω : ℝ)) *
      max (K - S * Real.exp ((r - q - σ ^ 2 / 2) * (θ ω : ℝ) +
        σ * brownian (θ ω) ω)) 0 ∂law) = v}

def boundary (K r q σ t : ℝ) : ℝ :=
  sSup {S : ℝ | 0 ≤ S ∧ value K r q σ S t = max (K - S) 0}

theorem value_eq (K r q σ S t : ℝ) :
    value K r q σ S t = brownianUsualAmericanPut K r q σ S t.toNNReal := by
  letI : MeasurableSpace Ω := completedMeasurableSpace gaussianLimit
  unfold value brownianUsualAmericanPut americanPutValue exerciseValues
  congr 1
  ext v
  constructor
  · rintro ⟨θ, hs, ht, h⟩
    exact ⟨⟨θ, fun u => by simpa only [WithTop.coe_le_coe] using hs u, ht⟩, h⟩
  · rintro ⟨θ, h⟩
    exact ⟨θ.time, fun u => by simpa only [WithTop.coe_le_coe] using θ.stopping u, θ.le_horizon, h⟩

theorem boundary_eq {K r q σ : ℝ} (hK : 0 < K) (hr : 0 < r) (hσ : 0 < σ) :
    ∀ t : ℝ, 0 < t → boundary K r q σ t = physicalStock K r q σ t := by
  intro t ht
  unfold boundary physicalStock brownianUsualExerciseBoundary exerciseThreshold exerciseSet
  congr 1
  ext S
  simp only [Set.mem_setOf_eq, value_eq]
  constructor
  · rintro ⟨hS, hv⟩
    have hle : S ≤ K := by
      by_contra! hgt
      have hpos := brownianUsualAmericanPut_pos (q := q) hK hr.le hσ (hK.trans hgt)
        (Real.toNNReal_pos.mpr ht)
      rw [hv, max_eq_right (sub_nonpos.mpr hgt.le)] at hpos
      exact lt_irrefl _ hpos
    exact ⟨hS, hle, hv.trans (max_eq_left (sub_nonneg.mpr hle))⟩
  · rintro ⟨hS, hle, hv⟩
    exact ⟨hS, hv.trans (max_eq_left (sub_nonneg.mpr hle)).symm⟩

open Filter
open scoped Topology

/-- The paper's variables are time (none) and derivative orders 0 to n (some i). -/
def arguments (n : ℕ) (f : ℝ → ℝ) (t : ℝ) (index : Option (Fin (n+1))) : ℂ :=
  Option.elim index (t : ℂ) (fun i => Complex.ofReal (iteratedDeriv i.val f t))

theorem manuscript_statement {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (f : ℝ → ℝ) (hf : f = boundary K r q σ ∨ f = fun t => Real.log (boundary K r q σ t / K))
    {n : ℕ} (P : MvPolynomial (Option (Fin (n+1))) ℂ) (hp : P ≠ 0)
    {S : Set ℝ} (hs : IsCompact S) (hS : S ⊆ Ioi 0) :
    {t ∈ S | eval (arguments n f t) P = 0}.Finite := by
  obtain ⟨v, hv, hagree⟩ : ∃ v : ℝ → ℝ,
      (v = physicalLog K r q σ ∨ v = physicalStock K r q σ) ∧
      ∀ t : ℝ, 0 < t → f t = v t := by
    rcases hf with rfl | rfl
    · exact ⟨_, Or.inr rfl, boundary_eq hK hr hσ⟩
    · refine ⟨_, Or.inl rfl, fun t ht => ?_⟩
      change Real.log (boundary K r q σ t / K) = _
      rw [boundary_eq hK hr hσ t ht]
      rfl
  let Q := optionEquivLeft ℂ (Fin (n+1)) P
  have hQ : Q ≠ 0 :=
    (map_ne_zero_iff _ (optionEquivLeft ℂ (Fin (n+1))).injective).mpr hp
  have hn : ∃ j ≤ Q.natDegree, Q.coeff j ≠ 0 :=
    ⟨_, le_rfl, by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ⟩
  apply (physical_finite_zeros hK hr hq hσ Q.coeff hn hs hS v hv).subset
  rintro t ⟨ht, he⟩
  refine ⟨ht, ?_⟩
  have hnear : f =ᶠ[𝓝 t] v := by
    filter_upwards [Ioi_mem_nhds (show 0 < t from hS ht)] with x hx using hagree x hx
  have hj : arguments n f t = arguments n v t := by
    funext i
    cases i with
    | none => rfl
    | some j => exact congrArg Complex.ofReal (hnear.iteratedDeriv j.val).eq_of_nhds
  rw [hj] at he
  unfold arguments at he
  rw [optionEquivLeft_elim_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at he
  exact Eq.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)) he

/-- The exercise level is positive, below the strike, and the observable
is analytic. The finite-zero assertion therefore concerns genuine derivatives. -/
theorem audited_statement {K r q σ : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    (∀ t > 0, 0 < boundary K r q σ t ∧ boundary K r q σ t < K) ∧
    ∀ f : ℝ → ℝ, (f = boundary K r q σ ∨ f = fun t => Real.log (boundary K r q σ t / K)) →
      AnalyticOnNhd ℝ f (Ioi 0) ∧
      ∀ (n : ℕ) (P : MvPolynomial (Option (Fin (n+1))) ℂ), P ≠ 0 →
        ∀ S : Set ℝ, IsCompact S → S ⊆ Ioi 0 →
          {t ∈ S | eval (arguments n f t) P = 0}.Finite := by
  constructor
  · intro t ht
    rw [boundary_eq hK hr hσ t ht, physicalStock]
    constructor
    · rw [physical_normalization hK hr hq hσ ht]
      exact mul_pos hK (Real.exp_pos _)
    · rw [physical_stock_normalization hK hr hq hσ ht]
      exact mul_lt_of_lt_one_right hK (canonicalStockBoundary_lt_one
        (Boundary.normalizedRate_pos hr hσ).le (by positivity))
  intro f hf
  refine ⟨?_, fun _ P hp _ hs hS => manuscript_statement hK hr hq hσ f hf P hp hs hS⟩
  obtain ⟨hl,hb⟩ := physical_analytic hK hr hq hσ
  intro t ht
  have he : boundary K r q σ =ᶠ[𝓝 t] physicalStock K r q σ := by
    filter_upwards [Ioi_mem_nhds (show 0 < t from ht)] with u hu using boundary_eq hK hr hσ u hu
  rcases hf with rfl | rfl
  · have ha : AnalyticAt ℝ (physicalStock K r q σ) t :=
      (Complex.reCLM.analyticAt _).comp (hb t ht)
    exact ha.congr he.symm
  · have ha : AnalyticAt ℝ (physicalLog K r q σ) t :=
      (Complex.reCLM.analyticAt _).comp (hl t ht)
    apply ha.congr
    filter_upwards [he] with u hu
    rw [hu]
    rfl

/-- Completing the filtration and making it right-continuous leaves the same
price as stopping with respect to the raw natural filtration. -/
theorem same_value_raw {K r q σ S : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hS : 0 < S) (t : ℝ) :
    value K r q σ S t =
      americanPutValue gaussianLimit brownianFiltration brownian K r q σ S t.toNNReal := by
  rw [value_eq]
  exact brownianUsualAmericanPut_eq_raw_of_pos hK.le hr.le hS _

end
end AmericanPutConvexity.StatementCheck

/-- info: 'AmericanPutConvexity.Hyper.physical_hypertranscendence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.Hyper.physical_hypertranscendence

/-- info: 'AmericanPutConvexity.Hyper.physical_finite_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.Hyper.physical_finite_zeros

/-- info: 'AmericanPutConvexity.StatementCheck.audited_statement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.audited_statement

/-- info: 'AmericanPutConvexity.StatementCheck.same_value_raw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.StatementCheck.same_value_raw

/-- info: 'AmericanPutConvexity.Hyper.physical_shift_finite_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.Hyper.physical_shift_finite_zeros

/-- info: 'AmericanPutConvexity.Hyper.physical_shift_grid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.Hyper.physical_shift_grid

/-- info: 'AmericanPutConvexity.Hyper.physical_no_recurrence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AmericanPutConvexity.Hyper.physical_no_recurrence
