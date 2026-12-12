import AmericanPutConvexity.Hyper.Formal
import AmericanPutConvexity.Hyper.Asymptotic
import AmericanPutConvexity.Hyper.Multiply
import AmericanPutConvexity.Hyper.Translate
import AmericanPutConvexity.Hyper.StockSeries
import AmericanPutConvexity.Hyper.CutTransfer

/-! # Differential transcendence from analytic data

The analytic hypotheses here are on individual functions and their rate
transforms. An equation on an arbitrary open interval leads to a contradiction
in a finitely generated field. Polynomial time coefficients suffice after
clearing denominators.
-/

namespace AmericanPutConvexity.Hyper
open Filter PowerSeries
open scoped Topology

/-- A polynomial differential equation can hold on no open interval of positive times. -/
def LocallyHypertranscendental (f : ℝ → ℂ) : Prop :=
  ∀ {m d : ℕ} (Q : ℕ → MvPolynomial (Fin m) ℂ), (∃ j ≤ d, Q j ≠ 0) →
    ∀ {l b : ℝ}, 0 ≤ l → l < b → ¬ ∀ t ∈ Set.Ioo l b, odeValue d f Q t = 0

def EscapesFiniteFields (a : PowerSeries ℂ) : Prop :=
  ∀ S : Finset ℂ, ∃ j, coeff j a ∉ IntermediateField.adjoin ℚ (S : Set ℂ)

variable {v γ r : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ} {f : ℝ → ℂ}

theorem EscapesFiniteFields.formal (he : EscapesFiniteFields a) :
    FormallyHypertranscendental a := by
  intro m Q hQ hz
  obtain ⟨S,hS⟩ := finite_coeff_field_ordinary Q a hQ hz
  obtain ⟨j,hj⟩ := he S
  exact hj (hS j)

theorem CutRecurrence.stock_escapes (h : CutRecurrence v γ u a) :
    EscapesFiniteFields (stockSeries a) := by
  intro S
  by_contra! hs
  obtain ⟨T,hT⟩ := stock_coeff_field h.zero (by rw [stockSeries_coeff_zero h.zero]; exact one_ne_zero)
    (stockSeries_derivative h.zero) ⟨S,hs⟩
  obtain ⟨j,hj⟩ := h.escapes T
  exact hj (hT j)

/-- Unconditional formal result for the normalized stock series. -/
theorem canonical_stock_hypertranscendence (v γ : ℝ) (hv : 0 < v) :
    FormallyHypertranscendental (stockSeries (cutSeries v γ canonicalRoot)) :=
  (cutSeries_recurrence (v : ℂ) γ canonicalRoot
    (Complex.ofReal_ne_zero.mpr hv.ne') (by simp) (by simp) canonicalRoot_sq).stock_escapes.formal

/-- For the observable s exp(F) - s the constant coefficient must be removed
*before* taking products of jets. -/
noncomputable def stockGapSeries (s : ℂ) (a : PowerSeries ℂ) : PowerSeries ℂ :=
  C s * (stockSeries a - 1)

theorem CutRecurrence.stock_gap_escapes (h : CutRecurrence v γ u a) {s : ℂ} (hs : s ≠ 0) :
    EscapesFiniteFields (stockGapSeries s a) := by
  classical
  intro S
  let K := IntermediateField.adjoin ℚ ((insert s S : Finset ℂ) : Set ℂ)
  have hle : IntermediateField.adjoin ℚ (S : Set ℂ) ≤ K :=
    IntermediateField.adjoin.mono _ _ _ (by
      intro x hx
      exact Finset.mem_insert_of_mem (show x ∈ S from hx))
  have hsk : s ∈ K := IntermediateField.subset_adjoin ℚ _ (Finset.mem_insert_self s S)
  obtain ⟨j,hj⟩ := h.stock_escapes (insert s S)
  refine ⟨j, fun hm => hj ?_⟩
  have he := hle hm
  rw [stockGapSeries, coeff_C_mul, map_sub] at he
  have hone : coeff j (1 : PowerSeries ℂ) ∈ K := by
    rw [coeff_one]
    split
    · exact K.one_mem
    · exact K.zero_mem
  simpa only [mul_div_cancel_left₀ _ hs, sub_add_cancel] using
    K.add_mem (K.div_mem he hsk) hone

theorem LocallyHypertranscendental.add_constant (h : LocallyHypertranscendental f)
    (c : ℂ) : LocallyHypertranscendental (fun t => f t + c) := by
  intro m d Q hQ l b hl hb
  exact no_ode_add_const c (fun R hR => h R hR hl hb) Q hQ

theorem LocallyHypertranscendental.of_sub {c : ℂ}
    (h : LocallyHypertranscendental (fun t => f t - c)) : LocallyHypertranscendental f := by
  have hh : LocallyHypertranscendental (fun t => f t - c + c) := h.add_constant c
  simp only [sub_add_cancel] at hh
  exact @hh

theorem hyper_of_germs (he : EscapesFiniteFields a) (hr : r ≠ 0)
    (hf : AnalyticOnNhd ℝ f (Set.Ioi 0))
    (hg : ∀ m : ℕ, CutGermData m f a r) : LocallyHypertranscendental f := by
  intro m d Q hQ l b hl hb hz
  obtain ⟨e,P,heQ,hz'⟩ := ode_multiply hf hQ hl hb hz
  obtain ⟨R,hR,hrz⟩ := jet_transfer ((hg (m+1)).leading e) hr P heQ hz'
  obtain ⟨S,hS⟩ := finite_coeff_field R a hR hrz
  obtain ⟨j,hj⟩ := he S
  exact hj (hS j)

/-- Combined result for a log gap with the two-sided trace and product laws. -/
theorem hyper_of_traces (data : CutConvolutionData v γ u a)
    (hf : AnalyticOnNhd ℝ f (Set.Ioi 0))
    (hg : ∀ m : ℕ, CutGermData m f a (-(v ^ 2))) :
    LocallyHypertranscendental f :=
  hyper_of_germs data.recurrence.escapes (neg_ne_zero.mpr (pow_ne_zero _ data.pos)) hf hg

end AmericanPutConvexity.Hyper
