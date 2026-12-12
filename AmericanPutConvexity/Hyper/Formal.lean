import AmericanPutConvexity.Hyper.Obstruction
import AmericanPutConvexity.Hyper.SeriesDA

/-!
# Unconditional hypertranscendence theorem for the formal series

No regularity or pricing assumptions enter here. This is a theorem about a
specific power series. To deduce a theorem about a function of real maturity
one additionally needs the analytic transfer.
-/

namespace AmericanPutConvexity.Hyper
open PowerSeries

/-- No nonzero polynomial in the series variable and any finite list of
ordinary formal derivatives (including the zeroth) evaluates to zero. -/
def FormallyHypertranscendental (a : PowerSeries ℂ) : Prop :=
  ∀ {m : ℕ} (Q : MvPolynomial (Fin (m+1)) ℂ), Q ≠ 0 →
    MvPolynomial.aeval (ordinaryJets a) Q ≠ 0

variable {v γ : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ}

theorem CutRecurrence.formal (h : CutRecurrence v γ u a) :
    FormallyHypertranscendental a := by
  intro m Q hQ he
  obtain ⟨S,hS⟩ := finite_coeff_field_ordinary Q a hQ he
  obtain ⟨j,hj⟩ := h.escapes S
  exact hj (hS j)

/-- The specific triangular series of (25), on the upper oblique branch.
This statement covers every real gamma and every positive real v. -/
theorem canonical_formal_hypertranscendence (v γ : ℝ) (hv : 0 < v) :
    FormallyHypertranscendental (cutSeries v γ canonicalRoot) :=
  (cutSeries_recurrence (v : ℂ) γ canonicalRoot
    (Complex.ofReal_ne_zero.mpr hv.ne') (by simp) (by simp) canonicalRoot_sq).formal

theorem unique_formal_solution (v γ : ℝ) (hv : 0 < v) :
    ∃! a, CutRecurrence v γ canonicalRoot a ∧ FormallyHypertranscendental a := by
  obtain ⟨a,ha,hu⟩ := canonicalCutRecurrence v γ hv
  exact ⟨a, ⟨ha,ha.formal⟩, fun b hb => hu b hb.1⟩

end AmericanPutConvexity.Hyper
