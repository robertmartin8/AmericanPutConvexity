import AmericanPutConvexity.Hyper.Dilation
import AmericanPutConvexity.Hyper.Transfer

/-!
# Dilations of the canonical formal series

The three families below are treated separately. There is no claim of
joint independence of a series with its own exponential. The statements
are formal and do not require analytic continuation of a price transform.
-/

namespace AmericanPutConvexity.Hyper

variable {v γ : ℂ} {u : ℕ → ℂ} {a : PowerSeries ℂ}

theorem EscapesFiniteFields.dilations (ha : EscapesFiniteFields a) :
    AlgebraicIndependent seriesRationalField (seriesEmbedding ∘ allDilatedEulerJets a) :=
  allDilatedEulerJets_independent ha

theorem CutRecurrence.dilations (h : CutRecurrence v γ u a) :
    AlgebraicIndependent seriesRationalField (seriesEmbedding ∘ allDilatedEulerJets a) :=
  allDilatedEulerJets_independent h.escapes

theorem CutRecurrence.stock_dilations (h : CutRecurrence v γ u a) :
    AlgebraicIndependent seriesRationalField
      (seriesEmbedding ∘ allDilatedEulerJets (stockSeries a)) :=
  h.stock_escapes.dilations

theorem CutRecurrence.stock_gap_dilations (h : CutRecurrence v γ u a) {s : ℂ} (hs : s ≠ 0) :
    AlgebraicIndependent seriesRationalField
      (seriesEmbedding ∘ allDilatedEulerJets (stockGapSeries s a)) :=
  (h.stock_gap_escapes hs).dilations

/-- Independence over ℂ(w) for the formal logarithmic gap, with every
positive real dilation and every Euler order. -/
theorem canonical_dilation_independence (v γ : ℝ) (hv : 0 < v) :
    AlgebraicIndependent seriesRationalField
      (seriesEmbedding ∘ allDilatedEulerJets (cutSeries v γ canonicalRoot)) :=
  (cutSeries_recurrence (v : ℂ) γ canonicalRoot
    (Complex.ofReal_ne_zero.mpr hv.ne') (by simp) (by simp) canonicalRoot_sq).dilations

/-- Independence over ℂ(w) for the normalized formal stock series. -/
theorem canonical_stock_dilation_independence (v γ : ℝ) (hv : 0 < v) :
    AlgebraicIndependent seriesRationalField
      (seriesEmbedding ∘ allDilatedEulerJets (stockSeries (cutSeries v γ canonicalRoot))) :=
  (cutSeries_recurrence (v : ℂ) γ canonicalRoot
    (Complex.ofReal_ne_zero.mpr hv.ne') (by simp) (by simp) canonicalRoot_sq).stock_dilations

/-- Independence over ℂ(w) for the formal stock gap at any nonzero scale. -/
theorem canonical_stock_gap_dilation_independence (v γ : ℝ) (hv : 0 < v) {s : ℂ} (hs : s ≠ 0) :
    AlgebraicIndependent seriesRationalField
      (seriesEmbedding ∘ allDilatedEulerJets (stockGapSeries s (cutSeries v γ canonicalRoot))) :=
  (cutSeries_recurrence (v : ℂ) γ canonicalRoot
    (Complex.ofReal_ne_zero.mpr hv.ne') (by simp) (by simp) canonicalRoot_sq).stock_gap_dilations hs

end AmericanPutConvexity.Hyper
