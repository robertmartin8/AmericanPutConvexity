import AmericanPutConvexity.Hyper.PacketStockModes
import AmericanPutConvexity.Hyper.PacketProduct

/-! # Passing the rate data from a logarithmic gap to its stock gap -/

namespace AmericanPutConvexity.Hyper.Packet
open Filter PowerSeries
noncomputable section

variable {T ρ : ℝ} {A s : ℂ} {f w g : ℝ → ℂ} {a : PowerSeries ℂ}

theorem Modes.stockPower (hρ : 0 < ρ) (hw : Spectrum T ρ w) (h0 : coeff 0 a = 0)
    (hmode : ∀ N, Modes ρ A w a N) (m : ℕ) (hm : 0 < m) (N : ℕ) :
    Modes ρ A (convolutionPower w m) (a ^ m) N := by
  match m with
  | 0 => omega
  | 1 => simpa only [convolutionPower, pow_one] using hmode N
  | m+2 =>
    rw [convolutionPower, pow_succ]
    cases N with
    | zero => exact ⟨by intro n hn h; omega, by intro n hn h; omega⟩
    | succ N =>
      have hc := hw.stockPower hρ (m+1)
      have hz : coeff 0 (a^(m+1)) = 0 := by
        rw [coeff_zero_eq_constantCoeff] at h0 ⊢
        rw [map_pow, h0, zero_pow (by omega : m+1 ≠ 0)]
      exact Modes.product hρ hc.cont hw.cont hc.below hw.below hz h0
        (Modes.stockPower hρ hw h0 hmode (m+1) (by omega) N) (hmode N)

/-- The same cutoff and all Fourier modes transfer to a scaled exponential
increment. The amplitude and the input series stay fixed throughout. -/
theorem stock_rep (hρ : 0 < ρ) (hw : Rep T ρ f w) (h0 : coeff 0 a = 0)
    (hmode : ∀ N, Modes ρ A w a N)
    (he : ∀ᶠ t in atTop, g t = s * (Complex.exp (f t) - 1)) :
    ∃ v, Rep T ρ g v ∧ ∀ N, Modes ρ A v (stockGapSeries s a) N := by
  exact ⟨stockDensity s w, stockDensity_rep hρ hw he, fun N =>
    stockDensity_modes hρ hw.toSpectrum h0
      (fun m hm => Modes.stockPower hρ hw.toSpectrum h0 hmode m hm N) s⟩

end
end AmericanPutConvexity.Hyper.Packet
