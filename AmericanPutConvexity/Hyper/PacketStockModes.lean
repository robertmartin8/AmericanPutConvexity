import AmericanPutConvexity.Hyper.PacketStockRep
import AmericanPutConvexity.Hyper.StockTaylor
import AmericanPutConvexity.Hyper.Transfer

/-! # Fourier modes of the exponential density

Below the next center, the exponential series is a polynomial in convolution.
This is exactly the degree range of its formal power series counterpart.
-/

namespace AmericanPutConvexity.Hyper.Packet
open Filter MeasureTheory Set PowerSeries CauchyWindow
open scoped Topology
noncomputable section

variable {T ρ : ℝ} {A : ℂ} {w χ : ℝ → ℂ} {a : PowerSeries ℂ}
  {U : Set ℝ} {n N : ℕ}

private theorem stockDensity_wave (hρ : 0 < ρ) (hw : Spectrum T ρ w)
    (hc : Test U χ) (hu : U ⊆ Iio (n*ρ+ρ)) (s : ℂ) (y : ℝ) :
    wave (stockDensity s w) χ y =
      ∑ m ∈ Finset.Icc 1 n, s * (m.factorial : ℂ)⁻¹ * wave (convolutionPower w m) χ y := by
  let F (m : ℕ) (x : ℝ) := phase y x * χ x * convolutionPower w m x
  have hi (m : ℕ) : Integrable (F m) := by
    have hp : Continuous (phase y) := by unfold phase; fun_prop
    have hf : Continuous (F m) :=
      (hp.mul hc.smooth.continuous).mul (hw.stockPower hρ m).cont
    exact hf.integrable_of_hasCompactSupport hc.compact.mul_left.mul_right
  change _ = ∑ m ∈ Finset.Icc 1 n, s * (m.factorial : ℂ)⁻¹ * ∫ x, F m x
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun m _ => (hi m).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : χ x = 0
  · simp [F, hx]
  have hx' : x < n*ρ+ρ := hu (hc.sub (subset_tsupport χ hx))
  rw [stockDensity_eq_sum hρ hw.below s n hx', Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold F
  ring

private theorem stockDensity_limit (hρ : 0 < ρ) (hw : Spectrum T ρ w)
    (hc : Test U χ) (hu : U ⊆ Iio (n*ρ+ρ)) (s : ℂ) {p u : ℝ} {b : ℕ → ℂ}
    (h : ∀ m ∈ Finset.Icc 1 n, limit p u (convolutionPower w m) χ (b m)) :
    limit p u (stockDensity s w) χ
      (∑ m ∈ Finset.Icc 1 n, s * (m.factorial : ℂ)⁻¹ * b m) := by
  unfold limit at *
  apply (tendsto_finsetSum _ (fun m hm => (h m hm).const_mul (s * (m.factorial : ℂ)⁻¹))).congr'
  filter_upwards with y
  rw [stockDensity_wave hρ hw hc hu, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem stockDensity_modes (hρ : 0 < ρ) (hw : Spectrum T ρ w) (h0 : coeff 0 a = 0)
    (hpow : ∀ m : ℕ, 0 < m → Modes ρ A (convolutionPower w m) (a ^ m) N)
    (s : ℂ) : Modes ρ A (stockDensity s w) (stockGapSeries s a) N := by
  constructor
  · intro n hn hn' χ hc
    have hl := stockDensity_limit hρ hw hc (n := n) (fun _ hx => hx.2) s
      (b := fun m => A^n * coeff n (a ^ m) * χ (n*ρ))
      (fun m hm => (hpow m (Finset.mem_Icc.mp hm).1).peak n hn hn' χ hc)
    rw [stockGapSeries, coeff_stockSeries_sub_one h0 s hn, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_mul]
    convert hl using 1
    apply Finset.sum_congr rfl
    intro m _
    ring
  · intro n hn hn' χ hc p hp
    have hl := stockDensity_limit hρ hw hc (n := n) (fun _ hx => hx.2) s
      (b := fun _ => 0) (fun m hm => (hpow m (Finset.mem_Icc.mp hm).1).away n hn hn' χ hc p hp)
    simpa using hl

end
end AmericanPutConvexity.Hyper.Packet
