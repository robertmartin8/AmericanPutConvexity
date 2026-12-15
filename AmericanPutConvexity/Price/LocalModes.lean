import AmericanPutConvexity.Price.Response

/-! # Local Fourier modes of a response with entire multipliers -/

namespace AmericanPutConvexity.Price
open Hyper Hyper.Packet Hyper.CauchyWindow Set Filter MeasureTheory PowerSeries
open scoped Topology
noncomputable section

def modeSeries (ρ : ℝ) (P : ℕ → ℂ → ℂ) (a : PowerSeries ℂ) :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.Icc 1 n, P m ((n*ρ:ℝ):ℂ) * coeff n (a^m)

theorem mode_zero (ρ : ℝ) (P : ℕ → ℂ → ℂ) (a : PowerSeries ℂ) :
    coeff 0 (modeSeries ρ P a) = 0 := by simp [modeSeries,coeff_mk]

variable {ρ T : ℝ} {v w χ : ℝ → ℂ} {P : ℕ → ℂ → ℂ} {A : ℂ} {a : PowerSeries ℂ}
  {U : Set ℝ} {n : ℕ}

theorem Responds.wave_sum (hr : Responds ρ w v P) (hρ : 0 < ρ) (hw : Spectrum T ρ w)
    (ha : ∀ m x, AnalyticAt ℂ (P m) x) (hc : Test U χ) (hu : U ⊆ Iio (n*ρ+ρ)) (y : ℝ) :
    wave v χ y = ∑ m ∈ Finset.Icc 1 n, wave (convolutionPower w m)
      (fun x => χ x * P m x) y := by
  let F (m : ℕ) (x : ℝ) := phase y x * (χ x * P m x) * convolutionPower w m x
  have hi (m : ℕ) : Integrable (F m) := by
    have hp : Continuous (phase y) := by unfold phase;fun_prop
    have hχ := hc.mul_analytic (P := P m) (fun _ _ => ha m _)
    have hf : Continuous (F m) :=
      (hp.mul hχ.smooth.continuous).mul (hw.stockPower hρ m).cont
    exact hf.integrable_of_hasCompactSupport hχ.compact.mul_left.mul_right
  change _ = ∑ m ∈ Finset.Icc 1 n, ∫ x, F m x
  rw [← integral_finsetSum _ (fun m _ => hi m)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : χ x = 0
  · simp [F,hx]
  have hb : x < n*ρ+ρ := hu (hc.sub (subset_tsupport χ hx))
  rw [hr n x hb,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold F
  ring

theorem Responds.local_limit (hr : Responds ρ w v P) (hρ : 0 < ρ) (hw : Spectrum T ρ w)
    (ha : ∀ m x, AnalyticAt ℂ (P m) x) (hc : Test U χ) (hu : U ⊆ Iio (n*ρ+ρ))
    {p u : ℝ} {b : ℕ → ℂ}
    (h : ∀ m ∈ Finset.Icc 1 n, limit p u (convolutionPower w m)
      (fun x => χ x * P m x) (b m)) :
    limit p u v χ (∑ m ∈ Finset.Icc 1 n, b m) := by
  unfold limit at *
  apply (tendsto_finsetSum _ h).congr'
  filter_upwards with y
  rw [hr.wave_sum hρ hw ha hc hu,Finset.mul_sum]

theorem Responds.modes (hr : Responds ρ w v P) (hρ : 0 < ρ) (hw : Spectrum T ρ w)
    (ha : ∀ m x, AnalyticAt ℂ (P m) x) (h0 : coeff 0 a = 0)
    (hm : ∀ N, Modes ρ A w a N) (N : ℕ) : Modes ρ A v (modeSeries ρ P a) N := by
  have hp (m : ℕ) (hx : 0 < m) := Modes.stockPower hρ hw h0 hm m hx N
  constructor
  · intro n hn hn' χ hc
    have hl := hr.local_limit hρ hw ha hc (n := n) (fun _ hx => hx.2)
      (b := fun m => A^n * coeff n (a^m) * (χ (n*ρ)*P m ((n*ρ:ℝ):ℂ)))
      (fun m h => (hp m (Finset.mem_Icc.mp h).1).peak n hn hn' _
        (hc.mul_analytic (P := P m) (fun _ _ => ha m _)))
    rw [modeSeries,coeff_mk,Finset.mul_sum,Finset.sum_mul]
    convert! hl using 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · intro n hn hn' χ hc p hp'
    have hl := hr.local_limit hρ hw ha hc (n := n) (fun _ hx => hx.2)
      (b := fun _ => 0) (fun m h => (hp m (Finset.mem_Icc.mp h).1).away n hn hn' _
        (hc.mul_analytic (P := P m) (fun _ _ => ha m _)) p hp')
    simpa using hl

end
end AmericanPutConvexity.Price
