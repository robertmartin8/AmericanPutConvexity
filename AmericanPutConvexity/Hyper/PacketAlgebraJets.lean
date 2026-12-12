import AmericanPutConvexity.Hyper.PacketWindowsData
import AmericanPutConvexity.Hyper.PacketSpectrum

/-! # Time derivatives of a represented function -/
namespace AmericanPutConvexity.Hyper.Packet
open Filter Set MeasureTheory PowerSeries CauchyWindow
open scoped Topology ContDiff
noncomputable section

variable {T ρ : ℝ} {A : ℂ} {a b : PowerSeries ℂ} {f w χ : ℝ → ℂ}

private theorem test_freq {s : Set ℝ} (hχ : Test s χ) : Test s (freq χ) := by
  have hd := hχ.smooth
  refine ⟨?_, ?_, ?_⟩
  · unfold freq
    exact Complex.ofRealCLM.contDiff.neg.mul hd
  · exact HasCompactSupport.mul_left (f := fun x : ℝ => -(x:ℂ)) hχ.compact
  · exact (tsupport_mul_subset_right (f := fun x : ℝ => -(x:ℂ))).trans hχ.sub

private theorem wave_freq (w χ : ℝ → ℂ) : wave (freq w) χ = wave w (freq χ) := by
  funext y
  apply integral_congr_ae
  filter_upwards with x
  unfold freq
  ring

/-- Time differentiation multiplies each leading mode by minus its rate.
Testing against the rate times the test function preserves its support. -/
private theorem modes_deriv {N : ℕ} (hw : Modes ρ A w a N)
    (hcoeff : ∀ n : ℕ, coeff n b = -((n:ℂ)*ρ) * coeff n a) :
    Modes ρ A (freq w) b N := by
  constructor
  · intro n hn hnN χ hχ
    have hk := hw.peak n hn hnN _ (test_freq hχ)
    have he : A^n * coeff n b * χ (n*ρ) =
        A^n * coeff n a * freq χ (n*ρ) := by
      rw [hcoeff, freq]
      push_cast
      ring
    unfold limit
    rw [wave_freq, he]
    exact hk
  · intro n hn hnN χ hχ p hp
    unfold limit
    rw [wave_freq]
    exact hw.away n hn hnN _ (test_freq hχ) p hp

private theorem represents_zero : Represents T ρ A 0 0 := by
  right
  refine ⟨0, ?_, map_zero _, fun N => ?_⟩
  · refine ⟨⟨continuous_const, fun _ _ => rfl, ?_⟩, ?_⟩
    · intro t _
      unfold tilt
      simp
    · exact Eventually.of_forall fun _ => by simp [lap]
  · constructor
    · intro n _ _ χ _
      simp [limit, wave]
    · intro n _ _ χ _ p _
      simp [limit, wave]

private theorem represents_deriv (hρ : 0 < ρ) (hf : Represents T ρ A f a)
    (hcoeff : ∀ n : ℕ, coeff n b = -((n:ℂ)*ρ) * coeff n a) :
    Represents T ρ A (deriv f) b := by
  rcases hf with ⟨rfl,rfl⟩ | ⟨w,hw,_,hm⟩
  · have hb : b = 0 := by
      apply PowerSeries.ext
      intro n
      by_cases hn : n = 0 <;> simp [hcoeff, coeff_one, hn]
    have hd : deriv (1 : ℝ → ℂ) = 0 := by
      funext t
      exact deriv_const t (1:ℂ)
    rw [hd, hb]
    exact represents_zero
  · exact Or.inr ⟨freq w, Rep.deriv hρ hw, by simp [hcoeff], fun N => modes_deriv (hm N) hcoeff⟩

/-- Iterated time derivatives correspond to powers of the Euler derivative
with the negative spectral step as multiplier. -/
theorem Represents.jets (hρ : 0 < ρ) {f : ℝ → ℂ} {a : PowerSeries ℂ}
    (hf : Represents T ρ A f a) {m : ℕ} (i : Fin m) :
    Represents T ρ A (iteratedDeriv i.val f) ((-(ρ:ℂ)) ^ i.val • eulerJet a i) := by
  let J := fun j : ℕ => PowerSeries.mk fun n => (-((n:ℂ)*ρ))^j * coeff n a
  have hJ (j : ℕ) : Represents T ρ A (iteratedDeriv j f) (J j) := by
    induction j with
    | zero =>
      have h0 : J 0 = a := PowerSeries.ext fun n => by simp [J]
      rwa [iteratedDeriv_zero, h0]
    | succ j ih =>
      rw [iteratedDeriv_succ]
      apply represents_deriv hρ ih
      intro n
      simp only [J, coeff_mk, pow_succ']
      ring
  have he : (-(ρ:ℂ)) ^ i.val • eulerJet a i = J i.val := by
    apply PowerSeries.ext
    intro n
    simp only [map_smul, smul_eq_mul, eulerJet, J, coeff_mk]
    rw [← mul_neg, mul_pow]
    ring
  rw [he]
  exact hJ _

end
end AmericanPutConvexity.Hyper.Packet
