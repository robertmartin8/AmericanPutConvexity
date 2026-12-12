import AmericanPutConvexity.Hyper.ShiftCore

/-! # Translating a spectrum and bounding the resulting Laplace transform -/

namespace AmericanPutConvexity.Hyper.Shift
open Filter Set MeasureTheory Packet PowerSeries
open scoped Topology
noncomputable section

variable {f w : ℝ → ℂ} {T S ρ s : ℝ} {A : ℂ} {a : PowerSeries ℂ}

private theorem shifted_rep (hf : Rep T ρ f w) (hs : T ≤ S+s) :
    Rep S ρ (fun t => f (t+s)) (tilt s w) := by
  have hmul (t : ℝ) : tilt t (tilt s w) = tilt (t+s) w := by
    funext x
    rw [tilt,tilt,tilt,← mul_assoc,← Complex.exp_add, Complex.ofReal_add, neg_add, add_mul]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · have hw := hf.cont
    unfold tilt
    fun_prop
  · intro x hx
    rw [tilt,hf.below x hx,mul_zero]
  · intro t ht
    rw [hmul]
    exact hf.int _ (hs.trans_lt (by linarith))
  · obtain ⟨R,hR⟩ := eventually_atTop.mp hf.tail
    filter_upwards [eventually_ge_atTop (R-s)] with t ht
    rw [hR _ (by linarith)]
    change (∫ x, tilt (t+s) w x) = ∫ x, tilt t (tilt s w) x
    rw [hmul]

private theorem shifted_modes {n : ℕ} (hw : Modes ρ A w a n) (s : ℝ) :
    Modes ρ A (tilt s w) (rescale (scale ρ s : ℂ) a) n := by
  let P (z : ℂ) := Complex.exp (-(s:ℂ)*z)
  have ht {E : Set ℝ} {χ : ℝ → ℂ} (hc : Test E χ) : Test E (fun x => χ x * P x) :=
    hc.mul_analytic (P := P) (fun _ _ => (analyticAt_const.mul analyticAt_id).cexp)
  have he (χ : ℝ → ℂ) : wave (tilt s w) χ = wave w (fun x => χ x * P x) := by
    funext y
    simp only [wave,tilt,P,mul_assoc]
  constructor
  · intro j hj hjn χ hc
    have hp : P (((j:ℝ)*ρ : ℝ) : ℂ) = (scale ρ s : ℂ)^j := by
      unfold P scale
      rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]
      push_cast
      congr 1
      ring
    have h := hw.peak j hj hjn _ (ht hc)
    unfold limit at h ⊢
    rw [hp] at h
    rw [he, coeff_rescale,show A^j * ((scale ρ s:ℂ)^j * coeff j a) * χ (j*ρ) =
      A^j * coeff j a * (χ (j*ρ) * (scale ρ s:ℂ)^j) by ring]
    exact h
  · intro j hj hjn χ hc p hp
    unfold limit
    rw [he]
    exact hw.away j hj hjn _ (ht hc) p hp

/-- Translation in maturity becomes a rescaling of the formal mode variable. -/
theorem shifted (hf : Rep T ρ f w) (ha : coeff 0 a = 0) (hw : ∀ n, Modes ρ A w a n)
    (hs : T ≤ S+s) :
    Represents S ρ A (fun t => f (t+s)) (rescale (scale ρ s : ℂ) a) := by
  refine Or.inr ⟨tilt s w, shifted_rep hf hs, ?_, fun n => shifted_modes (hw n) s⟩
  rw [coeff_rescale,ha,mul_zero]

/-- The positive support cutoff gives a single bound throughout a smaller half-plane. -/
theorem hardy_of_represents (hr : 0 < ρ) (hf : Represents T ρ A f a) : Hardy (T+1) f := by
  rcases hf with ⟨rfl,_⟩ | ⟨w,hw,_,_⟩
  · exact ⟨fun _ => 1,analyticOnNhd_const,⟨1,fun _ _ => (norm_one (α := ℂ)).le⟩,
      Eventually.of_forall fun _ => rfl⟩
  have ht := lt_add_one T
  refine ⟨lap w,fun z hz => hw.toSpectrum.analytic (ht.trans hz),
    ⟨∫ x, ‖tilt (T+1) w x‖,?_⟩,hw.tail⟩
  intro z hz
  apply (hw.toSpectrum.abs_le (z := z) rfl).trans
  apply integral_mono (hw.int _ (ht.trans hz)).norm (hw.int _ ht).norm
  intro x
  rcases lt_or_ge x ρ with hx|hx
  · simp [tilt,hw.below x hx]
  simp only [tilt,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz.le) (hr.le.trans hx)))
    (norm_nonneg _)

end
end AmericanPutConvexity.Hyper.Shift
