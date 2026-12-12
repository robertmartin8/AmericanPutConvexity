import AmericanPutConvexity.Hyper.CauchyWindowProjection

/-! # Angular Fourier convention and exponentially tilted Cauchy integrals -/

namespace AmericanPutConvexity.Hyper.CauchyWindow
open Filter Set MeasureTheory Complex
open scoped Topology ContDiff
noncomputable section

variable {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℂ}

def osc (Y x : ℝ) := Complex.exp (I * Y * x)

theorem angular_phase (Y x : ℝ) : phase (Y/(2*Real.pi)) x = osc Y x := by
  rw [phase,osc,K]
  congr 1
  push_cast
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

def boundary (μ : Measure ℝ) (g : ℝ → ℂ) (χ : SchwartzMap ℝ ℂ) (Y : ℝ) :=
  projection μ g χ (Y/(2*Real.pi))

/-- The sign is for an approach from the lower half-plane and the Fourier
test with positive angular frequency. -/
theorem lower_angular (χ : SchwartzMap ℝ ℂ) (hm : Measurable g) (hg : Integrable g μ) :
    (∀ Y : ℝ, Tendsto (fun e : ℝ => ∫ x : ℝ, osc Y x * χ x *
      (∫ a, g a / denom e a x ∂μ)) (𝓝[>] 0) (𝓝 (boundary μ g χ Y))) ∧
    ∀ n : ℕ, Tendsto (fun Y : ℝ => (Y:ℂ)^n *
      (boundary μ g χ Y + (2 * Real.pi * I) * ∫ a, osc Y a * χ a * g a ∂μ))
      atTop (𝓝 0) := by
  constructor
  · intro Y
    have hl := lower_limit χ hm hg (Y/(2*Real.pi))
    unfold tested at hl
    simpa only [angular_phase,boundary] using hl
  · intro n
    have hY : Tendsto (fun Y : ℝ => Y/(2*Real.pi)) atTop atTop :=
      (tendsto_div_const_atTop_of_pos (by positivity : (0:ℝ) < 2*Real.pi)).mpr tendsto_id
    have ht := ((error_rapid χ hm hg n).comp hY).const_mul ((2*(Real.pi:ℂ))^n)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards with Y
    simp only [Function.comp_apply,principal,boundary,angular_phase,K,neg_mul,sub_neg_eq_add]
    rw [← mul_assoc, ← mul_pow]
    have hs : 2 * (Real.pi:ℂ) * ((Y/(2*Real.pi) : ℝ) : ℂ) = Y := by
      have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp
    rw [hs]

def tilted (T : ℝ) (w : ℝ → ℂ) (a : ℝ) := Complex.exp (-(T:ℂ)*a) * w a

def cauchy (μ : Measure ℝ) (T : ℝ) (w : ℝ → ℂ) (x e : ℝ) :=
  Complex.exp ((T:ℂ)*(x-e*I)) * ∫ a, tilted T w a / denom e a x ∂μ

/-- Lower boundary value of the tilted Cauchy term in the transform of a
signed Laplace integral. For any compactly supported smooth test the
remainder after projection decays faster than every inverse power. -/
theorem tilted_localization (T : ℝ) {w χ : ℝ → ℂ} (hm : Measurable w)
    (hi : Integrable (tilted T w) μ)
    (hc : HasCompactSupport χ) (hd : ContDiff ℝ ∞ χ) :
    ∃ B : ℝ → ℂ, (∀ Y : ℝ,
      Tendsto (fun e : ℝ => ∫ x : ℝ, osc Y x * χ x * cauchy μ T w x e)
        (𝓝[>] 0) (𝓝 (B Y))) ∧
      ∀ n : ℕ, Tendsto (fun Y : ℝ => (Y:ℂ)^n *
        (B Y + (2*Real.pi*I) * ∫ a, osc Y a * χ a * w a ∂μ)) atTop (𝓝 0) := by
  let hT (x : ℝ) := Complex.exp ((T:ℂ)*x)
  have hχ : ContDiff ℝ ∞ (χ * hT) := hd.mul (show ContDiff ℝ ∞ hT by
    have hcast : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
    unfold hT
    fun_prop)
  have hk : HasCompactSupport (χ * hT) := hc.mul_right
  let ψ := hk.toSchwartzMap hχ
  have hm' : Measurable (tilted T w) := by unfold tilted; fun_prop
  obtain ⟨hl,hr⟩ := lower_angular ψ hm' hi
  refine ⟨boundary μ (tilted T w) ψ, ?_, ?_⟩
  · intro Y
    have ht : Tendsto (fun e : ℝ => Complex.exp (-(T:ℂ)*(e*I)))
        (𝓝[>] 0) (𝓝 1) := by
      have h := (show Continuous (fun e : ℝ => Complex.exp (-(T:ℂ)*(e*I))) by fun_prop)
      simpa using ((h.continuousAt (x:=0)).continuousWithinAt (s := Ioi 0)).tendsto
    have h := ht.mul (hl Y)
    rw [one_mul] at h
    apply h.congr'
    filter_upwards with e
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change _ * (osc Y x * (χ x * hT x) * _) = _
    rw [cauchy,mul_sub, sub_eq_add_neg,Complex.exp_add,← neg_mul]
    unfold hT
    ring
  · intro n
    apply (hr n).congr'
    filter_upwards with Y
    congr 3
    apply integral_congr_ae
    filter_upwards with a
    change osc Y a * (χ a * hT a) * tilted T w a = _
    have h : hT a * Complex.exp (-(T:ℂ)*a) = 1 := by
      unfold hT
      rw [← Complex.exp_add, neg_mul, add_neg_cancel,Complex.exp_zero]
    unfold tilted
    linear_combination (osc Y a * χ a * w a) * h

end
end AmericanPutConvexity.Hyper.CauchyWindow
