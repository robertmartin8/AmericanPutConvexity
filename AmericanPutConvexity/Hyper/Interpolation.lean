import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Interpolation of exponential decay for derivatives on a real half-line. -/

namespace AmericanPutConvexity.Hyper

open Filter Asymptotics

private theorem derivative_estimate {f : ℝ → ℂ} {t h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (hf : ∀ x ≥ t, DifferentiableAt ℝ f x)
    (hf' : ∀ x ≥ t, DifferentiableAt ℝ (deriv f) x)
    (hb : ∀ x ≥ t, ‖deriv (deriv f) x‖ ≤ B) :
    h * ‖deriv f t‖ ≤ B * h * h + (‖f (t+h)‖ + ‖f t‖) := by
  have hd : ∀ x ∈ Set.Ico t (t+h), ‖deriv f x - deriv f t‖ ≤ B * h := by
    intro x hx
    exact (norm_image_sub_le_of_norm_deriv_le_segment' (f := deriv f)
      (f' := deriv (deriv f)) (a := t) (b := t+h)
      (fun y hy => (hf' y hy.1).hasDerivAt.hasDerivWithinAt)
      (fun y hy => hb y hy.1) x ⟨hx.1, hx.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hB)
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun x => f x - (x-t) • deriv f t)
      (f' := fun x => deriv f x - deriv f t)
      (fun x hx => by
        have hx' := (hf x hx.1).hasDerivAt.sub
          (((hasDerivAt_id' x).sub_const t).smul_const (deriv f t))
        rw [one_smul] at hx'
        exact hx'.hasDerivWithinAt)
      hd (t+h) ⟨by linarith, le_rfl⟩
  simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero] at he
  rw [sub_right_comm, norm_sub_rev] at he
  have htri := norm_le_norm_sub_add (h • deriv f t) (f (t+h) - f t)
  rw [norm_smul, Real.norm_of_nonneg hh.le] at htri
  exact htri.trans (add_le_add he (norm_sub_le _ _))

private abbrev Decay (f : ℝ → ℂ) (R : ℝ) :=
  f =O[atTop] (fun t : ℝ => Real.exp (-R*t))

private theorem decay_bound {f : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R) (hf : Decay f R) :
    ∃ A > 0, ∀ᶠ t in atTop, ∀ x ≥ t, ‖f x‖ ≤ A * Real.exp (-R*t) := by
  obtain ⟨A, hA, hb⟩ := hf.exists_pos
  obtain ⟨a, ha⟩ := eventually_atTop.mp hb.bound
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop a] with t ht x hx
  have h := ha x (ht.trans hx)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hR))) hA.le)

private theorem midpoint_decay {f : ℝ → ℂ} {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hf : ∀ᶠ t in atTop, DifferentiableAt ℝ f t)
    (hf' : ∀ᶠ t in atTop, DifferentiableAt ℝ (deriv f) t)
    (h₀ : Decay f R) (h₂ : Decay (deriv (deriv f)) S) :
    Decay (deriv f) ((R+S)/2) := by
  obtain ⟨A, _, ha⟩ := decay_bound hR h₀
  obtain ⟨B, hB, hb⟩ := decay_bound hS h₂
  obtain ⟨a, hreg⟩ := eventually_atTop.mp (hf.and hf')
  refine isBigO_iff.mpr ⟨B + 2*A, ?_⟩
  filter_upwards [ha, hb, eventually_ge_atTop a] with t ht hu hta
  let h := Real.exp ((S-R)/2*t)
  have hh : 0 < h := Real.exp_pos _
  have he := derivative_estimate (f := f) hh (mul_pos hB (Real.exp_pos _)).le
    (fun x hx => (hreg x (hta.trans hx)).1)
    (fun x hx => (hreg x (hta.trans hx)).2) hu
  have e₁ : Real.exp (-S*t) * h * h = Real.exp (-R*t) := by
    dsimp [h]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have e₂ : h * Real.exp (-((R+S)/2)*t) = Real.exp (-R*t) := by
    dsimp [h]
    rw [← Real.exp_add]
    congr 1
    ring
  apply le_of_mul_le_mul_left _ hh
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (he.trans (add_le_add le_rfl (add_le_add (ht _ (le_add_of_nonneg_right hh.le))
    (ht _ le_rfl)))).trans ?_
  rw [mul_assoc B, mul_assoc B, e₁, mul_left_comm h, e₂]
  exact le_of_eq (by ring)

private theorem weaker_decay {f : ℝ → ℂ} {R r : ℝ} (hlt : r ≤ R) (hf : Decay f R) :
    Decay f r := by
  refine hf.trans (isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hlt) ht

private noncomputable def rate (n : ℕ) : ℝ := n / ((n : ℝ)+2)

private theorem rate_step (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    rate (n+1) * R ≤ (R + rate n * (rate n * R)) / 2 := by
  have he : (R + rate n * (rate n * R)) / 2 - rate (n+1) * R =
      2 * R / (((n : ℝ)+2)^2 * ((n : ℝ)+3)) := by
    simp only [rate, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤
    2 * R / (((n : ℝ)+2)^2 * ((n : ℝ)+3))))

section

variable {g : ℝ → ℂ}
    (hreg : ∀ j : ℕ, ∀ᶠ t in atTop, DifferentiableAt ℝ (iteratedDeriv j g) t)
    (hbd : ∀ j : ℕ, ∃ A : ℝ, ∀ᶠ t in atTop, ‖iteratedDeriv j g t‖ ≤ A)

include hreg hbd

/-- Two applications at rate α yield one at (1+α²)/2. -/
private theorem boost_decay (n j : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hg : Decay (iteratedDeriv j g) R) :
    Decay (iteratedDeriv (j+1) g) (rate n * R) := by
  induction n generalizing j R with
  | zero =>
    obtain ⟨A, ha⟩ := hbd (j+1)
    refine isBigO_iff.mpr ⟨A, ?_⟩
    simpa [rate] using ha
  | succ n ih =>
    have hα : 0 ≤ rate n := by unfold rate; positivity
    have h₂ := ih (j+1) (mul_nonneg hα hR) (ih j hR hg)
    have hd := hreg (j+1)
    rw [iteratedDeriv_succ] at hd ⊢
    rw [iteratedDeriv_succ, iteratedDeriv_succ] at h₂
    exact weaker_decay (rate_step n R hR)
      (midpoint_decay hR (mul_nonneg hα (mul_nonneg hα hR)) (hreg j) hd hg h₂)

/-- For a smooth function with eventually bounded derivatives, exponential decay
at rate R implies decay of each fixed derivative at every smaller positive rate.
All regularity and boundedness thresholds may depend on the derivative order. -/
theorem interpolated_decay {R r : ℝ} (hg : g =O[atTop] (fun t : ℝ => Real.exp (-R*t)))
    (hr : 0 < r) (hlt : r < R) (j : ℕ) :
    iteratedDeriv j g =O[atTop] (fun t : ℝ => Real.exp (-r*t)) := by
  induction j generalizing r with
  | zero =>
    rw [iteratedDeriv_zero]
    exact weaker_decay hlt.le hg
  | succ j ih =>
    let s := (r+R)/2
    have hrs : r < s := by dsimp [s]; linarith
    have hsR : s < R := by dsimp [s]; linarith
    have hs := hr.trans hrs
    obtain ⟨n, hn⟩ := exists_nat_gt (2*r / (s-r))
    have hnr : r ≤ rate n * s := by
      have := (div_lt_iff₀ (sub_pos.mpr hrs)).mp hn
      unfold rate
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    exact weaker_decay hnr (boost_decay hreg hbd n j hs.le (ih hs hsR))

end

end AmericanPutConvexity.Hyper
