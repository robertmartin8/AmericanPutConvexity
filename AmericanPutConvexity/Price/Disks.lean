import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Convergent spatial Cauchy series for a moving analytic wall

Each time differentiation consumes two spatial indices. We use Cauchy's
inequality on a finite sequence of shrinking disks. The bound keeps the
prefactor of the initial data, uniformly in the center of the disk.
-/

namespace AmericanPutConvexity.Price
open Metric Set
noncomputable section

variable {u : ℕ → ℂ → ℂ} {a : ℂ} {r M B W : ℝ}

/-- Bounds on a time disk for the Cauchy recurrence. -/
structure Disk (u : ℕ → ℂ → ℂ) (a : ℂ) (r M B : ℝ) : Prop where
  rad : 0 < r
  size : 0 ≤ M
  coeff : 0 ≤ B
  diff : ∀ n, DifferentiableOn ℂ (u n) (closedBall a (2*r))
  zero : ∀ z ∈ closedBall a (2*r), ‖u 0 z‖ ≤ M
  one : ∀ z ∈ closedBall a (2*r), ‖u 1 z‖ ≤ M
  step : ∀ n z, z ∈ closedBall a (2*r) →
    ‖u (n+2) z‖ ≤ ‖deriv (u n) z‖ + B * (‖u n z‖ + ‖u (n+1) z‖)

theorem Disk.estimate (h : Disk u a r M B) (N : ℕ) (hw : 1 ≤ W)
    (hw' : ((N:ℝ)+1)/r + B*(1+W) ≤ W^2) {z : ℂ} (hz : z ∈ closedBall a r) :
    ‖u N z‖ ≤ M * W^N := by
  have hr := h.rad
  have hm := h.size
  have hw0 : 0 < W := zero_lt_one.trans_le hw
  let δ := r / ((N:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  let R (n : ℕ) := 2*r - n*δ
  have hu (n : ℕ) : closedBall a (R n) ⊆ closedBall a (2*r) :=
    closedBall_subset_closedBall (sub_le_self _ (by positivity))
  have hstep (n : ℕ) : R (n+1) + δ = R n := by unfold R; push_cast; ring
  have hall (n : ℕ) (w : ℂ) (hx : w ∈ closedBall a (R n)) :
      ‖u n w‖ ≤ M * W^n := by
    induction n using Nat.twoStepInduction generalizing w with
    | zero => simpa using h.zero w (hu _ hx)
    | one =>
      rw [pow_one]
      exact (h.one w (hu _ hx)).trans (le_mul_of_one_le_right hm hw)
    | more n h₀ h₁ =>
      have hi : closedBall w δ ⊆ closedBall a (R n) := by
        apply closedBall_subset_closedBall'
        have := mem_closedBall.mp hx
        linarith [hstep n,hstep (n+1)]
      have hx₁ : w ∈ closedBall a (R (n+1)) := by
        apply mem_closedBall.mpr
        linarith [mem_closedBall.mp hx,hstep (n+1)]
      have hdif : DiffContOnCl ℂ (u n) (ball w δ) :=
        ((h.diff n).mono (closure_ball_subset_closedBall.trans (hi.trans (hu n)))).diffContOnCl
      have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd hdif
        (fun y hy => h₀ y (hi (sphere_subset_closedBall hy)))
      have hprev := h₀ w (hi (mem_closedBall_self hd.le))
      refine (h.step n w (hu _ hx)).trans ?_
      refine (add_le_add he (mul_le_mul_of_nonneg_left (add_le_add hprev (h₁ w hx₁))
        h.coeff)).trans ?_
      calc
        _ = M * W^n * (((N:ℝ)+1)/r + B*(1+W)) := by
          rw [pow_succ]
          unfold δ
          field_simp
        _ ≤ M * W^n * W^2 := mul_le_mul_of_nonneg_left hw' (by positivity)
        _ = _ := by rw [pow_add]; ring
  apply hall
  apply closedBall_subset_closedBall _ hz
  have he : ((N:ℝ)+1) * δ = r := mul_div_cancel₀ _ (by positivity : (N:ℝ)+1 ≠ 0)
  unfold R
  nlinarith

private lemma choose_scale (hr : 0 < r) (hB : 0 ≤ B) {J : ℝ} (hJ : 0 < J) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ N : ℕ, let W := L + (N:ℝ) / J
      ((N:ℝ)+1)/r + B*(1+W) ≤ W^2 := by
  let L := 1 + 2*B + (J+1)/r
  have hl : 1 ≤ L := by unfold L; linarith [div_pos (show 0 < J+1 by positivity) hr]
  refine ⟨L,hl,?_⟩
  intro N W
  have hw : L ≤ W := le_add_of_nonneg_right (by positivity)
  have hw1 := hl.trans hw
  have hw0 : 0 ≤ W := zero_le_one.trans hw1
  have he : (N:ℝ) ≤ J * W := by
    unfold W
    rw [mul_add,mul_div_cancel₀ _ hJ.ne']
    exact le_add_of_nonneg_left (mul_nonneg hJ.le (zero_le_one.trans hl))
  calc
    _ ≤ (W*(J+1))/r + B*(2*W) :=
      add_le_add (div_le_div_of_nonneg_right (by nlinarith) hr.le)
        (mul_le_mul_of_nonneg_left (by linarith) hB)
    _ = W * ((J+1)/r + 2*B) := by ring
    _ ≤ W * W := mul_le_mul_of_nonneg_left (by unfold L at hw; linarith) hw0
    _ = _ := (sq _).symm

/-- A common geometric majorant for the whole exponential generating
series on every bounded set of spatial arguments. -/
theorem disk_geometric (hr : 0 < r) (hB : 0 ≤ B) {Y : ℝ} (hY : 0 < Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℕ → ℂ → ℂ} {a : ℂ} {M : ℝ},
      Disk u a r M B → ∀ n : ℕ, ∀ z ∈ closedBall a r,
        ‖u n z‖ * Y^n / n.factorial ≤ M * C * (1/2:ℝ)^n := by
  let J := 2 * Y * Real.exp 1
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨L,hL,hW⟩ := choose_scale hr hB hJ
  refine ⟨Real.exp (J * L), Real.exp_pos _, ?_⟩
  intro u a M h n z hz
  let W := L + (n:ℝ)/J
  have hw : 1 ≤ W := hL.trans (le_add_of_nonneg_right (by positivity))
  have hw0 : 0 < W := zero_lt_one.trans_le hw
  have hm := h.size
  have he : Real.exp (J * W) = Real.exp (J * L) * (Real.exp 1)^n := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    unfold W
    rw [mul_add,mul_div_cancel₀ _ hJ.ne',mul_one]
  have hp := Real.pow_div_factorial_le_exp (J * W) (by positivity) n
  rw [he] at hp
  calc
    _ ≤ (M * W^n) * Y^n / n.factorial :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h.estimate n hw (hW n) hz)
        (by positivity)) (by positivity)
    _ = M * ((J*W)^n / n.factorial) * (1 / (2 * Real.exp 1))^n := by
      simp only [J,mul_pow,div_pow,one_pow]
      field_simp
    _ ≤ M * (Real.exp (J * L) * (Real.exp 1)^n) * (1 / (2 * Real.exp 1))^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hm) (by positivity)
    _ = _ := by
      rw [← mul_assoc, mul_assoc (M * _), ← mul_pow]
      congr 2
      field_simp

end
end AmericanPutConvexity.Price
