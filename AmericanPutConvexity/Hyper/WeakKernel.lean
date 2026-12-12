import AmericanPutConvexity.Hyper.PickKernel

/-!
# Pairing the sine contributions across a half-period

The imaginary kernel decreases strictly on [0,A]. For the last part
of the interval pair x with A + T - x, where the derivative's sine
factor has opposite sign while the real weight is no larger.
-/

namespace AmericanPutConvexity.Hyper

open Set

variable {g v p A T : ℝ}

private noncomputable def weakWeight (g v x : ℝ) : ℝ :=
  Real.exp ((v - g) * x) * (g - (g - 1) * Real.exp x)

private theorem weakWeight_antitone (hg : 1 ≤ g) (hvg : v ≤ g) (hgv : g ≤ v + 1) :
    Antitone (weakWeight g v) := by
  have he (x : ℝ) : weakWeight g v x =
      g * Real.exp ((v - g) * x) - (g - 1) * Real.exp ((v + 1 - g) * x) := by
    rw [show (v + 1 - g) * x = (v - g) * x + x by ring, Real.exp_add, weakWeight]
    ring
  intro x y hxy
  rw [he, he]
  exact sub_le_sub
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hxy (sub_nonpos.mpr hvg))) (zero_le_one.trans hg))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hgv))) (sub_nonneg.mpr hg))

private theorem paired_sine {F q : ℝ → ℝ} (hq : Antitone q) (hp : 0 < p)
    (hA : 0 < A) (hT : A ≤ T) (hphase : p * (A + T) = 2 * Real.pi)
    (hd : ∀ x, HasDerivAt F (-q x * Real.sin (p * x)) x) :
    F T ≤ F A := by
  let S := A + T
  let H := fun x => F x - F (S - x)
  have hH (x : ℝ) :
      HasDerivAt H ((q (S - x) - q x) * Real.sin (p * x)) x := by
    have hs : Real.sin (p * (S - x)) = -Real.sin (p * x) := by
      rw [mul_sub, show p * S = 2 * Real.pi from hphase, Real.sin_two_pi_sub]
    have h := (hd x).sub ((hd (S - x)).comp x ((hasDerivAt_id' x).const_sub S))
    rw [hs, show -q x * Real.sin (p * x) -
        -q (S - x) * -Real.sin (p * x) * -1 =
        (q (S - x) - q x) * Real.sin (p * x) by ring] at h
    exact h
  have hanti : AntitoneOn H (Icc A (S / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => (hH x).continuousAt.continuousWithinAt)
      (fun x _ => (hH x).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(hH x).deriv]
    have hxs : x ≤ S - x := by linarith [hx.2]
    have hs : p * x ≤ Real.pi := by
      have hl := mul_le_mul_of_nonneg_left hx.2.le hp.le
      rw [← mul_div_assoc, show p * S = 2 * Real.pi from hphase] at hl
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hq hxs))
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos hp (hA.trans hx.1)).le hs)
  have hA' : A ≤ S / 2 := by unfold S; linarith
  have h := hanti ⟨le_rfl, hA'⟩ ⟨hA', le_rfl⟩ hA'
  dsimp only [H] at h
  rwa [show S - S / 2 = S / 2 by ring, sub_self, show S - A = T by unfold S; ring,
    sub_nonneg] at h

/-- At the frequency for which the midpoint has phase π, the imaginary
kernel is strictly negative at T and nonpositive on the whole history [0,A]. -/
theorem weak_kernel_pair (hg : 1 ≤ g) (hvg : v ≤ g) (hgv : g ≤ v + 1)
    (hp : 0 < p) (hA : 0 < A) (hT : A ≤ T) (hphase : p * (A + T) = 2 * Real.pi)
    (hm : (g - 1) * Real.exp A ≤ g) :
    (qKernel g ((p : ℂ) * Complex.I - v) T).im < 0 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ A → (qKernel g ((p : ℂ) * Complex.I - v) x).im ≤ 0 := by
  let F := fun x : ℝ => (qKernel g ((p : ℂ) * Complex.I - v) x).im
  have hd (x : ℝ) : HasDerivAt F (-weakWeight g v x * Real.sin (p * x)) x := by
    rw [weakWeight, ← neg_mul]
    exact pick_kernel_deriv g v hp x
  have he : F 0 = 0 := by simp [F, qKernel]
  have hpa : p * A ≤ Real.pi := by
    rw [mul_add] at hphase
    linarith [mul_le_mul_of_nonneg_left hT hp.le]
  have ha : StrictAntiOn F (Icc 0 A) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(hd x).deriv]
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hx.1)
      ((mul_lt_mul_of_pos_left hx.2 hp).trans_le hpa)
    have hgt : (g - 1) * Real.exp x < g := by
      rcases hg.eq_or_lt with h | h
      · simp [← h]
      · exact (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hx.2) (sub_pos.mpr h)).trans_le hm
    exact mul_neg_of_neg_of_pos
      (neg_lt_zero.mpr (mul_pos (Real.exp_pos _) (sub_pos.mpr hgt))) hs
  have hz : (0 : ℝ) ∈ Icc 0 A := ⟨le_rfl, hA.le⟩
  exact ⟨(paired_sine (weakWeight_antitone hg hvg hgv) hp hA hT hphase hd).trans_lt
    ((ha hz ⟨hA.le, le_rfl⟩ hA).trans_eq he),
    fun _ hx hxA => (ha.antitoneOn hz ⟨hx, hxA⟩ hx).trans_eq he⟩

end AmericanPutConvexity.Hyper
