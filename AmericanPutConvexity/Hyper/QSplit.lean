import AmericanPutConvexity.Hyper.QKernel
import AmericanPutConvexity.Hyper.Rate

/-!
# Taylor splitting of the rate transform of the kernel

The integral of the remainder converges up to the next threshold.
The split as an identity of integrals is on their common half-plane.
-/

namespace AmericanPutConvexity.Hyper

open MeasureTheory Set Stopping

variable {k h : ℝ} {z : ℂ}

/-- The decay constant works for all parameters `r` in a bounded disc. -/
theorem qRem_decay (hk : 0 < k) (hh : 0 ≤ h) (γ : ℂ) (n : ℕ) (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℂ, ‖r‖ ≤ A → ∀ t > (0 : ℝ),
      ‖qRem γ r (logGap k h t) n‖ ≤
        B * Real.exp (-(((n + 1 : ℕ) : ℝ) * speed k h ^ 2) * t) := by
  obtain ⟨M, hM, hm⟩ := power_decay hk hh 1
  obtain ⟨D, hD, hd⟩ := power_decay hk hh (n + 1)
  obtain ⟨C, hC, hc⟩ := qRem_bound γ n A M
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro r hr t ht
  have hf : ‖logGap k h t‖ ≤ M := by
    have h₁ := hm t ht
    rw [pow_one, Nat.cast_one, one_mul] at h₁
    exact h₁.trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht.le)))
  have h₂ := hd t ht
  rw [Pi.pow_apply, norm_pow] at h₂
  rw [mul_assoc C]
  exact (hc r _ hr hf).trans (mul_le_mul_of_nonneg_left h₂ hC)

theorem qRem_rate_integrable (hk : 0 < k) (hh : 0 ≤ h) (γ r : ℂ) (n : ℕ)
    (hz : z.re < ((n + 1 : ℕ) : ℝ) * speed k h ^ 2) :
    IntegrableOn (rateKernel (fun t => qRem γ r (logGap k h t) n) z) (Ioi 0) := by
  obtain ⟨_, _, hb⟩ := qRem_decay hk hh γ n ‖r‖
  exact rate_integrable ((qRem_measurable γ r n).comp (measurable_log_gap hk h))
    (hb r le_rfl) hz

theorem qKernel_rate_integrable (hk : 0 < k) (hh : 0 ≤ h) (hz : z.re < speed k h ^ 2)
    (γ r : ℂ) :
    IntegrableOn (rateKernel (fun t => qKernel γ r (logGap k h t)) z) (Ioi 0) := by
  simpa [qRem] using qRem_rate_integrable hk hh γ r 0 (z := z) (by simpa using hz)

private theorem lt_multiple_speed_sq (hz : z.re < speed k h ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    z.re < (m : ℝ) * speed k h ^ 2 :=
  hz.trans_le (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hm))

theorem logGap_power_rate_integrable (hk : 0 < k) (hh : 0 ≤ h)
    (hz : z.re < speed k h ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (rateKernel (logGap k h ^ m) z) (Ioi 0) := by
  obtain ⟨_, _, hb⟩ := power_decay hk hh m
  exact rate_integrable ((measurable_log_gap hk h).pow_const m) hb
    (lt_multiple_speed_sq hz hm)

private theorem rateKernel_qKernel (k h : ℝ) (z γ r : ℂ) (n : ℕ) :
    rateKernel (fun t => qKernel γ r (logGap k h t)) z =
      fun t => (∑ m ∈ Finset.Icc 1 n, q γ r m * rateKernel (logGap k h ^ m) z t) +
        rateKernel (fun x => qRem γ r (logGap k h x) n) z t := by
  funext t
  simp only [rateKernel, qRem, Pi.pow_apply, mul_sub, Finset.mul_sum]
  simp only [mul_left_comm (q γ r _) (Complex.exp _), add_sub_cancel]

theorem qKernel_rate_split (hk : 0 < k) (hh : 0 ≤ h) (hz : z.re < speed k h ^ 2)
    (γ r : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    rateTransform 0 (fun t => qKernel γ r (logGap k h t)) z =
      rateTransform 0 (logGap k h) z +
        ∑ m ∈ Finset.Icc 2 n, q γ r m * rateTransform 0 (logGap k h ^ m) z +
        rateTransform 0 (fun t => qRem γ r (logGap k h t) n) z := by
  have hi : ∀ m ∈ Finset.Icc 1 n,
      Integrable (fun t => q γ r m * rateKernel (logGap k h ^ m) z t)
        (volume.restrict (Ioi 0)) := by
    intro m hm
    exact Integrable.const_mul
      (logGap_power_rate_integrable hk hh hz (Finset.mem_Icc.mp hm).1) _
  have hj := qRem_rate_integrable hk hh γ r n (lt_multiple_speed_sq hz (by omega))
  unfold rateTransform
  rw [rateKernel_qKernel k h z γ r n, integral_add (integrable_finsetSum _ hi) hj,
    integral_finsetSum _ hi, ← Finset.insert_Icc_add_one_left_eq_Icc hn,
    Finset.sum_insert (by simp)]
  have hq : q γ r 1 = 1 := by simp [q, weight]
  simp only [integral_const_mul, hq, one_mul, pow_one, one_add_one_eq_two]

end AmericanPutConvexity.Hyper
