import AmericanPutConvexity.Hyper.Parametric
import AmericanPutConvexity.Hyper.QKernel
import AmericanPutConvexity.Hyper.Rate

/-! # Analyticity of the nonlinear transform remainder

For the actual stopping threshold the degree-n Taylor subtraction gains
n half-plane widths. Analytic parameters allow either a rate coordinate
or a local square-root coordinate at a branch point.
-/

namespace AmericanPutConvexity.Hyper
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {k h : ℝ} {x r : ℂ → ℂ} {z : ℂ}

def remainderTransform (k h : ℝ) (γ : ℂ) (n : ℕ) (r x : ℂ) : ℂ :=
  rateTransform 0 (fun t => qRem γ r (logGap k h t) n) x

theorem canonical_remainder_analytic (hk : 0 < k) (hh : 0 ≤ h) (γ : ℂ) (n : ℕ)
    (hx : AnalyticAt ℂ x z) (hr : AnalyticAt ℂ r z)
    (hz : (x z).re < ((n+1 : ℕ) : ℝ) * speed k h ^ 2) :
    AnalyticAt ℂ (fun w => remainderTransform k h γ n (r w) (x w)) z := by
  obtain ⟨L,hzL,hL⟩ := exists_between hz
  obtain ⟨B,hB,hb⟩ := power_decay hk hh 1
  obtain ⟨D,hD,hd⟩ := power_decay hk hh (n+1)
  obtain ⟨C,hC,hc⟩ := qRem_bound γ n (‖r z‖+1) B
  let U := {w | AnalyticAt ℂ x w ∧ AnalyticAt ℂ r w ∧
    (x w).re < L ∧ ‖r w‖ < ‖r z‖ + 1}
  have hu : U ∈ 𝓝 z := by
    have hx' : ContinuousAt (fun w => (x w).re) z := Complex.continuous_re.continuousAt.comp
      hx.continuousAt
    exact hx.eventually_analyticAt.and (hr.eventually_analyticAt.and
      ((hx'.eventually (gt_mem_nhds hzL)).and
        (hr.continuousAt.norm.eventually (gt_mem_nhds (by linarith)))))
  let F := fun (w : ℂ) (t : ℝ) => Complex.exp (x w * t) * qRem γ (r w) (logGap k h t) n
  have hint := (integrableOn_exp_mul_Ioi (sub_neg.mpr hL) 0).const_mul (C*D)
  apply analytic_integral_local (F := F) hu _ _ hint
  · intro w hw t ht
    have hbt : ‖logGap k h t‖ ≤ B := by
      have hp := hb t ht
      rw [pow_one] at hp
      exact hp.trans (mul_le_of_le_one_right hB
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by
          apply neg_nonpos.mpr; positivity) ht.le)))
    have hdt := hd t ht
    rw [Pi.pow_apply,norm_pow] at hdt
    have hq := (hc _ _ hw.2.2.2.le hbt).trans (mul_le_mul_of_nonneg_left hdt hC)
    unfold F
    rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    apply (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le).trans
    rw [← mul_assoc C, mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hD)
    exact Real.exp_le_exp.mpr (by nlinarith [hw.2.2.1])
  · intro t _ w hw
    exact (hw.1.mul analyticAt_const).cexp.mul
      ((qRem_analytic γ (logGap k h t) n _ (mem_univ _)).comp hw.2.1)
  · intro w _
    exact (show Continuous (fun t : ℝ => Complex.exp (x w * t)) by fun_prop).measurable.mul
      ((qRem_measurable γ (r w) n).comp (measurable_log_gap hk h))

/-- In particular the first threshold is regular in the local square-root
coordinate for every nonlinear remainder. -/
theorem canonical_remainder_at_first (hk : 0 < k) (hh : 0 ≤ h) (γ : ℂ)
    {n : ℕ} (hn : 1 ≤ n) :
    AnalyticAt ℂ (fun w => remainderTransform k h γ n (w - speed k h)
      ((speed k h : ℂ)^2 - w^2)) 0 := by
  apply canonical_remainder_analytic (x := fun w => (speed k h : ℂ)^2 - w^2)
    (r := fun w => w - speed k h) hk hh γ n
    (analyticAt_const.sub (analyticAt_id.pow 2)) (analyticAt_id.sub analyticAt_const)
  have hs := pow_pos (speed_pos hk h) 2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero, ← Complex.ofReal_pow,
    Complex.ofReal_re,Nat.cast_add,Nat.cast_one]
  nlinarith

end
end AmericanPutConvexity.Hyper
