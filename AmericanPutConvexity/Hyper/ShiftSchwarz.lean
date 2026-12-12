import AmericanPutConvexity.Hyper.ShiftCore
import Mathlib.Analysis.Complex.Schwarz

/-! # Removing one real zero of a bounded analytic function in a half-plane -/
namespace AmericanPutConvexity.Hyper.Shift
open Set Metric
open scoped Topology
noncomputable section

variable {T x : ℝ} {w z : ℂ}

private def disk (T x : ℝ) (z : ℂ) := (z-x)/(z+x-2*T)
private def half (T x : ℝ) (w : ℂ) := T + ((x:ℂ)-T) * ((1+w)/(1-w))

private theorem disk_den (hx : T < x) (hz : T < z.re) :
    z + x - 2*T ≠ (0:ℂ) := by
  have hp : 0 < (z + x - 2*T).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, mul_zero, sub_zero]
    linarith
  exact fun he => hp.ne' (by rw [he,Complex.zero_re])

private theorem disk_mem (hx : T < x) (hz : T < z.re) :
    disk T x z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right, disk, norm_div, div_lt_one (norm_pos_iff.mpr (disk_den hx hz)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, zero_mul, sub_zero, add_zero]
  nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hz)]

private theorem half_den (hw : w ∈ ball (0:ℂ) 1) : 1-w ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he] at hw
  simp at hw

private theorem half_mem (hx : T < x) (hw : w ∈ ball (0:ℂ) 1) :
    T < (half T x w).re := by
  have hn : ‖w‖ < 1 := by simpa [mem_ball] using hw
  have hsq : w.re * w.re + w.im * w.im < 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hp : 0 < ((1+w)/(1-w)).re := by
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.mpr (half_den hw))
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    nlinarith
  simp only [half, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, sub_zero, zero_mul]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hx) hp)

private theorem half_disk (hx : T < x) (hz : T < z.re) : half T x (disk T x z) = z := by
  have hd := disk_den hx hz
  have hn := half_den (disk_mem hx hz)
  unfold half
  rw [← eq_sub_iff_add_eq', ← mul_div_assoc, div_eq_iff hn]
  have heq : disk T x z * (z+x-2*T) = z-x := div_mul_cancel₀ _ hd
  linear_combination heq

/-- Extract one half-plane Blaschke factor while preserving the bound, including
at its zero. On the disk this is the removable difference quotient at zero. -/
theorem schwarz_half {G : ℂ → ℂ} {T M : ℝ} (ha : AnalyticOnNhd ℂ G {z | T < z.re})
    (hM : 0 < M) (hb : ∀ z : ℂ, T < z.re → ‖G z‖ ≤ M) {x : ℝ}
    (hx : T < x) (hz : G x = 0) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | T < z.re} ∧
    (∀ z : ℂ, T < z.re → ‖H z‖ ≤ M) ∧
    ∀ y : ℝ, T < y → G y = ((y-x)/(y+x-2*T):ℝ) * H y := by
  let F := G ∘ half T x
  have h0 : F 0 = 0 := by simpa [F, half] using hz
  have hF : DifferentiableOn ℂ F (ball 0 1) := by
    intro w hw
    have hp : AnalyticAt ℂ (half T x) w :=
      analyticAt_const.add (analyticAt_const.mul
        ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
          (half_den hw)))
    exact ((ha _ (half_mem hx hw)).comp hp).differentiableAt.differentiableWithinAt
  have hm : MapsTo F (ball 0 1) (closedBall (F 0) M) := by
    intro w hw
    rw [h0, mem_closedBall, dist_zero_right]
    exact hb _ (half_mem hx hw)
  have hD := (Complex.differentiableOn_dslope (ball_mem_nhds (0:ℂ) zero_lt_one)).mpr hF
  refine ⟨dslope F 0 ∘ disk T x, ?_, ?_, ?_⟩
  · intro z hz'
    have hq : AnalyticAt ℂ (disk T x) z :=
      (analyticAt_id.sub analyticAt_const).div
        ((analyticAt_id.add analyticAt_const).sub analyticAt_const) (disk_den hx hz')
    exact (hD.analyticOnNhd isOpen_ball _ (disk_mem hx hz')).comp hq
  · intro z hz'
    have h := Complex.norm_dslope_le_div_of_mapsTo_ball hF hm (disk_mem hx hz')
    exact h.trans (div_le_self hM.le le_rfl)
  · intro y hy
    have h := sub_smul_dslope F 0 (disk T x y)
    rw [h0, sub_zero, sub_zero, smul_eq_mul, show F (disk T x y) = G y by
      unfold F; rw [Function.comp_apply, half_disk hx (show T < (y:ℂ).re from hy)]] at h
    rw [← h, Function.comp_apply, disk]
    push_cast
    rfl

end
end AmericanPutConvexity.Hyper.Shift
