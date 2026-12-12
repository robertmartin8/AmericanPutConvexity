import AmericanPutConvexity.Hyper.PickContinuation
import AmericanPutConvexity.Hyper.PickApprox
import AmericanPutConvexity.Hyper.PickNormal
import AmericanPutConvexity.Hyper.PickIntegrals
import AmericanPutConvexity.Hyper.PickShift
import AmericanPutConvexity.Hyper.PickSign
import AmericanPutConvexity.Hyper.PickStock

/-!
# Complete monotonicity fails on every tail in a low-rate regime

The argument only uses the first branch, with no assumption on the existence
of a spectral density for the exercise boundary. The positivity condition
on any translated tail is inherited from finite positive exponential sums.
-/

namespace AmericanPutConvexity.Hyper
open Set Filter MeasureTheory Stopping
open scoped Topology
noncomputable section

variable {k h T C : ℝ} {f : ℝ → ℝ}

theorem lowerPick_of_approximation {A : ℕ → ℕ → ℝ} (hb : MixtureBound A C)
    (hf : ∀ t : ℝ, 0 < t → Tendsto (fun n => mixSum A n t) atTop (𝓝 (f t))) :
    HasLowerPick f := by
  obtain ⟨P,L,hL,hLa,hP,hs,hlim⟩ := mix_normal hb
  refine ⟨P,hP,hs,?_⟩
  intro z hz hz'
  exact tendsto_nhds_unique (hlim z hz) ((mix_converges hb hf hz').mono_left hLa)

theorem CompletelyMonotoneFrom.lowerPick (hf : CompletelyMonotoneFrom f T) :
    HasLowerPick (fun t => f (T+t)) := by
  obtain ⟨_,_,hb,hg⟩ := cm_approximation hf
  exact lowerPick_of_approximation hb hg

/-- The criterion is stable under a real regular correction to the
transform. This is what allows us to pass from log stock to stock. -/
theorem no_lower_pick (hk : 0 < k) (hh : 0 ≤ h) (hphase : PickViolation k h)
    (hT : 0 ≤ T) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ t : ℝ, 0 < t → |f t| ≤ C)
    {c : ℝ} (hc : 0 < c) {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H {z | z.re < 2*speed k h ^ 2})
    (hHreal : ∀ x : ℝ, x < 2*speed k h ^ 2 → (H x).im = 0)
    (he : ∀ z : ℂ, z.re < 0 → rateTransform 0 (fun t => (f t : ℂ)) z =
       c * rateTransform 0 (logGap k h) z + H z) :
    ¬ HasLowerPick (fun t => f (T+t)) := by
  intro hcm
  obtain ⟨P,hP,hleft,hsign⟩ := pick_shift hT hf hb hcm
  obtain ⟨p,hp,hv,hviol⟩ := hphase
  let b := (p:ℂ)*Complex.I
  let x := speed k h ^ 2 + p^2
  have hx : x < 2*speed k h^2 := by unfold x; nlinarith
  have hxpos : 0 < x := by unfold x; positivity
  let w := fun t : ℝ => (t:ℂ) + b
  let Z := fun t : ℝ => pickRate k h (w t)
  have hr (t : ℝ) : (w t).re = t := by simp [w,b]
  have hi (t : ℝ) : (w t).im = p := by simp [w,b]
  have hbz : pickRate k h b = x := pick_rate_end k h p
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, Z t ∈ lowerDomain := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    change (pickRate k h (w t)).im < 0
    rw [(pick_rate_parts _ _ _).2, hr,hi]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) ht) hp
  have hw : Tendsto w (𝓝[>] 0) (𝓝 b) := by
    have hw' : Continuous w := by unfold w; fun_prop
    simpa [w, ContinuousWithinAt] using (hw'.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  have hz : Tendsto Z (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    rw [← hbz]
    exact (show ContinuousAt (pickRate k h) b by unfold pickRate; fun_prop).tendsto.comp hw
  have hg := pick_sheet_analytic hk hh (w := b)
    (hbz ▸ Complex.ofReal_ne_zero.mpr hxpos.ne') (by rw [hbz,Complex.ofReal_re]; exact hx)
  have hHx := hH (x:ℂ) (by simpa using hx)
  have hlim := ((hg.continuousAt.tendsto.comp hw).const_mul (c:ℂ)).add
    (hHx.continuousAt.tendsto.comp hz)
  have hbad := hsign x Z _ hu hz (hlim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (pick_continue hk hh hp hv hP hH
      (fun z hz hlt => (hleft z hz hlt).trans (he z hlt))
      (w := w t) (by rw [hr]; exact ht) (hi t)).symm))
  rw [Complex.add_im, hHreal x hx, add_zero, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hbad
  exact (mul_pos hc hviol).not_ge hbad

end
end AmericanPutConvexity.Hyper
