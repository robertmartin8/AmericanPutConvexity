import AmericanPutConvexity.Hyper.PacketRootGerm
import AmericanPutConvexity.Hyper.PacketRootWave

/-! # A nonzero localized Fourier coefficient at a square-root edge -/

namespace AmericanPutConvexity.Hyper.Packet
open Filter MeasureTheory Set CauchyWindow
open scoped Topology FourierTransform ContDiff
noncomputable section

private theorem root_localized {w χ : ℝ → ℂ} {a d : ℂ}
    (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ)
    (hr : ContDiff ℝ 2 (fun x => χ x * (w x - a*𝓕 edgeModel x - d*𝓕 edgeModel₂ x))) :
    Tendsto (fun y => (edgeWeight y : ℂ) * rootOsc (fun x => χ x * w x) y)
      atTop (𝓝 (a * χ 0)) := by
  let r := fun x => χ x * (w x - a*𝓕 edgeModel x - d*𝓕 edgeModel₂ x)
  let f := fun x => χ x * 𝓕 edgeModel x
  let g := fun x => χ x * 𝓕 edgeModel₂ x
  have hrc : HasCompactSupport r := hc.mul_right
    (f' := fun x => w x - a*𝓕 edgeModel x - d*𝓕 edgeModel₂ x)
  have hri : Integrable r := hr.continuous.integrable_of_hasCompactSupport hrc
  obtain ⟨hm,hi,hb,ht⟩ := edge_model_bounds
  obtain ⟨hm',hi',hb',ht'⟩ := edge_model₂_bounds
  have hf : Integrable f := root_model_int hi hc hs
  have hg : Integrable g := root_model_int hi' hc hs
  have hl := ((root_smooth_wave hrc hr).add
    ((root_model_wave hm hi hb ht hc hs).const_mul a)).add
    ((root_model_wave hm' hi' hb' ht' hc hs).const_mul d)
  rw [mul_one, mul_zero, mul_zero, add_zero, zero_add] at hl
  have he : (fun x => χ x * w x) =
      fun x => (r x + a * f x) + d * g x := by
    ext x
    dsimp only [r, f, g]
    ring
  refine hl.congr' (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [he, root_osc_add (f := fun x => r x + a * f x) (hri.add (hf.const_mul a)) (hg.const_mul d),
    root_osc_add hri (hf.const_mul a), root_osc_const, root_osc_const]
  dsimp only [f,g,r]
  ring

/-- The coefficient is common to all tests supported sufficiently near b.
For x > b the chosen square root is positive imaginary. -/
theorem root_limit {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (hd : deriv H 0 ≠ 0) (b : ℝ) :
    ∃ (C : ℂ) (δ : ℝ), C ≠ 0 ∧ 0 < δ ∧ ∀ χ, Test (Ioo (b-δ) (b+δ)) χ →
      limit (3/2) b (fun x => H (Complex.sqrt ((b:ℂ) - x))) χ (C * χ b) := by
  obtain ⟨a,d,ha,hr⟩ := root_germ hH hd
  obtain ⟨δ,hδ,hlocal⟩ := Metric.eventually_nhds_iff.mp (hr.eventually (by norm_num))
  refine ⟨a,δ,ha,hδ,?_⟩
  intro χ hχ
  let ψ := fun x => χ (x+b)
  have hψ : HasCompactSupport ψ := hχ.compact.comp_homeomorph (Homeomorph.addRight b)
  have hψd : ContDiff ℝ ∞ ψ := hχ.smooth.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => x+b) by fun_prop)
  let w := fun x : ℝ => H (Complex.sqrt (-(x:ℂ)))
  have hs : ContDiff ℝ 2 (fun x => ψ x * (w x - a*𝓕 edgeModel x - d*𝓕 edgeModel₂ x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x+b ∈ tsupport χ
    · have hx' := hχ.sub hx
      have hdist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [hx'.1, hx'.2]
      exact ((hψd.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from
        WithTop.coe_le_coe.mpr le_top)).contDiffAt).mul (hlocal hdist)
    · have hzero := notMem_tsupport_iff_eventuallyEq.mp hx
      have he : Tendsto (fun z : ℝ => z+b) (𝓝 x) (𝓝 (x+b)) :=
        (continuous_id.add continuous_const).tendsto x
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [hzero.comp_tendsto he] with z hz
      change χ (z+b) = 0 at hz
      simp only [ψ,hz,zero_mul]
  have hlim := root_localized hψ hψd hs
  rw [show ψ 0 = χ b by simp [ψ]] at hlim
  unfold limit
  refine hlim.congr' (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [mul_assoc, root_center_shift]
  rfl

end
end AmericanPutConvexity.Hyper.Packet
