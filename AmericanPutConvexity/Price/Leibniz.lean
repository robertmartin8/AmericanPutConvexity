import AmericanPutConvexity.Price.Segments

/-! # Differentiating the integral at a moving contact -/

namespace AmericanPutConvexity.Price
open Set Filter MeasureTheory Asymptotics
open scoped Topology Interval
noncomputable section

variable {t : ℝ} {F H : ℝ → ℝ → ℂ}

theorem right_slice (hc : ∀ y s, 0 < s → ContinuousAt (Function.uncurry F) (y,s))
    (ht : 0 < t) : Continuous (fun y => F y t) := by
  rw [continuous_iff_continuousAt]
  exact fun y => (hc _ _ ht).comp (f := fun x => (x,t)) (by fun_prop)

theorem fixed_integral (ht : 0 < t) (a b : ℝ)
    (hc : ∀ y s, 0 < s → ContinuousAt (Function.uncurry F) (y,s))
    (hd : ∀ y s, 0 < s → ContinuousAt (Function.uncurry H) (y,s))
    (he : ∀ y s, 0 < s → HasDerivAt (F y) (H y s) s) :
    HasDerivAt (fun s => ∫ y in a..b, F y s) (∫ y in a..b, H y t) t := by
  let S := Icc (t/2) (t+1)
  have hn : S ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht) (lt_add_one _)
  have hs {s : ℝ} (h : s ∈ S) : 0 < s := (half_pos ht).trans_le h.1
  have ha : ContinuousOn (Function.uncurry H) (uIcc a b ×ˢ S) :=
    fun p hp => (hd _ _ (hs hp.2)).continuousWithinAt
  obtain ⟨M,hm⟩ := (isCompact_uIcc.prod isCompact_Icc).exists_bound_of_continuousOn ha
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => F y s) (F' := fun s y => H y s) (bound := fun _ => M) hn ?_
    ((right_slice hc ht).intervalIntegrable a b) (right_slice hd ht).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards [lt_mem_nhds ht] with s h
    exact (right_slice hc h).aestronglyMeasurable
  · exact Eventually.of_forall fun y hy s h => hm (y,s) ⟨uIoc_subset_uIcc hy,h⟩
  · exact Eventually.of_forall fun y _ s h => he y s (hs h)

/-- If the two integrands agree at the moving end, replacing it by the
current end makes an error of smaller order than the time increment. -/
theorem moving_zero (ht : 0 < t) {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g t)
    (hc : ∀ y s, 0 < s → ContinuousAt (Function.uncurry F) (y,s))
    (hz : F (g t) t = 0) {d : ℂ}
    (he : HasDerivAt (fun s => ∫ y in (0:ℝ)..g t, F y s) d t) :
    HasDerivAt (fun s => ∫ y in (0:ℝ)..g s, F y s) d t := by
  let A (s : ℝ) := ∫ y in (0:ℝ)..g s, F y s
  let B (s : ℝ) := ∫ y in (0:ℝ)..g t, F y s
  have h : (fun s => A s - B s) =o[𝓝 t] (fun s => g s - g t) := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (g t,t), ‖F p.1 p.2‖ ≤ ε := by
      have hw : ‖Function.uncurry F (g t,t)‖ < ε := by simpa [hz] using hε
      filter_upwards [(hc _ _ ht).norm.eventually (gt_mem_nhds hw)] with p hp
      exact le_of_lt hp
    rw [nhds_prod_eq] at hn
    obtain ⟨_,hy,_,hs,hm⟩ := eventually_prod_iff.mp hn
    have hu : Tendsto (fun _ : ℝ => g t) (𝓝 t) (𝓝 (g t)) := tendsto_const_nhds
    filter_upwards [hs,(hu.uIcc hg.continuousAt.tendsto).eventually hy.smallSets,
      lt_mem_nhds ht] with s h₁ h₂ h₃
    have hcts := right_slice hc h₃
    unfold A B
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcts.intervalIntegrable 0 (g t))
      (hcts.intervalIntegrable (g t) (g s)),add_sub_cancel_left,Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      fun y hy => hm (h₂ y (uIoc_subset_uIcc hy)) h₁
  rw [hasDerivAt_iff_isLittleO]
  apply ((h.trans_isBigO hg.hasDerivAt.isBigO_sub).add
    (hasDerivAt_iff_isLittleO.mp he)).congr_left
  intro s
  change A s - B s + (B s - B t - (s-t) • d) = A s - B t - (s-t) • d
  abel

end
end AmericanPutConvexity.Price
