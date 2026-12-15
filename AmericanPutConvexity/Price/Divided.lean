import AmericanPutConvexity.Price.Source

/-! # Entire divided differences across the first spectral threshold

The quotient (F(z) - F(-z)) / (2 z) is a single-valued entire function
of z². This also covers the band containing the branch point itself.
-/

namespace AmericanPutConvexity.Price
open Filter Set
open scoped Topology
noncomputable section

def evenPart (F : ℂ → ℂ) (z : ℂ) := (dslope F 0 z + dslope F 0 (-z))/2
def divided (F : ℂ → ℂ) (u : ℂ) := evenPart F (Complex.sqrt u)

theorem root_sq (u : ℂ) : Complex.sqrt u ^ 2 = u := by
  simp only [Complex.sqrt,Complex.cpow_ofNat_inv_pow]

theorem sqrt_origin : ContinuousAt Complex.sqrt 0 := by
  have he : (fun u : ℂ => ‖Complex.sqrt u‖) = fun u : ℂ => Real.sqrt ‖u‖ := by
    funext u
    conv_rhs => rw [← root_sq u,norm_pow,Real.sqrt_sq (norm_nonneg _)]
  rw [ContinuousAt,Complex.sqrt_zero,tendsto_zero_iff_norm_tendsto_zero,he]
  simpa using (continuous_id.norm.sqrt.continuousAt (x := (0:ℂ))).tendsto

theorem divided_root (F : ℂ → ℂ) {u z : ℂ} (hz : z^2 = u) :
    divided F u = evenPart F z := by
  unfold divided
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((root_sq u).trans hz.symm) with he|he
  · rw [he]
  · rw [he]
    unfold evenPart
    rw [neg_neg,add_comm]

theorem divided_formula (F : ℂ → ℂ) {u z : ℂ} (hz : z^2 = u) (hn : z ≠ 0) :
    divided F u = (F z - F (-z))/(2*z) := by
  rw [divided_root F hz,evenPart,dslope_of_ne F hn,dslope_of_ne F (neg_ne_zero.mpr hn),
    slope_def_field,slope_def_field,sub_zero,sub_zero]
  field_simp
  ring

theorem divided_zero (F : ℂ → ℂ) : divided F 0 = deriv F 0 := by
  rw [divided,Complex.sqrt_zero,evenPart,neg_zero,dslope_same]
  ring

theorem divided_entire {F : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ F z) (u : ℂ) :
    AnalyticAt ℂ (divided F) u := by
  have hd : DifferentiableOn ℂ (dslope F 0) univ :=
    (Complex.differentiableOn_dslope univ_mem).mpr
      (fun z _ => (hf z).differentiableAt.differentiableWithinAt)
  have ha (z : ℂ) : AnalyticAt ℂ (evenPart F) z :=
    ((hd.analyticAt univ_mem).add ((hd.analyticAt univ_mem).comp
      (f := fun w : ℂ => -w) analyticAt_id.neg)).div_const
  suffices h : DifferentiableOn ℂ (divided F) univ from h.analyticAt univ_mem
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (c := (0:ℂ)) univ_mem).mp
  refine ⟨?_,(ha _).continuousAt.comp (f := Complex.sqrt) sqrt_origin⟩
  intro x hx
  have hn : x ≠ 0 := hx.2
  by_cases hs : x ∈ Complex.slitPlane
  · have hw : AnalyticAt ℂ Complex.sqrt x := analyticAt_id.cpow analyticAt_const hs
    exact ((ha _).comp hw).differentiableAt.differentiableWithinAt
  · have ht : -x ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      push Not at hs
      left
      rw [Complex.neg_re]
      have hx' : x.re ≠ 0 := fun h => hn (Complex.ext h hs.2)
      exact neg_pos.mpr (lt_of_le_of_ne hs.1 hx')
    have he : divided F = fun z => evenPart F (Complex.I*Complex.sqrt (-z)) := by
      funext z
      exact divided_root F (by rw [mul_pow,Complex.I_sq,root_sq];ring)
    have hw : AnalyticAt ℂ (fun z => Complex.I * Complex.sqrt (-z)) x :=
      analyticAt_const.mul (analyticAt_id.neg.cpow analyticAt_const ht)
    rw [he]
    exact ((ha _).comp hw).differentiableAt.differentiableWithinAt

end
end AmericanPutConvexity.Price
