import AmericanPutConvexity.Hyper.Synthesis

/-! # Detecting a genuine square-root singularity from a real-axis estimate -/

namespace AmericanPutConvexity.Hyper
open Filter
open scoped Topology

/-- An analytic function of w with a linear-size increment between w and
2w on the positive ray cannot have zero derivative at the origin. -/
theorem edge_derivative_ne {F : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (ha : AnalyticAt ℂ F 0)
    (hl : ∀ᶠ w : ℝ in 𝓝[>] (0 : ℝ), c*w ≤ ‖F w - F (↑(2*w) : ℂ)‖) :
    deriv F 0 ≠ 0 := by
  intro he
  have hd : HasDerivAt F 0 0 := by simpa only [he] using ha.differentiableAt.hasDerivAt
  have hd₂ : HasDerivAt (fun z : ℂ => F (2*z)) 0 0 := by
    have he' : HasDerivAt F 0 (2*0) := by simpa using hd
    simpa only [Function.comp_def,one_mul,mul_one,zero_mul] using
      he'.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_mul 2)
  have hp := (hd.sub hd₂).tendsto_slope
  rw [sub_zero] at hp
  have hi : Tendsto (fun w : ℝ => (w:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hw)
  have hn := (hp.comp hi).norm
  rw [norm_zero] at hn
  apply hc.not_ge
  apply ge_of_tendsto hn
  filter_upwards [hl,self_mem_nhdsWithin] with w hw hw'
  have hpos : 0 < w := hw'
  simp only [Function.comp_apply,slope_def_field, Pi.sub_apply,mul_zero,sub_self,sub_zero,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
  exact (le_div_iff₀ hpos).mpr (by simpa using hw)

/-- A nonzero derivative in the square-root coordinate prevents any
holomorphic descent to the original rate variable at the threshold. -/
theorem no_analytic_descent {F : ℂ → ℂ} {ρ : ℂ} (he : deriv F 0 ≠ 0) :
    ¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G ρ ∧
      F =ᶠ[𝓝 0] (fun w => G (ρ - w^2)) := by
  rintro ⟨G,hG,h⟩
  have h₁ : HasDerivAt (fun w : ℂ => ρ - w^2) 0 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).pow 2).const_sub ρ)
  have h₂ : DifferentiableAt ℂ G (ρ-(0:ℂ)^2) := by simpa using hG.differentiableAt
  apply he
  rw [h.deriv_eq]
  simpa [Function.comp_def] using (h₂.hasDerivAt.comp (0:ℂ) h₁).deriv

end AmericanPutConvexity.Hyper
