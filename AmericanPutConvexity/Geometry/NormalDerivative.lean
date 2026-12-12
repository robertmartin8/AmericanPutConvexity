import AmericanPutConvexity.Geometry.NormalLaw
import AmericanPutConvexity.Geometry.FixedHistory
import AmericanPutConvexity.Geometry.MovingCut

/-! # Differentiating the normal heat identity at a moving cutoff -/

namespace AmericanPutConvexity.Geometry
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {b J : ℝ → ℝ} {b₀ B a : ℝ}

def middleValue (ν : Measure ℝ) (b : ℝ → ℝ) (t : ℝ) :=
  ∫ s in Ioc (t/2) (t-1), oldHeatKernel (b s - b t) (t-s) ∂ν

def middleGradient (ν : Measure ℝ) (b J : ℝ → ℝ) (a t : ℝ) :=
  (∫ s in Ioc (t/2) (t-1), oldHeatKernelDt (b s - b t) (t-s) (deriv b t) ∂ν) +
    oldHeatKernel (b (t-1) - b t) 1 * (a * J (t-1))

private theorem kernel_cont {t : ℝ} (ht : ContinuousAt b t) (ht' : ContinuousAt b (t-1)) :
    ContinuousAt (Function.uncurry (fun x s => oldHeatKernel (b s-b x) (x-s))) (t,t-1) := by
  have h₁ : ContinuousAt (fun z : ℝ × ℝ => b z.1) (t,t-1) :=
    ht.comp continuousAt_fst
  have h₂ : ContinuousAt (fun z : ℝ × ℝ => b z.2) (t,t-1) :=
    ht'.comp (f := Prod.snd) (x := (t,t-1)) continuousAt_snd
  have h₃ : ContinuousAt (fun z : ℝ × ℝ => z.1-z.2) (t,t-1) :=
    continuousAt_fst.sub continuousAt_snd
  have h₄ : t - (t-1) = 1 := by ring
  exact ((h₂.sub h₁).div (h₃.mul h₃.sqrt) (by simp [h₄])).mul
    (Real.continuous_exp.continuousAt.comp (x := (t,t-1))
      (((h₂.sub h₁).pow 2).neg.div ((continuousAt_const (y := (4:ℝ))).mul h₃) (by simp [h₄])))

/-- Exact errors of the half-history approximation, including the
contribution of the moving upper endpoint. -/
theorem HeatIdentities.errors (d : HeatIdentities μ ν b J b₀ B a)
    (hm : Measurable b)
    (hb : ∀ᶠ t in atTop, DifferentiableAt ℝ b t ∧ ContinuousAt (deriv b) t)
    (hr : ∀ᶠ t in atTop, HasDerivAt (fun x => ∫ u in Ioo (0:ℝ) 1, recent b J u x)
      (∫ u in Ioo (0:ℝ) 1, deriv (recent b J u) t) t) :
    ∀ᶠ t in atTop,
      J t - past μ ν b t + a * (∫ u in Ioo (0:ℝ) 1, recent b J u t) =
        -middleValue ν b t ∧
      deriv J t - pastDt μ ν b t + a * (∫ u in Ioo (0:ℝ) 1, deriv (recent b J u) t) =
        -middleGradient ν b J a t := by
  have hs (t : ℝ) : ∀ᵐ s ∂ν.restrict (Iic (t-1)), id s ≤ t-1 ∧ |b s| ≤ B :=
    (ae_restrict_mem measurableSet_Iic).and (ae_restrict_of_ae d.wall)
  have hi : ∀ᶠ t in atTop, IntegrableOn (fun s => oldHeatKernel (b s-b t) (t-s))
      (Iic (t-1)) ν := by
    filter_upwards [late_neighbourhood hb] with t ht
    exact (fixedHistory_integrable measurable_id hm (hs t) (ht.mono fun _ h => h.1)
      ht.self_of_nhds.2).1
  filter_upwards [late_neighbourhood hb,one_earlier hb,hr,one_earlier d.density,
    late_neighbourhood d.normal,late_neighbourhood hi,eventually_ge_atTop (2:ℝ)]
      with t ht he hr' hd heq hi' ht2
  have hb' := ht.mono fun _ h => h.1
  have hc := ht.self_of_nhds.2
  have h₀ : ∀ᵐ y ∂μ, (0:ℝ) ≤ t-1 ∧ |id y| ≤ B :=
    d.initial.mono fun _ h => ⟨by linarith,h⟩
  have hinit := fixedHistory_hasDerivAt (σ := fun _ => 0) measurable_const measurable_id h₀ hb' hc
  have hp := fixedHistory_hasDerivAt measurable_id hm (hs t) hb' hc
  have hnear := fixedHistory_integrable_near measurable_id hm (hs t) hb' hc
  have hi₂ := fixedHistory_integrable measurable_id hm (hs t) hb' hc
  have hcut := moving_cut_deriv hd
    (kernel_cont hb'.self_of_nhds.continuousAt he.1.continuousAt) (hi'.and hnear) hp
  have hgrad := (((hinit.sub hcut).sub (hr'.const_mul a)).congr_of_eventuallyEq heq).deriv
  have heq' := heq.self_of_nhds
  have hc₁ := cut_integral ht2 (ν := ν)
    (f := fun s => oldHeatKernel (b s-b t) (t-s)) hi₂.1
  have hc₂ := cut_integral ht2 (ν := ν)
    (f := fun s => oldHeatKernelDt (b s-b t) (t-s) (deriv b t)) hi₂.2
  have hu : {_s : ℝ | (0:ℝ) ≤ t/2} = univ := Set.eq_univ_of_forall fun _ => by
    change (0:ℝ) ≤ t/2
    linarith
  simp only [id_eq,show t-(t-1) = 1 by ring,hc₂] at hgrad
  rw [hc₁] at heq'
  unfold past pastDt middleValue middleGradient
  rw [hu,Measure.restrict_univ,heq',hgrad]
  constructor <;> ring

end
end AmericanPutConvexity.Geometry
