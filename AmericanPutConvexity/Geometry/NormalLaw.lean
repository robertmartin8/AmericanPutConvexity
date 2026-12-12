import AmericanPutConvexity.Geometry.HistorySplit

/-! # The two boundary heat identities in normalized coordinates

The initial and absorption measures include the common normalizing
constant a. The recent integral uses unscaled J and elapsed time.
Only the value identity is assumed for the normal flux.
-/

namespace AmericanPutConvexity.Geometry
open Filter MeasureTheory Set Hyper Stopping
open scoped Topology
noncomputable section

variable {μ ν : Measure ℝ} {b J δ : ℝ → ℝ} {b₀ B D a : ℝ}

structure HeatIdentities (μ ν : Measure ℝ) (b J : ℝ → ℝ) (b₀ B a : ℝ) : Prop where
  time : ∀ᵐ s ∂ν, 0 ≤ s
  initial : ∀ᵐ y ∂μ, |y| ≤ B
  moment : 0 < (∫ y, y - b₀ ∂μ) - ∫ s, b s - b₀ ∂ν
  wall : ∀ᵐ s ∂ν, |b s| ≤ B
  below : ∀ᵐ s ∂ν, b s ≤ b₀
  smooth : ∀ᶠ t in atTop, ContinuousAt (deriv J) t
  scale : 0 ≤ a
  density : ∀ᶠ t in atTop, HasDerivAt (fun y => ν.real (Iic y)) (a * J t) t
  finite : ∀ᶠ t : ℝ in atTop, IntegrableOn (fun s =>
    Real.sqrt t / Real.sqrt (t-s) * Real.exp (-((b s - b t)^2)/(4*(t-s)))) (Iio t) ν
  balance : ∀ᶠ t : ℝ in atTop, (∫ s in Iio t, Real.sqrt t / Real.sqrt (t-s) *
    Real.exp (-((b s - b t)^2)/(4*(t-s))) ∂ν) = ∫ y, Real.exp (-((y-b t)^2)/(4*t)) ∂μ
  normal : ∀ᶠ t in atTop, J t = (∫ y, oldHeatKernel (y - b t) (t-0) ∂μ) -
    (∫ s in Iic (t-1), oldHeatKernel (b s - b t) (t-s) ∂ν) -
    a * (∫ u in Ioo (0:ℝ) 1, recent b J u t)

/-- Uniform bounds in a neighbourhood of each sufficiently late time
justify differentiating the weakly singular part at fixed elapsed time. -/
theorem recent_window
    (hc : ∀ᶠ t in atTop, ContinuousAt (deriv J) t)
    (hD : 0 ≤ D)
    (h : ∀ᶠ t in atTop, 0 < δ t ∧ δ t ≤ 1 ∧
      ∀ s ∈ Icc (t-1) t, DifferentiableAt ℝ b s ∧ DifferentiableAt ℝ (deriv b) s ∧
        DifferentiableAt ℝ J s ∧ |J s| ≤ D ∧ |deriv b s| ≤ δ t ∧
        |deriv (deriv b) s| ≤ δ t * (1+|deriv J s|)) :
    ∀ᶠ t in atTop, HasDerivAt (fun x => ∫ u in Ioo (0:ℝ) 1, recent b J u x)
      (∫ u in Ioo (0:ℝ) 1, deriv (recent b J u) t) t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hc.and h)
  filter_upwards [eventually_ge_atTop (T+2)] with t ht
  have hcont : ContinuousOn (fun z => |deriv J z|) (Icc (t-2) (t+1)) :=
    continuousOn_of_forall_continuousAt fun z hz => (hT z (by linarith [hz.1])).1.abs
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show t-2 ≤ t+1 by linarith)) hcont
  apply recent_integral_hasDerivAt (B := D) (M := |deriv J r|) (δ := 1)
  filter_upwards [Ioo_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)] with x hx
  obtain ⟨_,hd,hx'⟩ := (hT x (by linarith [hx.1])).2
  have hm : ∀ s ∈ Icc (x-1) x, |deriv J s| ≤ |deriv J r| :=
    fun s hs => hr (show s ∈ Icc (t-2) (t+1) from
      ⟨by linarith [hs.1,hx.1],by linarith [hs.2,hx.2]⟩)
  refine ⟨hD,abs_nonneg _,zero_lt_one,le_rfl,fun s hs => (hx' s hs).1,
    fun s hs => (hx' s hs).2.1,fun s hs => (hx' s hs).2.2.1,fun s hs =>
    (hx' s hs).2.2.2.1,hm,fun s hs => (hx' s hs).2.2.2.2.1.trans hd,?_⟩
  intro s hs
  exact (hx' s hs).2.2.2.2.2.trans (mul_le_mul hd (by linarith [hm s hs])
    (by positivity) zero_le_one)

theorem late_neighbourhood {P : ℝ → Prop} (h : ∀ᶠ t in atTop, P t) :
    ∀ᶠ t in atTop, ∀ᶠ x in 𝓝 t, P x := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop T] with t ht
  filter_upwards [Ici_mem_nhds ht] with x hx using hT x hx

theorem one_earlier {P : ℝ → Prop} (h : ∀ᶠ t in atTop, P t) :
    ∀ᶠ t in atTop, P (t-1) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (T+1)] with t ht using hT _ (by linarith)

theorem cut_integral {t : ℝ} {f : ℝ → ℝ} (ht : 2 ≤ t)
    (h : IntegrableOn f (Iic (t-1)) ν) :
    (∫ s in Iic (t-1), f s ∂ν) =
    (∫ s in Iic (t/2), f s ∂ν) + ∫ s in Ioc (t/2) (t-1), f s ∂ν := by
  have hle : t/2 ≤ t-1 := by linarith
  rw [← Iic_union_Ioc_eq_Iic hle]
  exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    (h.mono_set (Iic_subset_Iic.mpr hle)) (h.mono_set Ioc_subset_Iic_self)

end
end AmericanPutConvexity.Geometry
