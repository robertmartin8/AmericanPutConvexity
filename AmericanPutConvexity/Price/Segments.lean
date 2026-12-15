import AmericanPutConvexity.Price.RealDeficit

/-! # Holomorphic integration on a segment with a moving end -/

namespace AmericanPutConvexity.Price
open Hyper Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section

variable {ρ T M : ℝ} {G : ℂ → ℂ} {P : ℂ → ℂ → ℂ}

def unitMean (F : ℂ → ℝ → ℂ) (z : ℂ) := ∫ s in Ioc (0:ℝ) 1, F z s

theorem tame_mean (hρ : 0 < ρ) (ht : 0 < T) (hm : 0 < M)
    {F : ℂ → ℝ → ℂ} (hc : ∀ z : ℂ, T < z.re → Continuous (F z))
    (ha : ∀ z : ℂ, T < z.re → ∀ s, AnalyticAt ℂ (fun w => F w s) z)
    (hb : ∀ z : ℂ, T < z.re → ∀ s ∈ Ioc (0:ℝ) 1, ‖F z s‖ ≤ M*weight ρ z) :
    Tame ρ (unitMean F) := by
  have hh : DifferentiableOn ℂ (unitMean F) {z : ℂ | T < z.re} := by
    intro z hz
    have hn := right_nhds (show T < z.re from hz)
    apply DifferentiableAt.differentiableWithinAt
    apply Wall.hol_int (f := F) (integrableOn_const (C := M) measure_Ioc_lt_top.ne)
    · exact hn.mono fun w hw => (hc w hw).aestronglyMeasurable
    · filter_upwards [hn] with w hw
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hb w hw s hs).trans (mul_le_of_le_one_right hm.le (weight_le hρ (ht.trans hw)))
    · exact ⟨_,hn,Eventually.of_forall fun s w hw => (ha w hw s).differentiableAt⟩
  refine ⟨T,M,hρ,ht,hm,fun _ hz => hh.analyticAt (right_nhds hz),?_⟩
  intro z hz
  apply (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (hb z hz)).trans_eq
  simp [Real.volume_real_Ioc_of_le zero_le_one]

def segment (P : ℂ → ℂ → ℂ) (G : ℂ → ℂ) :=
  unitMean (fun z s => G z * P ((s:ℂ)*G z) z)

theorem unit_shrink {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (w : ℂ) : ‖(s:ℂ)*w‖ ≤ ‖w‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

theorem Profile.times (hp : Profile ρ P) {f : ℂ → ℂ} (hf : ∀ y, AnalyticAt ℂ f y) :
    Profile ρ (fun y z => f y * P y z) := by
  refine ⟨hp.rate,?_⟩
  intro R hR
  obtain ⟨T,M,ht,hm,h⟩ := hp.local_bound R hR
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hfc.continuousOn
  refine ⟨T,(|C|+1)*M,ht,by positivity,?_⟩
  intro z hz
  refine ⟨hfc.mul (h z hz).1,fun Y hy => ((hf _).comp hy).mul ((h z hz).2.1 Y hy),?_⟩
  intro y hy
  rw [norm_mul,mul_assoc]
  exact mul_le_mul ((hC _ (by simpa [mem_closedBall] using hy)).trans
    (by linarith [le_abs_self C])) ((h z hz).2.2 y hy) (norm_nonneg _) (by positivity)

theorem Profile.segment (hp : Profile ρ P) (ht : 0 < T) (hm : 0 < M)
    (ha : ∀ z : ℂ, T < z.re → AnalyticAt ℂ G z)
    (hb : ∀ z : ℂ, T < z.re → ‖G z‖ ≤ M) : Tame ρ (Price.segment P G) := by
  obtain ⟨U,N,hu,hn,h⟩ := hp.local_bound M hm
  refine tame_mean hp.rate (lt_max_of_lt_left ht : 0 < max T U) (mul_pos hm hn) ?_ ?_ ?_
  · intro z hz
    exact continuous_const.mul ((h z ((le_max_right _ _).trans_lt hz)).1.comp
      (Complex.continuous_ofReal.mul continuous_const))
  · intro z hz s
    have hg := ha z ((le_max_left _ _).trans_lt hz)
    exact hg.mul ((h z ((le_max_right _ _).trans_lt hz)).2.1 _ (analyticAt_const.mul hg))
  · intro z hz s hs
    have hg := hb z ((le_max_left _ _).trans_lt hz)
    rw [norm_mul,mul_assoc]
    exact mul_le_mul hg ((h z ((le_max_right _ _).trans_lt hz)).2.2 _ ((unit_shrink hs _).trans hg))
      (norm_nonneg _) hm.le

theorem Tame.static_segment (hg : Tame ρ G) {f : ℂ → ℂ} (hf : ∀ y, AnalyticAt ℂ f y) :
    Tame ρ (segment (fun y _ => f y) G) := by
  obtain ⟨T,M,h⟩ := hg
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) M).exists_bound_of_continuousOn hc.continuousOn
  have hm := h.size
  refine tame_mean h.rate h.start (show 0 < M*(|C|+1) by positivity) ?_ ?_ ?_
  · exact fun z _ => continuous_const.mul (hc.comp (Complex.continuous_ofReal.mul continuous_const))
  · exact fun z hz _ => (h.hol _ hz).mul ((hf _).comp (analyticAt_const.mul (h.hol _ hz)))
  · intro z hz s hs
    have hy := (unit_shrink hs _).trans (h.uniform hz)
    rw [norm_mul,mul_right_comm M]
    exact mul_le_mul (h.bound z hz) ((hC _ (by simpa [mem_closedBall] using hy)).trans
      (by linarith [le_abs_self C])) (norm_nonneg _) (mul_nonneg hm.le (weight_pos _ _).le)

theorem segment_real {t d : ℝ} (he : G t = d) (P : ℂ → ℂ → ℂ) :
    segment P G t = ∫ y in (0:ℝ)..d, P y t := by
  rw [segment,unitMean,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul,he,← Complex.real_smul]
  simpa only [Complex.ofReal_mul,zero_mul,one_mul] using
    intervalIntegral.smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1)
      (fun y : ℝ => P y t) d

end
end AmericanPutConvexity.Price
