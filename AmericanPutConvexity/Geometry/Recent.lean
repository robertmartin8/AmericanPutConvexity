import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Recent history at fixed elapsed time

The derivative of the Gaussian factor times the wall increment costs at most
one. This preserves the integrable square-root singularity after differentiating.
-/

namespace AmericanPutConvexity.Geometry

open Set MeasureTheory

noncomputable section

def recent (b J : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (b (t-u)-b t) / (u * Real.sqrt u) * Real.exp (-((b (t-u)-b t)^2)/(4*u)) * J (t-u)

structure RecentBounds (b J : ℝ → ℝ) (t B M δ : ℝ) : Prop where
  B_nonneg : 0 ≤ B
  M_nonneg : 0 ≤ M
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  db : ∀ s ∈ Icc (t-1) t, DifferentiableAt ℝ b s
  d2b : ∀ s ∈ Icc (t-1) t, DifferentiableAt ℝ (deriv b) s
  dJ : ∀ s ∈ Icc (t-1) t, DifferentiableAt ℝ J s
  J_le : ∀ s ∈ Icc (t-1) t, |J s| ≤ B
  dJ_le : ∀ s ∈ Icc (t-1) t, |deriv J s| ≤ M
  db_le : ∀ s ∈ Icc (t-1) t, |deriv b s| ≤ δ
  d2b_le : ∀ s ∈ Icc (t-1) t, |deriv (deriv b) s| ≤ δ * (1+M)

variable {b J : ℝ → ℝ} {t B M δ u : ℝ}

private theorem shift_mem (t : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
    t-u ∈ Icc (t-1) t :=
  ⟨sub_le_sub_left hu1 t, sub_le_self _ hu.le⟩

private theorem increment_bound {f : ℝ → ℝ} {C : ℝ}
    (df : ∀ s ∈ Icc (t-1) t, DifferentiableAt ℝ f s)
    (bound : ∀ s ∈ Icc (t-1) t, |deriv f s| ≤ C) (hu : 0 < u) (hu1 : u ≤ 1) :
    |f (t-u) - f t| ≤ C*u := by
  have h := (convex_Icc (t-1) t).norm_image_sub_le_of_norm_deriv_le df
    (C := C) (fun s hs => by simpa only [Real.norm_eq_abs] using bound s hs)
    (right_mem_Icc.mpr (sub_le_self _ zero_le_one)) (shift_mem t hu hu1)
  simpa only [Real.norm_eq_abs, show t-u-t = -u by ring, abs_neg, abs_of_pos hu] using h

private def weight (u y : ℝ) := y * Real.exp (-(y^2)/(4*u))

private def slope (u y : ℝ) := (1-y^2/(2*u)) * Real.exp (-(y^2)/(4*u))

private theorem weight_deriv (hu : 0 < u) (y : ℝ) :
    HasDerivAt (weight u) (slope u y) y := by
  unfold weight slope
  convert! (hasDerivAt_id' y).fun_mul ((((hasDerivAt_id' y).pow 2).neg.div_const (4*u)).exp)
    using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  field_simp
  ring

private theorem weight_bound (hu : 0 < u) (y : ℝ) : |weight u y| ≤ |y| := by
  unfold weight
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

private theorem slope_bound {y : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hy : |y| ≤ u) :
    |slope u y| ≤ 1 := by
  have hsq : y^2 ≤ u := by
    nlinarith [pow_le_pow_left₀ (abs_nonneg y) hy 2, sq_abs y]
  have hl : y^2/(2*u) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  unfold slope
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sub_nonneg.mpr hl)]
  exact mul_le_one₀ (sub_le_self _ (by positivity)) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

private theorem recent_eq (b J : ℝ → ℝ) (u : ℝ) :
    recent b J u = fun s => weight u (b (s-u)-b s) * J (s-u) / (u*Real.sqrt u) := by
  funext s
  unfold recent weight
  ring

private theorem denominator_bound {N A : ℝ} (hu : 0 < u) (h : |N| ≤ A*u) :
    |N / (u * Real.sqrt u)| ≤ A / Real.sqrt u := by
  rw [abs_div, abs_of_pos (show 0 < u * Real.sqrt u by positivity)]
  field_simp
  rwa [mul_comm u A]

theorem recent_bound (h : RecentBounds b J t B M δ) (hu : 0 < u) (hu1 : u ≤ 1) :
    |recent b J u t| ≤ B*δ/Real.sqrt u := by
  rw [recent_eq]
  apply denominator_bound hu
  rw [abs_mul, mul_comm, mul_assoc]
  exact mul_le_mul (h.J_le _ (shift_mem t hu hu1))
    ((weight_bound hu _).trans (increment_bound h.db h.db_le hu hu1))
    (abs_nonneg _) h.B_nonneg

private theorem shift_deriv {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (t-u)) :
    HasDerivAt (fun s => f (s-u)) (deriv f (t-u)) t := by
  simpa only [Function.comp_def, mul_one] using
    hf.hasDerivAt.comp t ((hasDerivAt_id' t).sub_const u)

private def numeratorRate (b J : ℝ → ℝ) (u t : ℝ) : ℝ :=
  slope u (b (t-u)-b t) * (deriv b (t-u)-deriv b t) * J (t-u) +
    weight u (b (t-u)-b t) * deriv J (t-u)

private theorem recent_rate (h : RecentBounds b J t B M δ) (hu : 0 < u) (hu1 : u ≤ 1) :
    HasDerivAt (recent b J u) (numeratorRate b J u t / (u*Real.sqrt u)) t := by
  have hs := shift_mem t hu hu1
  have ht : t ∈ Icc (t-1) t := right_mem_Icc.mpr (sub_le_self _ zero_le_one)
  have hd := (shift_deriv (h.db _ hs)).fun_sub (h.db _ ht).hasDerivAt
  rw [recent_eq]
  exact (((weight_deriv hu _).comp t hd).fun_mul (shift_deriv (h.dJ _ hs))).div_const _

theorem recent_differentiableAt (h : RecentBounds b J t B M δ) (hu : 0 < u) (hu1 : u ≤ 1) :
    DifferentiableAt ℝ (recent b J u) t :=
  (recent_rate h hu hu1).differentiableAt

theorem recent_deriv_bound (h : RecentBounds b J t B M δ) (hu : 0 < u) (hu1 : u ≤ 1) :
    |deriv (recent b J u) t| ≤ (1+B)*δ*(1+M)/Real.sqrt u := by
  have hs := shift_mem t hu hu1
  have hy := increment_bound h.db h.db_le hu hu1
  have hw := (weight_bound hu _).trans hy
  have hg := slope_bound hu hu1 (hy.trans (mul_le_of_le_one_left hu.le h.δ_le))
  have hdy := increment_bound h.d2b h.d2b_le hu hu1
  rw [(recent_rate h hu hu1).deriv]
  apply denominator_bound hu
  unfold numeratorRate
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  have hδ := h.δ_pos
  have hM := h.M_nonneg
  calc
    _ ≤ 1 * (δ*(1+M)*u) * B + δ*u*M := by
      gcongr
      · exact h.J_le _ hs
      · exact h.dJ_le _ hs
    _ ≤ _ := by linarith [mul_pos hδ hu]

private theorem shift_meas {f : ℝ → ℝ}
    (df : ∀ s ∈ Icc (t-1) t, DifferentiableAt ℝ f s) :
    AEMeasurable (fun u => f (t-u)) (volume.restrict (Ioo (0:ℝ) 1)) := by
  apply ContinuousOn.aemeasurable _ measurableSet_Ioo
  intro u hu
  exact ((df _ (shift_mem t hu.1 hu.2.le)).continuousAt.comp
    (continuousAt_const.sub (continuousAt_id' u))).continuousWithinAt

private theorem weight_meas (h : RecentBounds b J t B M δ) :
    AEMeasurable (fun u => weight u (b (t-u)-b t)) (volume.restrict (Ioo (0:ℝ) 1)) ∧
    AEMeasurable (fun u => slope u (b (t-u)-b t)) (volume.restrict (Ioo (0:ℝ) 1)) := by
  have hy := (shift_meas h.db).sub (aemeasurable_const (b := b t))
  have hi : AEMeasurable (fun u : ℝ => u) (volume.restrict (Ioo (0:ℝ) 1)) := aemeasurable_id'
  have hsq := hy.pow_const (2 : ℕ)
  have he := (hsq.neg.div ((aemeasurable_const (b := (4:ℝ))).mul hi)).exp
  exact ⟨hy.mul he,
    ((aemeasurable_const (b := (1:ℝ))).sub
      (hsq.div ((aemeasurable_const (b := (2:ℝ))).mul hi))).mul he⟩

private theorem root_estimate {f : ℝ → ℝ} {C : ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioo (0:ℝ) 1)))
    (hb : ∀ u, 0 < u → u ≤ 1 → |f u| ≤ C/Real.sqrt u) :
    IntegrableOn f (Ioo (0:ℝ) 1) ∧
      (∫ u in Ioo (0:ℝ) 1, |f u|) ≤ 2*C := by
  have hg : IntegrableOn (fun x => x ^ (-(1/2):ℝ)) (Ioo (0:ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hg' := (show Integrable _ _ from hg).const_mul C
  have hmono : ∀ u ∈ Ioo (0:ℝ) 1, |f u| ≤ C * u ^ (-(1/2):ℝ) := by
    intro u hu
    rw [Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact hb u hu.1 hu.2.le
  have hfi : IntegrableOn f (Ioo (0:ℝ) 1) := by
    apply hg'.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simpa only [Real.norm_eq_abs] using hmono u hu
  refine ⟨hfi, (setIntegral_mono_on hfi.abs hg' measurableSet_Ioo hmono).trans ?_⟩
  rw [integral_const_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num)),
    Real.one_rpow, Real.zero_rpow (by norm_num)]
  exact le_of_eq (by ring)

private theorem recent_estimate (h : RecentBounds b J t B M δ) :
    IntegrableOn (fun u => recent b J u t) (Ioo (0:ℝ) 1) ∧
      (∫ u in Ioo (0:ℝ) 1, |recent b J u t|) ≤ 2*(B*δ) := by
  refine root_estimate ?_ (fun _ => recent_bound h)
  simp only [recent_eq]
  exact ((weight_meas h).1.mul (shift_meas h.dJ)).div (aemeasurable_id'.mul aemeasurable_id'.sqrt)

private theorem recent_deriv_estimate (h : RecentBounds b J t B M δ) :
    IntegrableOn (fun u => deriv (recent b J u) t) (Ioo (0:ℝ) 1) ∧
      (∫ u in Ioo (0:ℝ) 1, |deriv (recent b J u) t|) ≤ 2*((1+B)*δ*(1+M)) := by
  refine root_estimate ?_ (fun _ => recent_deriv_bound h)
  have hmeas : AEMeasurable (fun u => numeratorRate b J u t / (u*Real.sqrt u))
      (volume.restrict (Ioo (0:ℝ) 1)) := by
    obtain ⟨hw, hs⟩ := weight_meas h
    have hd : Measurable (fun u => deriv J (t-u)) :=
      (measurable_deriv J).comp (measurable_const.sub measurable_id')
    exact (((hs.mul ((shift_meas h.d2b).sub aemeasurable_const)).mul
      (shift_meas h.dJ)).add (hw.mul hd.aemeasurable)).div
        (aemeasurable_id'.mul aemeasurable_id'.sqrt)
  apply hmeas.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact (recent_rate h hu.1 hu.2.le).deriv.symm

theorem recent_integrableOn (h : RecentBounds b J t B M δ) :
    IntegrableOn (fun u => recent b J u t) (Ioo (0:ℝ) 1) :=
  (recent_estimate h).1

theorem recent_deriv_integrableOn (h : RecentBounds b J t B M δ) :
    IntegrableOn (fun u => deriv (recent b J u) t) (Ioo (0:ℝ) 1) :=
  (recent_deriv_estimate h).1

theorem integral_abs_recent_le (h : RecentBounds b J t B M δ) :
    (∫ u in Ioo (0:ℝ) 1, |recent b J u t|) ≤ 2*(B*δ) :=
  (recent_estimate h).2

theorem integral_abs_recent_deriv_le (h : RecentBounds b J t B M δ) :
    (∫ u in Ioo (0:ℝ) 1, |deriv (recent b J u) t|) ≤ 2*((1+B)*δ*(1+M)) :=
  (recent_deriv_estimate h).2

theorem abs_integral_recent_le (h : RecentBounds b J t B M δ) :
    |∫ u in Ioo (0:ℝ) 1, recent b J u t| ≤ 2*(B*δ) :=
  abs_integral_le_integral_abs.trans (integral_abs_recent_le h)

theorem abs_integral_recent_deriv_le (h : RecentBounds b J t B M δ) :
    |∫ u in Ioo (0:ℝ) 1, deriv (recent b J u) t| ≤ 2*((1+B)*δ*(1+M)) :=
  abs_integral_le_integral_abs.trans (integral_abs_recent_deriv_le h)

open scoped Topology in
/-- Uniform estimates on a neighborhood justify differentiating the recent integral
at fixed elapsed time. -/
theorem recent_integral_hasDerivAt (h : ∀ᶠ s in 𝓝 t, RecentBounds b J s B M δ) :
    HasDerivAt (fun s => ∫ u in Ioo (0:ℝ) 1, recent b J u s)
      (∫ u in Ioo (0:ℝ) 1, deriv (recent b J u) t) t := by
  have ht := h.self_of_nhds
  obtain ⟨S, hS, hs⟩ := h.exists_mem
  have hg : IntegrableOn (fun x => x ^ (-(1/2):ℝ)) (Ioo (0:ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s u => recent b J u s) (F' := fun s u => deriv (recent b J u) s)
    (μ := volume.restrict (Ioo (0:ℝ) 1)) hS ?_ (recent_integrableOn ht)
    (recent_deriv_integrableOn ht).aestronglyMeasurable ?_
    ((show Integrable _ _ from hg).const_mul ((1+B)*δ*(1+M))) ?_).2
  · exact h.mono fun _ h' => (recent_integrableOn h').aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    intro s hs'
    rw [Real.norm_eq_abs, Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact recent_deriv_bound (hs s hs') hu.1 hu.2.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact fun s hs' => (recent_differentiableAt (hs s hs') hu.1 hu.2.le).hasDerivAt

open scoped Topology in
theorem deriv_integral_recent_le (h : ∀ᶠ s in 𝓝 t, RecentBounds b J s B M δ) :
    |deriv (fun s => ∫ u in Ioo (0:ℝ) 1, recent b J u s) t| ≤ 2*((1+B)*δ*(1+M)) := by
  rw [(recent_integral_hasDerivAt h).deriv]
  exact abs_integral_recent_deriv_le h.self_of_nhds

end
end AmericanPutConvexity.Geometry
