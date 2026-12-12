import AmericanPutConvexity.Hyper.SharpEdge
import AmericanPutConvexity.Geometry.UniformGrid

/-! # The critical moment and two-sided real square-root bounds -/
namespace AmericanPutConvexity.Hyper
open Geometry Stopping MeasureTheory Set
noncomputable section
variable {k h t w : ℝ}

def criticalWeight (k h t : ℝ) := Real.exp (speed k h ^ 2 * t) *
    (canonicalLogBoundary k h t - Real.log (floorPrice k h))

private theorem critical_bounds (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    0 < criticalWeight k h t ∧ criticalWeight k h t ≤ gapUpperConst k h ∧
      criticalWeight k h t ≤ gapUpperConst k h * t ^ (-(3/2:ℝ)) := by
  have hc := gapUpperConst_pos k h
  refine ⟨mul_pos (Real.exp_pos _) (sub_pos.mpr (log_floor_strict hk hh ht)),?_⟩
  have hm := mul_le_mul_of_nonneg_left (canonical_gap_sandwich hk hh ht).2
    (Real.exp_pos (speed k h ^ 2 * t)).le
  have hb : criticalWeight k h t ≤ gapUpperConst k h * (1+t)^(-(3/2:ℝ)) := by
    apply hm.trans_eq
    rw [tailScale,mul_left_comm,← Real.exp_add, Real.rpow_def_of_pos (by positivity)]
    ring_nf
  refine ⟨hb.trans ?_,hb.trans ?_⟩
  · exact mul_le_of_le_one_right hc.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)) hc.le

theorem canonical_critical_integrable (hk : 0 < k) (hh : 0 ≤ h) :
    IntegrableOn (criticalWeight k h) (Ioi 0) := by
  have hb : Measurable (canonicalLogBoundary k h) :=
    (canonicalStockBoundary_antitone hk.le).measurable.log
  have hm : Measurable (criticalWeight k h) := by unfold criticalWeight; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · refine Integrable.mono' (integrableOn_const (C := gapUpperConst k h) (by simp))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (critical_bounds hk hh ht.1).1.le]
    exact (critical_bounds hk hh ht.1).2.1
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt
      (by norm_num : -(3/2:ℝ) < -1) zero_lt_one).const_mul (gapUpperConst k h))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := zero_lt_one.trans (show 1 < t from ht)
    rw [Real.norm_of_nonneg (critical_bounds hk hh hp).1.le]
    exact (critical_bounds hk hh hp).2.2

private def loss (k h w t : ℝ) :=
  (1-Real.exp (-(w^2)*t)) * criticalWeight k h t

private theorem loss_bounds (hk : 0 < k) (hh : 0 ≤ h) (w : ℝ) (ht : 0 < t) :
    0 ≤ loss k h w t ∧ loss k h w t ≤ criticalWeight k h t ∧
      loss k h w t ≤ (gapUpperConst k h * w^2) * t ^ (-(1/2:ℝ)) := by
  obtain ⟨hp,_,hb⟩ := critical_bounds hk hh ht
  have he := Real.exp_le_one_iff.mpr (show -(w^2)*t ≤ 0 by nlinarith [sq_nonneg w])
  refine ⟨mul_nonneg (sub_nonneg.mpr he) hp.le,
    mul_le_of_le_one_left hp.le (by linarith [Real.exp_pos (-(w^2)*t)]),?_⟩
  have hu : 1-Real.exp (-(w^2)*t) ≤ w^2*t := by linarith [Real.add_one_le_exp (-(w^2)*t)]
  apply (mul_le_mul hu hb hp.le (by positivity)).trans_eq
  rw [show -(1/2:ℝ) = 1 + -(3/2:ℝ) by norm_num,Real.rpow_add ht,Real.rpow_one]
  ring

private theorem loss_integrable (hk : 0 < k) (hh : 0 ≤ h) (w : ℝ) :
    IntegrableOn (loss k h w) (Ioi 0) := by
  have hi := canonical_critical_integrable hk hh
  apply Integrable.mono' hi
  · unfold loss
    exact (show Measurable (fun t => 1-Real.exp (-(w^2)*t)) by fun_prop).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (loss_bounds hk hh w ht).1]
  exact (loss_bounds hk hh w ht).2.1

private theorem loss_eq (hk : 0 < k) (hh : 0 ≤ h) (w : ℝ) :
    ‖rateTransform 0 (logGap k h) ((speed k h : ℂ)^2) -
      rateTransform 0 (logGap k h) ((speed k h : ℂ)^2 - (w:ℂ)^2)‖ =
    ∫ t in Ioi 0, loss k h w t := by
  have h0 : rateKernel (logGap k h) ((speed k h : ℂ)^2) =
      fun t => (criticalWeight k h t : ℂ) := by
    ext1 t
    simp only [rateKernel,logGap,logPrice,criticalWeight,Complex.ofReal_mul,
      Complex.ofReal_exp,Complex.ofReal_pow,Complex.ofReal_sub]
  have h1 : rateKernel (logGap k h) ((speed k h : ℂ)^2 - (w:ℂ)^2) =
      fun t => ((criticalWeight k h t - loss k h w t : ℝ) : ℂ) := by
    ext1 t
    rw [loss,show criticalWeight k h t - (1-Real.exp (-(w^2)*t))*criticalWeight k h t =
      Real.exp (-(w^2)*t)*criticalWeight k h t by ring]
    rw [Complex.ofReal_mul,← congrFun h0 t]
    simp only [rateKernel,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.ofReal_pow,← mul_assoc,← Complex.exp_add]
    ring_nf
  have hpos : 0 ≤ ∫ t in Ioi 0, loss k h w t :=
    setIntegral_nonneg measurableSet_Ioi (fun _ ht => (loss_bounds hk hh w ht).1)
  rw [rateTransform,rateTransform,h0,h1]
  simp only [integral_complex_ofReal]
  rw [
    integral_sub (canonical_critical_integrable hk hh) (loss_integrable hk hh w),
    ← Complex.ofReal_sub,sub_sub_cancel,Complex.norm_real,Real.norm_of_nonneg hpos]

private theorem loss_upper (hk : 0 < k) (hh : 0 ≤ h) (hw : 0 < w) :
    (∫ t in Ioi 0, loss k h w t) ≤ 4 * gapUpperConst k h * w := by
  let L := 1 / w^2
  have hL : 0 < L := by unfold L; positivity
  have hsq : L ^ (1/2:ℝ) = 1/w := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq hw.le]
  have ha := (loss_integrable hk hh w).mono_set (show Ioc 0 L ⊆ Ioi 0 from fun _ h => h.1)
  have hb := (loss_integrable hk hh w).mono_set (Ioi_subset_Ioi hL.le)
  have ha' : IntegrableOn (fun t : ℝ => t ^ (-(1/2:ℝ))) (Ioc 0 L) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hL).mpr (by norm_num))
  have hb' := integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) hL
  rw [← Ioc_union_Ioi_eq_Ioi hL.le, setIntegral_union (s := Ioc 0 L) (t := Ioi L)
    (disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy) measurableSet_Ioi ha hb]
  apply (add_le_add (setIntegral_mono_on ha (ha'.const_mul (gapUpperConst k h * w^2))
      measurableSet_Ioc (fun _ hx => (loss_bounds hk hh w hx.1).2.2))
    (setIntegral_mono_on hb (hb'.const_mul (gapUpperConst k h)) measurableSet_Ioi
      (fun _ hx => (loss_bounds hk hh w (hL.trans hx)).2.1.trans
        (critical_bounds hk hh (hL.trans hx)).2.2))).trans_eq
  rw [integral_const_mul,integral_const_mul,← intervalIntegral.integral_of_le hL.le,
    integral_rpow (Or.inl (by norm_num)),integral_Ioi_rpow_of_lt (by norm_num) hL,
    show -(1/2:ℝ)+1 = 1/2 by norm_num,show -(3/2:ℝ)+1 = -(1/2) by norm_num,
    Real.rpow_neg hL.le, hsq, Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)]
  field_simp
  ring

/-- The transform has a finite value at the threshold and a real square-root
modulus there. This uses no assumption of a convergent Puiseux expansion. -/
theorem canonical_cusp (hk : 0 < k) (hh : 0 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℝ, 0 < w → w ≤ 1 →
      let M := rateTransform 0 (logGap k h)
      let R := (speed k h : ℂ)^2
      c*w ≤ ‖M R - M (R - (w:ℂ)^2)‖ ∧
      ‖M R - M (R - (w:ℂ)^2)‖ ≤ 4*gapUpperConst k h*w := by
  obtain ⟨c,hc,hl⟩ := canonical_weighted_floor hk hh
  have he : 0 < 1-Real.exp (-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨2*((1-Real.exp (-1))*c),by positivity,?_⟩
  intro w hw hw' M R
  unfold M R
  rw [loss_eq hk hh]
  refine ⟨?_,loss_upper hk hh hw⟩
  let L := 1/w^2
  have hL : 0 < L := by unfold L; positivity
  have h1 : 1 ≤ L := (one_le_div (by positivity : 0 < w^2)).mpr (by nlinarith)
  have hsq : L ^ (1/2:ℝ) = 1/w := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq hw.le]
  let C := (1-Real.exp (-1))*c
  have hbound (t : ℝ) (ht : t ∈ Ioi L) : C * t^(-(3/2:ℝ)) ≤ loss k h w t := by
    have hp := hL.trans ht
    have ha : 1 ≤ w^2 * t := by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < w^2)).mp (le_of_lt ht)
    have hb : c * t^(-(3/2:ℝ)) ≤ criticalWeight k h t := by
      rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),
        show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add hp,Real.rpow_one,
        ← Real.sqrt_eq_rpow,criticalWeight]
      linarith only [hl t (h1.trans (le_of_lt ht)) hp]
    unfold C loss
    rw [mul_assoc]
    exact mul_le_mul (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _)
      hb (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hi := loss_integrable hk hh w
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi 0)] loss k h w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (loss_bounds hk hh w ht).1
  apply le_trans _ (setIntegral_mono_set hi hpos
    (Filter.Eventually.of_forall (Ioi_subset_Ioi hL.le)))
  apply le_trans _ (setIntegral_mono_on
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) hL).const_mul C)
    (hi.mono_set (Ioi_subset_Ioi hL.le)) measurableSet_Ioi hbound)
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hL,
    show -(3/2:ℝ)+1 = -(1/2) by norm_num,Real.rpow_neg hL.le,hsq]
  unfold C
  simp only [one_div,inv_inv]
  exact le_of_eq (by ring)

end
end AmericanPutConvexity.Hyper
