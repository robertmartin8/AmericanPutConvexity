import AmericanPutConvexity.Hyper.HalfPlane
import AmericanPutConvexity.Hyper.VerticalShift
import AmericanPutConvexity.Hyper.VerticalFourier

/-! # A continuous signed Laplace density from a half-plane bound

This lemma uses no contour inversion hypothesis. Shift the vertical
Fourier integral first. Its support and integrability then follow from
the common bound, so classical Fourier inversion applies at the origin.
-/

namespace AmericanPutConvexity.Hyper
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def lineDensity (G : ℂ → ℂ) (u x : ℝ) :=
  (Real.exp (x*u) : ℂ) * inverseLine (lineTrace G u) x

private theorem density_integral (G : ℂ → ℂ) (u x : ℝ) :
    lineDensity G u x = (∫ y, lineTrace (HalfPlaneBound.tilt G x) u y) / (2 * Real.pi : ℂ) := by
  unfold lineDensity inverseLine
  rw [← mul_div_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold lineTrace HalfPlaneBound.tilt
  rw [Complex.ofReal_exp,← mul_assoc,← Complex.exp_add]
  push_cast
  ring_nf

namespace HalfPlaneBound
variable {G : ℂ → ℂ} {g : ℝ → ℝ} {T ρ u v : ℝ}

theorem density_eq (d : HalfPlaneBound G g T ρ) (hu : T < u) (hv : T < v) (x : ℝ) :
    lineDensity G u x = lineDensity G v x := by
  have step (a b : ℝ) (ha : T < a) (hab : a ≤ b) : lineDensity G a x = lineDensity G b x := by
    rw [density_integral,density_integral]
    congr 1
    exact vertical_shift (F := tilt G x) hab (fun _ hz => d.tilt_hol (ha.trans_le hz.1) x)
      (d.tilt_int ha x) (d.tilt_int (ha.trans_le hab) x) (d.tilt_strip ha b x)
  rcases le_total u v with h|h
  · exact step _ _ hu h
  · exact (step _ _ hv h).symm

theorem density_bound (d : HalfPlaneBound G g T ρ) (hu : T < u) (x : ℝ) :
    ‖lineDensity G u x‖ ≤ Real.exp ((x-ρ)*u) * ((∫ y, g y) / ‖(2 * Real.pi : ℂ)‖) := by
  rw [density_integral,norm_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (d.int.const_mul _)
    (Eventually.of_forall (d.tilt_bound hu x))

theorem density_support (d : HalfPlaneBound G g T ρ) (hu : T < u) {x : ℝ} (hx : x < ρ) :
    lineDensity G u x = 0 := by
  have ht := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hx))).mul_const
      ((∫ y, g y) / ‖(2 * Real.pi : ℂ)‖)
  rw [zero_mul] at ht
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop T] with v hv
  rw [d.density_eq hu hv]
  exact d.density_bound hv x

theorem density_continuous (d : HalfPlaneBound G g T ρ) (hu : T < u) :
    Continuous (lineDensity G u) :=
  Continuous.mul (by fun_prop) (inverseLine_continuous (d.trace_int hu))

theorem line_eq (d : HalfPlaneBound G g T ρ) (hu : T < u) (hv : T < v) (x : ℝ) :
    inverseLine (lineTrace G v) x = (Real.exp (-v*x) : ℂ) * lineDensity G u x := by
  rw [d.density_eq hu hv,lineDensity,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,
    show -v*x + x*v = 0 by ring,Real.exp_zero,Complex.ofReal_one,one_mul]

theorem inverse_integrable (d : HalfPlaneBound G g T ρ) (hv : T < v) :
    Integrable (inverseLine (lineTrace G v)) := by
  obtain ⟨u,hu,huv⟩ := exists_between hv
  let C := Real.exp (-ρ*u) * ((∫ y, g y) / ‖(2 * Real.pi : ℂ)‖)
  have hi : IntegrableOn (fun x => Real.exp ((u-v)*x) * C) (Ioi (ρ-1)) :=
    (integrableOn_exp_mul_Ioi (sub_neg.mpr huv) (ρ-1)).mul_const _
  apply (hi.integrable_indicator measurableSet_Ioi).mono'
    (inverseLine_continuous (d.trace_int hv)).aestronglyMeasurable
  filter_upwards with x
  rw [d.line_eq hu hv]
  by_cases h : x ∈ Ioi (ρ-1)
  · rw [indicator_of_mem h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (d.density_bound hu x) (Real.exp_pos _).le).trans_eq
    unfold C
    rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
    ring_nf
  · rw [indicator_of_notMem h,d.density_support hu (show x < ρ by have := le_of_not_gt (show ¬ x > ρ-1 from h); linarith),mul_zero,norm_zero]

theorem invert (d : HalfPlaneBound G g T ρ) (hu : T < u) (hv : T < v) :
    Integrable (fun x => (Real.exp (-v*x) : ℂ) * lineDensity G u x) ∧
    (∫ x, (Real.exp (-v*x) : ℂ) * lineDensity G u x) = G v := by
  rw [← funext (d.line_eq hu hv)]
  have hi := d.inverse_integrable hv
  exact ⟨hi,by simpa [lineTrace] using
    inverseLine_invert (d.trace_int hv) (d.trace_cont hv).continuousAt hi⟩

/-- Real restriction, with the same continuous density at every maturity. -/
theorem signed_laplace (d : HalfPlaneBound G g T ρ) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ x < ρ, w x = 0) ∧
    ∀ t : ℝ, T < t → Integrable (fun x => Real.exp (-t*x) * w x) ∧
      (∫ x, Real.exp (-t*x) * w x) = (G t).re := by
  have hu : T < T+1 := by linarith
  refine ⟨fun x => (lineDensity G (T+1) x).re,Complex.continuous_re.comp (d.density_continuous hu),
    fun x hx => by simp [d.density_support hu hx],?_⟩
  intro t ht
  obtain ⟨hi,he⟩ := d.invert hu ht
  have hr := integral_re hi
  rw [he] at hr
  constructor
  · simpa only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hi.re
  · simpa only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hr

end HalfPlaneBound
end
end AmericanPutConvexity.Hyper
