import AmericanPutConvexity.Price.Leibniz

/-! # A Green integral supported above the same spectral threshold -/

namespace AmericanPutConvexity.Price
open Hyper Stopping Set Filter MeasureTheory
open Hyper.Wall (drift)
open scoped Topology
noncomputable section

def multiplier (k h : ℝ) (z y : ℂ) := Complex.exp (((drift k h:ℂ)-z)*y)
def field (k h : ℝ) (z : ℂ) (y t : ℝ) := multiplier k h z y * deficit k h 0 y t
def slab (k h : ℝ) (z y : ℂ) := multiplier k h z y * contact k h y
def changeRate (k h : ℝ) (z : ℂ) (y t : ℝ) :=
  multiplier k h z y *
    (deficit k h 2 y t + ((k-h-1:ℝ):ℂ) * deficit k h 1 y t - (k:ℂ)*deficit k h 0 y t)

def green (k h d : ℝ) (z : ℂ) (t : ℝ) :=
  (∫ y in (0:ℝ)..d, field k h z y t) +
    ∫ y in (0:ℝ)..realLogGap k h t, slab k h z y - field k h z y t

variable {k h t : ℝ}

theorem multiplier_analytic (k h : ℝ) (z y : ℂ) : AnalyticAt ℂ (multiplier k h z) y :=
  (analyticAt_const.mul analyticAt_id).cexp

theorem slab_analytic (k h : ℝ) (z y : ℂ) : AnalyticAt ℂ (slab k h z) y :=
  (multiplier_analytic _ _ _ _).mul ((analyticAt_const.mul
    (analyticAt_const.mul analyticAt_id).cexp).sub
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_cexp)))

theorem slab_cont (k h : ℝ) (z : ℂ) : Continuous (fun y : ℝ => slab k h z y) :=
  (continuous_iff_continuousAt.mpr (fun y => (slab_analytic k h z y).continuousAt)).comp
    Complex.continuous_ofReal

theorem mult_cont (k h : ℝ) (z : ℂ) (y s : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => multiplier k h z p.1) (y,s) :=
  (multiplier_analytic k h z y).continuousAt.comp (x := (y,s)) (f := fun p : ℝ × ℝ => (p.1:ℂ)) (by fun_prop)

theorem field_cont (hk : 0 < k) (hh : 0 ≤ h) (z : ℂ)
    (y s : ℝ) (hs : 0 < s) : ContinuousAt (Function.uncurry (field k h z)) (y,s) :=
  (mult_cont k h z y s).mul (deficit_cont hk hh hs 0 y)

theorem change_cont (hk : 0 < k) (hh : 0 ≤ h) (z : ℂ)
    (y s : ℝ) (hs : 0 < s) : ContinuousAt (Function.uncurry (changeRate k h z)) (y,s) :=
  (mult_cont k h z y s).mul
      (((deficit_cont hk hh hs 2 y).add ((continuousAt_const (y := ((k-h-1:ℝ):ℂ))).mul
        (deficit_cont hk hh hs 1 y))).sub ((continuousAt_const (y := (k:ℂ))).mul (deficit_cont hk hh hs 0 y)))

theorem contacts (hk : 0 < k) (h t : ℝ) :
    deficit k h 0 (realLogGap k h t) t = contact k h (realLogGap k h t) ∧
    deficit k h 1 (realLogGap k h t) t = slope k h (realLogGap k h t) := by
  have he : (floorPrice k h:ℂ)*Complex.exp (realLogGap k h t) =
      (Real.exp (canonicalLogBoundary k h t):ℂ) := by
    rw [← Complex.ofReal_exp,realLogGap,Real.exp_sub,Real.exp_log (floor_pos hk h),
      ← Complex.ofReal_mul,mul_div_cancel₀ _ (floor_pos hk h).ne']
  simp only [deficit,contact,slope,he,show Real.log (floorPrice k h) + realLogGap k h t =
    canonicalLogBoundary k h t by unfold realLogGap; ring,branch_contact,wall,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_neg,sub_neg_eq_add,and_self]

theorem green_rep (hk : 0 < k) (hh : 0 ≤ h) (d : ℝ) (z : ℂ) :
    ∃ T w, Packet.Rep T (speed k h^2) (green k h d z) w := by
  obtain ⟨G,hg,he⟩ := tame_wall hk hh
  let P (y u : ℂ) := multiplier k h z y * surface k h G 0 y u
  have hp : Profile (speed k h^2) P :=
    (profile_surface hk h hg 0).times (multiplier_analytic _ _ _)
  have h₀ := hp.segment (G := fun _ => (d:ℂ)) one_pos (show 0 < ‖(d:ℂ)‖+1 by positivity)
    (fun _ _ => analyticAt_const) (fun _ _ => le_add_of_nonneg_right one_pos.le)
  have h₁ := hg.static_segment (slab_analytic k h z)
  obtain ⟨U,N,hu⟩ := hg
  have h₂ := hp.segment hu.start hu.size hu.hol (fun _ hx => hu.uniform hx)
  obtain ⟨T,M,hb⟩ := h₀.add (h₁.sub h₂)
  refine ⟨T,_,hb.packet ?_⟩
  filter_upwards [he,surface_tail hk h ⟨U,N,hu⟩ he,eventually_gt_atTop (0:ℝ)] with t ht hf ht'
  have hx : G t = (realLogGap k h t:ℂ) := by
    rw [ht,realLogGap,Complex.ofReal_sub]
    rfl
  rw [segment_real (G := fun _ => (d:ℂ)) (t := t) rfl,segment_real hx,segment_real hx]
  simp only [P,hf]
  rw [green,intervalIntegral.integral_sub ((slab_cont k h z).intervalIntegrable _ _)
    ((right_slice (field_cont hk hh z) ht').intervalIntegrable _ _)]
  rfl

theorem green_dt (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) (d : ℝ) (z : ℂ) :
    HasDerivAt (green k h d z) ((∫ y in (0:ℝ)..d, changeRate k h z y t) -
      ∫ y in (0:ℝ)..realLogGap k h t, changeRate k h z y t) t := by
  have ht' (y s : ℝ) (hs : 0 < s) : HasDerivAt (field k h z y) (changeRate k h z y s) s :=
    (deficit_dt hk hh hs 0 y).const_mul _
  have hc := field_cont hk hh z
  have hd := change_cont hk hh z
  obtain ⟨_,hb⟩ := canonical_chart hk hh ht
  have hg : DifferentiableAt ℝ (realLogGap k h) t := hb.real.differentiableAt.sub_const _
  let A (y s : ℝ) := slab k h z y - field k h z y s
  have ha (y s : ℝ) (hs : 0 < s) : ContinuousAt (Function.uncurry A) (y,s) :=
    ((slab_cont k h z).continuousAt.comp continuousAt_fst).sub (hc y s hs)
  have hz : A (realLogGap k h t) t = 0 := by unfold A; rw [slab,field,(contacts hk h t).1,sub_self]
  have hf := fixed_integral ht 0 (realLogGap k h t) ha (H := fun y s => -changeRate k h z y s)
    (fun y s hs => (hd y s hs).neg) (fun y s hs => (ht' y s hs).const_sub _)
  rw [intervalIntegral.integral_neg] at hf
  rw [sub_eq_add_neg]
  exact (fixed_integral ht 0 d hc hd ht').add (moving_zero ht hg ha hz hf)

end
end AmericanPutConvexity.Price
