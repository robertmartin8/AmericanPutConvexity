import AmericanPutConvexity.Geometry.TailContract
import AmericanPutConvexity.Geometry.TailHopf

/-!
# Left of a positive sample on a contact line

Raising the intercept places the line strictly in continuation. Its own
point and a fixed positive sample then surround each intermediate point
in the positive interval. Taking the intercept back down to contact
preserves the weak inequality.
-/

namespace AmericanPutConvexity.Geometry
open Set Filter Boundary Boundary.Comparison Stopping Hyper
open scoped Topology

private theorem intercept_continuous {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    (p : ℝ → ℝ → ℝ) (c x t : ℝ) :
    Continuous (fun e => straightDifference p k h c e x t) := by
  have hf := profile_data (β := k-h-1-c) hk.le
  have hg := profile_data (β := k-h-1+2-c) hh
  have h₁ := hf.smooth.continuous
  have h₂ := hg.smooth.continuous
  unfold straightDifference normalizedDifference price
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => (hf.pos _).ne')

theorem line_prefix_nonnegative {k h c d D t L : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    (hd : d < D) (ht : 0 < t) (hline : canonicalLogBoundary k h t = d - c*t)
    (hi : ∀ e ∈ Ioc d D, OrdConnected {x | canonicalLogBoundary k h t < x ∧
      0 < straightDifference (canonicalPrice k h) k h c e x t})
    (hpos : 0 < lineDifference (canonicalPrice k h) k h c d L t) :
    ∀ y ∈ Icc 0 L, 0 ≤ lineDifference (canonicalPrice k h) k h c d y t := by
  let p := canonicalPrice k h
  let b := d - c*t
  have hb : canonicalLogBoundary k h t = b := hline
  have hleft (e : ℝ) (he : d < e) :
      0 < straightDifference p k h c e (e - c*t) t := by
    have hx : canonicalLogBoundary k h t < e - c*t := hline.trans_lt (sub_lt_sub_right he _)
    have hc : putPayoff (e - c*t) < p (e - c*t) t :=
      lt_of_le_of_ne (canonicalPrice_bounds hk.le _ _).1
        (fun h => hx.not_ge ((weak_contact hk hh ht).mp h.symm))
    change 0 < (p (e - c*t) t - straightPrice k h c e (e - c*t) t) /
      profile (k-h-1-c) k (e - c*t + c*t - e)
    rw [(straightPrice_fit hk hh c e t).1]
    exact div_pos (sub_pos.mpr ((le_max_left _ _).trans_lt hc)) ((profile_data hk.le).pos _)
  intro y hy
  change 0 ≤ straightDifference p k h c d (y+b) t
  rcases hy.1.eq_or_lt with he | hy0
  · rw [← he,zero_add]
    have hv : p b t = 1 - Real.exp b := weak_exercise_value hk hh ht hb.ge
    change 0 ≤ (p b t - straightPrice k h c d b t) / profile (k-h-1-c) k (b + c*t - d)
    have hq : straightPrice k h c d b t = 1 - Real.exp b := (straightPrice_fit hk hh c d t).1
    rw [hv,hq,sub_self,zero_div]
  have hR : 0 < straightDifference p k h c d (L+b) t := hpos
  have hR' : ∀ᶠ e in 𝓝 d, 0 < straightDifference p k h c e (L+b) t :=
    ((intercept_continuous hk hh p c (L+b) t).tendsto d).eventually (lt_mem_nhds hR)
  apply ge_of_tendsto (((intercept_continuous hk hh p c (y+b) t).tendsto d).mono_left
    (nhdsWithin_le_nhds (s := Ioi d)))
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hd),
    nhdsWithin_le_nhds (gt_mem_nhds (lt_add_of_pos_right d hy0)),
    nhdsWithin_le_nhds hR'] with e he heD hey heR
  have hl : canonicalLogBoundary k h t < e - c*t := hline.trans_lt (sub_lt_sub_right he _)
  have hm : e - c*t ≤ y+b := by unfold b; linarith
  have hr : y+b ≤ L+b := add_le_add_left hy.2 _
  have hc := hi e ⟨he,heD.le⟩
  exact (hc.out (x := e - c*t) ⟨hl,hleft e he⟩ (y := L+b)
    ⟨(hl.trans_le hm).trans_le hr,heR⟩ (show y+b ∈ Icc (e - c*t) (L+b) from ⟨hm,hr⟩)).2.le

end AmericanPutConvexity.Geometry
