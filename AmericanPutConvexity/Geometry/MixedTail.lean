import AmericanPutConvexity.Geometry.HeatTail
import AmericanPutConvexity.Geometry.GapRatio

/-! # Eventual positivity for any fixed sequence of positive steps

The onset of positivity can depend on the entire list. In particular
there is no uniform claim as the steps shrink or the order grows.
-/

namespace AmericanPutConvexity.Geometry
open Filter MeasureTheory Hyper Stopping
open scoped Topology
noncomputable section

def mixedDiff : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, t => f t
  | d::ds, f, t => mixedDiff ds f t - mixedDiff ds f (t+d)

def stencilFactor (ρ : ℝ) (ds : List ℝ) := (ds.map fun d => 1-Real.exp (-ρ*d)).prod

def tailWeight (ρ t : ℝ) := t * Real.sqrt t * Real.exp (ρ*t)

theorem tail_shift {ρ L : ℝ} {f : ℝ → ℝ}
    (hf : Tendsto (fun t => tailWeight ρ t * f t) atTop (𝓝 L)) (d : ℝ) :
    Tendsto (fun t => tailWeight ρ t * f (t+d)) atTop (𝓝 (Real.exp (-ρ*d) * L)) := by
  have ht : Tendsto (fun t : ℝ => t+d) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hr : Tendsto (fun t : ℝ => t/(t+d)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := d)).div_atTop ht).const_sub (1:ℝ)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ))] with t ht'
    field_simp
    ring
  have hz := (((hr.mul hr.sqrt).mul_const (Real.exp (-ρ*d))).mul (hf.comp ht))
  rw [Real.sqrt_one,one_mul,one_mul] at hz
  apply hz.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (eventually_gt_atTop (0:ℝ))]
    with t ht₀ ht₁
  simp only [Function.comp_apply,tailWeight,Real.sqrt_div ht₀.le]
  have he : Real.exp (ρ*t) = Real.exp (-ρ*d) * Real.exp (ρ*(t+d)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have hs := Real.sqrt_pos.mpr ht₁
  field_simp

theorem mixedDiff_limit {ρ L : ℝ} {f : ℝ → ℝ}
    (hf : Tendsto (fun t => tailWeight ρ t * f t) atTop (𝓝 L)) (ds : List ℝ) :
    Tendsto (fun t => tailWeight ρ t * mixedDiff ds f t) atTop (𝓝 (stencilFactor ρ ds * L)) := by
  induction ds with
  | nil => simpa [mixedDiff,stencilFactor] using hf
  | cons d ds ih =>
    have h := ih.sub (tail_shift ih d)
    simpa only [mixedDiff,stencilFactor,List.map_cons,List.prod_cons,sub_mul,
      one_mul,mul_assoc,mul_sub] using h

theorem mixedDiff_tail {ρ L : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hf : Tendsto (fun t => tailWeight ρ t * f t) atTop (𝓝 L)) (ds : List ℝ)
    (hd : ∀ d ∈ ds, 0 < d) :
    Tendsto (fun t => mixedDiff ds f t / f t) atTop (𝓝 (stencilFactor ρ ds)) ∧
      ∀ᶠ t in atTop, 0 < mixedDiff ds f t := by
  have hc : 0 < stencilFactor ρ ds := by
    apply List.prod_pos
    intro x hx
    obtain ⟨d,h,he⟩ := List.mem_map.mp hx
    rw [← he]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hρ) (hd d h)))
  have hm := mixedDiff_limit hf ds
  constructor
  · have hr := hm.div hf hL.ne'
    rw [mul_div_cancel_right₀ _ hL.ne'] at hr
    apply hr.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact mul_div_mul_left _ _ (show tailWeight ρ t ≠ 0 by unfold tailWeight; positivity)
  · filter_upwards [hm.eventually_const_lt (mul_pos hc hL),eventually_gt_atTop (0:ℝ)]
      with t ht ht'
    exact pos_of_mul_pos_right ht (by unfold tailWeight; positivity)

theorem canonical_mixed_tail {k h b₀ B a : ℝ} {μ ν : Measure ℝ} [IsFiniteMeasure μ] {J : ℝ → ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hs : TailStefan k h (canonicalLogBoundary k h) J)
    (hl : Real.log (floorPrice k h) ≤ b₀)
    (d : HeatIdentities μ ν (canonicalLogBoundary k h) J b₀ B a)
    (ds : List ℝ) (hd : ∀ x ∈ ds, 0 < x) :
    let u := fun t => canonicalLogBoundary k h t - Real.log (floorPrice k h)
    let v := fun t => canonicalStockBoundary k h t - floorPrice k h
    let C := stencilFactor (speed k h ^ 2) ds
    Tendsto (fun t => mixedDiff ds u t / u t) atTop (𝓝 C) ∧
    Tendsto (fun t => mixedDiff ds v t / v t) atTop (𝓝 C) ∧
    ∀ᶠ t in atTop, 0 < mixedDiff ds u t ∧ 0 < mixedDiff ds v t := by
  intro u v C
  obtain ⟨_,_,_,hp,ht⟩ := canonical_heat_tail hk hh hs hl d
  have hρ := pow_pos (speed_pos hk h) 2
  have hu : Tendsto (fun t => tailWeight (speed k h ^ 2) t * u t)
      atTop (𝓝 (gapAmplitude μ ν k h)) := ht
  have hv : Tendsto (fun t => tailWeight (speed k h ^ 2) t * v t)
      atTop (𝓝 (gapAmplitude μ ν k h * floorPrice k h)) := by
    apply (hu.mul (canonical_gap_ratio hk hh)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
    have hn := (sub_pos.mpr (log_floor_strict hk hh ht')).ne'
    unfold u v
    field_simp
  obtain ⟨he,hf⟩ := mixedDiff_tail hρ hp hu ds hd
  obtain ⟨he',hf'⟩ := mixedDiff_tail hρ (mul_pos hp (floor_pos hk h)) hv ds hd
  exact ⟨he,he',hf.and hf'⟩

end
end AmericanPutConvexity.Geometry
