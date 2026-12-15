import AmericanPutConvexity.Price.Uniqueness
import AmericanPutConvexity.Price.PricingSeries
import AmericanPutConvexity.Geometry.TailStrict

/-! # The entire spatial extension agrees with the actual stopping price -/

namespace AmericanPutConvexity.Price
open Set Filter Stopping Hyper Geometry
open scoped Topology ContDiff
noncomputable section

variable {k h x t : ℝ} {b : ℝ → ℝ} {B : ℂ → ℂ} {u : Plane}

/-- Homogeneous uniqueness in the continuation domain. -/
theorem cauchy_unique (hk : 0 ≤ k) (hb : AntitoneOn b (Ioi 0))
    (ha : ∀ t, 0 < t → ContinuousAt b t)
    (hc : ∀ z : ℝ × ℝ, 0 < z.2 → ContinuousAt u z)
    (hv : ∀ t, 0 < t → u (b t,t) = 0)
    (hd : ∀ t, 0 < t → HasDerivAt (fun y => u (y,t)) 0 (b t))
    (hp : ∀ x t, 0 < t → b t < x → Classical k h u (x,t))
    (ht : 0 < t) (hx : b t ≤ x) : u (x,t) = 0 := by
  let w (z : ℝ × ℝ) := u (max z.1 (b z.2),z.2)
  have hleft {y s : ℝ} (hs : 0 < s) (hy : y ≤ b s) : w (y,s) = 0 := by
    simp only [w,max_eq_right hy,hv s hs]
  have hright {y s : ℝ} (hy : b s ≤ y) : w (y,s) = u (y,s) := by
    simp only [w,max_eq_left hy]
  have hw : Fits k h b w := by
    refine ⟨hleft,?_,?_⟩
    · intro y s hs hy
      rcases hy.eq_or_lt with rfl|hy
      · have hl : HasDerivWithinAt (fun y => w (y,s)) 0 (Iic (b s)) (b s) :=
          (hasDerivAt_const _ (0:ℝ)).hasDerivWithinAt.congr_of_mem
            (fun _ h => hleft hs h) (by simp)
        have hr : HasDerivWithinAt (fun y => w (y,s)) 0 (Ici (b s)) (b s) :=
          (hd s hs).hasDerivWithinAt.congr_of_mem (fun _ h => hright h) (by simp)
        have h := hl.union hr
        rw [Iic_union_Ici] at h
        exact h.hasDerivAt (by simp)
      · exact (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
          ((eventually_lt_nhds hy).mono fun z hz => hleft hs hz.le)
    · intro y s hs hy
      have h₁ : ContinuousAt (fun z : ℝ × ℝ => b z.2) (y,s) :=
        (ha s hs).comp (f := Prod.snd) continuousAt_snd
      apply (hp y s hs hy).congr
      filter_upwards [h₁.eventually_lt continuousAt_fst hy] with z hz
      exact (hright hz.le).symm
  have hcw (z : ℝ × ℝ) (hz : 0 < z.2) : ContinuousAt w z :=
    (hc (max z.1 (b z.2),z.2) hz).comp (x := z) (f := fun p : ℝ × ℝ => (max p.1 (b p.2),p.2))
      ((continuousAt_fst.max ((ha _ hz).comp (f := Prod.snd) continuousAt_snd)).prodMk_nhds
        continuousAt_snd)
  exact (hright hx).symm.trans (hw.zero hk hb hcw ht x)

theorem Chart.price (hb : Chart b t B) (k h x : ℝ) :
    Classical k h (fun z => branch k (k-h-1) b 0 z.1 z.2) (x,t) := by
  let c := k-h-1
  refine ⟨(hb.space k c 0 x).contDiffAt,(hb.dt k c 0 x).differentiableAt,?_⟩
  have hx : deriv (fun y => branch k c b 0 y t) = fun y => branch k c b 1 y t :=
    funext fun y => (hb.dx k c 0 y).deriv
  simp only [pricingOperator]
  rw [(hb.dt k c 0 x).deriv,hx,(hb.dx k c 1 x).deriv]
  unfold c
  ring

/-- The Cauchy problem at the exercise boundary determines the entire
continuation branch, without an a priori analytic continuation assumption. -/
theorem branch_eq_price (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t)
    (hx : canonicalLogBoundary k h t ≤ x) :
    branch k (k-h-1) (canonicalLogBoundary k h) 0 x t = canonicalPrice k h x t := by
  let b := canonicalLogBoundary k h
  let f (z : ℝ × ℝ) := branch k (k-h-1) b 0 z.1 z.2
  let v (z : ℝ × ℝ) := canonicalPrice k h z.1 z.2
  apply sub_eq_zero.mp
  apply cauchy_unique (u := fun z => f z - v z) (h := h) hk.le
    (canonical_strict_all hk hh).antitoneOn _ _ _ _ _ ht hx
  · intro s hs
    obtain ⟨_,ha⟩ := canonical_chart hk hh hs
    exact ha.real.continuousAt
  · intro z hz
    obtain ⟨_,ha⟩ := canonical_chart hk hh hz
    exact (ha.continuous _ _ _ z.1).sub (canonicalPrice_continuous hk.le).continuousAt
  · intro s hs
    exact sub_eq_zero.mpr ((branch_contact _ _ b 0 s).trans
      (weak_exercise_value hk hh hs le_rfl).symm)
  · intro s hs
    obtain ⟨_,ha⟩ := canonical_chart hk hh hs
    have hd := (ha.dx k (k-h-1) 0 (b s)).sub (weak_smooth_fit hk hh hs)
    rw [branch_contact,show wall k (k-h-1) b 1 s = -Real.exp (b s) from rfl,sub_self] at hd
    exact hd
  · intro y s hs hy
    obtain ⟨_,ha⟩ := canonical_chart hk hh hs
    have hz : (y,s) ∈ canonicalContinuationRegion k h :=
      ⟨hs,lt_of_le_of_ne (canonicalPrice_bounds hk.le y s).1
        (fun he => hy.not_ge ((weak_contact hk hh hs).mp he.symm))⟩
    exact (ha.price k h y).sub (Classical.of_smooth (canonicalPrice_contDiffAt hk.le hz)
      (canonicalPrice_pricingOperator hk.le hz))

end
end AmericanPutConvexity.Price
