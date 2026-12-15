import AmericanPutConvexity.Price.Deficit

/-! # Identification on the real ray and the pricing equation -/

namespace AmericanPutConvexity.Price
open Hyper Stopping Set Filter
open scoped Topology
noncomputable section

variable {k h t : ℝ} {G : ℂ → ℂ}

theorem steady_sum (k h : ℝ) (j : ℕ) (x y : ℂ) :
    HasSum (fun n : ℕ => steady k h (j+n) x * (y-x)^n / (n.factorial:ℂ))
      (steady k h j y) := by
  have he := (NormedSpace.expSeries_div_hasSum_exp (-(beta k h:ℂ)*(y-x))).mul_left
    (steady k h j x)
  rw [← Complex.exp_eq_exp_ℂ,steady,mul_assoc _ (Complex.exp _) (Complex.exp _),← Complex.exp_add,
    show -(beta k h:ℂ)*x + -(beta k h:ℂ)*(y-x) = -(beta k h:ℂ)*y by ring] at he
  apply he.congr_fun
  intro n
  simp only [steady,pow_add,mul_pow]
  ring

theorem surface_eq (hk : 0 < k) (h : ℝ) (hg : AnalyticAt ℂ G t)
    (hb : Chart (canonicalLogBoundary k h) t (shifted k h G)) (j : ℕ) (y : ℝ) :
    surface k h G j y t = deficit k h j y t := by
  let l := Real.log (floorPrice k h)
  let c := k-h-1
  let b := canonicalLogBoundary k h
  have hp := (hb.normalℂ k c j ((l+y:ℝ):ℂ)).summable.hasSum
  change HasSum (fun n => cterm k c (shifted k h G) j n (l+y:ℝ) t)
    (cbranch k c (shifted k h G) j (l+y:ℝ) t) at hp
  rw [hb.cbranch] at hp
  refine HasSum.tsum_eq ((steady_sum k h j (G t) y).sub hp |>.congr_fun ?_)
  intro n
  have he : ((l+y:ℝ):ℂ) - shifted k h G t = (y:ℂ)-G t := by
    unfold shifted l
    push_cast
    ring
  rw [cterm,rowTerm,he,rows_eq hk h hg]
  unfold c
  ring

theorem surface_tail (hk : 0 < k) (h : ℝ) (hg : Tame (speed k h^2) G)
    (he : ∀ᶠ t : ℝ in atTop, G t = logGap k h t) :
    ∀ᶠ t : ℝ in atTop, ∀ j (y : ℝ), surface k h G j y t = deficit k h j y t := by
  obtain ⟨T,M,hg⟩ := hg
  obtain ⟨U,hu⟩ := eventually_atTop.mp he
  filter_upwards [eventually_gt_atTop T,eventually_gt_atTop U] with t ht ht' j y
  have ha := hg.hol t ht
  refine surface_eq hk h ha ⟨analyticAt_const.add ha,?_⟩ j y
  filter_upwards [lt_mem_nhds ht'] with s hs
  rw [shifted,hu s (le_of_lt hs),logGap,logPrice,add_sub_cancel]

theorem deficit_rep (hk : 0 < k) (hh : 0 ≤ h) (j : ℕ) (y : ℝ) :
    ∃ T w, Packet.Rep T (speed k h^2) (deficit k h j y) w := by
  obtain ⟨G,hg,he⟩ := tame_wall hk hh
  obtain ⟨T,M,hm⟩ := (profile_surface hk h hg j).fixed y
  exact ⟨T,_,hm.packet ((surface_tail hk h hg he).mono fun _ hx => (hx j y).symm)⟩

theorem deficit_dx (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) (j : ℕ) (y : ℝ) :
    HasDerivAt (fun x => deficit k h j x t) (deficit k h (j+1) y t) y := by
  obtain ⟨_,hb⟩ := canonical_chart hk hh ht
  let l := Real.log (floorPrice k h)
  have hp := ((hb.dx k (k-h-1) j (l+y)).comp y
    ((hasDerivAt_id' y).const_add l)).ofReal_comp
  rw [mul_one] at hp
  exact (steady_deriv k h j y).comp_ofReal.sub hp

theorem deficit_dt (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) (j : ℕ) (y : ℝ) :
    HasDerivAt (deficit k h j y)
      (deficit k h (j+2) y t + ((k-h-1:ℝ):ℂ)*deficit k h (j+1) y t -
        (k:ℂ)*deficit k h j y t) t := by
  obtain ⟨_,hb⟩ := canonical_chart hk hh ht
  have hw := (hb.dt k (k-h-1) j (Real.log (floorPrice k h)+y)).ofReal_comp
  convert! hw.const_sub (steady k h j y) using 1
  unfold deficit
  have he := steady_step hk h j y
  push_cast at he ⊢
  linear_combination he

theorem deficit_cont (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) (j : ℕ) (y : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => deficit k h j p.1 p.2) (y,t) := by
  obtain ⟨_,hb⟩ := canonical_chart hk hh ht
  let l := Real.log (floorPrice k h)
  have hc : ContinuousAt (fun p : ℝ × ℝ => (l+p.1,p.2)) (y,t) := by fun_prop
  exact (((steady_deriv k h j y).comp_ofReal.continuousAt).comp continuousAt_fst).sub
    (Complex.continuous_ofReal.continuousAt.comp ((hb.continuous k (k-h-1) j (l+y)).comp (f := fun p : ℝ × ℝ => (l+p.1,p.2)) hc))

end
end AmericanPutConvexity.Price
