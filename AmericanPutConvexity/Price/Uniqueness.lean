import AmericanPutConvexity.Price.SmoothTest
import AmericanPutConvexity.Price.HeatTaylor

/-! # Uniqueness from zero price and zero delta at a monotone wall -/

namespace AmericanPutConvexity.Price
open Set Filter Stopping
open scoped Topology ContDiff
noncomputable section

variable {k h x t L R a T : ℝ} {u v : Plane} {b : ℝ → ℝ}

private theorem Fits.compare (hu : Fits k h b u) (hk : 0 ≤ k)
    (hb : AntitoneOn b (Ioi 0)) (ha : 0 < a) (haT : a < T)
    (hc : ContinuousOn u (Icc L R ×ˢ Icc a T)) (hv : Continuous v)
    (hi : ∀ x ∈ Icc L R, v (x,a) = u (x,a))
    (hl : ∀ t ∈ Icc a T, v (L,t) = u (L,t))
    (hr : ∀ t ∈ Icc a T, v (R,t) = u (R,t))
    (hs : ContDiffOn ℝ ∞ v (Ioo L R ×ˢ Ioo a T))
    (hp : ∀ z ∈ Ioo L R ×ˢ Ioo a T, pricingOperator k h v z = 0) :
    ∀ z ∈ Icc L R ×ˢ Icc a T, u z ≤ v z :=
  smoothPricingSubsolution_le hk haT hc hv.continuousOn
    (hs.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ hz _ => hu.test hb (ha.trans hz.2.1)) (fun z hz => (hp z hz).ge)
    (fun x hx => (hi x hx).ge) (fun s h => (hl s h).ge) (fun s h => (hr s h).ge)

theorem Fits.local_solution (hu : Fits k h b u) (hk : 0 ≤ k)
    (hb : AntitoneOn b (Ioi 0)) (hc : ∀ z : ℝ × ℝ, 0 < z.2 → ContinuousAt u z)
    (ha : 0 < a) (haT : a < T) (hLR : L < R) :
    ∃ v : Plane, EqOn v u (Icc L R ×ˢ Icc a T) ∧
      (∀ z ∈ Ioo L R ×ˢ Ioo a T, ContDiffAt ℝ ∞ v z) ∧
      ∀ z ∈ Ioo L R ×ˢ Ioo a T, pricingOperator k h v z = 0 := by
  let w (z : ℝ × ℝ) := u (z.1,max a z.2)
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun z =>
    (hc _ (ha.trans_le (le_max_left a z.2))).comp
      (f := fun p : ℝ × ℝ => (p.1,max a p.2)) (x := z) (by fun_prop)
  obtain ⟨v,hv,hi,hl,hr,hs,hp⟩ := exists_pricing_dirichlet_solution hw hLR k h a T
  have hi' : ∀ x ∈ Icc L R, v (x,a) = u (x,a) := by simpa only [w,max_self] using hi
  have hl' : ∀ t ∈ Icc a T, v (L,t) = u (L,t) := fun t ht => by
    simpa only [w,max_eq_right ht.1] using hl t ht
  have hr' : ∀ t ∈ Icc a T, v (R,t) = u (R,t) := fun t ht => by
    simpa only [w,max_eq_right ht.1] using hr t ht
  have hc' : ContinuousOn u (Icc L R ×ˢ Icc a T) :=
    fun z hz => (hc z (ha.trans_le hz.2.1)).continuousWithinAt
  refine ⟨v,?_,fun _ hz => hs.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz),hp⟩
  have h₁ := hu.compare hk hb ha haT hc' hv hi' hl' hr' hs hp
  have h₂ := hu.neg.compare (v := fun p => -v p) hk hb ha haT hc'.neg hv.neg
    (fun x hx => congrArg Neg.neg (hi' x hx)) (fun s h => congrArg Neg.neg (hl' s h))
    (fun s h => congrArg Neg.neg (hr' s h)) hs.neg
    (fun z hz => by rw [pricingOperator_neg,hp _ hz,neg_zero])
  exact fun z hz => le_antisymm (neg_le_neg_iff.mp (h₂ z hz)) (h₁ z hz)

/-- A local argument on a bounded cylinder avoids any growth condition at
infinite stock. -/
theorem Fits.zero (hu : Fits k h b u) (hk : 0 ≤ k) (hb : AntitoneOn b (Ioi 0))
    (hc : ∀ z : ℝ × ℝ, 0 < z.2 → ContinuousAt u z) (ht : 0 < t) (x : ℝ) : u (x,t) = 0 := by
  let L := b t - 2
  let R := x + 1
  let a := t/2
  let T := t+1
  rcases le_or_gt x (b t) with hx|hx
  · exact hu.left ht hx
  have hI : t ∈ Ioo a T := ⟨half_lt_self ht,lt_add_one t⟩
  have hLR : L < R := by unfold L R; linarith
  obtain ⟨v,he,hs,hp⟩ := hu.local_solution hk hb hc (half_pos ht) (hI.1.trans hI.2) hLR
  have hh := caloric_of_price (isOpen_Ioo.prod isOpen_Ioo) hs hp
  have hs' (y : ℝ) :
      heatFromPrice v k h (y,2*t) = 0 ↔ v (y,t) = 0 := by
    simp [heatFromPrice,Real.exp_ne_zero]
  have hU (y : ℝ) (hy : y ∈ Ioo L R) :
      (y,2*t/2) ∈ Ioo L R ×ˢ Ioo a T := ⟨hy,by simpa⟩
  have hb' : b t - 1 ∈ Ioo L R := by unfold L R; constructor <;> linarith
  have hz : ∀ᶠ y in 𝓝 (b t - 1), heatFromPrice v k h (y,2*t) = 0 := by
    filter_upwards [isOpen_Ioo.eventually_mem hb',Iio_mem_nhds (sub_lt_self (b t) zero_lt_one)]
      with y hy hy'
    apply (hs' y).mpr
    exact (he (show (y,t) ∈ Icc L R ×ˢ Icc a T from
      ⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hI⟩)).trans (hu.left ht (le_of_lt hy'))
  have hx' : x ∈ Ioo L R := by unfold L R; exact ⟨by linarith,lt_add_one _⟩
  rw [← he (show (x,t) ∈ Icc L R ×ˢ Icc a T from
    ⟨Ioo_subset_Icc_self hx',Ioo_subset_Icc_self hI⟩)]
  exact (hs' x).mp (hh.unique isOpen_Ioo isPreconnected_Ioo (t := 2*t) hU hb' hz x hx')

end
end AmericanPutConvexity.Price
