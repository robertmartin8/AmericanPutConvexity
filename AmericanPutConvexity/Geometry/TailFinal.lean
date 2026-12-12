import AmericanPutConvexity.Geometry.TailRigid
import AmericanPutConvexity.Geometry.TailPhysical

/-! # Permanent strict log convexity for every dividend and the two-level test -/
namespace AmericanPutConvexity.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

open Hyper
variable {k h u v D m T : ℝ}

theorem canonical_two_level_log (hk : 0 < k) (hh : 0 ≤ h)
    (hD : ValidIntercept k h D) (hu : 0 < u) (huv : u < v)
    (hd : canonicalLogBoundary k h v +
      ((canonicalLogBoundary k h u - canonicalLogBoundary k h v)/(v-u))*v < D) :
    StrictConvexOn ℝ (Ici v) (canonicalLogBoundary k h) := by
  have ha := canonical_antitone hk hh
  have hi := certified_time_interval hk hh hD
  exact strict_log_of_intercepts hk hh hD (Ici_subset_Ioi.mpr (hu.trans huv))
    (convexOn_of_two_levels ha hi hu huv hd)
    (fun _ hx _ _ hxy => low_intercept_of_two_levels ha hi hu huv hd hx hxy)

theorem canonical_two_level_stock (hk : 0 < k) (hh : 0 ≤ h)
    (hD : ValidIntercept k h D) (hu : 0 < u) (huv : u < v)
    (hd : canonicalLogBoundary k h v +
      ((canonicalLogBoundary k h u - canonicalLogBoundary k h v)/(v-u))*v < D) :
    StrictConvexOn ℝ (Ici v) (canonicalStockBoundary k h) := by
  have hc := canonical_two_level_log hk hh hD hu huv hd
  have hs : Ici v ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.mpr (hu.trans huv)
  apply (strictConvexOn_exp_of_convex_injective hc.convexOn
    ((canonical_strict_all hk hh).mono hs).injOn).congr
  intro t ht
  exact weak_exp_boundary hk hh (hs ht)

theorem canonical_tangent_recovery (hk : 0 < k) (hh : 0 ≤ h)
    (hD : ValidIntercept k h D) (hv : 0 < v)
    (hm : HasDerivAt (canonicalLogBoundary k h) m v) (hd : canonicalLogBoundary k h v - m*v < D) :
    StrictConvexOn ℝ (Ici v) (canonicalLogBoundary k h) := by
  let b := canonicalLogBoundary k h
  have hs := hm.tendsto_slope.mono_left (nhdsLT_le_nhdsNE v)
  have ht : Tendsto (fun u => b v - slope b v u * v) (𝓝[<] v) (𝓝 (b v - m*v)) :=
    tendsto_const_nhds.sub (hs.mul_const v)
  have hu : ∀ᶠ u in 𝓝[<] v, 0 < u := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hv)
  have hv' : ∀ᶠ u in 𝓝[<] v, u < v := self_mem_nhdsWithin
  obtain ⟨u,hl,hu',huv⟩ := ((ht.eventually (gt_mem_nhds hd)).and (hu.and hv')).exists
  change b v - slope b v u * v < D at hl
  rw [slope_def_field, ← neg_sub v u, div_neg, neg_mul, sub_neg_eq_add] at hl
  exact canonical_two_level_log hk hh hD hu' huv hl

theorem canonical_one_level_log (hk : 0 < k) (hh : 0 ≤ h)
    (hD : ValidIntercept k h D) (hT : 0 < T) (hB : canonicalLogBoundary k h T < D) :
    StrictConvexOn ℝ (Ici (T * (D - Real.log (floorPrice k h)) /
      (D - canonicalLogBoundary k h T))) (canonicalLogBoundary k h) := by
  let l := Real.log (floorPrice k h)
  let b := canonicalLogBoundary k h
  let v := T * (D-l) / (D-b T)
  have hTv : T < v := by
    rw [show v = T * (D-l) / (D-b T) from rfl,lt_div_iff₀ (sub_pos.mpr hB)]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (log_floor_strict hk hh hT) _) hT
  have he : v * (D-b T) = T * (D-l) := div_mul_cancel₀ _ (sub_pos.mpr hB).ne'
  have hd : b v + ((b T - b v)/(v-T))*v < D := by
    have hlt : l < b v := log_floor_strict hk hh (hT.trans hTv)
    rw [div_mul_eq_mul_div,← lt_sub_iff_add_lt',div_lt_iff₀ (sub_pos.mpr hTv)]
    linarith [mul_lt_mul_of_pos_left hlt hT]
  exact canonical_two_level_log hk hh hD hT hTv hd

theorem canonical_clock_closed (hk : 0 < k) (hkh : k < h) (hm : 1 < m) :
    StrictConvexOn ℝ (Ici (recoveryClock k h m)) (canonicalLogBoundary k h) := by
  have hD : ValidIntercept k h (chordCap k h) := by
    rw [ValidIntercept,if_neg (not_le.mpr hkh)]
    exact Or.inl le_rfl
  have hc := canonical_one_level_log hk (hk.trans hkh).le hD
    (clockStart_pos hk hkh hm) (clockStart_lt_cap hk hkh hm)
  exact hc.subset (Ici_subset_Ici.mpr (chordDeadline_lt_clock hk hkh hm).le) (convex_Ici _)

theorem canonical_strict_log_recovery (hk : 0 < k) (hh : 0 ≤ h) :
    StrictConvexOn ℝ (Ioi (recoveryDeadline k h)) (canonicalLogBoundary k h) := by
  rw [recoveryDeadline]
  split
  · next hhk => exact canonical_strict_log_low hk hh hhk
  · next hkh =>
    exact (canonical_clock_closed hk (not_le.mp hkh) (by norm_num : (1:ℝ) < 2)).subset
      Ioi_subset_Ici_self (convex_Ioi _)

end
end AmericanPutConvexity.Geometry
