import AmericanPutConvexity.Hyper.WallCore

namespace AmericanPutConvexity.Hyper.Wall
open MeasureTheory Filter Set
open scoped Topology

/-! # Inverting a positive decreasing gap

Every positive level strictly below a value of the gap has a unique
positive crossing time. All other levels receive time zero.
-/

theorem inverse_exists {F : ℝ → ℝ} (hp : ∀ {t : ℝ}, 0 < t → 0 < F t)
    (ha : StrictAntiOn F (Ioi 0)) (hc : ∀ {t : ℝ}, 0 < t → ContinuousAt F t)
    (hv : Tendsto F atTop (𝓝 0)) :
    ∃ τ : ℝ → ℝ, Measurable τ ∧ (∀ y, 0 ≤ τ y) ∧
      (∀ {y t : ℝ}, 0 < y → 0 < t → (t < τ y ↔ y < F t)) ∧
      (∀ {y : ℝ}, 0 < y → 0 < τ y → F (τ y) = y) := by
  have hex (y : ℝ) : ∃ v : ℝ, 0 ≤ v ∧ (0 < v → F v = y) ∧
      ∀ t : ℝ, 0 < t → (t < v ↔ 0 < y ∧ y < F t) := by
    by_cases h : ∃ t : ℝ, 0 < t ∧ 0 < y ∧ y < F t
    · obtain ⟨a, ha0, hy, hay⟩ := h
      obtain ⟨b, hab, hby⟩ := ((eventually_gt_atTop a).and
        (hv.eventually (gt_mem_nhds hy))).exists
      have hcont : ContinuousOn F (Icc a b) := continuousOn_of_forall_continuousAt
        (fun _ ht => hc (ha0.trans_le ht.1))
      obtain ⟨v, hv', hvy⟩ := intermediate_value_Ioo' hab.le hcont
        (show y ∈ Ioo (F b) (F a) from ⟨hby, hay⟩)
      have hv0 := ha0.trans hv'.1
      refine ⟨v, hv0.le, fun _ => hvy, ?_⟩
      intro t ht
      rw [← hvy]
      exact ⟨fun htv => ⟨hp hv0, ha ht hv0 htv⟩,
        fun hlt => lt_of_not_ge fun hvt => hlt.2.not_ge (ha.antitoneOn hv0 ht hvt)⟩
    · refine ⟨0, le_rfl, fun h0 => (lt_irrefl _ h0).elim, ?_⟩
      intro t ht
      exact iff_of_false ht.not_gt fun h' => h ⟨t,ht,h'⟩
  let τ := fun y => (hex y).choose
  have hτ (y) := (hex y).choose_spec
  refine ⟨τ, ?_, fun y => (hτ y).1, ?_, fun {y} _ => (hτ y).2.1⟩
  · apply measurable_of_Ioi
    intro t
    apply IsOpen.measurableSet
    rw [isOpen_iff_mem_nhds]
    intro y hy
    change t < τ y at hy
    rcases lt_or_ge t 0 with ht | ht
    · exact mem_of_superset univ_mem fun v _ => ht.trans_le (hτ v).1
    obtain ⟨u, htu, huy⟩ := exists_between hy
    have hu := ht.trans_lt htu
    have hI := ((hτ y).2.2 u hu).mp huy
    exact mem_of_superset (Ioo_mem_nhds hI.1 hI.2)
      fun v hv' => htu.trans (((hτ v).2.2 u hu).mpr hv')
  · intro y t hy ht
    exact ((hτ y).2.2 t ht).trans (and_iff_right hy)

end AmericanPutConvexity.Hyper.Wall
