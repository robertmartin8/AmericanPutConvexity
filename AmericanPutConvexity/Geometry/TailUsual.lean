import AmericanPutConvexity.Geometry.TailFinal

/-! # A two-observation certificate in market units -/
namespace AmericanPutConvexity.Geometry
open Set Filter Stopping Boundary Boundary.Comparison
open scoped Topology ContDiff
noncomputable section

variable {K r q σ u v D : ℝ}

def physicalLog (K r q σ τ : ℝ) : ℝ :=
  Real.log (brownianUsualExerciseBoundary K r q σ τ.toNNReal/K)

def physicalStock (K r q σ τ : ℝ) : ℝ :=
  brownianUsualExerciseBoundary K r q σ τ.toNNReal

theorem physical_strict_transfer {S : Set ℝ}
    (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (hS : S ⊆ Ioi 0) (hc : Convex ℝ S)
    (hb : StrictConvexOn ℝ ((fun t : ℝ => σ^2/2*t) '' S)
      (canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ))) :
    StrictConvexOn ℝ S (physicalLog K r q σ) ∧
    StrictConvexOn ℝ S (physicalStock K r q σ) := by
  have hk : 0 < normalizedRate r σ := normalizedRate_pos hr hσ
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  have ha : 0 < σ^2/2 := by positivity
  have hp {τ : ℝ} (hτ : τ ∈ S) : physicalLog K r q σ τ =
      canonicalLogBoundary (normalizedRate r σ) (normalizedRate q σ) (σ^2/2*τ) :=
    physical_log_normalization hK hr hq hσ (hS hτ)
  have hl : StrictConvexOn ℝ S (physicalLog K r q σ) := by
    refine ⟨hc,?_⟩
    intro x hx y hy hxy a b hax hby hab
    have hn : σ^2/2*x ≠ σ^2/2*y := fun he => hxy (mul_left_cancel₀ ha.ne' he)
    have he := hb.2 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hn hax hby hab
    rw [hp (hc hx hy hax.le hby.le hab),hp hx,hp hy]
    simpa only [smul_eq_mul,mul_add,mul_left_comm] using he
  have hs : StrictAntiOn (physicalLog K r q σ) S := by
    intro s hs t ht hst
    rw [hp hs,hp ht]
    exact canonical_strict_all hk hh (mul_pos ha (hS hs)) (mul_pos ha (hS ht))
      (mul_lt_mul_of_pos_left hst ha)
  have he := strictConvexOn_exp_of_convex_injective hl.convexOn hs.injOn
  refine ⟨hl,hc,?_⟩
  have hstock {τ : ℝ} (hτ : τ ∈ S) : physicalStock K r q σ τ =
      K * Real.exp (physicalLog K r q σ τ) := by
    rw [physicalStock,hp hτ]
    exact physical_normalization hK hr hq hσ (hS hτ)
  intro x hx y hy hxy a b hax hby hab
  have hi := mul_lt_mul_of_pos_left (he.2 hx hy hxy hax hby hab) hK
  rw [hstock (hc hx hy hax.le hby.le hab),hstock hx,hstock hy]
  simpa only [smul_eq_mul,mul_add,mul_left_comm] using hi

theorem physical_strict_recovery (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ) :
    StrictConvexOn ℝ (Ioi (physicalDeadline r q σ)) (physicalLog K r q σ) ∧
    StrictConvexOn ℝ (Ioi (physicalDeadline r q σ)) (physicalStock K r q σ) := by
  have hk := normalizedRate_pos hr hσ
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  have ha : 0 < σ^2/2 := by positivity
  apply physical_strict_transfer hK hr hq hσ
    (Ioi_subset_Ioi (div_nonneg (recoveryDeadline_nonneg hk _) ha.le)) (convex_Ioi _)
  apply (canonical_strict_log_recovery hk hh).subset _
    ((convex_Ioi _).linear_image (LinearMap.mul ℝ ℝ (σ^2/2)))
  rintro _ ⟨t, ht, rfl⟩
  exact (div_lt_iff₀' ha).mp ht

theorem physical_two_level (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q) (hσ : 0 < σ)
    (hD : ValidIntercept (normalizedRate r σ) (normalizedRate q σ) D)
    (hu : 0 < u) (huv : u < v)
    (hd : physicalLog K r q σ v +
      ((physicalLog K r q σ u - physicalLog K r q σ v)/(v-u))*v < D) :
    StrictConvexOn ℝ (Ici v) (physicalLog K r q σ) ∧
    StrictConvexOn ℝ (Ici v) (physicalStock K r q σ) := by
  have hk := normalizedRate_pos hr hσ
  have hh : 0 ≤ normalizedRate q σ := by unfold normalizedRate; positivity
  have ha : 0 < σ^2/2 := by positivity
  have hsv := hu.trans huv
  unfold physicalLog at hd
  rw [physical_log_normalization hK hr hq hσ hsv, physical_log_normalization hK hr hq hσ hu]
    at hd
  have hg : ∀ A : ℝ, A / (σ^2/2*v-σ^2/2*u) * (σ^2/2*v) = A / (v-u) * v := by
    intro A
    rw [← mul_sub]
    have hne := (sub_pos.mpr huv).ne'
    field_simp
  have hc := canonical_two_level_log hk hh hD (mul_pos ha hu) (mul_lt_mul_of_pos_left huv ha)
    (by rw [hg]; exact hd)
  apply physical_strict_transfer hK hr hq hσ (Ici_subset_Ioi.mpr hsv) (convex_Ici _)
  apply hc.subset _ ((convex_Ici _).linear_image (LinearMap.mul ℝ ℝ (σ^2/2)))
  rintro _ ⟨t, ht, rfl⟩
  exact mul_le_mul_of_nonneg_left ht ha.le

/-- An elementary recovery test independent of volatility, in the original units. -/
theorem physical_three_halves (hK : 0 < K) (hr : 0 < r) (hrq : r < q) (hσ : 0 < σ)
    (hu : 0 < u) (huv : u < v)
    (hd : physicalLog K r q σ v +
      ((physicalLog K r q σ u - physicalLog K r q σ v)/(v-u))*v < 3 * Real.log (r/q)/2) :
    StrictConvexOn ℝ (Ici v) (physicalLog K r q σ) ∧
    StrictConvexOn ℝ (Ici v) (physicalStock K r q σ) := by
  have hq := hr.trans hrq
  have hkh : normalizedRate r σ < normalizedRate q σ := by
    unfold normalizedRate
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hrq (by norm_num)) (by positivity)
  apply physical_two_level hK hr hq.le hσ _ hu huv hd
  rw [ValidIntercept, if_neg (not_le.mpr hkh)]
  right
  left
  have he : normalizedRate r σ / normalizedRate q σ = r/q := by
    unfold normalizedRate
    field_simp
  rw [expiryWall,he]

end
end AmericanPutConvexity.Geometry
