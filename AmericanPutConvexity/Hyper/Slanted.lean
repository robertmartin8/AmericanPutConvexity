import AmericanPutConvexity.Boundary.QuantitativeHopf
import AmericanPutConvexity.Boundary.MovingLine

/-!
# Quantitative Hopf estimate at a single contact

The fixed strip in moving coordinates corresponds to a rectangle slanting
to the left at speed one. Its left edge lies in the positive region for
all times strictly before the terminal time, so no information is required
about the value on the vertical boundary except at the contact itself.
-/

namespace AmericanPutConvexity.Hyper

open Set AmericanPutConvexity.Boundary

/-- A positive caloric function with fixed drift dominates a positive
linear function at the terminal left endpoint. -/
theorem slanted_hopf {U : ℝ → ℝ → ℝ} {a T d D : ℝ}
    (haT : a < T) (hc : Continuous (fun z : ℝ × ℝ => U z.1 z.2))
    (hs : ∀ x t, d < x → a < t → t ≤ T →
      ContDiffAt ℝ 2 (fun z : ℝ × ℝ => U z.1 z.2) (x,t))
    (hp : ∀ x t, d < x → a < t → t ≤ T →
      deriv (U x) t = deriv (deriv (fun y => U y t)) x + D * deriv (fun y => U y t) x)
    (hpos : ∀ x t, d < x → a ≤ t → t ≤ T → 0 < U x t)
    (hz : 0 ≤ U d T) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1, c * y ≤ U (d + y) T := by
  let u := movingLineTransform U 1 (d + T)
  have hshift (x t : ℝ) (hx : 0 < x) (ht : t ≤ T) :
      d < x + (d + T - 1 * t) := by linarith
  have hu : Continuous (fun z : ℝ × ℝ => u z.1 z.2) :=
    hc.comp (show Continuous (fun z : ℝ × ℝ => (z.1 + (d + T - 1 * z.2), z.2)) by fun_prop)
  have hus (x t : ℝ) (hx : 0 < x) (ht : a < t) (htT : t ≤ T) :=
    hs _ t (hshift x t hx htT) ht htT
  have hux : ∀ x t, 0 < x → x < 1 → a < t → t ≤ T →
      ContDiffAt ℝ 2 (fun y => u y t) x := by
    intro x t hx _ ht htT
    exact (hus x t hx ht htT).comp x
      (f := fun y : ℝ => (y + (d + T - 1 * t),t)) (by fun_prop)
  have hut : ∀ x t, 0 < x → x < 1 → a < t → t ≤ T → DifferentiableAt ℝ (u x) t := by
    intro x t hx _ ht htT
    exact (movingLineTransform_hasDeriv_t (V := U) (c := 1) (d := d + T)
      (y := x) ((hus x t hx ht htT).differentiableAt (by simp))).differentiableAt
  have he : ∀ x t, 0 < x → x < 1 → a < t → t ≤ T →
      deriv (deriv (fun y => u y t)) x + (D - 1) * deriv (fun y => u y t) x ≤
        deriv (u x) t := by
    intro x t hx _ ht htT
    exact (movingLineTransform_equation (V := U) (D := fun _ _ => D)
      (c := 1) (d := d + T) (y := x) ((hus x t hx ht htT).differentiableAt (by simp))
      (hp _ t (hshift x t hx htT) ht htT)).ge
  have hb : ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x a := by
    intro x hx
    exact hpos _ _ (show d < x + (d + T - 1 * a) by linarith [hx.1]) le_rfl haT.le
  have hl : ∀ t, a ≤ t → t ≤ T → 0 ≤ u 0 t := by
    intro t ht htT
    rcases htT.eq_or_lt with rfl | hlt
    · simpa only [u, movingLineTransform, zero_add, one_mul, add_sub_cancel_right] using hz
    exact (hpos _ _ (show d < 0 + (d + T - 1 * t) by linarith) ht hlt.le).le
  have hr : ∀ t ∈ Icc a T, 0 < u 1 t := fun t ht =>
    hpos _ _ (hshift _ t zero_lt_one ht.2) ht.1 ht.2
  obtain ⟨c, hc', h⟩ := terminal_linear_lower (u := u) (L := 1)
    (D := fun _ _ => D - 1) (M := -(D - 1)) zero_lt_one haT.le hu.continuousOn hux hut he
    (fun _ _ _ _ _ _ => by simp) hb hl hr
  refine ⟨c, hc', fun y hy => ?_⟩
  simpa only [u, movingLineTransform, one_mul, add_sub_cancel_right, add_comm y d] using h y hy

end AmericanPutConvexity.Hyper
