import AmericanPutConvexity.Geometry.TailChords

/-! # Strict convexity of a decreasing boundary without affine intervals -/

namespace AmericanPutConvexity.Geometry

open Set

/-- Equal adjacent slopes would force the graph on the first subinterval
to coincide with its decreasing secant. -/
theorem strictConvexOn_of_no_affine {b : ℝ → ℝ} {S : Set ℝ}
    (hb : StrictAntiOn b S) (hc : ConvexOn ℝ S b)
    (hn : ∀ x ∈ S, ∀ y ∈ S, x < y → ∀ c d : ℝ, 0 < c →
      (∀ t ∈ Icc x y, b t = d - c*t) → False) :
    StrictConvexOn ℝ S b := by
  apply strictConvexOn_of_slope_strict_mono_adjacent hc.1
  intro x y z hx hz hxy hyz
  have hy : y ∈ S := hc.1.ordConnected.out hx hz ⟨hxy.le, hyz.le⟩
  let m := (b y - b x)/(y-x)
  have hm : m < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr (hb hx hy hxy)) (sub_pos.mpr hxy)
  by_contra! hbad
  apply hn x hx y hy hxy (-m) (b y - m*y) (neg_pos.mpr hm)
  intro t ht
  have htS : t ∈ S := hc.1.ordConnected.out hx hy ht
  rcases ht.2.eq_or_lt with rfl | hty
  · ring
  have hlo : m ≤ (b y - b t)/(y-t) := by
    rcases ht.1.eq_or_lt with rfl | hxt
    · exact le_rfl
    exact hc.secant_mono_aux3 hx hy hxt hty
  have he := le_antisymm ((hc.slope_mono_adjacent htS hz hty hyz).trans hbad) hlo
  have he' : b y - b t = m * (y-t) := (div_eq_iff (sub_pos.mpr hty).ne').mp he
  linarith

end AmericanPutConvexity.Geometry
