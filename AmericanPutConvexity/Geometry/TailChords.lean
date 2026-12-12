import AmericanPutConvexity.Geometry.TailData

/-!
# Convexity on a tail from line comparisons

For each sufficiently late right endpoint, the secant from a fixed starting
time has intercept below the cap. The ordered sublevel sets then bound all
shorter secants ending there, without assuming continuity of the boundary.
-/

namespace AmericanPutConvexity.Geometry

open Set Filter
open scoped Topology

theorem deadline_ge_start {l D T u : ℝ} (hT : 0 < T) (hu : l ≤ u) (hD : u < D) :
    T ≤ T * (D-l) / (D-u) := by
  rw [le_div_iff₀ (sub_pos.mpr hD)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hu _) hT.le

private theorem below_low_secant {b : ℝ → ℝ} {D x y z c : ℝ}
    (hb : AntitoneOn b (Ioi 0))
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hc : 0 ≤ c)
    (he : c * (z-x) = b x - b z) (hd : b z + c*z < D) :
    b y ≤ b z + c * (z-y) := by
  rcases hc.eq_or_lt with h | h
  · subst c
    have hm := hb hx (hx.trans_le hxy) hxy
    linarith
  by_contra! hbad
  obtain ⟨d, hlow, hhigh⟩ := exists_between
    (show b z + c*z < min D (b y + c*y) from lt_min hd (by linarith))
  have hleft : x ∈ {t | 0 < t ∧ b t < d - c * t} := ⟨hx, by linarith⟩
  have hright : z ∈ {t | 0 < t ∧ b t < d - c * t} :=
    ⟨hx.trans_le (hxy.trans hyz), by linarith⟩
  have hmid := ((hi c d h (lt_min_iff.mp hhigh).1.le).out hleft hright
    (show y ∈ Icc x z from ⟨hxy, hyz⟩)).2
  linarith [(lt_min_iff.mp hhigh).2]

-- The secant from T controls every shorter secant with the same right end.
private theorem low_intercept_of_subsecant {b : ℝ → ℝ} {D T x z : ℝ}
    (hb : AntitoneOn b (Ioi 0))
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hT : 0 < T) (hTx : T ≤ x) (hxz : x < z)
    (hd : b z + ((b T - b z)/(z-T))*z < D) :
    b z + ((b x - b z)/(z-x))*z < D := by
  have hTz := hTx.trans_lt hxz
  have hz0 := hT.trans hTz
  let c := (b T - b z) / (z-T)
  have hc : 0 ≤ c :=
    div_nonneg (sub_nonneg.mpr (hb hT hz0 hTz.le)) (sub_nonneg.mpr hTz.le)
  have he : c * (z-T) = b T - b z := div_mul_cancel₀ _ (sub_pos.mpr hTz).ne'
  have hbound := below_low_secant hb hi hT hTx hxz.le hc he hd
  have hrc : (b x - b z)/(z-x) ≤ c := (div_le_iff₀ (sub_pos.mpr hxz)).mpr (by linarith)
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right hrc hz0.le) (b z)) hd

private theorem slopes_of_low_secant {b : ℝ → ℝ} {D x y z : ℝ}
    (hb : AntitoneOn b (Ioi 0))
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hx0 : 0 < x) (hxy : x < y) (hyz : y < z)
    (hdr : b z + ((b x - b z)/(z-x))*z < D) :
    (b y - b x)/(y-x) ≤ (b z - b y)/(z-y) := by
  have hxz := hxy.trans hyz
  have hz0 := hx0.trans hxz
  let r := (b x - b z) / (z-x)
  have hr : 0 ≤ r :=
    div_nonneg (sub_nonneg.mpr (hb hx0 hz0 hxz.le)) (sub_nonneg.mpr hxz.le)
  have her : r * (z-x) = b x - b z := div_mul_cancel₀ _ (sub_pos.mpr hxz).ne'
  have hm := below_low_secant hb hi hx0 hxy.le hyz.le hr her hdr
  apply le_trans (b := -r)
  · rw [div_le_iff₀ (sub_pos.mpr hxy)]
    linarith
  · rw [le_div_iff₀ (sub_pos.mpr hyz)]
    linarith

/-- Every secant starting beyond the deadline has intercept strictly below the cap. -/
theorem low_intercept_of_one_level {b : ℝ → ℝ} {l D T x z : ℝ}
    (hb : AntitoneOn b (Ioi 0)) (hl : ∀ t, 0 < t → l ≤ b t)
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hT : 0 < T) (hD : b T < D) (hx : T * (D-l) / (D-b T) < x) (hxz : x < z) :
    b z + ((b x-b z)/(z-x))*z < D := by
  have hTx := (deadline_ge_start hT (hl T hT) hD).trans_lt hx
  have hTz := hTx.trans hxz
  have hz0 := hT.trans hTz
  apply low_intercept_of_subsecant hb hi hT hTx.le hxz
  let c := (b T - b z) / (z-T)
  have he : c * (z-T) = b T - b z := div_mul_cancel₀ _ (sub_pos.mpr hTz).ne'
  change b z + c*z < D
  have h1 := (div_lt_iff₀ (sub_pos.mpr hD)).mp (hx.trans hxz)
  have h2 := mul_le_mul_of_nonneg_left (hl z hz0) hT.le
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hTz).le
  linarith [congrArg (fun a => z * a) he]

/-- The intercept cap and the floor give an explicit time after which
every chord lies above the graph. -/
theorem convexOn_of_low_intercepts {b : ℝ → ℝ} {l D T : ℝ}
    (hb : AntitoneOn b (Ioi 0)) (hl : ∀ t, 0 < t → l ≤ b t)
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hT : 0 < T) (hD : b T < D) :
    ConvexOn ℝ (Ioi (T * (D-l) / (D-b T))) b := by
  apply convexOn_of_slope_mono_adjacent (convex_Ioi _)
  intro x y z hx _ hxy hyz
  have hTx := (deadline_ge_start hT (hl T hT) hD).trans_lt (mem_Ioi.mp hx)
  exact slopes_of_low_secant hb hi (hT.trans hTx) hxy hyz
    (low_intercept_of_one_level hb hl hi hT hD hx (hxy.trans hyz))

/-- A low secant forces every later secant to have low intercept. -/
theorem low_intercept_of_two_levels {b : ℝ → ℝ} {D u v x z : ℝ}
    (hb : AntitoneOn b (Ioi 0))
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hu : 0 < u) (huv : u < v) (hd : b v + ((b u-b v)/(v-u))*v < D)
    (hx : v ≤ x) (hxz : x < z) : b z + ((b x-b z)/(z-x))*z < D := by
  have hv := hu.trans huv
  obtain ⟨c, hlow, hhigh⟩ := exists_between
    (show (b u-b v)/(v-u) < (D-b v)/v from (lt_div_iff₀ hv).mpr (by linarith))
  have hc : 0 < c :=
    (div_nonneg (sub_nonneg.mpr (hb hu hv huv.le)) (sub_nonneg.mpr huv.le)).trans_lt hlow
  have hcap : b v + c*v < D := by linarith [(lt_div_iff₀ hv).mp hhigh]
  have hleft : u ∈ {t | 0 < t ∧ b t < b v + c*v - c*t} :=
    ⟨hu, by linarith [(div_lt_iff₀ (sub_pos.mpr huv)).mp hlow]⟩
  have hvz := hx.trans_lt hxz
  apply low_intercept_of_subsecant hb hi hv hx hxz
  -- If z were strictly below the same line, v would be strictly below it too.
  have hz : b v + c*v - c*z ≤ b z := by
    by_contra! hbad
    have hright : z ∈ {t | 0 < t ∧ b t < b v + c*v - c*t} :=
      ⟨hv.trans hvz, hbad⟩
    have hm := ((hi c _ hc hcap.le).out hleft hright
      (show v ∈ Icc u z from ⟨huv.le, hvz.le⟩)).2
    linarith
  let r := (b v-b z)/(z-v)
  have hrc : r ≤ c := (div_le_iff₀ (sub_pos.mpr hvz)).mpr (by linarith)
  have he : r * (z-v) = b v-b z := div_mul_cancel₀ _ (sub_pos.mpr hvz).ne'
  change b z + r*z < D
  linarith [mul_le_mul_of_nonneg_right hrc hv.le]

/-- One low secant ending at v certifies convexity on the whole closed ray from v. -/
theorem convexOn_of_two_levels {b : ℝ → ℝ} {D u v : ℝ}
    (hb : AntitoneOn b (Ioi 0))
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hu : 0 < u) (huv : u < v) (hd : b v + ((b u-b v)/(v-u))*v < D) :
    ConvexOn ℝ (Ici v) b := by
  apply convexOn_of_slope_mono_adjacent (convex_Ici _)
  intro x y z hx _ hxy hyz
  exact slopes_of_low_secant hb hi ((hu.trans huv).trans_le hx) hxy hyz
    (low_intercept_of_two_levels hb hi hu huv hd hx (hxy.trans hyz))

/-- The tangent intercept criterion uses only differentiability at the starting date. -/
theorem convexOn_of_low_tangent {b : ℝ → ℝ} {D v m : ℝ}
    (hb : AntitoneOn b (Ioi 0))
    (hi : ∀ c d : ℝ, 0 < c → d ≤ D → OrdConnected {t | 0 < t ∧ b t < d - c * t})
    (hv : 0 < v) (hm : HasDerivAt b m v) (hd : b v - m*v < D) :
    ConvexOn ℝ (Ici v) b := by
  have hs := hm.tendsto_slope.mono_left (nhdsLT_le_nhdsNE v)
  have ht : Tendsto (fun u => b v - slope b v u * v) (𝓝[<] v) (𝓝 (b v - m*v)) :=
    tendsto_const_nhds.sub (hs.mul_const v)
  have hu : ∀ᶠ u in 𝓝[<] v, 0 < u := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hv)
  have hv' : ∀ᶠ u in 𝓝[<] v, u < v := self_mem_nhdsWithin
  obtain ⟨u,hl,hu',huv⟩ := ((ht.eventually (gt_mem_nhds hd)).and (hu.and hv')).exists
  change b v - slope b v u * v < D at hl
  rw [slope_def_field, ← neg_sub v u, div_neg, neg_mul, sub_neg_eq_add] at hl
  exact convexOn_of_two_levels hb hi hu' huv hl

end AmericanPutConvexity.Geometry
