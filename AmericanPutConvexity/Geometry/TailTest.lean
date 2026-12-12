import AmericanPutConvexity.Geometry.TailStationary

/-!
# A one-sided sign test for the stationary profile

The test and its rescaled derivative vanish at zero. A failed test to
the left of a successful one forces the next rescaled derivative to
increase somewhere, contradicting its strict decrease.
-/

namespace AmericanPutConvexity.Geometry
open Hyper Set
noncomputable section

theorem capTest_down {k h d D : ℝ} (hk : 0 < k) (hkh : k < h) (hD : D < 0)
    (ht : 0 ≤ capTest k h D) (hd : d ≤ D) : 0 ≤ capTest k h d := by
  let β := beta k h
  let γ := gamma k h
  let n := γ + β
  have hb : 0 < β := beta_pos hk h
  have hg : 1 < γ := by
    dsimp only [γ,gamma]
    dsimp only [β,beta] at hb
    linarith
  have hn : 0 < n := add_pos (zero_lt_one.trans hg) hb
  let T := capTest k h
  let L := fun x : ℝ =>
    -(1+β) + n*γ*Real.exp ((n-1)*x) - (n+1)*(γ-1)*Real.exp (n*x)
  let B := fun x : ℝ => (n-1)*γ - (n+1)*(γ-1)*Real.exp x
  have ht0 : T 0 = 0 := by simp only [T,capTest,mul_zero,Real.exp_zero]; ring
  have hl0 : L 0 = 0 := by simp only [L,mul_zero,Real.exp_zero,n]; ring
  have hex (x : ℝ) : Real.exp x * Real.exp ((n-1)*x) = Real.exp (n*x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hT (x : ℝ) : HasDerivAt T (Real.exp x * L x) x := by
    have he := Real.hasDerivAt_exp x
    have h := ((he.const_mul (1+β)).const_sub β).fun_add
      (((he.const_mul (γ-1)).const_sub γ).fun_mul ((hasDerivAt_id' x).const_mul n).exp)
    convert! h using 1
    dsimp only [L]
    rw [← hex]
    ring
  have hL (x : ℝ) : HasDerivAt L (n * Real.exp ((n-1)*x) * B x) x := by
    have he := hasDerivAt_id' x
    have h := (((he.const_mul (n-1)).exp.const_mul (n*γ)).const_add (-(1+β))).fun_sub
      ((he.const_mul n).exp.const_mul ((n+1)*(γ-1)))
    convert! h using 1
    dsimp only [B]
    rw [← hex]
    ring
  have hB : Antitone B := by
    intro x y hxy
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hg.le))) _
  have hcT : Continuous T := continuous_iff_continuousAt.mpr fun x => (hT x).continuousAt
  have hcL : Continuous L := continuous_iff_continuousAt.mpr fun x => (hL x).continuousAt
  rcases hd.eq_or_lt with rfl | hlt
  · exact ht
  by_contra! hneg
  obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope T (fun x => Real.exp x * L x)
    hlt hcT.continuousOn (fun x _ => hT x)
  obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_slope T (fun x => Real.exp x * L x)
    hD hcT.continuousOn (fun x _ => hT x)
  have hyL : 0 < L y := by
    apply pos_of_mul_pos_right _ (Real.exp_pos y).le
    rw [ey]
    exact div_pos (sub_pos.mpr (hneg.trans_le ht)) (sub_pos.mpr hlt)
  have hzL : L z ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (Real.exp_pos z)
    rw [ez,ht0]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hD.le)
  have hyz := hy.2.trans hz.1
  obtain ⟨p,hp,ep⟩ := exists_hasDerivAt_eq_slope L (fun x => n * Real.exp ((n-1)*x) * B x)
    hyz hcL.continuousOn (fun x _ => hL x)
  obtain ⟨q,hq,eq⟩ := exists_hasDerivAt_eq_slope L (fun x => n * Real.exp ((n-1)*x) * B x)
    hz.2 hcL.continuousOn (fun x _ => hL x)
  have hpB : B p < 0 := by
    apply neg_of_mul_neg_right _ (mul_pos hn (Real.exp_pos ((n-1)*p))).le
    rw [ep]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (hzL.trans_lt hyL)) (sub_pos.mpr hyz)
  have hqB : 0 ≤ B q := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos hn (Real.exp_pos ((n-1)*q)))
    rw [eq,hl0]
    exact div_nonneg (sub_nonneg.mpr hzL) (sub_nonneg.mpr hz.2.le)
  exact hpB.not_ge (hqB.trans (hB (hp.2.trans hq.1).le))

end
end AmericanPutConvexity.Geometry
