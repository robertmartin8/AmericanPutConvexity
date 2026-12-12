import AmericanPutConvexity.Hyper.ExpiryBalance

/-! # The square-root logarithmic scale of the two canonical boundaries -/
namespace AmericanPutConvexity.Hyper
open Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff ComplexOrder
noncomputable section

open Stopping
variable {k h : ℝ}

private theorem large_log_cap (hk : 0 < k) :
    ∀ᶠ x : ℝ in atTop, 2*x*Real.exp (2*x)/k + Real.exp 4 ≤ Real.exp (4*x) := by
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (2/k + Real.exp 4))] with x hx he
  have h4 : 1 ≤ Real.exp (3*x) := by linarith [Real.add_one_le_exp (3*x)]
  have ha : x * Real.exp (2*x) ≤ Real.exp (3*x) := by
    calc
      _ ≤ Real.exp x * Real.exp (2*x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  calc
    _ ≤ (2/k + Real.exp 4)*Real.exp (3*x) := by
      rw [add_mul,show 2*x*Real.exp (2*x)/k = (2/k)*(x*Real.exp (2*x)) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
        (le_mul_of_one_le_right (Real.exp_pos 4).le h4)
    _ ≤ Real.exp x * Real.exp (3*x) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- Bounds uniform up to constant factors at a fixed market, also for h=k. -/
theorem canonical_expiry_log_bounds (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) :
    ∀ᶠ x : ℝ in atTop,
    Real.sqrt x / 8 ≤ expiryRatio (fun t => -canonicalLogBoundary k h t) x ∧
    expiryRatio (fun t => -canonicalLogBoundary k h t) x ≤ 6 * Real.sqrt x := by
  have he : Tendsto (fun x : ℝ => Real.exp (x/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop k,
    he.eventually (eventually_ge_atTop (4*k)), large_log_cap hk] with x hx hxk h4 hc
  have hx' : 0 < x := by linarith
  have hs := Real.sqrt_pos.mpr hx'
  have hsq := Real.sq_sqrt hx'.le
  have h1 : 1 ≤ Real.sqrt x := by nlinarith
  let l := Real.sqrt x * Real.exp x
  have hlx : x ≤ l := by
    exact (show x ≤ Real.exp x by linarith [Real.add_one_le_exp x]).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le h1)
  have hl := hx.trans hlx
  have hkl := hxk.trans hlx
  have ht : 0 < expiryTime x := Real.exp_pos _
  have hlt : l^2 * expiryTime x = x := by
    unfold l
    rw [expiryTime, mul_pow, hsq, mul_assoc, sq, ← Real.exp_add,
      ← Real.exp_add, show x+x+-2*x=0 by ring, Real.exp_zero, mul_one]
  let g := expiryRatio (fun t => -canonicalLogBoundary k h t) x
  have hlg : -l * canonicalLogBoundary k h (expiryTime x) = Real.sqrt x * g := by
    unfold l g expiryRatio
    ring
  change Real.sqrt x / 8 ≤ g ∧ g ≤ 6 * Real.sqrt x
  constructor
  · rcases expiry_balance_low hk hh hhk hl hkl ht with hlow | hlow
    · have hle : x ≤ x/2 + Real.sqrt x * g := by
        rw [← Real.exp_le_exp, Real.exp_add]
        exact (le_mul_of_one_le_left (Real.exp_pos _).le h1).trans
          (hlow.trans (mul_le_mul h4 (by rw [hlg]) (Real.exp_pos _).le
            (Real.exp_pos _).le))
      apply le_of_mul_le_mul_left _ hs
      nlinarith
    · apply le_of_mul_le_mul_left _ hs
      have hp : 0 < l := by linarith
      nlinarith [mul_lt_mul_of_pos_left hlow hp]
  · have hhg := expiry_balance_high hk hh hhk hl hkl ht
    have hsu := (expiry_rate_bounds hk hh hhk hl hkl).2
    have hl2 : l^2 = x*Real.exp (2*x) := by
      unfold l
      rw [mul_pow,hsq,sq,← Real.exp_add,two_mul]
    have h : -l * canonicalLogBoundary k h (expiryTime x) -
        balanceRate k h l * expiryTime x ≤ 4*x := by
      apply Real.exp_le_exp.mp
      refine hhg.trans (le_trans ?_ hc)
      apply add_le_add_left
      exact div_le_div_of_nonneg_right (hsu.trans_eq (by rw [hl2]; ring)) hk.le
    apply le_of_mul_le_mul_left _ hs
    nlinarith [mul_le_mul_of_nonneg_right hsu ht.le]


theorem canonical_expiry_log_growth (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) :
    ExpiryGrowth (expiryRatio (fun t => -canonicalLogBoundary k h t)) := by
  have hb := canonical_expiry_log_bounds hk hh hhk
  constructor
  · exact tendsto_atTop_mono' atTop (hb.mono (fun _ hs => hs.1))
      (Real.tendsto_sqrt_atTop.atTop_div_const (by norm_num))
  · have h₀ : Tendsto (fun x : ℝ => (6:ℝ)/Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀ ?_ ?_
    · filter_upwards [hb,eventually_gt_atTop 0] with x hx hxp
      exact div_nonneg ((show 0 ≤ Real.sqrt x / 8 by positivity).trans hx.1) hxp.le
    · filter_upwards [hb,eventually_gt_atTop 0] with x hx hxp
      apply (div_le_div_of_nonneg_right hx.2 hxp.le).trans_eq
      field_simp
      nlinarith [Real.sq_sqrt hxp.le]

theorem canonical_expiry_stock_growth (hk : 0 < k) (hh : 0 ≤ h) (hhk : h ≤ k) :
    ExpiryGrowth (expiryRatio (fun t => 1-canonicalStockBoundary k h t)) := by
  let f := expiryRatio (fun t => -canonicalLogBoundary k h t)
  let g := expiryRatio (fun t => 1-canonicalStockBoundary k h t)
  have hs := floor_pos hk h
  have hb : ∀ x : ℝ, floorPrice k h * f x ≤ g x ∧ g x ≤ f x := by
    intro x
    have ht : 0 < expiryTime x := Real.exp_pos _
    let b := canonicalLogBoundary k h (expiryTime x)
    have he : Real.exp b = canonicalStockBoundary k h (expiryTime x) :=
      Real.exp_log (hs.trans_le (stock_floor hk hh ht))
    have hneg : b < 0 := weak_log_neg hk hh ht
    have hfl : floorPrice k h ≤ Real.exp b := he.symm ▸ stock_floor hk hh ht
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-b)) (Real.exp_pos b).le
    rw [← Real.exp_add,add_neg_cancel, Real.exp_zero] at h₁
    change floorPrice k h * (Real.exp x * -b) ≤
      Real.exp x * (1 - canonicalStockBoundary k h (expiryTime x)) ∧
      Real.exp x * (1 - canonicalStockBoundary k h (expiryTime x)) ≤ Real.exp x * -b
    rw [← he, mul_left_comm]
    constructor
    · exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
    · exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp b]) (Real.exp_pos _).le
  have hf : ExpiryGrowth f := canonical_expiry_log_growth hk hh hhk
  have hg : Tendsto g atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall fun x => (hb x).1)
      (hf.1.const_mul_atTop hs)
  refine ⟨hg, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf.2 ?_ ?_⟩
  · filter_upwards [hg.eventually (eventually_ge_atTop 0),eventually_ge_atTop 0]
      with x hx hxp
    exact div_nonneg hx hxp
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_le_div_of_nonneg_right (hb x).2 hx


end
end AmericanPutConvexity.Hyper
