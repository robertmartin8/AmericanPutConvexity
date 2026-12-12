import AmericanPutConvexity.Geometry.SharpUpper
import AmericanPutConvexity.Geometry.MixedTail

/-! # A parameter-only mesh and a finite wait for a joint return

All statements below apply to the actual optimal stopping threshold.
Neither smooth fit nor a high-dividend boundary regularity premise is used. -/
namespace AmericanPutConvexity.Geometry
open Stopping Hyper Set
noncomputable section

def gapLowerConst (k h : ℝ) :=
  lowerCoeff (speed k h) (beta k h) (Real.log (floorPrice k h))
def gapUpperConst (k h : ℝ) :=
  upperCoeff (speed k h) ((k-h-1)/2) (beta k h) (Real.log (floorPrice k h))

def gridWidth (k h N : ℝ) := Real.log (N * gapUpperConst k h / gapLowerConst k h) /
    (speed k h)^2

variable {k h t δ : ℝ}

theorem gapLowerConst_pos (hk : 0 < k) (h : ℝ) : 0 < gapLowerConst k h :=
  lowerCoeff_pos (beta_pos hk h) (floor_log_neg hk h)

theorem gapUpperConst_pos (k h : ℝ) : 0 < gapUpperConst k h := by
  unfold gapUpperConst upperCoeff envelopeCoeff
  positivity

theorem canonical_gap_sandwich (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    let g := canonicalLogBoundary k h t - Real.log (floorPrice k h)
    gapLowerConst k h * tailScale (speed k h) t ≤ g ∧
    g ≤ gapUpperConst k h * tailScale (speed k h) t :=
  ⟨canonical_sharp_lower hk hh ht,canonical_sharp_upper hk hh ht⟩

theorem gridWidth_pos (hk : 0 < k) (hh : 0 ≤ h) {N : ℝ} (hn : 1 < N) :
    0 < gridWidth k h N := by
  have hi := (canonical_gap_sandwich hk hh zero_lt_one)
  have hlu := le_of_mul_le_mul_right (hi.1.trans hi.2)
    (show 0 < tailScale (speed k h) 1 from Real.exp_pos _)
  apply div_pos _ (pow_pos (speed_pos hk h) 2)
  exact Real.log_pos ((one_lt_div (gapLowerConst_pos hk h)).mpr
    (hlu.trans_lt (lt_mul_of_one_lt_left (gapUpperConst_pos k h) hn)))

/-- Uniform contraction for the two positive gaps on any coarse step. -/
theorem canonical_uniform_drop (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t)
    {N : ℝ} (hn : 1 < N) (hw : gridWidth k h N ≤ δ) :
    let b := canonicalLogBoundary k h
    let B := canonicalStockBoundary k h
    let s := floorPrice k h
    N * (b (t+δ)-Real.log s) < b t-Real.log s ∧ N * (B (t+δ)-s) < B t-s := by
  intro b B s
  have hδ := (gridWidth_pos hk hh hn).trans_le hw
  have ht' := add_pos ht hδ
  have hv := speed_pos hk h
  let v := speed k h
  have ha := gapLowerConst_pos hk h
  have hu := gapUpperConst_pos k h
  have hn0 := zero_lt_one.trans hn
  have hq : Real.log (N * gapUpperConst k h / gapLowerConst k h) ≤ δ*v^2 :=
    (div_le_iff₀ (pow_pos hv 2)).mp hw
  have hi : N * gapUpperConst k h / gapLowerConst k h * tailScale v (t+δ) <
      tailScale v t := by
    let R := N*gapUpperConst k h / gapLowerConst k h
    have hR : 0 < R := by unfold R; positivity
    change R * _ < _
    rw [← Real.exp_log hR, tailScale, tailScale, ← Real.exp_add,Real.exp_lt_exp]
    have hl := Real.log_lt_log (show 0 < 1+t by positivity) (show 1+t < 1+(t+δ) by linarith)
    unfold R
    linarith
  rw [div_mul_eq_mul_div,div_lt_iff₀ ha,mul_comm (tailScale _ t),mul_assoc] at hi
  have hl : N * (b (t+δ)-Real.log s) < b t-Real.log s :=
    (mul_le_mul_of_nonneg_left (canonical_gap_sandwich hk hh ht').2 hn0.le).trans_lt
      (hi.trans_le (canonical_gap_sandwich hk hh ht).1)
  refine ⟨hl,?_⟩
  have hex (u : ℝ) (hp : 0 < u) : Real.exp (b u) = B u :=
    Real.exp_log ((floor_pos hk h).trans (stock_floor_strict hk hh hp))
  have hs : Real.exp (Real.log s) = s := Real.exp_log (floor_pos hk h)
  have he (x : ℝ) : Real.exp (b (t+δ)) * (x-b (t+δ)) ≤ Real.exp x - Real.exp (b (t+δ)) := by
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-b (t+δ))) (Real.exp_pos (b (t+δ))).le
    rw [← Real.exp_add,add_sub_cancel] at e
    linarith
  rw [← hex _ ht', ← hex _ ht]
  have he' := he (Real.log s)
  rw [hs] at he'
  linarith only [mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr hn.le),
    mul_lt_mul_of_pos_left hl (Real.exp_pos (b (t+δ))),he (b t)]

theorem canonical_uniform_midpoint (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t)
    (hw : gridWidth k h 2 ≤ δ) :
    let b := canonicalLogBoundary k h
    let B := canonicalStockBoundary k h
    2*b (t+δ) < b t + b (t+2*δ) ∧ 2*B (t+δ) < B t + B (t+2*δ) := by
  have hδ := (gridWidth_pos hk hh (by norm_num : (1:ℝ)<2)).trans_le hw
  obtain ⟨hl,hs⟩ := canonical_uniform_drop hk hh ht (by norm_num : (1:ℝ)<2) hw
  constructor
  · linarith [log_floor_strict hk hh (show 0 < t+2*δ by positivity)]
  · linarith [stock_floor_strict hk hh (show 0 < t+2*δ by positivity)]

/-- A coarse grid result implies a finite return on every finer grid. -/
private theorem subdivide {f : ℝ → ℝ} {n : ℕ}
    (h : 2*f (t+n*δ) < f t + f (t+2*(n*δ))) :
    ∃ i : ℕ, i+2 ≤ 2*n ∧ 2*f (t+i*δ+δ) < f (t+i*δ)+f (t+i*δ+2*δ) := by
  let g (i : ℕ) := f (t+i*δ)
  let d (i : ℕ) := g (i+1) - g i
  by_contra! hn
  have hstep (i : ℕ) (hi : i+2 ≤ 2*n) : d (i+1) ≤ d i := by
    have ht' := hn i hi
    have h1 : g (i+1) = f (t+i*δ+δ) := by unfold g; push_cast; ring_nf
    have h2 : g (i+1+1) = f (t+i*δ+2*δ) := by unfold g; push_cast; ring_nf
    unfold d
    rw [h2,h1]
    unfold g
    linarith
  have hpair (i : ℕ) (hi : i < n) : d (n+i) ≤ d i := by
    suffices ∀ j : ℕ, j ≤ n → d (j+i) ≤ d i from this n le_rfl
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [Nat.succ_add]
      exact (hstep _ (by omega)).trans (ih (by omega))
  have hs (i : ℕ) (hi : i ≤ n) : g (n+i)-g n ≤ g i - g 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hp := hpair i hi
      unfold d at hp
      rw [Nat.add_succ]
      linarith [ih (by omega)]
  have e := hs n le_rfl
  unfold g at e
  push_cast at e
  rw [show t+((n:ℝ)+n)*δ=t+2*(n*δ) by ring,zero_mul,add_zero] at e
  linarith

theorem canonical_bounded_wait (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t)
    (hδ : 0 < δ) {n : ℕ} (hn : gridWidth k h 2 ≤ n*δ) :
    ∃ i : ℕ, i+2 ≤ 2*n ∧
      let x := t+i*δ
      let b := canonicalLogBoundary k h
      let B := canonicalStockBoundary k h
      2*b (x+δ) < b x + b (x+2*δ) ∧ 2*B (x+δ) < B x + B (x+2*δ) := by
  obtain ⟨i,hi,hb⟩ := subdivide (canonical_uniform_midpoint hk hh ht hn).1
  refine ⟨i,hi,hb,?_⟩
  let x := t+i*δ
  let b := canonicalLogBoundary k h
  have hx : 0 < x := by unfold x; positivity
  have hex (u : ℝ) (hu : 0 < u) : Real.exp (b u) = canonicalStockBoundary k h u :=
    Real.exp_log ((floor_pos hk h).trans (stock_floor_strict hk hh hu))
  have he (y : ℝ) : Real.exp (b (x+δ)) * (y-b (x+δ)) ≤ Real.exp y - Real.exp (b (x+δ)) := by
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-b (x+δ))) (Real.exp_pos (b (x+δ))).le
    rw [← Real.exp_add,add_sub_cancel] at e
    linarith
  change 2*canonicalStockBoundary k h (x+δ) < canonicalStockBoundary k h x +
    canonicalStockBoundary k h (x+2*δ)
  rw [← hex _ (by positivity),← hex _ hx,← hex _ (by positivity)]
  change 2*b (x+δ) < b x + b (x+2*δ) at hb
  linarith only [he (b x),he (b (x+2*δ)),mul_lt_mul_of_pos_left hb (Real.exp_pos (b (x+δ)))]

private theorem mixed_from_drop {f : ℝ → ℝ} {N : ℝ} (hn : 1 < N)
    (hf : ∀ t, 0 < t → 0 < f t) (ds : List ℝ) (hds : (ds.length:ℝ) ≤ N)
    (hd : ∀ d ∈ ds, 0 < d ∧ ∀ t, 0 < t → N * f (t+d) < f t) (ht : 0 < t) :
    0 < mixedDiff ds f t ∧ mixedDiff ds f t ≤ f t ∧
    (N-ds.length)*f t ≤ N*mixedDiff ds f t := by
  induction ds generalizing t with
  | nil => simp [mixedDiff,hf t ht]
  | cons d ds ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at hds
    have hh : ∀ d ∈ ds, 0 < d ∧ ∀ t, 0 < t → N * f (t+d) < f t :=
      fun x hx => hd x (List.mem_cons_of_mem _ hx)
    obtain ⟨hp,hd'⟩ := hd d (by simp)
    have hs := ih (by linarith) hh ht
    have hs' := ih (by linarith) hh (add_pos ht hp)
    have hn0 := zero_lt_one.trans hn
    rw [mixedDiff,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hstrict : (N-(ds.length+1:ℝ))*f t < N*(mixedDiff ds f t - mixedDiff ds f (t+d)) := by
      linarith only [hs.2.2,mul_le_mul_of_nonneg_left hs'.2.1 hn0.le,hd' t ht]
    exact ⟨pos_of_mul_pos_right
      ((mul_nonneg (sub_nonneg.mpr hds) (hf t ht).le).trans_lt hstrict) hn0.le,
      (sub_le_self _ hs'.1.le).trans hs.2.1,hstrict.le⟩

/-- For every prescribed order there is a single spacing threshold valid
at all maturities, including for unequal steps. -/
theorem canonical_uniform_mixed (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t)
    {N : ℝ} (hn : 1 < N) (ds : List ℝ) (hds : (ds.length:ℝ) ≤ N)
    (hw : ∀ d ∈ ds, gridWidth k h N ≤ d) :
    0 < mixedDiff ds (fun u => canonicalLogBoundary k h u - Real.log (floorPrice k h)) t ∧
    0 < mixedDiff ds (fun u => canonicalStockBoundary k h u - floorPrice k h) t := by
  have hp := gridWidth_pos hk hh hn
  constructor
  · exact (mixed_from_drop (f := fun u => canonicalLogBoundary k h u - Real.log (floorPrice k h))
      hn (fun _ hu => sub_pos.mpr (log_floor_strict hk hh hu)) ds hds
      (fun d hd => ⟨hp.trans_le (hw d hd),
        fun _ hu => (canonical_uniform_drop hk hh hu hn (hw d hd)).1⟩) ht).1
  · exact (mixed_from_drop (f := fun u => canonicalStockBoundary k h u - floorPrice k h)
      hn (fun _ hu => sub_pos.mpr (stock_floor_strict hk hh hu)) ds hds
      (fun d hd => ⟨hp.trans_le (hw d hd),
        fun _ hu => (canonical_uniform_drop hk hh hu hn (hw d hd)).2⟩) ht).1

end
end AmericanPutConvexity.Geometry
