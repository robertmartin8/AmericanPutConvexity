import AmericanPutConvexity.Hyper.StrictFloor
import AmericanPutConvexity.Hyper.Put

/-! # Recurring strict midpoint convexity at every fixed spacing

If a strictly positive gap decays at least exponentially, each arithmetic
progression contains arbitrarily late triples with a quantitative positive
second difference. This result is weaker than convexity on a whole tail.
-/

namespace AmericanPutConvexity.Geometry
open Filter Hyper Stopping
open scoped Topology

theorem quantitative_return {u : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hp : ∀ n, 0 < u n)
    (hz : Tendsto (fun n => u n / r^n) atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 0)) (N : ℕ) :
    ∃ n ≥ N, (1-r)^2 * u n < u (n+2) - 2*u (n+1) + u n := by
  have hdrop : ∃ n ≥ N, u (n+1) < r*u n := by
    by_contra! hn
    have hmono : Monotone (fun j : ℕ => u (N+j) / r^(N+j)) := by
      apply monotone_nat_of_le_succ
      intro j
      rw [← Nat.add_assoc,pow_succ]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_right (hn (N+j) (by omega)) (pow_pos hr (N+j)).le
      linarith only [h]
    have hlim := hz.comp (tendsto_atTop_mono (fun i : ℕ => Nat.le_add_left i N) tendsto_id)
    exact (not_lt_of_ge (ge_of_tendsto hlim (Eventually.of_forall
      (fun i => hmono (Nat.zero_le i))))) (div_pos (hp _) (pow_pos hr _))
  obtain ⟨n,hn,hneg⟩ := hdrop
  let g : ℕ → ℝ := fun j => u (j+1) - r*u j
  have hg : g n < 0 := sub_neg.mpr hneg
  have hgl : Tendsto g atTop (𝓝 0) := by
    simpa only [g,Function.comp_def,mul_zero, sub_zero] using
      (hu.comp (tendsto_add_atTop_nat 1)).sub (hu.const_mul r)
  by_contra! hbad
  have hall : ∀ j : ℕ, g (n+j) ≤ g n := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have hj : g (n+j) < 0 := ih.trans_lt hg
      have hm : (2-r)*g (n+j) ≤ g (n+j) := by nlinarith
      rw [← Nat.add_assoc]
      apply le_trans _ (hm.trans ih)
      have hb := hbad (n+j) (by omega)
      unfold g
      linarith only [hb]
  have hlim := hgl.comp (tendsto_atTop_mono (fun i : ℕ => Nat.le_add_left i n) tendsto_id)
  exact hg.not_ge (le_of_tendsto hlim (Eventually.of_forall hall))

variable {k h t δ q₀ : ℝ}

theorem log_gap_scaled_zero (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) (hδ : 0 < δ)
    (hq : q₀ < speed k h ^ 2) :
    Tendsto (fun n : ℕ => (canonicalLogBoundary k h (t+n*δ) - Real.log (floorPrice k h)) /
      Real.exp (-q₀*δ)^n) atTop (𝓝 0) := by
  let R := speed k h ^ 2
  let a := (k-h-1)/2
  let s := floorPrice k h
  let C := 4 * (Real.exp |a| * Real.exp (|a| * (-Real.log s))) / s
  have hd : 0 < (R-q₀)*δ := mul_pos (sub_pos.mpr hq) hδ
  have hz : Tendsto (fun n : ℕ => Real.exp (-((R-q₀)*δ) * n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hd))
  have hlim := hz.const_mul (C * Real.exp (-R*t))
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro n
    exact div_nonneg (sub_nonneg.mpr (log_floor_strict hk hh (by positivity)).le) (by positivity)
  intro n
  have hb := log_gap_bound hk hh (show 0 < t+(n:ℝ)*δ by positivity)
  dsimp only at hb
  rw [logGap,logPrice,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hb
  apply (div_le_div_of_nonneg_right ((le_abs_self _).trans hb) (by positivity :
    0 ≤ Real.exp (-q₀*δ)^n)).trans_eq
  change C * Real.exp (-R*(t+n*δ)) / _ = _
  dsimp only
  rw [← Real.exp_nat_mul,mul_div_assoc,← Real.exp_sub,mul_assoc,← Real.exp_add]
  ring_nf

/-- Every grid of positive maturities has arbitrarily late convex triples.
The quantitative bound can approach the exponential profile's second
difference as closely as desired by choosing q₀ below the threshold. -/
theorem canonical_log_returns (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) (hδ : 0 < δ)
    (hq : 0 < q₀) (hl : q₀ < speed k h ^ 2) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      let x := t + n*δ
      let b := canonicalLogBoundary k h
      (1-Real.exp (-q₀*δ))^2 * (b x - Real.log (floorPrice k h)) <
        b (x+2*δ) - 2*b (x+δ) + b x := by
  have hg : Tendsto (fun n : ℕ => t + (n:ℝ)*δ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  have hu := ((canonical_log_limit hk hh).comp hg).sub_const (Real.log (floorPrice k h))
  rw [sub_self] at hu
  obtain ⟨n, hn, h⟩ := quantitative_return (Real.exp_pos (-q₀*δ))
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) hδ))
    (fun i : ℕ => sub_pos.mpr (log_floor_strict hk hh (show 0 < t+(i:ℝ)*δ by positivity)))
    (log_gap_scaled_zero hk hh ht hδ hl) hu N
  refine ⟨n,hn,?_⟩
  dsimp only
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,add_mul,one_mul,← add_assoc] at h
  linarith only [h]

private theorem exp_support (x y : ℝ) :
    Real.exp y * (x-y) ≤ Real.exp x - Real.exp y := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  rw [← Real.exp_add, add_sub_cancel] at he
  linarith

/-- Both observables bend strictly upwards on the very same triples. -/
theorem canonical_joint_returns (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) (hδ : 0 < δ)
    (N : ℕ) : ∃ n : ℕ, N ≤ n ∧
      let x := t + n*δ
      let b := canonicalLogBoundary k h
      let B := canonicalStockBoundary k h
      2*b (x+δ) < b x + b (x+2*δ) ∧ 2*B (x+δ) < B x + B (x+2*δ) := by
  have hr := pow_pos (speed_pos hk h) 2
  obtain ⟨n,hn,hb⟩ := canonical_log_returns hk hh ht hδ (half_pos hr) (half_lt_self hr) N
  let x := t + (n:ℝ)*δ
  let b := canonicalLogBoundary k h
  have hx : 0 < x := by unfold x; positivity
  have hp := sub_pos.mpr (log_floor_strict hk hh hx)
  have he := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (half_pos hr)) hδ)
  have he' := mul_pos (pow_pos (sub_pos.mpr he) 2) hp
  have hb' : 0 < b (x+2*δ) - 2*b (x+δ) + b x := he'.trans hb
  refine ⟨n, hn, ?_⟩
  change 2*b (x+δ) < b x + b (x+2*δ) ∧ _
  refine ⟨by linarith only [hb'], ?_⟩
  have hex (u : ℝ) (hu : 0 < u) : Real.exp (b u) = canonicalStockBoundary k h u :=
    Real.exp_log ((floor_pos hk h).trans (stock_floor_strict hk hh hu))
  change 2*canonicalStockBoundary k h (x+δ) <
    canonicalStockBoundary k h x + canonicalStockBoundary k h (x+2*δ)
  rw [← hex _ (by positivity), ← hex _ hx, ← hex _ (by positivity)]
  linarith only [exp_support (b x) (b (x+δ)),exp_support (b (x+2*δ)) (b (x+δ)),
    mul_pos (Real.exp_pos (b (x+δ))) hb']

end AmericanPutConvexity.Geometry
