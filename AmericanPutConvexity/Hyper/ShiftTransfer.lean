import AmericanPutConvexity.Hyper.ShiftCore

/-! # Transfer of algebraic independence through the time-weighted Fourier windows -/

namespace AmericanPutConvexity.Hyper.Shift
open Filter MvPolynomial
open scoped Topology
noncomputable section

variable {ι : Type} {r : ℂ} {Y : ι → ℝ → ℂ} {X : ι → PowerSeries ℂ}
  {g : ℝ → ℂ} {a : PowerSeries ℂ}

private def weighted (Y : ι → ℝ → ℂ) (g : ℝ → ℂ) (l : ℕ) (P : MvPolynomial ι ℂ) :
    ℝ → ℂ := fun t => (t:ℂ)^l * (g t * eval (fun i => Y i t) P)

private theorem weighted_limit (W : FourierWindows r) (hg : W.R g a)
    (hY : ∀ i, W.R (Y i) (X i)) {n : ℕ} (hn : 0 < n)
    (l : ℕ) (P : MvPolynomial ι ℂ) :
    Tendsto (fun k => W.z k ^ l * W.J n 0 k (weighted Y g l P)) atTop
      (𝓝 (PowerSeries.coeff n (a * aeval X P))) := by
  induction P using MvPolynomial.induction_on generalizing a g with
  | C c =>
    have ht : weighted Y g l (C c) = c • (fun t : ℝ => (t : ℂ)^l * g t) := by
      funext t
      simp only [weighted, eval_C, Pi.smul_apply, smul_eq_mul]
      ring
    have he : a * algebraMap ℂ (PowerSeries ℂ) c = c • a := by
      rw [mul_comm, Algebra.smul_def]
    rw [ht, aeval_C, he, PowerSeries.coeff_smul]
    simpa only [map_smul, smul_eq_mul, mul_left_comm c, ite_true] using
      (W.time_limit hg hn l 0).const_mul c
  | add P Q hP hQ =>
    have ht : weighted Y g l (P + Q) = weighted Y g l P + weighted Y g l Q := by
      funext t
      simp only [weighted, map_add, Pi.add_apply, mul_add]
    simpa only [ht, map_add, mul_add] using (hP hg).add (hQ hg)
  | mul_X P i hP =>
    have ht : weighted Y g l (P * MvPolynomial.X i) = weighted Y (g * Y i) l P := by
      funext t
      simp only [weighted, map_mul, eval_X, Pi.mul_apply]
      ring
    rw [ht, map_mul (aeval X), aeval_X, mul_comm (aeval X P), ← mul_assoc]
    exact hP (W.product hg (hY i))

private theorem weighted_top (W : FourierWindows r) (hg : W.R g a)
    (hY : ∀ i, W.R (Y i) (X i)) {n : ℕ} (hn : 0 < n)
    {l d : ℕ} (hl : l ≤ d) (P : MvPolynomial ι ℂ) :
    Tendsto (fun k => W.z k ^ d * W.J n 0 k (weighted Y g l P)) atTop
      (𝓝 (if l = d then PowerSeries.coeff n (a * aeval X P) else 0)) := by
  have ht := weighted_limit W hg hY hn l P
  by_cases he : l = d
  · subst l
    rw [if_pos rfl]
    exact ht
  have hz := (W.small.pow (d-l)).mul ht
  rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hl he)), zero_mul] at hz
  rw [if_neg he]
  apply hz.congr'
  filter_upwards with k
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hl]

private theorem weighted_zero (W : FourierWindows r) (hg : W.R g a)
    (hY : ∀ i, W.R (Y i) (X i)) {d n : ℕ} (hn : 0 < n) (P : ℕ → MvPolynomial ι ℂ)
    (he : ∀ᶠ t : ℝ in atTop, expr Y d P t = 0) :
    PowerSeries.coeff n (a * aeval X (P d)) = 0 := by
  let u := ∑ l ∈ Finset.range (d+1), weighted Y g l (P l)
  have hu : ∀ᶠ t : ℝ in atTop, u t = 0 := by
    filter_upwards [he] with t ht
    suffices u t = g t * expr Y d P t by rw [this, ht, mul_zero]
    simp only [u, Finset.sum_apply, expr, Finset.mul_sum, weighted]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  have ht := tendsto_finsetSum (Finset.range (d+1))
    (fun l hl => weighted_top W hg hY hn (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) (P l))
  have hm : d ∈ Finset.range (d+1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  rw [Finset.sum_eq_single_of_mem d hm (fun l _ hld => if_neg hld), if_pos rfl] at ht
  have ht' : Tendsto (fun k => W.z k ^ d * W.J n 0 k u) atTop
      (𝓝 (PowerSeries.coeff n (a * aeval X (P d)))) := by
    simpa only [u, map_sum, Finset.mul_sum] using ht
  apply tendsto_nhds_unique ht'
  simp only [W.tail n hn u hu, mul_zero]
  exact tendsto_const_nhds

/-- A nonzero represented factor with zero constant term transfers
the positive-mode limits to all coefficients, including degree zero. -/
theorem free_of_independent {ι : Type} {r : ℂ} (W : FourierWindows r)
    {g : ℝ → ℂ} {a : PowerSeries ℂ} (hg : W.R g a) (ha : a ≠ 0)
    (h0 : PowerSeries.coeff 0 a = 0) {Y : ι → ℝ → ℂ} {X : ι → PowerSeries ℂ}
    (hY : ∀ i, W.R (Y i) (X i)) (hX : AlgebraicIndependent ℂ X) : Free Y := by
  intro d P hp h
  have top {e : ℕ} (he : ∀ᶠ t : ℝ in atTop, expr Y e P t = 0) : P e = 0 := by
    have hz : a * aeval X (P e) = 0 := by
      apply PowerSeries.ext
      intro n
      rw [map_zero]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, zero_mul]
      · exact weighted_zero W hg hY hn P he
    exact hX.eq_zero_of_aeval_eq_zero _ ((mul_eq_zero.mp hz).resolve_left ha)
  induction d with
  | zero =>
    obtain ⟨j,hj,hpj⟩ := hp
    exact hpj ((Nat.eq_zero_of_le_zero hj).symm ▸ top h)
  | succ d ih =>
    have hd := top h
    apply ih
    · obtain ⟨j,hj,hpj⟩ := hp
      exact ⟨j, Nat.le_of_lt_succ (lt_of_le_of_ne hj (fun he => hpj (he.symm ▸ hd))), hpj⟩
    · filter_upwards [h] with t ht
      simpa only [expr, Finset.sum_range_succ (n := d+1), hd, map_zero, mul_zero, add_zero]
        using ht

end
end AmericanPutConvexity.Hyper.Shift
