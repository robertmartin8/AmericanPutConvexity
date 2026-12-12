import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AmericanPutConvexity.Geometry

open Filter
open scoped Topology

/-- Alternating forward differences, with positive first difference on a
decreasing sequence. -/
noncomputable def gridDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, u, n => u n
  | m+1, u, n => gridDiff m u n - gridDiff m u (n+1)

theorem gridDiff_tendsto {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (m : ℕ) :
    Tendsto (gridDiff m u) atTop (𝓝 0) := by
  induction m with
  | zero => exact hu
  | succ m ih =>
    have h := ih.sub (ih.comp (tendsto_add_atTop_nat 1))
    rw [sub_zero] at h
    exact h


private theorem tail_max {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0)) (N : ℕ)
    (hp : 0 < v N) : ∃ k ≥ N, ∀ n ≥ N, v n ≤ v k := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hv.eventually (gt_mem_nhds hp))
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.Icc N (max N T)) v
    (Finset.nonempty_Icc.mpr (le_max_left N T))
  refine ⟨k, (Finset.mem_Icc.mp hk).1, fun n hn => ?_⟩
  by_cases ht : n ≤ max N T
  · exact hmax n (Finset.mem_Icc.mpr ⟨hn, ht⟩)
  · exact (hT n (by omega)).le.trans
      (hmax N (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left N T⟩))

private theorem strict_below_geometric {u : ℕ → ℝ} {r C : ℝ} {m N : ℕ}
    (hr : 0 < r) (hr1 : r < 1) (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ n ≥ N, gridDiff m u n < (1-r)^m * C * r^n) :
    ∀ n ≥ N, u n < C * r^n := by
  induction m with
  | zero => simpa only [gridDiff, pow_zero, one_mul] using h
  | succ m ih =>
    apply ih
    let v := fun n : ℕ => gridDiff m u n - (1-r)^m * C * r^n
    have hv : Tendsto v atTop (𝓝 0) := by
      have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul ((1-r)^m * C)
      rw [mul_zero] at hg
      simpa only [sub_zero] using (gridDiff_tendsto hu m).sub hg
    have hstep (n : ℕ) (hn : N ≤ n) : v n < v (n+1) := by
      have hs := h n hn
      rw [gridDiff, pow_succ] at hs
      dsimp [v]
      rw [pow_succ r]
      linarith
    intro n hn
    have hle : v (n+1) ≤ 0 := by
      apply ge_of_tendsto hv
      filter_upwards [eventually_ge_atTop (n+1)] with k hk
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk hle => exact hle.trans (hstep k (by omega)).le
    exact sub_neg.mp ((hstep n hn).trans_le hle)

/-- On every tail, a positive sequence decaying faster than a geometric
sequence attains at least its geometric relative difference of any fixed order. -/
theorem all_order_return {u : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hp : ∀ n, 0 < u n) (hz : Tendsto (fun n => u n / r^n) atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 0)) (m N : ℕ) :
    ∃ n ≥ N, (1-r)^m * u n ≤ gridDiff m u n := by
  obtain ⟨k, hk, hmax⟩ := tail_max hz N (div_pos (hp N) (pow_pos hr N))
  let C := u k / r^k
  have hC (n : ℕ) (hn : N ≤ n) : u n ≤ C * r^n :=
    (div_le_iff₀ (pow_pos hr n)).mp (hmax n hn)
  by_contra! h
  have hb (n : ℕ) (hn : N ≤ n) : gridDiff m u n < (1-r)^m * C * r^n := by
    rw [mul_assoc]
    exact (h n hn).trans_le (mul_le_mul_of_nonneg_left (hC n hn)
      (pow_nonneg (sub_nonneg.mpr hr1.le) m))
  have hlt := strict_below_geometric hr hr1 hu hb k hk
  exact (lt_irrefl (u k)) (by simpa only [C, div_mul_cancel₀ _ (pow_pos hr k).ne'] using hlt)

end AmericanPutConvexity.Geometry
