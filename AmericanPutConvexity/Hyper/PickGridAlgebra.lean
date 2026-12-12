import AmericanPutConvexity.Hyper.PickGridData

/-!
# From alternating grid differences to binomial averages

Expand the same operator using the shift and the signed first
difference, then using the shift and the identity.
-/

namespace AmericanPutConvexity.Hyper

open Geometry
noncomputable section

private def gridShift : Module.End ℝ (ℕ → ℝ) where
  toFun u k := u (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem gridShift_pow (n : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    (gridShift ^ n) u k = u (k + n) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih (gridShift u)

private theorem gridDiff_pow (n : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    ((1 - gridShift) ^ n) u k = gridDiff n u k := by
  induction n generalizing k with
  | zero => simp [gridDiff]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((1 - gridShift) ^ n) u k - ((1 - gridShift) ^ n) u (k+1) = _
    rw [ih, ih, gridDiff]

private theorem grid_binomial {A B : Module.End ℝ (ℕ → ℝ)} (h : Commute A B)
    (a b : ℝ) (N : ℕ) (u : ℕ → ℝ) :
    ((a • A + b • B)^N) u 0 =
      ∑ j ∈ Finset.range (N+1), (N.choose j : ℝ) * a^j * b^(N-j) *
        (B^(N-j)) ((A^j) u) 0 := by
  rw [((h.smul_left a).smul_right b).add_pow, LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_pow, smul_pow, smul_mul_assoc, mul_smul_comm, (h.pow_pow j (N-j)).eq]
  simp only [Module.End.mul_apply, Module.End.natCast_apply, LinearMap.smul_apply,
    map_nsmul, Pi.smul_apply]
  rw [smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  ring

theorem grid_weight_eq (u : ℕ → ℝ) (N : ℕ) (y : ℝ) :
    (∑ j ∈ Finset.range (N+1), gridWeight u N j * y^j) =
      ∑ r ∈ Finset.range (N+1), binWeight N r (1-y) * u r := by
  have hd : Commute (1 - gridShift) gridShift :=
    (Commute.one_left _).sub_left (Commute.refl _)
  have he : y • (1 - gridShift) + (1 : ℝ) • gridShift =
      (1-y) • gridShift + y • (1 : Module.End ℝ (ℕ → ℝ)) := by
    rw [smul_sub, sub_smul (1 : ℝ) y gridShift, one_smul]
    abel
  calc
    _ = ((y • (1 - gridShift) + (1 : ℝ) • gridShift)^N) u 0 := by
      rw [grid_binomial hd]
      apply Finset.sum_congr rfl
      intro j _
      rw [gridShift_pow, zero_add, gridDiff_pow, gridWeight]
      ring
    _ = _ := by
      rw [he, grid_binomial (Commute.one_right _)]
      simp only [binWeight, sub_sub_cancel, one_pow, Module.End.one_apply,
        gridShift_pow, zero_add]

theorem grid_weight_sum (u : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range (N+1), gridWeight u N j) = u 0 := by
  have he := grid_weight_eq u N 1
  simp only [one_pow, mul_one, sub_self] at he
  rw [he, Finset.sum_eq_single 0]
  · simp [binWeight]
  · intro j _ hj
    simp [binWeight, zero_pow hj]
  · simp

theorem grid_average_eq (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    mixSum (fun n => gridWeight (gridValues f n) (n^2)) n t = gridAverage f n t := by
  unfold gridAverage mixSum
  rw [← grid_weight_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Real.exp_nat_mul, show -((j : ℝ) / n) * t = j * (-t / (n : ℝ)) by ring]

end
end AmericanPutConvexity.Hyper
