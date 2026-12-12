import AmericanPutConvexity.Hyper.PickBoundary
import AmericanPutConvexity.Hyper.PickGridAlgebra
import AmericanPutConvexity.Hyper.PickGridDecay
import AmericanPutConvexity.Hyper.PickGridLimit

/-!
# A finite observation test without differentiating the boundary

On the grid 0, 1/n, ..., n, weight the order-j backward stencil ending
at n by the binomial coefficient (n² choose j). If the negative weights
have arbitrarily small total mass, the function must have the lower
half-plane positivity property. This test only assumes continuity on
the open positive ray and bounded values.
-/

namespace AmericanPutConvexity.Hyper
open Set Filter Geometry
open scoped Topology
noncomputable section

def sampleWeight (f : ℝ → ℝ) (n j : ℕ) : ℝ := gridWeight (gridValues f n) (n^2) j

def negativeMass (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n^2+1), max (-sampleWeight f n j) 0

private def clippedWeight (f : ℝ → ℝ) (n j : ℕ) : ℝ :=
  if negativeMass f n ≤ 1 then max (sampleWeight f n j) 0 else 0

variable {f : ℝ → ℝ} {C a t : ℝ} {n : ℕ}

private theorem clipped_bound (f : ℝ → ℝ) : MixtureBound (clippedWeight f) (|f 0|+1) := by
  refine ⟨by positivity,fun n j => ?_,fun n => ?_⟩
  · unfold clippedWeight
    split
    · exact le_max_right _ _
    · exact le_rfl
  by_cases h : negativeMass f n ≤ 1
  · have hj (j : ℕ) : clippedWeight f n j =
        sampleWeight f n j + max (-sampleWeight f n j) 0 := by
      rw [clippedWeight,if_pos h]
      rcases le_total 0 (sampleWeight f n j) with h | h <;> simp [max_def] <;> split_ifs <;> linarith
    simp only [hj,Finset.sum_add_distrib]
    have he : ∑ j ∈ Finset.range (n^2+1), sampleWeight f n j = f 0 := by
      simpa only [sampleWeight,gridValues,Nat.cast_zero,zero_div] using grid_weight_sum (gridValues f n) (n^2)
    rw [he]
    exact add_le_add (le_abs_self _) h
  · simp only [clippedWeight,if_neg h,Finset.sum_const_zero]
    positivity

private theorem clipped_error (ht : 0 < t) (hn : negativeMass f n ≤ 1) :
    gridAverage f n t ≤ mixSum (clippedWeight f) n t ∧
    mixSum (clippedWeight f) n t ≤ gridAverage f n t + negativeMass f n := by
  rw [← grid_average_eq]
  simp only [mixSum,clippedWeight,if_pos hn]
  unfold negativeMass
  constructor
  · apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    let w := sampleWeight f n j
    let u := Real.exp (-((j:ℝ)/n)*t)
    have he : u ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht.le)
    change max w 0 * u ≤ w*u + max (-w) 0
    rcases le_total 0 w with hw | hw
    · simp [max_eq_left hw,max_eq_right (neg_nonpos.mpr hw)]
    · rw [max_eq_right hw,max_eq_left (neg_nonneg.mpr hw),zero_mul]
      nlinarith

private theorem grid_lower_pick_of_small (hf : ∀ t : ℝ, 0 < t → ContinuousAt f t)
    (hb : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |f x| ≤ C)
    (F : Filter ℕ) [F.NeBot] [F.IsCountablyGenerated] (hF : F ≤ atTop)
    (hm : Tendsto (negativeMass f) F (𝓝 0)) : HasLowerPick f := by
  have hw := clipped_bound f
  have hconv (t : ℝ) (ht : 0 < t) :
      Tendsto (fun n => mixSum (clippedWeight f) n t) F (𝓝 (f t)) := by
    have h₁ := (grid_average_limit (hf t ht) hb ht).mono_left hF
    have h₂ := h₁.add hm
    rw [add_zero] at h₂
    have h := (hm.eventually (gt_mem_nhds zero_lt_one)).mono
      (fun n hn => clipped_error ht (show negativeMass f n ≤ 1 from le_of_lt hn))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ (h.mono fun _ hh => hh.1) (h.mono fun _ hh => hh.2)
  obtain ⟨P,L,hL,hLa,hP,hs,hlim⟩ := mix_normal_with hw F
  refine ⟨P,hP,hs,?_⟩
  intro z hz hz'
  exact tendsto_nhds_unique (hlim z hz) ((mix_converges_with hw F hconv hz').mono_left hLa)

theorem negative_mass_separated (hf : ∀ t : ℝ, 0 < t → ContinuousAt f t)
    (hb : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |f x| ≤ C) (hn : ¬ HasLowerPick f) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, η ≤ negativeMass f n := by
  by_contra! h
  have hs (m : ℕ) : ∃ n ≥ m, negativeMass f n < 1/((m:ℝ)+1) := by
    have he := h (1/((m:ℝ)+1)) (by positivity)
    exact frequently_atTop.mp he m
  choose a ha hm using hs
  have hA : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  apply hn
  refine grid_lower_pick_of_small hf hb (map a atTop) hA ?_
  apply tendsto_map'
  exact squeeze_zero (fun m => by simp only [Function.comp_apply,negativeMass]; exact Finset.sum_nonneg (fun _ _ => le_max_right _ _))
    (fun m => (hm m).le) tendsto_one_div_add_atTop_nhds_zero_nat

end
end AmericanPutConvexity.Hyper
