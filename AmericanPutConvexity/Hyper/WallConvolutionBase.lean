import AmericanPutConvexity.Hyper.WallWeights
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-! # Integrability of the radial weights -/

namespace AmericanPutConvexity.Hyper.Wall
open MeasureTheory Set Filter
open scoped Topology
noncomputable section


theorem shape_int :
    IntegrableOn shape (Ioi 0) ∧ (∫ r in Ioi 0, shape r) ≤ 2 := by
  let g := fun t : ℝ => -2 / Real.sqrt (1+t)
  have hd : ∀ t ∈ Ici 0, HasDerivAt g (shape t) t := by
    intro t ht
    have h : 0 < 1+t := by linarith [mem_Ici.mp ht]
    have hs := (Real.sqrt_pos.mpr h)
    convert! (hasDerivAt_const t (-2:ℝ)).div (((hasDerivAt_id' t).const_add 1).sqrt h.ne') hs.ne' using 1
    unfold shape amp
    field_simp
    nlinarith [Real.sq_sqrt h.le]
  have hp : ∀ t ∈ Ioi 0, 0 ≤ shape t := fun _ ht => (shape_pos (mem_Ioi.mp ht).le).le
  have ht : Tendsto g atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono
      (show (fun t : ℝ => t) ≤ (fun t => 1+t) from fun _ => le_add_of_nonneg_left zero_le_one)
      tendsto_id)).const_div_atTop _
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht]
  norm_num [g]

end
end AmericanPutConvexity.Hyper.Wall
