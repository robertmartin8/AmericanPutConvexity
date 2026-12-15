import AmericanPutConvexity.Price.Primitive

/-! # Elementary functions and the usual standard Gaussian distribution function -/

namespace AmericanPutConvexity.Price
open Filter Set MeasureTheory
open scoped Topology ContDiff
noncomputable section

theorem SmallAt.exponential (x : ℝ) : SmallAt Real.exp x := by
  let S : Finset ℂ := {(Real.exp x:ℂ)}
  let E := IntermediateField.adjoin ℚ (S:Set ℂ)
  refine ⟨Real.contDiff_exp.contDiffAt,E,⟨S,rfl⟩,?_⟩
  intro i
  induction i with
  | zero => exact IntermediateField.subset_adjoin ℚ _ (show (Real.exp x:ℂ) ∈ (S:Set ℂ) by simp [S])
  | succ i ih => rwa [iteratedDeriv_succ',Real.deriv_exp]

theorem SmallAt.log {x : ℝ} (hx : x ≠ 0) : SmallAt Real.log x := by
  apply ((SmallAt.const 1 x).div (SmallAt.var x) hx).primitive
  filter_upwards [eventually_ne_nhds hx] with y hy
  simpa only [id_eq,one_div] using Real.hasDerivAt_log hy

theorem SmallAt.sqrt {x : ℝ} (hx : 0 < x) : SmallAt Real.sqrt x := by
  have h := SmallAt.var (Real.sqrt x)
  apply (h.mul h).inverse (Real.contDiffAt_sqrt hx.ne')
  filter_upwards [lt_mem_nhds hx] with y hy using Real.mul_self_sqrt (le_of_lt hy)

theorem SmallAt.trig (x : ℝ) : SmallAt Real.sin x ∧ SmallAt Real.cos x := by
  let S : Finset ℂ := {(Real.sin x:ℂ),(Real.cos x:ℂ)}
  let E := IntermediateField.adjoin ℚ (S:Set ℂ)
  have h (i : ℕ) : Complex.ofReal (iteratedDeriv i Real.sin x) ∈ E ∧
      Complex.ofReal (iteratedDeriv i Real.cos x) ∈ E := by
    induction i with
    | zero =>
      constructor
      · exact IntermediateField.subset_adjoin ℚ _
          (show (Real.sin x:ℂ) ∈ (S:Set ℂ) by simp [S])
      · exact IntermediateField.subset_adjoin ℚ _
          (show (Real.cos x:ℂ) ∈ (S:Set ℂ) by simp [S])
    | succ i ih =>
      rw [iteratedDeriv_succ',iteratedDeriv_succ',Real.deriv_sin,Real.deriv_cos',
        iteratedDeriv_fun_neg,Complex.ofReal_neg]
      exact ⟨ih.2,E.neg_mem ih.1⟩
  exact ⟨⟨Real.contDiff_sin.contDiffAt,E,⟨S,rfl⟩,fun i => (h i).1⟩,
    ⟨Real.contDiff_cos.contDiffAt,E,⟨S,rfl⟩,fun i => (h i).2⟩⟩

theorem SmallAt.arctan (x : ℝ) : SmallAt Real.arctan x := by
  have h := SmallAt.var x
  have h₁ := SmallAt.const 1 x
  apply (h₁.div (h₁.add (h.mul h)) (by simp [← sq]; positivity)).primitive
  exact Eventually.of_forall fun y => by simpa only [id_eq,sq] using Real.hasDerivAt_arctan y

theorem SmallAt.rpow {f g : ℝ → ℝ} {x : ℝ}
    (hf : SmallAt f x) (hg : SmallAt g x) (hx : 0 < f x) :
    SmallAt (fun y => (f y) ^ (g y)) x := by
  apply ((SmallAt.exponential _).comp (((SmallAt.log hx.ne').comp hf).mul hg)).congr
  filter_upwards [hf.1.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact (Real.rpow_def_of_pos hy _).symm

def gaussian (y : ℝ) := Real.exp (-(y*y)/2) / Real.sqrt (2*Real.pi)
def normalCDF (x : ℝ) := ∫ y in Iic x, gaussian y

theorem normalCDF_deriv (x : ℝ) : HasDerivAt normalCDF (gaussian x) x := by
  have hc : Continuous gaussian := by unfold gaussian;fun_prop
  have hi : Integrable gaussian := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).div_const
      (Real.sqrt (2*Real.pi))
    refine h.congr (Eventually.of_forall fun y => ?_)
    unfold gaussian
    dsimp
    ring_nf
  have he : normalCDF = fun t => (∫ y in (0:ℝ)..t, gaussian y) + normalCDF 0 := by
    funext t
    exact sub_eq_iff_eq_add.mp
      (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

theorem SmallAt.normal (x : ℝ) : SmallAt normalCDF x := by
  have h := SmallAt.var x
  have h₂ := SmallAt.const 2 x
  have hs := ((SmallAt.const 0 x).sub (h.mul h)).div h₂ (by norm_num)
  have hg : SmallAt gaussian x := by
    unfold gaussian
    simpa only [zero_sub,id_eq] using
      ((SmallAt.exponential _).comp hs).div (SmallAt.const (Real.sqrt (2*Real.pi)) x)
        (by positivity)
  exact hg.primitive (Eventually.of_forall normalCDF_deriv)

end
end AmericanPutConvexity.Price
