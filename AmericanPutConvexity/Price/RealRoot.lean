import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Algebra.Polynomial

/-! # Real specializations. Persistence of a simple root -/

namespace AmericanPutConvexity.Price.Reduction
open Set Filter Polynomial
open scoped Topology
noncomputable section

/-- The real minimal-polynomial root is simple even when the base is
an integrally closed coefficient ring rather than a field. -/
theorem minpoly_simple {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CharZero A] [Algebra A ℝ] [Module.IsTorsionFree A ℝ] {x : ℝ} (hx : IsIntegral A x) :
    deriv (fun y => (minpoly A x).eval₂ (algebraMap A ℝ) y) x ≠ 0 := by
  have hn := (minpoly.natDegree_pos hx).ne'
  have h : (aeval x) (derivative (minpoly A x)) ≠ 0 := by
    intro hz
    exact (natDegree_derivative_lt hn).not_ge
      (natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hx hz) (derivative_ne_zero.mpr hn))
  simp_rw [← eval_map]
  rw [((Polynomial.map _ _).hasDerivAt _).deriv,derivative_map,eval_map]
  exact h

private theorem bracket_pos {f : ℝ → ℝ} {x a b : ℝ} (ha : a < x) (hb : x < b)
    (hz : f x = 0) (hd : 0 < deriv f x) :
    ∃ l r : ℝ, a < l ∧ l < r ∧ r < b ∧ f l < 0 ∧ 0 < f r := by
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos hd hz
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,hs⟩ := (nhds_basis_Ioo x).eventually_iff.mp he
  obtain ⟨l,hl,hl'⟩ := exists_between (max_lt ha hu)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hb hv)
  have hl₀ := max_lt_iff.mp hl
  have hr₀ := lt_min_iff.mp hr'
  exact ⟨l,r,hl₀.1,hl'.trans hr,hr₀.1,
    sign_eq_neg_one_iff.mp ((hs ⟨hl₀.2,hl'.trans hv⟩).trans
      (sign_eq_neg_one_iff.mpr (sub_neg.mpr hl'))),
    sign_eq_one_iff.mp ((hs ⟨hu.trans hr,hr₀.2⟩).trans
      (sign_eq_one_iff.mpr (sub_pos.mpr hr)))⟩

theorem bracket {f : ℝ → ℝ} {x a b : ℝ} (ha : a < x) (hb : x < b)
    (hz : f x = 0) (hd : deriv f x ≠ 0) :
    ∃ l r : ℝ, a < l ∧ l < r ∧ r < b ∧
      ((f l < 0 ∧ 0 < f r) ∨ (f r < 0 ∧ 0 < f l)) := by
  rcases hd.lt_or_gt with h|h
  · have h' : 0 < deriv (fun y => -f y) x := by rw [deriv.fun_neg']; exact neg_pos.mpr h
    obtain ⟨l,r,h₁,h₂,h₃,h₄,h₅⟩ := bracket_pos ha hb (by simp [hz]) h'
    exact ⟨l,r,h₁,h₂,h₃,Or.inr ⟨neg_pos.mp h₅,neg_neg_iff_pos.mp h₄⟩⟩
  · obtain ⟨l,r,h₁,h₂,h₃,h₄⟩ := bracket_pos ha hb hz h
    exact ⟨l,r,h₁,h₂,h₃,Or.inl h₄⟩

theorem simple_real_root {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : ∀ a, Continuous (f a)) (hs : ∀ b, Continuous (fun a => f a b))
    (hz : f x y = 0) (hd : deriv (f x) y ≠ 0)
    {V : Set (ℝ × ℝ)} (hv : V ∈ 𝓝 (x,y)) :
    ∀ᶠ a in 𝓝 x, ∃ b, (a,b) ∈ V ∧ f a b = 0 := by
  obtain ⟨U,hu,W,hw,hsu⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨⟨l,r⟩,⟨hl,hr⟩,hW⟩ := (nhds_basis_Ioo y).mem_iff.mp hw
  obtain ⟨s,t,h₁,h₂,h₃,h₄⟩ := bracket hl hr hz hd
  have hbox {a b : ℝ} (ha : a ∈ U) (hb : b ∈ Icc s t) : (a,b) ∈ V :=
    hsu ⟨ha,hW ⟨h₁.trans_le hb.1,hb.2.trans_lt h₃⟩⟩
  rcases h₄ with h|h
  · filter_upwards [hu,(hs s).continuousAt.eventually (gt_mem_nhds h.1),
      (hs t).continuousAt.eventually (lt_mem_nhds h.2)] with a ha hs' ht'
    obtain ⟨b,hb,he⟩ := intermediate_value_Icc h₂.le (hf a).continuousOn
      (show (0:ℝ) ∈ Icc (f a s) (f a t) from ⟨le_of_lt hs',le_of_lt ht'⟩)
    exact ⟨b,hbox ha hb,he⟩
  · filter_upwards [hu,(hs t).continuousAt.eventually (gt_mem_nhds h.1),
      (hs s).continuousAt.eventually (lt_mem_nhds h.2)] with a ha ht' hs'
    obtain ⟨b,hb,he⟩ := intermediate_value_Icc' h₂.le (hf a).continuousOn
      (show (0:ℝ) ∈ Icc (f a t) (f a s) from ⟨le_of_lt ht',le_of_lt hs'⟩)
    exact ⟨b,hbox ha hb,he⟩

end
end AmericanPutConvexity.Price.Reduction
