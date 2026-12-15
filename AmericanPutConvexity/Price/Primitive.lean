import AmericanPutConvexity.Price.SmallJets

/-! # Antiderivatives and smooth local inverses -/

namespace AmericanPutConvexity.Price
open Filter Set
open scoped Topology ContDiff
noncomputable section

variable {f g : ℝ → ℝ} {x : ℝ}

theorem smooth_primitive (hf : ContDiffAt ℝ ∞ f x)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt g (f y) y) : ContDiffAt ℝ ∞ g x := by
  apply contDiffAt_infty.mpr
  intro n
  obtain ⟨S,h₁,h₂,h₃⟩ := mem_nhds_iff.mp
    (hd.and ((contDiffAt_infty.mp hf n).eventually (by simp)))
  have hg : ContDiffOn ℝ ((n:ℕ∞ω)+1) g S := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen h₂).mpr
    refine ⟨fun y hy => (h₁ hy).1.differentiableAt.differentiableWithinAt,
      fun h => by simp at h,?_⟩
    have h : ContDiffOn ℝ n f S := fun y hy => (h₁ hy).2.contDiffWithinAt
    exact h.congr fun _ hy => (h₁ hy).1.deriv
  exact (hg.contDiffAt (h₂.mem_nhds h₃)).of_le le_self_add

theorem SmallAt.primitive (hf : SmallAt f x)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt g (f y) y) : SmallAt g x := by
  obtain ⟨E,hE,h,hg⟩ := hf.2.enlarge {(g x:ℂ)}
  refine ⟨smooth_primitive hf.1 hd,E,hE,?_⟩
  have he : deriv g =ᶠ[𝓝 x] f := hd.mono fun _ hy => hy.deriv
  intro i
  cases i with
  | zero => exact h _ (Finset.mem_singleton_self _)
  | succ i =>
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq]
    exact hg _

theorem SmallAt.inverse (hf : SmallAt f (g x)) (hg : ContDiffAt ℝ ∞ g x)
    (he : (fun t => f (g t)) =ᶠ[𝓝 x] id) : SmallAt g x := by
  obtain ⟨E,hE,h,hf'⟩ := hf.2.enlarge {(g x:ℂ)}
  have hd : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 x]
      (fun y => deriv g y * deriv f (g y)) := by
    filter_upwards [hg.continuousAt.eventually (smooth_near hf.1),smooth_near hg,
      eventually_eventually_nhds.mpr he] with y hy hy' he'
    have hh := (hy.hasDerivAt.comp y hy'.hasDerivAt).congr_of_eventuallyEq
      (show (id:ℝ → ℝ) =ᶠ[𝓝 y] (fun t => f (g t)) from EventuallyEq.symm he')
    rw [mul_comm,← hh.deriv,deriv_id]
  have hn : deriv f (g x) ≠ 0 := right_ne_zero_of_mul (hd.self_of_nhds.symm.trans_ne one_ne_zero)
  refine ⟨hg,E,hE,?_⟩
  suffices hh : ∀ n, InField E x n g from fun i => hh i i le_rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact h _ (Finset.mem_singleton_self _)
  | succ n ih =>
    have ha : InField E (g x) n (deriv f) := InField.next (fun j _ => hf' j)
    have hb := ha.comp ih (smooth_deriv hf.1) hg
    have hc : InField E x n (fun _ => (1:ℝ)) := InField.const (by simp)
    have hw := (hc.congr hd).of_mul_smooth hb (smooth_deriv hg)
      ((smooth_deriv hf.1).comp x hg) hn
    intro j hj
    cases j with
    | zero => exact h _ (Finset.mem_singleton_self _)
    | succ j =>
      rw [iteratedDeriv_succ']
      exact hw j (by omega)

end
end AmericanPutConvexity.Price
