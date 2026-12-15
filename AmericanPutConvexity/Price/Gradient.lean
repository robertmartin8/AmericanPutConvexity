import AmericanPutConvexity.Price.Caloric

/-! # Interior spatial gradient bound, by reflection and a quadratic barrier

Only the maximum principle on a compact rectangle is needed.
-/

namespace AmericanPutConvexity.Price
open Set Filter Boundary
open scoped Topology
noncomputable section

variable {u : Plane} {U : Set (ℝ × ℝ)} {x t y s R M : ℝ}

private def barrier (u : Plane) (x t R A e y s : ℝ) : ℝ :=
  e * (u (x+y,s) - u (x-y,s)) - A * (3*R*y - 2*y^2 + (t-s))

private def bx (u : Plane) (x R A e y s : ℝ) : ℝ :=
  e * (X u (x+y,s) + X u (x-y,s)) - A * (3*R-4*y)

private theorem barrier_dx (hc : Caloric u U) (hp : (x+y,s) ∈ U) (hm : (x-y,s) ∈ U)
    (t R A e : ℝ) :
    HasDerivAt (fun z => barrier u x t R A e z s) (bx u x R A e y s) y := by
  have h₁ := (hc.dx hp).comp y ((hasDerivAt_id' y).const_add x)
  have h₂ := (hc.dx hm).comp y ((hasDerivAt_id' y).const_sub x)
  have h₃ := ((((hasDerivAt_id' y).const_mul (3*R)).sub
    (((hasDerivAt_id' y).pow 2).const_mul 2)).add_const (t-s)).const_mul A
  convert! (((h₁.sub h₂).const_mul e).sub h₃) using 1
  simp only [bx,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

private theorem barrier_dxx (hc : Caloric u U) (hp : (x+y,s) ∈ U) (hm : (x-y,s) ∈ U)
    (t R A e : ℝ) : deriv (deriv (fun z => barrier u x t R A e z s)) y =
    e * (X (X u) (x+y,s) - X (X u) (x-y,s)) + 4*A := by
  have hh : deriv (fun z => barrier u x t R A e z s) =ᶠ[𝓝 y]
      (fun z => bx u x R A e z s) := by
    have h₁ : ContinuousAt (fun z => (x+z,s)) y := by fun_prop
    have h₂ : ContinuousAt (fun z => (x-z,s)) y := by fun_prop
    filter_upwards [h₁.eventually (hc.isOpen.eventually_mem hp),
      h₂.eventually (hc.isOpen.eventually_mem hm)] with z hz hw
    exact (barrier_dx hc hz hw _ _ _ _).deriv
  have h₁ := (hc.next.dx hp).comp y ((hasDerivAt_id' y).const_add x)
  have h₂ := (hc.next.dx hm).comp y ((hasDerivAt_id' y).const_sub x)
  have h₃ := (((hasDerivAt_id' y).const_mul 4).const_sub (3*R)).const_mul A
  rw [hh.deriv_eq]
  apply HasDerivAt.deriv
  convert! (((h₁.add h₂).const_mul e).sub h₃) using 1
  ring

private theorem barrier_dt (hc : Caloric u U) (hp : (x+y,s) ∈ U) (hm : (x-y,s) ∈ U)
    (t R A e : ℝ) : HasDerivAt (barrier u x t R A e y)
    (e * ((1/2)*X (X u) (x+y,s) - (1/2)*X (X u) (x-y,s)) + A) s := by
  have h₃ := (((hasDerivAt_id' s).const_sub t).const_add (3*R*y - 2*y^2)).const_mul A
  convert! ((((hc.dt hp).sub (hc.dt hm)).const_mul e).sub h₃) using 1
  ring

/-- A backward cylinder, with width and duration specified separately. -/
def cyl (x t r d : ℝ) : Set (ℝ × ℝ) := Icc (x-r) (x+r) ×ˢ Icc (t-d) t

private theorem signed_gradient (hc : Caloric u U) (hr : 0 < R) (hm : 0 < M)
    (hU : cyl x t R (R^2) ⊆ U) (hM : ∀ z ∈ cyl x t R (R^2), |u z| ≤ M)
    {e : ℝ} (he : |e| ≤ 1) : e * X u (x,t) ≤ 3*M/R := by
  let A := 2*M/R^2
  let w := barrier u x t R A e
  have ha : 0 < A := by unfold A; positivity
  have heq : A * R^2 = 2*M := div_mul_cancel₀ _ (by positivity)
  have ha' : t-R^2 ≤ t := sub_le_self _ (sq_nonneg _)
  have hpBox {y s : ℝ} (hy : 0 ≤ y) (hy' : y ≤ R) (hs : t-R^2 ≤ s) (hs' : s ≤ t) :
      (x+y,s) ∈ cyl x t R (R^2) := ⟨⟨by dsimp; linarith,add_le_add_right hy' _⟩,hs,hs'⟩
  have hmBox {y s : ℝ} (hy : 0 ≤ y) (hy' : y ≤ R) (hs : t-R^2 ≤ s) (hs' : s ≤ t) :
      (x-y,s) ∈ cyl x t R (R^2) :=
    ⟨⟨sub_le_sub_left hy' _,by dsimp; linarith⟩,hs,hs'⟩
  have hb {y s : ℝ} (hy : 0 ≤ y) (hy' : y ≤ R) (hs : t-R^2 ≤ s) (hs' : s ≤ t)
      (h : R^2 ≤ 3*R*y - 2*y^2 + (t-s)) : w y s ≤ 0 := by
    apply sub_nonpos.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ((abs_sub _ _).trans ?_)
    have hl := add_le_add (hM _ (hpBox hy hy' hs hs')) (hM _ (hmBox hy hy' hs hs'))
    rw [← two_mul,← heq] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left h ha.le)
  have hq : IsCompact (movingStrip (fun _ => 0) R (t-R^2) t) :=
    movingStrip_isCompact continuousOn_const (fun _ _ => hr.le)
  have hcomp : ∀ z ∈ movingStrip (fun _ => 0) R (t-R^2) t, w z.1 z.2 ≤ 0 := by
    refine strict_dirichlet_heat_maximum (κ := 1/2) (by norm_num) hq continuousOn_const
      ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨y,s⟩ ⟨hs,hs',hy,hy'⟩
      have hp := (hc.smooth _ (hU (hpBox hy hy' hs hs'))).continuousAt.comp
        (f := fun z : ℝ × ℝ => (x+z.1,z.2)) (x := (y,s)) (by fun_prop)
      have hn := (hc.smooth _ (hU (hmBox hy hy' hs hs'))).continuousAt.comp
        (f := fun z : ℝ × ℝ => (x-z.1,z.2)) (x := (y,s)) (by fun_prop)
      exact ((continuousAt_const.mul (hp.sub hn)).sub (show ContinuousAt
        (fun z : ℝ × ℝ => A * (3*R*z.1 - 2*z.1^2 + (t-z.2))) (y,s) by fun_prop)).continuousWithinAt
    · intro y s hs hs' hy hy'
      exact (barrier_dt hc (hU (hpBox hy.le hy'.le hs.le hs'))
        (hU (hmBox hy.le hy'.le hs.le hs')) t R A e).differentiableAt
    · intro y s hs hs' hy hy'
      have hp := hU (hpBox hy.le hy'.le hs.le hs')
      have hn := hU (hmBox hy.le hy'.le hs.le hs')
      unfold w
      rw [(barrier_dt hc hp hn t R A e).deriv,barrier_dxx hc hp hn]
      linarith
    · intro y hy hy'
      change 0 ≤ y at hy
      apply hb hy hy' le_rfl ha'
      nlinarith
    · intro s _ hs
      simp only [w,barrier,add_zero,sub_zero,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),
        zero_add,zero_sub]
      exact neg_nonpos.mpr (mul_nonneg ha.le (sub_nonneg.mpr hs))
    · intro s hs hs'
      exact hb hr.le le_rfl hs hs' (by linarith)
  have hz : (x,t) ∈ U := hU ⟨⟨sub_le_self _ hr.le,le_add_of_nonneg_right hr.le⟩,ha',le_rfl⟩
  have hd := barrier_dx (x := x) (y := 0) (s := t) hc (by simpa using hz)
    (by simpa using hz) t R A e
  have h := right_deriv_nonpos_at_max hd.hasDerivWithinAt (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with y hy hy'
    have hw : w 0 t = 0 := by simp [w,barrier]
    change w y t ≤ w 0 t
    rw [hw]
    exact hcomp (y,t) ⟨ha',le_rfl,le_of_lt hy,le_of_lt hy'⟩)
  simp only [bx,add_zero,sub_zero,mul_zero] at h
  apply (le_div_iff₀ hr).mpr
  linarith [mul_nonpos_of_nonpos_of_nonneg h hr.le]

theorem Caloric.gradient (hc : Caloric u U) (hr : 0 < R) (hm : 0 < M)
    (hU : cyl x t R (R^2) ⊆ U) (hM : ∀ z ∈ cyl x t R (R^2), |u z| ≤ M) :
    |X u (x,t)| ≤ 3*M/R := by
  have hp := signed_gradient hc hr hm hU hM (e := 1) (by norm_num)
  have hn := signed_gradient hc hr hm hU hM (e := -1) (by norm_num)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end AmericanPutConvexity.Price
