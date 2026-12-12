import AmericanPutConvexity.Geometry.TailData

/-!
# A terminal Hopf lemma with a nonnegative initial slice

The zero of a translated exponential barrier travels from the bottom right
corner to the top left. Strict positivity on the right edge alone therefore
supplies a positive scale.
-/

namespace AmericanPutConvexity.Geometry

open Set Boundary
open scoped ContDiff

/-- A supersolution vanishing at the terminal left corner has strictly positive
right derivative there if it stays positive on the opposite edge. -/
theorem terminal_hopf_weak_bottom {u D : ℝ → ℝ → ℝ} {L a T M v : ℝ}
    (hL : 0 < L) (haT : a < T)
    (hu : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) (movingStrip (fun _ => 0) L a T))
    (hux : ∀ x t, 0 < x → x < L → a < t → t ≤ T → ContDiffAt ℝ 2 (fun y => u y t) x)
    (hut : ∀ x t, 0 < x → x < L → a < t → t ≤ T → DifferentiableAt ℝ (u x) t)
    (hpde : ∀ x t, 0 < x → x < L → a < t → t ≤ T →
      deriv (deriv (fun y => u y t)) x + D x t * deriv (fun y => u y t) x ≤ deriv (u x) t)
    (hD : ∀ x t, 0 < x → x < L → a < t → t ≤ T → -M ≤ D x t)
    (hbottom : ∀ x ∈ Icc 0 L, 0 ≤ u x a)
    (hleft : ∀ t, a ≤ t → t ≤ T → 0 ≤ u 0 t)
    (hright : ∀ t ∈ Icc a T, 0 < u L t)
    (hzero : u 0 T = 0) (hd : HasDerivWithinAt (fun x => u x T) v (Ici 0) 0) :
    0 < v := by
  have hrcont : ContinuousOn (u L) (Icc a T) :=
    hu.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨ht.1,ht.2,hL.le,le_rfl⟩)
  obtain ⟨t₀,ht₀,htmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr haT.le) hrcont
  let C := L / (T - a)
  have hC := show 0 < C from div_pos hL (sub_pos.mpr haT)
  let lam := |M| + C + 1
  have hlam : 0 < lam := by dsimp [lam]; positivity
  let η := u L t₀ / Real.exp (lam * L)
  have hη : 0 < η := div_pos (hright t₀ ht₀) (Real.exp_pos _)
  let B := fun x t => expBarrier η lam (x - C * (T - t))
  let w := fun x t => B x t - u x t
  have hw : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2) (movingStrip (fun _ => 0) L a T) :=
    ((expBarrier_smooth η lam).continuous.comp
      (show Continuous (fun z : ℝ × ℝ => z.1 - C * (T - z.2)) by fun_prop)).continuousOn.sub hu
  have hBt (x t : ℝ) : HasDerivAt (B x)
      (deriv (expBarrier η lam) (x - C * (T - t)) * C) t := by
    have hf : HasDerivAt (fun s => x - C * (T - s)) C t := by
      convert! (((hasDerivAt_id' t).const_sub T).const_mul C).const_sub x using 1
      ring
    exact (expBarrier_hasDeriv η lam _).differentiableAt.hasDerivAt.comp t hf
  have hwt (x t : ℝ) (hat : a < t) (htT : t ≤ T) (hx : 0 < x) (hxL : x < L) :
      DifferentiableAt ℝ (w x) t :=
    (hBt x t).differentiableAt.sub (hut x t hx hxL hat htT)
  have hwpde (x t : ℝ) (hat : a < t) (htT : t ≤ T) (hx : 0 < x) (hxL : x < L) :
      deriv (w x) t ≤ deriv (deriv (fun y => w y t)) x + D x t * deriv (fun y => w y t) x := by
    have hs := hux x t hx hxL hat htT
    have hB : ContDiff ℝ 2 (fun y => B y t) :=
      ((expBarrier_smooth η lam).of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (show ContDiff ℝ 2 (fun y : ℝ => y - C * (T - t)) by fun_prop)
    have hxx : deriv (deriv (fun y => w y t)) x =
        deriv (deriv (fun y => B y t)) x - deriv (deriv (fun y => u y t)) x := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero, w] using
        iteratedDeriv_fun_sub (n := 2) hB.contDiffAt hs
    rw [hxx]
    dsimp only [w]
    rw [deriv_fun_sub (hBt x t).differentiableAt (hut x t hx hxL hat htT), (hBt x t).deriv,
      deriv_fun_sub (hB.differentiable (by norm_num) x) (hs.differentiableAt (by norm_num))]
    have hxxB : deriv (fun y => B y t) =
        fun y => deriv (expBarrier η lam) (y - C * (T - t)) :=
      funext (fun y => deriv_comp_sub_const (expBarrier η lam) (C * (T - t)) y)
    rw [hxxB, deriv_comp_sub_const]
    have hbar := expBarrier_operator_nonneg (x := x - C * (T - t)) (D := D x t - C)
      hη.le hlam.le (by dsimp [lam]; linarith [le_abs_self M, hD x t hx hxL hat htT])
    nlinarith only [hbar, hpde x t hx hxL hat htT]
  have hBneg (x t : ℝ) (hx : x ≤ C * (T - t)) : B x t ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos hη.le (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr hx))))
  have hcomp := parabolic_maximum (u := w) (D := D) (b := fun _ => 0)
    continuousOn_const (fun _ _ => hL.le) hw hwt hwpde
    (fun x hx hxL => by
      have hc : C * (T - a) = L := div_mul_cancel₀ _ (sub_pos.mpr haT).ne'
      exact sub_nonpos.mpr ((hBneg x a (hxL.trans_eq hc.symm)).trans (hbottom x ⟨hx,hxL⟩)))
    (fun t hat htT => sub_nonpos.mpr ((hBneg 0 t (mul_nonneg hC.le (sub_nonneg.mpr htT))).trans
      (hleft t hat htT)))
    (fun t hat htT => by
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_self L (mul_nonneg hC.le (sub_nonneg.mpr htT))) hlam.le)
      have heq : η * Real.exp (lam * L) = u L t₀ := div_mul_cancel₀ _ (Real.exp_pos _).ne'
      apply sub_nonpos.mpr
      exact (mul_le_mul_of_nonneg_left (le_trans (sub_le_self _ zero_le_one) he) hη.le).trans
        (heq.le.trans (htmin ⟨hat,htT⟩)))
  apply (mul_pos hη hlam).trans_le
  apply right_deriv_ge_of_linear_lower hL hzero hd
  intro x hx hxL
  have he := Real.add_one_le_exp (lam * x)
  have hb : η * lam * x ≤ B x T := by
    simp only [B, expBarrier, sub_self, mul_zero, sub_zero]
    nlinarith [mul_le_mul_of_nonneg_left he hη.le]
  exact hb.trans (sub_nonpos.mp (hcomp (x,T) ⟨haT.le, le_rfl, hx.le, hxL⟩))

end AmericanPutConvexity.Geometry
