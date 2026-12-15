import AmericanPutConvexity.Price.SquaredModulus

/-! # An arbitrary fixed real spot phase cannot remove the obstruction -/

namespace AmericanPutConvexity.Price
open Hyper Reduction PowerSeries IntermediateField Set Filter
noncomputable section

local notation "σ" => starRingEnd ℂ

variable {v γ : ℂ} {w : ℕ → ℂ} {a D : PowerSeries ℂ} {d : ℝ}

private theorem stable_conjugation {T : Set ℂ} (h : ∀ z ∈ T, σ z ∈ adjoin ℚ T)
    (z : ℂ) (hz : z ∈ adjoin ℚ T) : σ z ∈ adjoin ℚ T := by
  refine adjoin_induction ℚ (p := fun z _ => σ z ∈ adjoin ℚ T)
    h (fun q => ?_) (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_) (fun x y _ _ hx hy => ?_) hz
  · simp
  · rw [map_add];exact add_mem hx hy
  · rw [map_inv₀];exact inv_mem hx
  · rw [map_mul];exact mul_mem hx hy

/-- At each of the selected prime indices the unknown phase is killed by
multiplying by the complex conjugate, without placing that phase in K. -/
private theorem remove_phase {K : IntermediateField ℚ ℂ} (hk : ∀ z ∈ K, σ z ∈ K)
    {z H A B : ℂ} (hi : σ z = -z) (h : B = Complex.exp (-z*d) * H * A)
    (hh : H ∈ K) (hn : H ≠ 0) (hb : B ∈ K) : A * σ A ∈ K := by
  have he : B * σ B = (H * σ H) * (A * σ A) := by
    rw [h,map_mul,map_mul,← Complex.exp_conj,map_mul,map_neg,hi,Complex.conj_ofReal,neg_neg]
    calc
      _ = (Complex.exp (-z*d)*Complex.exp (z*d)) * ((H*σ H)*(A*σ A)) := by ring
      _ = _ := by rw [← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,one_mul]
  have hn' := mul_ne_zero hn ((map_ne_zero_iff σ (starRingEnd ℂ).injective).mpr hn)
  have hmem := K.div_mem (K.mul_mem hb (hk B hb)) (K.mul_mem hh (hk H hh))
  rwa [he,mul_div_cancel_left₀ _ hn'] at hmem

/-- The multiplier may include any nonzero complex polynomial in the
spectral root. The factor of 2 is the Green formula normalization. -/
theorem phase_escapes (h : CutRecurrence v γ w a) (hd : denominator v γ ≠ 0)
    {H : Polynomial ℂ} (hh : H ≠ 0) (he : ∀ n, 2 ≤ n →
      coeff n D = Complex.exp (-(v*w n)*d) * (H.eval (v*w n)/(2*(v*w n))) *
        amplitudeDifference v γ w a n) : EscapesFiniteFields D := by
  classical
  intro S
  let z (n : ℕ) := v*w n
  have hi : Function.Injective z := by
    intro i j he
    have hw := mul_left_cancel₀ h.pos he
    have hh := h.root i
    rw [hw,h.root] at hh
    exact Nat.cast_injective (sub_right_injective hh.symm)
  have hfin := (Polynomial.finite_setOf_isRoot hh).preimage hi.injOn
  obtain ⟨M,hM⟩ := hfin.bddAbove
  let R := insert v (insert γ (S ∪ (Finset.range (H.natDegree+1)).image H.coeff))
  let T := R ∪ R.image σ
  obtain ⟨N,hN⟩ := eventually_fresh_tower T w h.root
  obtain ⟨p,hp,h₃,hpN,P,hs⟩ := split_primes h.rv h.rg hd h.root (M+N+5)
  let K := adjoin ℚ ((T : Set ℂ) ∪ w '' Icc 1 p)
  have hT (x : ℂ) (hx : x ∈ T) : x ∈ K := subset_adjoin ℚ _ (Or.inl hx)
  have hR (x : ℂ) (hx : x ∈ R) : x ∈ K := hT x (Finset.mem_union_left _ hx)
  have hw (n : ℕ) (hn : n ∈ Icc 1 p) : w n ∈ K := subset_adjoin ℚ _ (Or.inr ⟨n,hn,rfl⟩)
  have hc : ∀ x ∈ K, σ x ∈ K := by
    apply stable_conjugation
    rintro x (hx|⟨n,hn,rfl⟩)
    · rcases Finset.mem_union.mp hx with hx|hx
      · exact hT _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        simpa using hR y hy
    · have hs : σ (w n)^2 = w n^2 := by
        rw [← map_pow,h.root,map_sub,map_one,map_natCast]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hi|hi
      · rw [hi];exact hw n hn
      · rw [hi];exact K.neg_mem (hw n hn)
  have hv := hR v (by simp [R])
  have hg := hR γ (by simp [R])
  have hj : w (p+2) ∈ K := h.next_root_mem_of_odd (by omega)
    (hp.odd_of_ne_two (by omega)) K hw
  have hz : z (p+2) ∈ K := K.mul_mem hv hj
  have hz' : z (p+2) ≠ 0 := fun h' => by
    have e := (mul_eq_zero.mp h').resolve_left h.pos
    have hu := h.root (p+2)
    rw [e,zero_pow (by decide : 2 ≠ 0)] at hu
    have : (1:ℕ) = p+2 := by exact_mod_cast (sub_eq_zero.mp hu.symm)
    omega
  have hzσ : σ (z (p+2)) = -z (p+2) := by
    unfold z
    rw [map_mul,show σ v = v from h.rv,show σ (w (p+2)) = -w (p+2) from
      imaginary (by omega) (h.root _),mul_neg]
  have hH : H.eval (z (p+2)) ∈ K := by
    rw [Polynomial.eval_eq_sum_range]
    exact K.sum_mem fun i hi => K.mul_mem (hR _ (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)))))
      (pow_mem hz _)
  have hH' : H.eval (z (p+2)) ≠ 0 := fun h' => (by omega : M < p+2).not_ge
    (hM (show p+2 ∈ z ⁻¹' {x | H.IsRoot x} from h'))
  have hf : Frame P w a := ⟨hp,by omega,h₃,hs,h.root,h⟩
  refine ⟨p+2,fun hm => hf.squared_outside K hv hg hw (hN p hp (by omega)) ?_⟩
  have hm' : coeff (p+2) D ∈ K := (adjoin_le_iff.mpr
    (show (S:Set ℂ) ⊆ (K : Set ℂ) from fun x hx => hR x (by change x ∈ S at hx; simp [R,hx]))) hm
  exact remove_phase hc hzσ (he (p+2) (by omega))
    (K.div_mem hH (K.mul_mem (by norm_num) hz)) (div_ne_zero hH' (mul_ne_zero two_ne_zero hz')) hm'

end
end AmericanPutConvexity.Price
