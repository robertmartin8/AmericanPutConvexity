import AmericanPutConvexity.Price.Rays

/-! # A polynomial in log-spot derivatives acts on the two modes -/

namespace AmericanPutConvexity.Price
open Hyper Hyper.Packet Filter
open Hyper.Wall (drift)
noncomputable section

/-- The two evaluations carry the same multiplier function at opposite
square roots. No time derivatives of the density are required. -/
def Readout (k h d : ℝ) (w f : ℝ → ℂ) (φ : ℂ → ℂ) : Prop :=
  ∃ T v, Rep T (speed k h ^ 2) f v ∧ ∀ x, speed k h ^ 2 < x →
    let z := ray k h x
    v x = (φ z * transfer k h d w x z - φ (-z) * transfer k h d w x (-z))/(2*z)

variable {k h d T : ℝ} {w f g : ℝ → ℂ} {φ ψ : ℂ → ℂ}

theorem Readout.scale (hf : Readout k h d w f φ) (c : ℂ) :
    Readout k h d w (fun t => c*f t) (fun z => c*φ z) := by
  obtain ⟨_,_,hr,he⟩ := hf
  refine ⟨_,_,hr.scale c,?_⟩
  intro x hx z
  rw [he x hx]
  unfold z
  ring

theorem Readout.plus (hf : Readout k h d w f φ) (hg : Readout k h d w g ψ) :
    Readout k h d w (fun t => f t + g t) (fun z => φ z + ψ z) := by
  obtain ⟨_,_,hr,he⟩ := hf
  obtain ⟨_,_,hs,hg⟩ := hg
  refine ⟨_,_,hr.plus hs,?_⟩
  intro x hx z
  rw [he x hx,hg x hx]
  unfold z
  ring

theorem Readout.time (hk : 0 < k) (hf : Readout k h d w f φ) :
    Readout k h d w (deriv f) (fun z => -spectral k h z * φ z) := by
  obtain ⟨_,_,hr,he⟩ := hf
  refine ⟨_,_,hr.deriv (pow_pos (speed_pos hk h) 2),?_⟩
  intro x hx z
  have hz : spectral k h z = x := ray_level hx
  dsimp only
  rw [freq,he x hx,show spectral k h (-z) = spectral k h z by simp [spectral],hz]
  unfold z
  ring

theorem Readout.congr (hf : Readout k h d w f φ) (he : g =ᶠ[atTop] f)
    (hp : ∀ z, ψ z = φ z) : Readout k h d w g ψ := by
  obtain ⟨T,v,hr,hv⟩ := hf
  rw [funext hp]
  exact ⟨T,v,⟨hr.toSpectrum,he.trans hr.tail⟩,hv⟩

theorem Readout.sum {ι : Type*} {F : ι → ℝ → ℂ} {P : ι → ℂ → ℂ}
    (s : Finset ι) (hf : ∀ i, Readout k h d w (F i) (P i)) [Nonempty ι] :
    Readout k h d w (fun t => ∑ i ∈ s, F i t) (fun z => ∑ i ∈ s, P i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    simpa using (hf i).scale 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).plus ih

theorem jet_readout (hk : 0 < k) (hh : 0 ≤ h) (hw : Rep T (speed k h ^ 2) (logGap k h) w)
    (d : ℝ) (j : ℕ) :
    Readout k h d w (deficit k h j d) (fun z => (z-(drift k h:ℂ))^j) := by
  obtain ⟨_,_,hu⟩ := deficit_rep hk hh 0 d
  obtain ⟨_,_,hv⟩ := deficit_rep hk hh 1 d
  induction j using Nat.twoStepInduction with
  | zero =>
    refine ⟨_,_,hu,?_⟩
    intro x hx
    simpa only [pow_zero,one_mul] using (density_pair hk hh hw hu hv hx).1
  | one =>
    refine ⟨_,_,hv,?_⟩
    intro x hx
    simpa only [pow_one] using (density_pair hk hh hw hu hv hx).2
  | more j h₀ h₁ =>
    apply (((h₀.time hk).plus (h₁.scale (-((k-h-1:ℝ):ℂ)))).plus (h₀.scale k)).congr
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [(deficit_dt hk hh ht j d).deriv]
      ring
    · intro z
      rw [spectral,speed_sq hk h,pow_add,pow_succ]
      unfold drift
      push_cast
      ring

def observed (k h d : ℝ) (H : Polynomial ℂ) (t : ℝ) :=
  ∑ i ∈ Finset.range (H.natDegree+1), H.coeff i *
    (branch k (k-h-1) (Stopping.canonicalLogBoundary k h) i
      (Real.log (floorPrice k h)+d) t : ℂ)

def stationary (k h d : ℝ) (H : Polynomial ℂ) :=
  ∑ i ∈ Finset.range (H.natDegree+1), H.coeff i * steady k h i d

theorem observed_readout (hk : 0 < k) (hh : 0 ≤ h) (hw : Rep T (speed k h ^ 2) (logGap k h) w)
    (d : ℝ) (H : Polynomial ℂ) :
    Readout k h d w (fun t => observed k h d H t - stationary k h d H)
      (fun z => -H.eval (z-(drift k h:ℂ))) := by
  apply (Readout.sum (Finset.range (H.natDegree+1))
    (F := fun i t => -H.coeff i * deficit k h i d t)
    (P := fun i z => -H.coeff i * (z-(drift k h:ℂ))^i)
    (fun i => (jet_readout hk hh hw d i).scale _)).congr
  · refine Eventually.of_forall fun t => ?_
    dsimp only [observed,stationary]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold deficit
    ring
  · intro z
    rw [Polynomial.eval_eq_sum_range,← Finset.sum_neg_distrib]
    simp only [neg_mul]

end
end AmericanPutConvexity.Price
