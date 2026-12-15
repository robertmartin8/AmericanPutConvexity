import AmericanPutConvexity.Hyper.Brownian

/-! # Linear operations and uniqueness of the continuous Laplace density -/

namespace AmericanPutConvexity.Hyper.Packet
open Filter MeasureTheory Set
open scoped Topology FourierTransform
noncomputable section

variable {T U ρ : ℝ} {f g w v : ℝ → ℂ}

theorem Rep.later (hf : Rep T ρ f w) (hu : T ≤ U) : Rep U ρ f w :=
  ⟨⟨hf.cont,hf.below,fun t ht => hf.int t (hu.trans_lt ht)⟩,hf.tail⟩

theorem Rep.scale (hf : Rep T ρ f w) (c : ℂ) :
    Rep T ρ (fun t => c*f t) (fun x => c*w x) := by
  have he (t : ℝ) : tilt t (fun x => c*w x) = fun x => c*tilt t w x := by
    funext x
    unfold tilt
    ring
  refine ⟨⟨continuous_const.mul hf.cont,fun x hx => by rw [hf.below x hx,mul_zero],?_⟩,?_⟩
  · intro t ht
    rw [he]
    exact (hf.int t ht).const_mul c
  · filter_upwards [hf.tail] with t ht
    rw [ht]
    change c * (∫ x, tilt t w x) = ∫ x, tilt t (fun x => c*w x) x
    rw [he,integral_const_mul]

theorem Rep.minus (hf : Rep T ρ f w) (hg : Rep U ρ g v) :
    Rep (max T U) ρ (fun t => f t - g t) (fun x => w x - v x) := by
  have he (t : ℝ) : tilt t (fun x => w x - v x) = fun x => tilt t w x - tilt t v x := by
    funext x
    simp only [tilt,mul_sub]
  refine ⟨⟨hf.cont.sub hg.cont,fun x hx => by rw [hf.below x hx,hg.below x hx,sub_zero],?_⟩,?_⟩
  · intro t ht
    rw [he]
    exact (hf.int t ((le_max_left _ _).trans_lt ht)).sub (hg.int t ((le_max_right _ _).trans_lt ht))
  · filter_upwards [hf.tail,hg.tail,eventually_gt_atTop T,eventually_gt_atTop U]
      with t ht ht' hT hU
    rw [ht,ht']
    change (∫ x, tilt t w x) - (∫ x, tilt t v x) = ∫ x, tilt t (fun x => w x - v x) x
    rw [he,integral_sub (hf.int t hT) (hg.int t hU)]

theorem Rep.plus (hf : Rep T ρ f w) (hg : Rep U ρ g v) :
    Rep (max T U) ρ (fun t => f t + g t) (fun x => w x + v x) := by
  simpa only [neg_one_mul,sub_neg_eq_add] using hf.minus (hg.scale (-1))

theorem Rep.vanish (hf : Rep T ρ f w) (he : ∀ᶠ t in atTop, f t = 0) :
    ∀ x, w x = 0 := by
  obtain ⟨D,hD,_,h⟩ := hf.cutoff
  obtain ⟨b,hb⟩ := eventually_atTop.mp he
  let c := max D b
  have hc : T < c := hD.trans_le (le_max_left _ _)
  have ha : AnalyticOnNhd ℂ (lap w) {z : ℂ | T < z.re} :=
    fun _ hz => hf.toSpectrum.analytic hz
  have ht : EqOn (lap w) (fun _ => 0) {z : ℂ | T < z.re} := by
    apply ha.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_halfSpace_gt Complex.reLm.isLinear T).isPreconnected
      (show (c:ℂ) ∈ {z : ℂ | T < z.re} from hc)
    have hl : Tendsto Complex.ofReal (𝓝[>] c) (𝓝[≠] (c:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto c).mono_left
        nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun hn => (ne_of_gt hx) (Complex.ofReal_injective hn)
    apply hl.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (h x ((le_max_left _ _).trans (le_of_lt hx))).symm.trans
      (hb x ((le_max_right _ _).trans (le_of_lt hx)))
  have hft : 𝓕 (tilt c w) = 0 := by
    funext y
    let z := (c:ℂ) + (2*Real.pi*y:ℝ) * Complex.I
    have hz : T < z.re := by simpa [z] using hc
    refine Eq.trans ?_ (ht hz)
    rw [Real.fourier_real_eq_integral_exp_smul,lap]
    apply integral_congr_ae
    filter_upwards with t
    unfold tilt z
    rw [smul_eq_mul,← mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hi : Integrable (𝓕 (tilt c w)) := by rw [hft];exact integrable_zero _ _ _
  have hg : Continuous (tilt c w) := by
    have hw := hf.cont
    unfold tilt
    fun_prop
  intro x
  have hr := (hf.int c hc).fourierInv_fourier_eq hi (hg.continuousAt (x := x))
  rw [hft,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hr
  have hz : tilt c w x = 0 := by simpa using hr.symm
  exact (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)

theorem Rep.unique (hf : Rep T ρ f w) (hg : Rep U ρ g v) (he : f =ᶠ[atTop] g) (x : ℝ) :
    w x = v x :=
  sub_eq_zero.mp ((hf.minus hg).vanish (he.mono fun _ hx => sub_eq_zero.mpr hx) x)

end
end AmericanPutConvexity.Hyper.Packet
