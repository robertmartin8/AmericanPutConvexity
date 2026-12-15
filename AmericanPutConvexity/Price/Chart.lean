import AmericanPutConvexity.Price.Disks
import AmericanPutConvexity.Price.WallJets
import AmericanPutConvexity.Hyper.Brownian

/-! # A common complex time chart for the wall and all Cauchy data -/

namespace AmericanPutConvexity.Price
open Set Metric Filter Stopping Hyper
open scoped Topology
noncomputable section

/-- The same germ supplies every real time derivative. -/
structure Chart (b : ℝ → ℝ) (t : ℝ) (B : ℂ → ℂ) : Prop where
  hol : AnalyticAt ℂ B (t:ℂ)
  agree : ∀ᶠ s : ℝ in 𝓝 t, B s = (b s : ℂ)

variable {b : ℝ → ℝ} {t k h r : ℝ} {B : ℂ → ℂ}

theorem Chart.near (hb : Chart b t B) : ∀ᶠ s in 𝓝 t, Chart b s B := by
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hb.hol.eventually_analyticAt,
    eventually_eventually_nhds.mpr hb.agree] with s hs h using ⟨hs,h⟩

theorem Chart.real (hb : Chart b t B) : AnalyticAt ℝ b t := by
  have h : AnalyticAt ℝ (fun s : ℝ => B s) t :=
    hb.hol.restrictScalars.comp (f := Complex.ofReal) (Complex.ofRealCLM.analyticAt t)
  exact (Complex.reCLM.analyticAt _).comp (h.congr hb.agree)

theorem Chart.derivative (hb : Chart b t B) : deriv B t = Complex.ofReal (deriv b t) := by
  exact hb.hol.differentiableAt.hasDerivAt.comp_ofReal.unique
    (hb.real.differentiableAt.hasDerivAt.ofReal_comp.congr_of_eventuallyEq hb.agree)

open Hyper.Wall in
theorem canonical_chart (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    ∃ B, Chart (canonicalLogBoundary k h) t B := by
  obtain ⟨D,hd⟩ := market_exists hk hh
  obtain ⟨Q,hm⟩ := hd.model hk hh
  obtain ⟨M,δ,_,hδ,hx⟩ := Data.extension hm (half_pos ht)
  obtain ⟨d,hd₀,hsmall⟩ := exists_between (lt_min (half_pos ht) (pow_pos hδ 2))
  let T := t-d
  have hT : t/2 ≤ T := by unfold T; linarith [(lt_min_iff.mp hsmall).1]
  have hT₀ := (half_pos ht).trans_le hT
  have hw : ((t-T:ℝ):ℂ) ∈ zone D.ρ T δ := by
    rw [show t-T=d by unfold T; ring]
    refine ⟨hd₀,?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hd₀.le]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (Real.sqrt_nonneg _) _)
    · exact (Real.sqrt_lt' hδ).mpr (min_le_left _ _ |>.trans_lt (lt_min_iff.mp hsmall).2)
    · exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr D.ρpos.le) hT₀.le)
  obtain ⟨U,hu,hb,he⟩ := hx T hT
  have ho := zone_open D.ρ T δ
  have hs := travel_smooth (ρ := D.ρ) (T := T) ho (zone_radial _ _ _) hu hb
  have hc : DifferentiableOn ℂ (travel D.ρ T U) (zone D.ρ T δ) :=
    fun _ hz => (hs hz).differentiableWithinAt
  rw [Complex.ofReal_sub] at hw
  refine ⟨fun z => (D.F T:ℂ) - travel D.ρ T U (z-T) + (Real.log (floorPrice k h) : ℂ),
    (analyticAt_const.sub ((hc.analyticAt (ho.mem_nhds hw)).comp
      (f := fun z : ℂ => z-T) (analyticAt_id.sub analyticAt_const))).add analyticAt_const, ?_⟩
  have ha : ContinuousAt (fun s : ℝ => (s:ℂ)-T) t := by fun_prop
  filter_upwards [ha.eventually (ho.mem_nhds hw)] with s hz
  rw [← Complex.ofReal_sub] at hz ⊢
  rw [Data.segment_eq hm hT₀ he hz,add_sub_cancel,Complex.ofReal_sub,sub_sub_cancel,
    hd.gap,realLogGap,Complex.ofReal_sub,sub_add_cancel]

/-- Holomorphic version of the recurrence. The first two functions and the
coefficient of the first spatial derivative can be chosen freely. -/
def cauchy (k : ℂ) (d f g : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | 1 => g
  | j+2 => fun z => deriv (cauchy k d f g j) z - d z * cauchy k d f g (j+1) z +
      k * cauchy k d f g j z

theorem cauchy_analytic {z : ℂ} {f g d : ℂ → ℂ} (hd : AnalyticAt ℂ d z)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (k : ℂ) (j : ℕ) :
    AnalyticAt ℂ (cauchy k d f g j) z := by
  induction j using Nat.twoStepInduction with
  | zero => exact hf
  | one => exact hg
  | more j h₀ h₁ => exact (h₀.deriv.sub (hd.mul h₁)).add (analyticAt_const.mul h₀)

def lifted (k c : ℝ) (B : ℂ → ℂ) :=
  cauchy (k:ℂ) (fun z => (c:ℂ) + deriv B z)
    (fun z => 1 - Complex.exp (B z)) (fun z => -Complex.exp (B z))

theorem lifted_analytic {z : ℂ} (ha : AnalyticAt ℂ B z) (k c : ℝ) (j : ℕ) :
    AnalyticAt ℂ (lifted k c B j) z :=
  cauchy_analytic (analyticAt_const.add ha.deriv) (analyticAt_const.sub ha.cexp) ha.cexp.neg _ _

theorem Chart.lift (hb : Chart b t B) (k c : ℝ) (j : ℕ) :
    Chart (wall k c b j) t (lifted k c B j) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    refine ⟨lifted_analytic hb.hol _ _ _,?_⟩
    filter_upwards [hb.agree] with u hu
    simp only [lifted,cauchy,wall,hu,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp]
  | one =>
    refine ⟨lifted_analytic hb.hol _ _ _,?_⟩
    filter_upwards [hb.agree] with u hu
    simp only [lifted,cauchy,wall,hu,Complex.ofReal_neg,Complex.ofReal_exp]
  | more j h₀ h₁ =>
    refine ⟨lifted_analytic hb.hol _ _ _,?_⟩
    filter_upwards [hb.near,h₀.near,h₁.agree] with u hu hv hw
    change deriv (lifted k c B j) u - ((c:ℂ) + deriv B u) * lifted k c B (j+1) u +
      (k:ℂ) * lifted k c B j u = Complex.ofReal (deriv (wall k c b j) u -
      (c + deriv b u) * wall k c b (j+1) u + k * wall k c b j u)
    rw [hv.derivative,hu.derivative,hv.agree.self_of_nhds,hw]
    push_cast
    rfl

/-- A uniform bound for the recurrence follows from a bound on its
coefficients and on just two consecutive rows. -/
theorem cauchy_disk {f g d : ℂ → ℂ} {a K : ℂ} {M C : ℝ} (hr : 0 < r)
    (hm : 0 ≤ M) (hC : 0 ≤ C) (hk : ‖K‖ ≤ C)
    (hd : ∀ z ∈ closedBall a (2*r), ‖d z‖ ≤ C)
    (ha : ∀ i, AnalyticOnNhd ℂ (cauchy K d f g i) (closedBall a (2*r)))
    (j : ℕ) (h₀ : ∀ z ∈ closedBall a (2*r), ‖cauchy K d f g j z‖ ≤ M)
    (h₁ : ∀ z ∈ closedBall a (2*r), ‖cauchy K d f g (j+1) z‖ ≤ M) :
    Disk (fun n => cauchy K d f g (j+n)) a r M C := by
  refine ⟨hr,hm,hC,fun n => (ha _).differentiableOn,h₀,h₁,?_⟩
  intro n z hz
  let U := cauchy K d f g
  change ‖deriv (U (j+n)) z - d z * U (j+n+1) z + K * U (j+n) z‖ ≤ _
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl) |>.trans ?_)
  rw [norm_mul,norm_mul]
  have hd' := mul_le_mul_of_nonneg_right (hd z hz) (norm_nonneg (U (j+n+1) z))
  have hk' := mul_le_mul_of_nonneg_right hk (norm_nonneg (U (j+n) z))
  change _ ≤ ‖deriv (U (j+n)) z‖ + C * (‖U (j+n) z‖ + ‖U (j+n+1) z‖)
  linarith

end
end AmericanPutConvexity.Price
