import AmericanPutConvexity.Hyper.PacketBalance
import AmericanPutConvexity.Hyper.PacketWindows
import AmericanPutConvexity.Hyper.PacketStock
import AmericanPutConvexity.Hyper.SignedDensity
import AmericanPutConvexity.Hyper.Multiply

/-! # From a signed exponential representation to differential transcendence -/

namespace AmericanPutConvexity.Hyper
open Filter Set MeasureTheory PowerSeries Packet
open scoped Topology ContDiff
noncomputable section

/-- A differential polynomial over the complex polynomials in time
cannot vanish throughout any ray. No analyticity outside a tail is required. -/
def TailHypertranscendental (f : ℝ → ℂ) : Prop :=
  ∀ {m d : ℕ} (Q : ℕ → MvPolynomial (Fin m) ℂ), (∃ j ≤ d, Q j ≠ 0) →
    ¬ ∀ᶠ t in atTop, odeValue d f Q t = 0

variable {k h T : ℝ} {w f : ℝ → ℂ} {a : PowerSeries ℂ} {r : ℂ}

theorem TailHypertranscendental.of_sub {c : ℂ}
    (hf : TailHypertranscendental (fun t => f t - c)) : TailHypertranscendental f := by
  intro m d Q hQ hz
  obtain ⟨j,hj,hne⟩ := hQ
  apply hf (d:=d) (fun l => jetTranslate c (Q l)) ⟨j,hj,jetTranslate_ne_zero c hne⟩
  filter_upwards [hz] with t ht
  simpa only [odeValue_translate,sub_add_cancel] using ht

theorem TailHypertranscendental.local_of_analytic
    (hf : TailHypertranscendental f) (ha : AnalyticOnNhd ℝ f (Ioi 0)) :
    LocallyHypertranscendental f := by
  intro m d Q hQ l b hl hb hz
  obtain ⟨x,hlx,hxb⟩ := exists_between hb
  have hloc : odeValue d f Q =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hlx hxb] with t ht using hz t ht
  have he := (analytic_odeValue ha d Q).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_Ioi (hl.trans_lt hlx) hloc
  exact hf Q hQ ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => he ht)

theorem FourierWindows.tail_hyper (W : FourierWindows r)
    (hw:W.R f a) (he:EscapesFiniteFields a) (hr:r≠0) :
    TailHypertranscendental f := by
  intro m d Q hQ hz
  obtain ⟨e,P,hP,hz'⟩ := ode_multiply_tail hQ hz
  have hj : LeadingJumpData (m+1) e f a r := by
    filter_upwards [eventually_gt_atTop 0] with n hn using ⟨W.jump hw hn (m+1) e⟩
  obtain ⟨R,hR,hrz⟩ := jet_transfer hj hr P hP hz'
  obtain ⟨S,hS⟩ := finite_coeff_field R a hR hrz
  obtain ⟨j,hj⟩ := he S
  exact hj (hS j)

theorem canonical_fourier_modes (hk:0<k) (hh:0≤h)
    (hw:Rep T (speed k h ^ 2) (logGap k h) w)
    (ha:CutRecurrence (speed k h) (gamma k h) canonicalRoot a) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ n,Modes (speed k h ^ 2) A w a n := by
  obtain ⟨A,hA,h1⟩ := first_modes hk hh hw ha
  exact ⟨A,hA,modes_all hk hw.toSpectrum ha h1 (rep_law hk hh hw)⟩

/-- A signed Laplace density on any tail suffices. There are no assumptions
on jumps, further analytic continuations, signs, moments or Fourier asymptotics. -/
theorem canonical_tail_hyper_of_spectrum (hk:0<k) (hh:0≤h)
    (hw:Rep T (speed k h ^ 2) (logGap k h) w) :
    TailHypertranscendental (logPrice k h) ∧ TailHypertranscendental (stockPrice k h) := by
  have hρ := pow_pos (speed_pos hk h) 2
  have hr : -(↑(speed k h ^ 2 : ℝ) : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hρ.ne')
  obtain ⟨a,ha,_⟩ := canonicalCutRecurrence (speed k h) (gamma k h) (speed_pos hk h)
  obtain ⟨A,hA,hmode⟩ := canonical_fourier_modes hk hh hw ha
  obtain ⟨W,hW⟩ := windows_exists T hρ hA
  have hlog : W.R (logGap k h) a := by
    rw [hW]
    exact Or.inr ⟨w,hw,ha.zero,hmode⟩
  refine ⟨TailHypertranscendental.of_sub (c:=(Real.log (floorPrice k h) : ℂ))
    (W.tail_hyper hlog ha.escapes hr), ?_⟩
  have he : ∀ᶠ t in atTop, stockGap k h t =
      (floorPrice k h : ℂ) * (Complex.exp (logGap k h t) - 1) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using stock_gap_eq hk hh ht
  obtain ⟨v,hv,hve⟩ := stock_rep hρ hw ha.zero hmode he
  have hstock : W.R (stockGap k h) (stockGapSeries (floorPrice k h) a) := by
    rw [hW]
    refine Or.inr ⟨v,hv,?_,hve⟩
    rw [stockGapSeries, coeff_C_mul, map_sub, stockSeries_coeff_zero ha.zero,coeff_one]
    simp
  apply TailHypertranscendental.of_sub (c:=(floorPrice k h:ℂ))
  have hfinal : TailHypertranscendental (stockGap k h) := W.tail_hyper hstock (ha.stock_gap_escapes (Complex.ofReal_ne_zero.mpr
      (floor_pos hk h).ne')) hr
  exact @hfinal

theorem canonical_hyper_of_spectrum (hk:0<k) (hh:0≤h)
    (ha:AnalyticOnNhd ℝ (logGap k h) (Ioi 0))
    (hw:Rep T (speed k h ^ 2) (logGap k h) w) :
    LocallyHypertranscendental (logPrice k h) ∧ LocallyHypertranscendental (stockPrice k h) := by
  obtain ⟨hl,hs⟩ := canonical_tail_hyper_of_spectrum hk hh hw
  have ha' : AnalyticOnNhd ℝ (logPrice k h) (Ioi 0) := by
    intro x hx
    have hr := (ha x hx).add (analyticAt_const (v:=(Real.log (floorPrice k h):ℂ)))
    simpa only [Pi.add_def,logGap,sub_add_cancel] using hr
  refine ⟨hl.local_of_analytic ha',hs.local_of_analytic ?_⟩
  intro t ht
  have hex : AnalyticAt ℝ Complex.exp (logGap k h t) := analyticAt_cexp.restrictScalars
  have hlocal : stockPrice k h =ᶠ[𝓝 t]
      (fun x => (floorPrice k h : ℂ) * (Complex.exp (logGap k h x) - 1) + floorPrice k h) := by
    filter_upwards [lt_mem_nhds (show 0<t from ht)] with x hx
    rw [← stock_gap_eq hk hh hx,stockGap,sub_add_cancel]
  apply AnalyticAt.congr _ hlocal.symm
  exact ((analyticAt_const (v := (floorPrice k h : ℂ))).mul
      ((hex.comp (ha t ht)).sub (analyticAt_const (v := 1)))).add analyticAt_const

theorem HalfPlaneBound.packet_rep {G:ℂ→ℂ} {g:ℝ→ℝ} {ρ:ℝ}
    (hb:HalfPlaneBound G g T ρ) (hf:∀ᶠ t in atTop,f t = G t) :
    Rep T ρ f (lineDensity G (T+1)) := by
  have hu : T<T+1 := by linarith
  have he (v x:ℝ) : Complex.exp (-(v:ℂ)*x) = (Real.exp (-v*x):ℂ) := by
    rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  refine ⟨⟨hb.density_continuous hu,fun _ hx => hb.density_support hu hx,?_⟩,?_⟩
  · intro t ht
    unfold Packet.tilt
    simpa only [he] using (hb.invert hu ht).1
  · filter_upwards [hf,eventually_gt_atTop T] with t ht ht'
    rw [ht]
    simpa only [lap,he] using (hb.invert hu ht').2.symm

theorem canonical_tail_hyper_of_half_plane (hk:0<k) (hh:0≤h) {G:ℂ→ℂ} {g:ℝ→ℝ}
    (hb:HalfPlaneBound G g T (speed k h ^2)) (hf:∀ᶠ t in atTop,logGap k h t = G t) :
    TailHypertranscendental (logPrice k h) ∧ TailHypertranscendental (stockPrice k h) :=
  canonical_tail_hyper_of_spectrum hk hh (hb.packet_rep hf)

theorem canonical_hyper_of_half_plane (hk:0<k) (hh:0≤h) {G:ℂ→ℂ} {g:ℝ→ℝ}
    (ha:AnalyticOnNhd ℝ (logGap k h) (Ioi 0))
    (hb:HalfPlaneBound G g T (speed k h ^2)) (hf:∀ᶠ t in atTop,logGap k h t = G t) :
    LocallyHypertranscendental (logPrice k h) ∧ LocallyHypertranscendental (stockPrice k h) :=
  canonical_hyper_of_spectrum hk hh ha (hb.packet_rep hf)

end
end AmericanPutConvexity.Hyper
