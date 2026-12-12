import AmericanPutConvexity.Hyper.BalanceTime
import AmericanPutConvexity.Hyper.WeakTime
import AmericanPutConvexity.Hyper.WeakFubini
import AmericanPutConvexity.Hyper.BalanceSpatial
import AmericanPutConvexity.Hyper.BalanceFlux
import AmericanPutConvexity.Hyper.BalanceEndpoints
import AmericanPutConvexity.Hyper.BalanceYan

/-!
# The real boundary transform, derived from the stopped value

On [d,L] with d the perpetual floor, the weighted premium has one spatial
trace at L and one at the true exercise level. After integrating the latter
in time, only the trace at L remains. Monotonicity provides the temporal
integrability necessary for exchanging the two integrations.
Take L to infinity before time. No derivative of the boundary is used.
-/

namespace AmericanPutConvexity.Hyper
open Set Filter MeasureTheory Stopping
open scoped Topology
noncomputable section

variable {k h l s d L T : ℝ}

private theorem balance_between (hk : 0 < k) (hh : 0 ≤ h)
    (ht : 0 < T) : canonicalLogBoundary k h T ∈ Icc (Real.log (floorPrice k h)) 0 :=
  ⟨Real.log_le_log (floor_pos hk h) (stock_floor hk hh ht),
   (weak_log_neg hk hh ht).le⟩

theorem balance_source_integrable (hk : 0 < k) (hh : 0 ≤ h)
    (l : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t => Real.exp (-s*t) * balanceSource k h l
      (canonicalLogBoundary k h t)) (Ioi 0) := by
  have hcont : Continuous (balanceSource k h l) := by unfold balanceSource; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := Real.log (floorPrice k h)) (b := 0)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hc : Measurable (fun t => Real.exp (-s*t) * balanceSource k h l
      (canonicalLogBoundary k h t)) := by
    exact (by fun_prop : Measurable (fun t => Real.exp (-s*t))).mul
      (hcont.measurable.comp (canonicalStockBoundary_antitone (h := h) hk.le).measurable.log)
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_const M).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hM _ (balance_between hk hh ht)) (Real.exp_pos _).le

private theorem balance_on_strip (hk : 0 < k) (hh : 0 ≤ h)
    (hl : 1 < l) (hs : 0 < balanceRate k h l)
    (hd : d = Real.log (floorPrice k h)) (hL : 0 < L) (hT : 0 < T)
    {G : ℝ} (hG : ∀ t : ℝ, 0 < t → |balanceFlux k h l L t| ≤ G) :
    |Real.exp (-balanceRate k h l*T) * balanceMass k h l d L T +
        (∫ t in (0:ℝ)..T, Real.exp (-balanceRate k h l*t) *
          balanceSource k h l (canonicalLogBoundary k h t)) -
        balanceMass k h l d L 0| ≤ G*T := by
  let s := balanceRate k h l
  let f := fun t => Real.exp (-s*t)*balanceSource k h l (canonicalLogBoundary k h t)
  let g := fun t => Real.exp (-s*t) *
    ((∫ x in d..L, balanceDensity k h l x t) - s * balanceMass k h l d L t)
  have hdL : d ≤ L := by
    rw [hd]
    exact (balance_between hk hh hT).1.trans ((balance_between hk hh hT).2.trans hL.le)
  obtain ⟨hsec,hi,he⟩ := weak_fubini hk hh hT hdL l s (weak_time_unweighted hk hh hT)
    (fun x => weak_time hk hh hT x s)
  have hf : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      ((balance_source_integrable hk hh l hs).mono_set Ioc_subset_Ioi_self)
  have hb : ‖∫ t in (0:ℝ)..T, (g t + f t)‖ ≤ G * |T - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hsec,ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hi' ht
    have ht' : 0 < t := ht.1
    have hdt : d ≤ canonicalLogBoundary k h t := by
      rw [hd]
      exact (balance_between hk hh ht').1
    have hz := balance_spatial hk hh hl hdt hL ht' hi'
    have hid : g t + f t = Real.exp (-s*t) * balanceFlux k h l L t := by
      unfold g f s
      rw [hz]
      ring
    rw [hid,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) ht'.le))).trans (hG t ht')
  rw [intervalIntegral.integral_add hi hf,he,Real.norm_eq_abs,sub_zero,abs_of_pos hT] at hb
  rw [add_sub_right_comm]
  exact hb

/-- The two exponential terms come from the carrying costs of cash and stock.
The statement concerns the canonical Brownian stopping boundary. -/
theorem canonical_spatial_balance (hk : 0 < k) (hh : 0 ≤ h) :
    SpatialBalance k h := by
  intro l hl hs
  let d := Real.log (floorPrice k h)
  let s := balanceRate k h l
  let I := fun T => ∫ t in (0:ℝ)..T, Real.exp (-s*t) *
    balanceSource k h l (canonicalLogBoundary k h t)
  have hd : d ≤ 0 := by
    have ha := balance_between hk hh zero_lt_one
    exact ha.1.trans ha.2
  obtain ⟨M,_,hM⟩ := balance_bound (h := h) hk hl d
  obtain ⟨g,hg,hu⟩ := balance_flux hk hh hl
  have h₀ := balance_initial (h := h) hk hl hd
  have hI (T : ℝ) (hT : 0 < T) : |I T - 1/(l*(l-1))| ≤ Real.exp (-s*T)*M := by
    have hv := ((tendsto_const_nhds (x := I T)).sub h₀).abs
    have hw := (hg.mul_const T).add_const (Real.exp (-s*T)*M)
    rw [zero_mul,zero_add] at hw
    refine le_of_tendsto_of_tendsto hv hw ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have hb := balance_on_strip hk hh hl hs (d := d) rfl hL hT (hu L hL)
    let Z := Real.exp (-s*T) * balanceMass k h l d L T
    calc
      |I T - balanceMass k h l d L 0|
          = |Z + I T - balanceMass k h l d L 0 - Z| := by congr 1; ring
      _ ≤ |Z + I T - balanceMass k h l d L 0| + |Z| := abs_sub _ _
      _ ≤ g L*T + Real.exp (-s*T)*M := by
        apply add_le_add hb
        unfold Z
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hM L (hd.trans hL.le) T hT.le) (Real.exp_pos _).le
  have hlim := intervalIntegral_tendsto_integral_Ioi 0
    (balance_source_integrable hk hh l hs) (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  have hleft := (hlim.sub_const (1 / (l*(l-1)))).abs
  have hright : Tendsto (fun T : ℝ => Real.exp (-s*T)*M) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def,id_eq,s] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))).mul_const M
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact le_of_tendsto_of_tendsto hleft hright (eventually_gt_atTop 0 |>.mono hI)

/-- The real transform used in Yan's unit-rate zero-yield problem is a theorem
about the stopping boundary, with no transform identity left as a premise. -/
theorem canonical_yan : YanIdentity :=
  yan_of_balance (canonical_spatial_balance zero_lt_one le_rfl)

theorem canonical_yan_master : MasterIdentity 1 0 (yanSource (Real.log 2)) :=
  yan_master canonical_yan

end
end AmericanPutConvexity.Hyper
