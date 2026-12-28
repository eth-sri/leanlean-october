module

public import DOZZ.GMC.SharpMoments.BallScaling
public import DOZZ.GMC.Annulus.ReferenceIntensity
import DOZZ.GMC.Annulus.HigherScales
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.UniformIntegrable
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.SharpMoments.CutoffConvergence
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.GMC.SharpMoments.WeightedTransfer

public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set Metric
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

/-- Uniform positive lower and finite upper bounds on coarse radii extend a sharp
small-radius bound to the full interval up to one. -/
theorem gmc_twoSided_radius_extend {S : Type*} {f : S → ℝ → ℝ≥0∞} {ξ a : ℝ} (ha : 0 < a) {C₀ : ℝ} (hC₀ : 0 < C₀) (hsmall : ∀ z r, 0 < r → r ≤ a →
      ENNReal.ofReal (C₀⁻¹ * r ^ ξ) ≤ f z r ∧ f z r ≤ ENNReal.ofReal (C₀ * r ^ ξ)) {l u : ℝ} (hl : 0 < l) (hu : 0 ≤ u) (hlarge : ∀ z r, a ≤ r → r ≤ 1 → ENNReal.ofReal l ≤ f z r ∧ f z r ≤ ENNReal.ofReal u) :
    ∃ C , 0 < C ∧ ∀ z r, 0 < r → r ≤ 1 →
      ENNReal.ofReal (C⁻¹ * r ^ ξ) ≤ f z r ∧ f z r ≤ ENNReal.ofReal (C * r ^ ξ) := by
  let d := a ^ |ξ|
  let D := a ^ (-|ξ|)
  have hd : 0 < d := Real.rpow_pos_of_pos ha _
  have hD : 0 < D := Real.rpow_pos_of_pos ha _
  let C := C₀ + u/d + D/l + 1
  have hC : 0 < C := by positivity
  have hCC₀ : C₀ ≤ C := by linarith [div_nonneg hu hd.le, (div_pos hD hl).le]
  have hDC : D/l ≤ C := by linarith [div_nonneg hu hd.le]
  refine ⟨C, hC, ?_⟩
  intro z r hr hr1
  by_cases hra : r ≤ a
  · obtain ⟨hlo, hup⟩ := hsmall z r hr hra
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ hC hC₀).mpr hCC₀) (by positivity))).trans hlo,
      hup.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC₀
        (by positivity)))⟩
  · have har :=  le_of_not_ge hra 
    have hrD  :=
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_abs_le ξ)).trans
        (Real.rpow_le_rpow_of_nonpos ha har (by simp))
    obtain ⟨hlo, hup⟩ := hlarge z r har hr1
    constructor
    · apply le_trans (ENNReal.ofReal_le_ofReal ?_) hlo
      have hDl  := (div_le_iff₀ hl).mp hDC
      have hh : _ / C ≤ l := (div_le_iff₀ hC).mpr (by linarith)
      grind
    · apply hup.trans (ENNReal.ofReal_le_ofReal ?_)
      exact ((div_le_iff₀ hd).mp (by linarith [(div_pos hD hl).le])).trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow ha.le har (abs_nonneg ξ)).trans
                                                    (Real.rpow_le_rpow_of_exponent_ge hr hr1 (le_abs_self ξ))) hC.le)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ e : ℝ} (hγ : 0 < γ) {s α : ℝ} (hγ2 : γ < 2) (z : ℂ) {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}
  (hα : 0 ≤ α) (hM : IsGMCOf P X γ M) (hXc : IsCircleAverage P X Xc) (hs : 0 < s) (ρ : ℝ) {t : ℝ}
  (C : ℝ≥0∞)

include hX hγ hγ2 hM in
/-- Two-sided ball-mass scaling with one constant uniform on compact center sets. See
[KRV, (momentscaling)]. -/
theorem equatorGFF_GMC_ball_moment_bound {p : ℝ} (hp : p < 4 / γ ^ 2) {K : Set ℂ} (hK : IsCompact K) :
    ∃ C , 0 < C ∧ ∀ z ∈ K, ∀ ε , 0 < ε → ε ≤ 1 →
      ENNReal.ofReal (C⁻¹ * Real.rpow ε (γ * Q γ * p - γ ^ 2 * p ^ 2 / 2)) ≤
          gmcMassMoment P M (Metric.ball z ε) p ∧
        gmcMassMoment P M (Metric.ball z ε) p ≤
          ENNReal.ofReal (C * Real.rpow ε (γ * Q γ * p - γ ^ 2 * p ^ 2 / 2)) := by
  let _ := hX.1
  obtain ⟨C₀, hC₀, hsmall⟩ := (show ∃ C , 0 < C ∧ ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1/8 → ENNReal.ofReal (C⁻¹ * r ^ gmcScaleExponent γ p) ≤ gmcMassMoment P M (Metric.ball z r) p ∧ gmcMassMoment P M (Metric.ball z r) p ≤ ENNReal.ofReal (C * r ^ gmcScaleExponent γ p) by
      obtain ⟨B, hB, hnorm⟩ := hK.isBounded.exists_pos_norm_le
      let R := B+1
      let T  := ENNReal.ofReal (Real.exp
        (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1+R))) / 2 * |p ^ 2-p|)) *
          ENNReal.ofReal ((1+R)^4) ^ |p|
      have hTtop : T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (by simp)
      have ht  := ENNReal.toReal_pos (by positivity) hTtop
      obtain ⟨C, hC, hlocal⟩ := (gmc_local_twoSided_ball_scaling_iff hX γ hγ hγ2 hM (by norm_num) (by norm_num) p).mp
          ⟨by
          let _ := hX.1
          by_cases hp : 0 < p
          · grind [gmc_reference_ball_positive_moment_pos]
          · apply pos_iff_ne_zero.mpr
            intro hz
            obtain ⟨ω, hω⟩ := (show ∀ᵐ ω ∂P, False by
                filter_upwards [ (lintegral_eq_zero_iff' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp_aemeasurable
                                                                                                                        (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM)))).mp hz ] with ω hω
                let _ := hM.1 ω
                exact gmc_finite_mass_nonpositive_power_ne_zero _ (le_of_not_gt hp) hω).exists
            assumption,
           gmc_ball_moment_lt_top_any_center hX hγ hγ2 hM p 0 _ (by norm_num) le_rfl hp⟩
      refine ⟨T.toReal*C, mul_pos ht hC, ?_⟩
      intro z hz r hr hr8
      have hzeroR : ‖(0 : ℂ)‖+r ≤ R := by simp; linarith
      have hz0 := gmc_ball_moment_transfer hX hγ z hγ2 hM r hr hr8 hp 0 (by positivity) (by grind) hzeroR
      have h0z := gmc_ball_moment_transfer hX hγ 0 hγ2 hM r hr hr8 hp z (by positivity) hzeroR (by grind)
      change _ ≤ T * _ at hz0 h0z
      rw [(ENNReal.ofReal_toReal hTtop).symm] at hz0 h0z
      have href := hlocal 0 r hr hr8 (by simp; linarith)
      exact ⟨Eq.trans_le (by
               rw [← ENNReal.ofReal_mul (inv_pos.mpr ht).le]
               ring_nf) ((mul_le_mul_of_nonneg_left (href.1.trans h0z) (by positivity)).trans_eq (by rw [← mul_assoc, show ENNReal.ofReal T.toReal⁻¹ * ENNReal.ofReal T.toReal = 1 by
                                                                                                         rw [← ENNReal.ofReal_mul (inv_pos.mpr ht).le, inv_mul_cancel₀ ht.ne']
                                                                                                         norm_num, one_mul])), (hz0.trans (mul_le_mul_of_nonneg_left href.2 (by positivity))).trans_eq (by rw [← ENNReal.ofReal_mul ht.le]; ring_nf)⟩)
  obtain ⟨B, hB, hnorm⟩ := hK.isBounded.exists_pos_norm_le
  let O := Metric.closedBall (0 : ℂ) (B+1)
  have hsubset (z : K) (r : ℝ) (hr1 : r ≤ 1) : _ ⊆ O := (ball_subset_closedBall_norm_add z.val r).trans
                                                                      (Metric.closedBall_subset_closedBall (by grind))
  have hmono {A D : Set ℂ} hAD hp0 :
      gmcMassMoment P M A p ≤ gmcMassMoment P M D p :=
    lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono hAD) hp0
  have hanti {A D : Set ℂ} (hAD : A ⊆ D) (hp0 : p ≤ 0) :
      gmcMassMoment P M D p ≤ gmcMassMoment P M A p :=
    by
    apply lintegral_mono
    intro ω
    change _ ^ p ≤ (M ω A) ^ p
    simpa only [← ENNReal.rpow_neg, neg_neg] using (ENNReal.inv_le_inv.mpr
                                           (ENNReal.rpow_le_rpow (measure_mono hAD) (neg_nonneg.mpr hp0)))
  have hcoarse : ∃ l u , 0 < l ∧ 0 ≤ u ∧ ∀ z : K, ∀ r : ℝ,
      1/8 ≤ r → r ≤ 1 → ENNReal.ofReal l ≤ gmcMassMoment P M (Metric.ball z.val r) p ∧
        gmcMassMoment P M (Metric.ball z.val r) p ≤ ENNReal.ofReal u := by
    by_cases hp0 : 0 ≤ p
    · refine ⟨C₀⁻¹ * (1/8) ^ gmcScaleExponent γ p,
        (gmcMassMoment P M O p).toReal, by positivity, ENNReal.toReal_nonneg, ?_⟩
      intro z r hr hr1
      exact ⟨(hsmall z.val z.property _ (by norm_num) le_rfl).1.trans
        (hmono (Metric.ball_subset_ball hr) hp0),
        (hmono (hsubset z r hr1) hp0).trans_eq (ENNReal.ofReal_toReal (gmc_bounded_moment_lt_top hX hγ hγ2 hM p hp Metric.isBounded_closedBall hp0).ne).symm⟩
    · have hp0'  := (lt_of_not_ge hp0).le
      have hOt  :=
        (hanti ((Metric.ball_subset_closedBall).trans
            (Metric.closedBall_subset_closedBall (by linarith)) : Metric.ball _ _ ⊆ O) hp0').trans_lt (gmc_ball_moment_lt_top_any_center hX hγ hγ2 hM p 0 _ (by norm_num) le_rfl hp)
      refine ⟨(gmcMassMoment P M O p).toReal,
        C₀ * (1/8) ^ gmcScaleExponent γ p,
        ENNReal.toReal_pos (show 0 < gmcMassMoment P M O p by
          apply pos_iff_ne_zero.mpr
          intro hz
          obtain ⟨ω, hω⟩ := (show ∀ᵐ ω ∂P, False by
              filter_upwards [ (lintegral_eq_zero_iff' ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM O Metric.isClosed_closedBall.measurableSet).pow_const p)).mp hz ] with ω hω
              let _ := hM.1 ω
              exact gmc_finite_mass_nonpositive_power_ne_zero O hp0' hω).exists
          assumption).ne' hOt.ne, (by positivity), ?_⟩
      intro z r hr hr1
      exact ⟨(ENNReal.ofReal_toReal hOt.ne).le.trans (hanti (hsubset z r hr1) hp0'),
        (hanti (Metric.ball_subset_ball hr) hp0').trans
          (hsmall z.val z.property _ (by norm_num) le_rfl).2⟩
  obtain ⟨l, u, hl, hu, hcoarse⟩ := hcoarse
  obtain ⟨C, hC, hbound⟩ := gmc_twoSided_radius_extend (by norm_num) hC₀ (fun z r => hsmall z.val z.property r) hl hu hcoarse
  exact ⟨C, hC, fun z hz r => hbound ⟨z, hz⟩ r⟩

include hs

/-- Along the integer cutoffs, `Real.exp (-n)` is eventually below any positive threshold. -/
theorem limitWeightedFatou_exists_nat_exp_neg_le :
    ∃ n₀ , ∀ n : ℕ, n₀ ≤ n → Real.exp (-n) ≤ s := eventually_atTop.mp ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds hs))

/-- A larger softening gives a smaller softened distance weight when the exponent is
nonpositive. -/
theorem limitWeightedFatou_ofReal_rpow_le {a s' : ℝ} (ha : 0 ≤ a) (hss : s ≤ s') (he : e ≤ 0) :
    ENNReal.ofReal ((a + s') ^ e) ≤ ENNReal.ofReal ((a + s) ^ e) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) he)

omit hs

/-- The softened distance weight is a measurable function of the displacement. -/
theorem limitWeightedFatou_weight_measurable :
    Measurable fun y : ℂ => ((‖y‖ + s) ^ e).toNNReal :=
  measurable_real_toNNReal.comp (by fun_prop)

/-- The softened distance weight with a nonpositive exponent is bounded by its value at the
origin. -/
theorem limitWeightedFatou_weight_le {e s : ℝ} (he : e ≤ 0) (hs : 0 < s) (y : ℂ) :
    ((‖y‖ + s) ^ e).toNNReal ≤ (s ^ e).toNNReal :=
  Real.toNNReal_le_toNNReal
    (Real.rpow_le_rpow_of_nonpos hs (by simp) he)

/-- The softened distance weight, shifted to the center `z`, is a measurable extended
nonnegative function. -/
theorem limitWeightedFatou_ofReal_weight_measurable :
    Measurable fun x  => ENNReal.ofReal ((‖x - z‖ + s) ^ e) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

include hX hγ hγ2 hM hXc

/-- Fatou in probability for boundedly weighted cutoff masses: a bound on the `t`th moments of
the cutoff masses for all large integer cutoffs bounds the `t`th moment of the limit. -/
theorem limitWeightedFatou_bounded_weight_moment_le {w : ℂ → ℝ≥0} (hw : Measurable w) {c : ℝ≥0} (hwc : ∀ y, w y ≤ c) (n₀ : ℕ) (hbound : ∀ n : ℕ, n₀ ≤ n →
      ∫⁻ ω, (∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞) ∂regularizedGMC P Xc γ n ω) ^ t ∂P
        ≤ C) :
    ∫⁻ ω, (∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞) ∂M ω) ^ t ∂P ≤ C := by
  have hB : MeasurableSet (Metric.ball z ρ) := Metric.isOpen_ball.measurableSet
  have hwm : Measurable fun x : ℂ => (w (x - z) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (hw.comp (measurable_id.sub_const z))
  refine momentConv_lintegral_rpow_limit_le ?_ (fun n => ?_) (fun n => ?_) ((regularizedGMC_weighted_mass_tendstoInMeasure hX hγ hγ2 z hM ρ hXc hw hwc).comp (tendsto_add_atTop_nat n₀)) fun n => hbound _ (Nat.le_add_left n₀ n)
  rotate_left
  · have hm : Measurable fun ω => ∫⁻ x, _ ∂regularizedGMC P Xc γ ((n + n₀ : ℕ) : ℝ) ω :=
      (Measure.measurable_lintegral (hwm.indicator hB)).comp
        (regularizedGMC_measurable γ _ hX hXc)
    refine hm.aemeasurable.congr (Eventually.of_forall fun ω => ?_)
    simp only [lintegral_indicator hB]
  · filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ (n + n₀ : ℕ)] with ω hω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (weightedSetLIntegral_le_const_mul z ρ hwc)
  · refine Eventually.of_forall fun ω => ?_
    have := hM.1 ω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (weightedSetLIntegral_le_const_mul z ρ hwc)

include hα

omit hX hγ2 hM hXc in
/-- The softened weighted disk masses converge to the weighted local mass as the softening
vanishes monotonically through positive values. -/
theorem limitWeightedFatou_mass_tendsto {μ : Measure ℂ} {ε : ℕ → ℝ} (hε : ∀ m, 0 < ε m) (hεanti : Antitone ε) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun m => ∫⁻ x in Metric.ball z ρ,
      ENNReal.ofReal ((‖x - z‖ + ε m) ^ (-γ * α)) ∂μ) atTop
      (𝓝 (weightedGmcBallMass γ μ α z ρ)) := lintegral_tendsto_of_tendsto_of_monotone
                                         (fun m => (limitWeightedFatou_ofReal_weight_measurable z).aemeasurable)
                                         (Eventually.of_forall fun x m m' hmm' =>  limitWeightedFatou_ofReal_rpow_le (hε m') (norm_nonneg _) (hεanti hmm') (by linarith [mul_nonneg hγ.le hα]) ) (Eventually.of_forall fun x =>  (by
      have h2 := (show Tendsto (fun m => ENNReal.ofReal (‖x - z‖) + ENNReal.ofReal (ε m)) atTop
          (𝓝 (ENNReal.ofReal (‖x - z‖) + 0)) by
          refine tendsto_const_nhds.add ?_
          simpa using ENNReal.tendsto_ofReal hε0).ennrpow_const (-γ * α)
      rw [add_zero] at h2
      refine h2.congr fun m => ?_
      rw [← ENNReal.ofReal_add (by positivity) (hε m).le,
        ENNReal.ofReal_rpow_of_pos (add_pos_of_nonneg_of_pos (by positivity) (hε m))]) )

/-- A uniform bound on the cutoff weighted moments at a nonnegative charge bounds the weighted
local moment of the limiting chaos. -/
theorem weightedGmcBallMoment_le_of_cutoff (hρ : 0 < ρ) (ht : 0 < t) (hC : ∀ δ , 0 < δ → δ ≤ ρ →
      ∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z ρ δ ω) t ∂P ≤ C) :
    weightedGmcBallMoment P M γ α z ρ t ≤ C := by
  set ε : ℕ → ℝ := fun m => ρ * (1 / (m + 1)) with hεdef
  have hεpos m : 0 < ε m := mul_pos hρ (by positivity)
  have hεanti : Antitone ε := fun m m' hmm' => by
    have hcast : (m : ℝ) ≤ m' := Nat.cast_le.mpr hmm'
    bound
  exact le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (fun m => ((gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (limitWeightedFatou_ofReal_weight_measurable z) Metric.isOpen_ball.measurableSet).pow_const t))
                    (Eventually.of_forall fun ω m m' hmm' => (ENNReal.rpow_le_rpow (lintegral_mono fun _ => limitWeightedFatou_ofReal_rpow_le (hεpos m') (norm_nonneg _) (hεanti hmm') (by linarith [mul_nonneg hγ.le hα])) ht.le)) (Eventually.of_forall fun ω => ((limitWeightedFatou_mass_tendsto hγ z hα ρ hεpos hεanti (by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat ).const_mul ρ)).ennrpow_const t))) fun m =>
(by
     have hs := (hεpos m)
     have he : -γ * α ≤ 0 := by linarith [mul_nonneg hγ.le hα]
     obtain ⟨n₀, hn₀⟩ := limitWeightedFatou_exists_nat_exp_neg_le hs
     refine limitWeightedFatou_bounded_weight_moment_le hX hγ hγ2 z hM hXc ρ C (limitWeightedFatou_weight_measurable) (limitWeightedFatou_weight_le he hs) n₀ ?_
     intro n hn
     have hδ : 0 < Real.exp (-n) := Real.exp_pos _
     have hδs  := hn₀ n hn
     refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow ?_ ht.le) (hC _ hδ (hδs.trans ((fun m => by bound) m)))
     unfold cutoffWeightedGmcBallMass
     rw [show Real.log _ = n by simp]
     exact lintegral_mono fun x => limitWeightedFatou_ofReal_rpow_le hδ (norm_nonneg _) hδs he)

end DOZZ.Proofs
