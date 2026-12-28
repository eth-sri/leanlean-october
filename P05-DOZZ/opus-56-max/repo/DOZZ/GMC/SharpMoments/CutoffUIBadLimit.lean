module

public import DOZZ.GMC.SharpMoments.CutoffConvergence
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.SharpMoments.CutoffUIBad
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.GMC.SharpMoments.CutoffUIBound
public import DOZZ.GMC.SharpMoments.PiecesMoment
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.SeibergUniform
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.SharpMoments.WeightedCutoffCompact
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The power weight `‖x‖ ^ β`, truncated to the bounded annulus `R ≤ ‖x‖ ≤ R + m`. -/
def limitExteriorFatou_trunc (R β : ℝ) (m : ℕ) : ℂ → ℝ≥0 :=
  {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m}.indicator fun x => (‖x‖ ^ β).toNNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : ℝ) {X : Ω → Distr}
  (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (β : ℝ) (hXc : IsCircleAverage P X Xc) (N : ℕ)
  {S : Set (ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ))} (m : ℕ) (hS : IsCompact S) {tst : ℝ}
  (htst : 0 < tst) (hinf : ∀ c ∈ S, 0 < weightedCutoffSlack (c.1, max c.2.2.2 0, tst))

/-- The truncation annulus is measurable. -/
theorem limitExteriorFatou_measurableSet_annulus :
    MeasurableSet {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m} :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-- The truncated weight is measurable. -/
theorem limitExteriorFatou_trunc_measurable :
    Measurable (limitExteriorFatou_trunc R β m) :=
  (measurable_norm.pow_const β).real_toNNReal.indicator
    (by measurability)

/-- The truncated weight vanishes outside the closed disk of radius `R + m`. -/
theorem limitExteriorFatou_trunc_eq_zero {x : ℂ} (hx : x ∉ closedBall 0 (R + m)) : limitExteriorFatou_trunc R β m x = 0 := by
  unfold limitExteriorFatou_trunc
  simp_all

/-- The truncated weight, viewed in `[0, ∞]`, is the indicator of the annulus times the weight. -/
theorem limitExteriorFatou_trunc_coe (x : ℂ) :
    (limitExteriorFatou_trunc R β m x) =
      {x  | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m}.indicator (fun x => ENNReal.ofReal (‖x‖ ^ β)) x := by
  by_cases hx : x ∈ {x  | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m}
  · simp only [limitExteriorFatou_trunc, Set.indicator_of_mem hx]
    rfl
  simp [limitExteriorFatou_trunc, Set.indicator_of_notMem hx]

/-- The truncated weights increase with the truncation level. -/
theorem limitExteriorFatou_trunc_mono (R β : ℝ) (x : ℂ) :
    Monotone fun m  => (limitExteriorFatou_trunc R β m x : ℝ≥0∞) := by
  intro m n hmn
  simp only [limitExteriorFatou_trunc_coe]
  gcongr

/-- A bounded function has finite integral against a finite measure. -/
theorem limitExteriorFatou_lintegral_lt_top {μ : Measure ℂ} [IsFiniteMeasure μ] {f : ℂ → ℝ≥0} {b : ℝ≥0} (hfb : ∀ x, f x ≤ b) : ∫⁻ x,  f x  ∂μ < ⊤ := ((lintegral_mono fun x => ENNReal.coe_le_coe.2 (hfb x)).trans_eq (lintegral_const _)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp))

include hX hXc

/-- A cutoff-uniform bound on exterior power moments bounds the exterior power moment of the
limiting chaos. -/
theorem gmc_exterior_power_moment_le_of_cutoff (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hβ : 0 ≤ β) {t : ℝ} (ht : 0 < t) (C : ℝ≥0∞) (hC : ∀ r : ℝ, 0 ≤ r → ∫⁻ ω, (∫⁻ x in {x : ℂ | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β)
      ∂regularizedGMC P Xc γ r ω) ^ t ∂P ≤ C) :
    ∫⁻ ω, (∫⁻ x in {x : ℂ | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β) ∂M ω) ^ t ∂P ≤ C := le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (fun m => ((gmc_lintegral_aemeasurable hX hγ hγ2 hM (measurable_coe_nnreal_ennreal.comp
                                                                                                                                                      (limitExteriorFatou_trunc_measurable R β m))).pow_const t))
                                                                                               (Eventually.of_forall fun ω m n hmn => (ENNReal.rpow_le_rpow (lintegral_mono fun x => limitExteriorFatou_trunc_mono R β x hmn)
                                                                                                                                   ht.le)) (Eventually.of_forall fun ω => ((ENNReal.continuous_rpow_const.tendsto _).comp
                                                                                                                                                                      (by
      rw [← lintegral_indicator (measurableSet_le measurable_const measurable_norm)]
      exact lintegral_tendsto_of_tendsto_of_monotone
        (fun m => (measurable_coe_nnreal_ennreal.comp
          (limitExteriorFatou_trunc_measurable R β m)).aemeasurable)
        (Eventually.of_forall (limitExteriorFatou_trunc_mono R β))
        (Eventually.of_forall (show ∀ (x : ℂ), Tendsto (fun m : ℕ => (limitExteriorFatou_trunc R β m x : ℝ≥0∞)) atTop (𝓝 ({x : ℂ | R ≤ ‖x‖}.indicator (fun x => ENNReal.ofReal (‖x‖ ^ β)) x)) by
          intro x
          by_cases hx : R ≤ ‖x‖
          · rw [Set.indicator_of_mem (show x ∈ _ from hx)]
            obtain ⟨N, hN⟩ := exists_nat_ge (‖x‖ - R)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop N] with m hm
            have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
            rw [limitExteriorFatou_trunc_coe,
              Set.indicator_of_mem (show x ∈ {x : ℂ | R ≤ _ ∧ _} from ⟨hx, by linarith⟩)]
          · rw [Set.indicator_of_notMem (show x ∉ _ from hx)]
            refine tendsto_const_nhds.congr fun m => ?_
            rw [limitExteriorFatou_trunc_coe,
              Set.indicator_of_notMem fun h => hx h.1]))))))
                                                                               (by
      intro m
      have hfm := limitExteriorFatou_trunc_measurable R β m
      have hb : ∀ (x : ℂ), limitExteriorFatou_trunc R β m x ≤ ((R + m) ^ β).toNNReal := by
          intro x
          unfold limitExteriorFatou_trunc
          by_cases hx : x ∈ {x  | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m}
          · rw [Set.indicator_of_mem hx]
            exact Real.toNNReal_le_toNNReal (Real.rpow_le_rpow (norm_nonneg x) hx.2 hβ)
          simp_all
      refine momentConv_lintegral_rpow_limit_le (f := fun n ω => ∫⁻ x, (limitExteriorFatou_trunc R β m x) ∂regularizedGMC P Xc γ n ω) (Eventually.of_forall fun ω => ?_) (fun n => ((Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp hfm)).comp
          (regularizedGMC_measurable γ n hX hXc)).aemeasurable) (fun n => ?_) (regularizedGMC_lintegral_tendstoInMeasure γ hX hγ hXc hγ2 hM hfm hb fun x => limitExteriorFatou_trunc_eq_zero R β m) fun n => (le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow
                                                                                                   (by
          simp only [limitExteriorFatou_trunc_coe]
          rw [lintegral_indicator (limitExteriorFatou_measurableSet_annulus R m)]
          exact lintegral_mono_set fun x hx => hx.1) ht.le) (hC n (Nat.cast_nonneg n)))
      · have := hM.1 ω
        exact (limitExteriorFatou_lintegral_lt_top hb).ne
      · filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hω
        exact (limitExteriorFatou_lintegral_lt_top hb).ne)

include hS htst hinf

/-- Far exterior cutoff moments of the power weight at infinity, uniformly over a compact
parameter set. -/
theorem cutoffUI_far_exterior_moment_le {E : ℝ} (hE : 0 ≤ E) (hEinf : ∀ c ∈ S, |c.1 * c.2.2.2| ≤ E) {R0 : ℝ} (hR0 : 2 ≤ R0) :
    ∃ A , A < ⊤ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ c ∈ S, ∀ ρ , 0 < ρ → ρ ≤ 1 / R0 →
      ∀ r , 0 ≤ r →
        ∫⁻ ω, (∫⁻ x in {x  | 1 / ρ ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0)
          ∂regularizedGMC P Xc c.1 r ω) ^ tst ∂P ≤ A * ENNReal.ofReal (ρ ^ κ) := by
  classical
  have hadmInf : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 ∧ 0 < tst ∧ tst < 4 / c.1 ^ 2 ∧
      tst < 2 / c.1 * (Q c.1 - max c.2.2.2 0) := by
    intro c hc
    have h := (weightedCutoffSlack_pos_iff).mp (hinf c hc)
    grind
  obtain ⟨κ, hκi, hκ0⟩ := ((show ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ c ∈ S,
      κ ≤ 2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2 - max (c.1 * c.2.2.2) 0 * tst by
      refine eventually_le_of_isCompact_of_pos hS (by fun_prop) fun c hc => ?_
      obtain ⟨hγ0, -, -, -, htinf⟩ := hadmInf c hc
      have hQ : c.1 * Q c.1 = 2 + c.1 ^ 2 / 2 := by
        rw [Q]
        field_simp
      have h1 : c.1 * tst / 2 < Q c.1 - max c.2.2.2 0 := by
        have h := mul_lt_mul_of_pos_left htinf (by positivity : (0 : ℝ) < c.1 / 2)
        have hl : c.1 / 2 * (2 / c.1 * (Q c.1 - max c.2.2.2 0)) = Q c.1 - max c.2.2.2 0 := by
          field_simp
        linarith
      have hexp : 2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2 -
          max (c.1 * c.2.2.2) 0 * tst = c.1 * tst * ((Q c.1 - max c.2.2.2 0) - c.1 * tst / 2) := by
        grind
      simp_all).and self_mem_nhdsWithin).exists
  have hadm0 : ∀ c ∈ S, 0 < weightedCutoffSlack (c.1, (0 : ℝ), tst) := by
    intro c hc
    obtain ⟨hγ0, hγ2, ht0, ht4, -⟩ := hadmInf c hc
    have hQ0 : 0 < Q c.1 := by rw [Q]; positivity
    refine (weightedCutoffSlack_pos_iff).mpr ⟨hγ0, hγ2, by assumption, ht0, ?_⟩
    refine lt_min ht4 ?_
    have : 4 / c.1 ^ 2 < 2 / c.1 * (Q c.1 - 0) := by
      rw [sub_zero, Q]
      field_simp
      grind [pow_pos]
    linarith
  obtain ⟨C0, hC0, hC0b⟩ := weightedCutoff_bound_uniform_compact hX hXc (hS.image_of_continuousOn ((continuous_fst.continuousOn).prodMk (continuousOn_const.prodMk continuousOn_const) : ContinuousOn (fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) =>
      (c.1, (0 : ℝ), tst)) S)) (by
      grind) (isCompact_closedBall ..) (2 * R0 + 1) (by linarith)
  set K0 : ℝ≥0∞ := ENNReal.ofReal (C0 * (2 * R0 + 1) ^ (4 * tst)) with hK0
  have hdisk : ∀ c ∈ S, ∀ r : ℝ, 0 ≤ r →
      ∫⁻ ω, regularizedGMC P Xc c.1 r ω (Metric.ball 0 (2 * R0 + 1)) ^ tst ∂P ≤ K0 := by
    intro c hc r hr
    obtain ⟨hγ0, hγ2, -, -, -⟩ := hadmInf c hc
    have h := hC0b _ ⟨c, hc, rfl⟩ 0 (mem_closedBall_self le_rfl) (Real.exp (-r)) _
      (Real.exp_pos _) ((Real.exp_le_one_iff.mpr (by linarith)).trans (by linarith)) le_rfl
    simp only [cutoffWeightedGmcBallMass_zero_charge] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC0.le))
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        have hQ : c.1 * Q c.1 = 2 + c.1 ^ 2 / 2 := by rw [Q]; field_simp
        have hγsq  := pow_lt_pow_left₀ hγ2 hγ0.le two_ne_zero
        nlinarith)
  set Gm : ℝ≥0∞ := ((1 - ENNReal.ofReal ((1 / 2) ^ κ) ^ (1 / max 1 tst)) ^ (max 1 tst))⁻¹
    with hGm
  refine ⟨ENNReal.ofReal (2 ^ (E * tst) * R0 ^ (4 * tst)) * K0 * Gm,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (geometric_factor_lt_top hκ0), κ, hκ0, fun c hc ρ hρ hρR0 r hr => ?_⟩
  obtain ⟨hγ0, hγ2, -, -, -⟩ := hadmInf c hc
  have hinvρ : R0 ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ]
    rw [le_div_iff₀ (by linarith)] at hρR0
    linarith
  have hext := cutoff_exterior_power_moment_le c.1 hX hXc htst (by linarith) (le_max_right (c.1 * c.2.2.2) 0) (fun r' =>
    exteriorAnnulus_moment_le_far c.1 hX hXc hR0 hinvρ (by
      intro r' hr'
      refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono ?_) htst.le)
        (hdisk c hc r' hr')
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      have := hx.2
      grind)) hr
  refine hext.trans ?_
  have hβE  := max_le ((le_abs_self _).trans (hEinf c hc)) hE
  have hξ : 2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2 ≤ 4 * tst := by
    have h1  := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hγ2 hγ0.le two_ne_zero) htst
    have h2 : 0 ≤ c.1 ^ 2 * tst ^ 2 := by positivity
    linarith only [h1, h2]
  have hcoeff := farExterior_coeff_le (κ := κ) _ hρ (hρR0.trans (by bound)) (by linarith : (1 : ℝ) ≤ R0) hβE htst hξ (by linarith [hκi c hc])
  have hG := geometric_factor_le hκ0 (hκi c hc) (le_refl tst)
  calc _
      = ENNReal.ofReal ((2 * (1 / ρ)) ^ (max (c.1 * c.2.2.2) 0 * tst) *
          (1 / ρ / R0) ^ (-(2 * tst + c.1 ^ 2 * tst / 2 - c.1 ^ 2 * tst ^ 2 / 2))) * K0 *
        ((1 - ENNReal.ofReal ((1 / 2) ^ (2 * tst + c.1 ^ 2 * tst / 2 -
          c.1 ^ 2 * tst ^ 2 / 2 - max (c.1 * c.2.2.2) 0 * tst)) ^ (1 / max 1 tst)) ^
            (max 1 tst))⁻¹ := by
        grind [ENNReal.ofReal_mul, Real.rpow_nonneg, mul_assoc]
    _ ≤ ENNReal.ofReal (2 ^ (E * tst) * R0 ^ (4 * tst) * ρ ^ κ) * K0 * Gm := by
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ring

/-- Limit moments of the bad part are uniformly small. -/
theorem cutoffUI_bad_limit_moment_le {Mfam : ℝ → Ω → Measure ℂ} (hMfam : ∀ γ ∈ Set.Ioo 0 2, IsGMCOf P X γ (Mfam γ)) (hrootp : ∀ c ∈ S, ∀ k, 0 < weightedCutoffSlack (c.1, max (c.2.2.1 k) 0, tst)) {ρs : ℝ} (hρs : 0 < ρs) (hρs1 : ρs ≤ 1) (hsep : ∀ c ∈ S, ∀ j k, j ≠ k → 2 * ρs ≤ ‖c.2.1 j - c.2.1 k‖) :
    ∃ ρ1 , 0 < ρ1 ∧ ∃ A , A < ⊤ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ c ∈ S, ∀ ρ , 0 < ρ →
      ρ ≤ ρ1 →
        ∫⁻ ω, (∫⁻ x in coulombBadRegion c.2.1 ρ, coulombWeight c.1 c.2.2.1 c.2.1 c.2.2.2 x
          ∂Mfam c.1 ω) ^ tst ∂P ≤ A * ENNReal.ofReal (ρ ^ κ) := by
  classical
  have hadmInf : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 := fun c hc => by
    have h := (weightedCutoffSlack_pos_iff).mp (hinf c hc)
    grind
  -- uniform sizes
  obtain ⟨Zs0, hZs0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) => ∑ j, ‖c.2.1 j‖) (by fun_prop)
  obtain ⟨E0, hE0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) =>
      ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2|) (by fun_prop)
  set Zs : ℝ := max Zs0 0 with hZsdef
  set E : ℝ := max E0 0 with hEdef
  have hZs : 0 ≤ Zs := le_max_right _ _
  have hE : 0 ≤ E := le_max_right _ _
  have hZc : ∀ c ∈ S, ∑ j, ‖c.2.1 j‖ ≤ Zs := fun c hc => by
    grind [Real.norm_eq_abs]
  have hEsum : ∀ c ∈ S, ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2| ≤ E := fun c hc => by
    grind [Real.norm_eq_abs]
  have hEinf : ∀ c ∈ S, |c.1 * c.2.2.2| ≤ E := fun c hc => by
    grind [Finset.sum_nonneg]
  have hSα : ∀ c ∈ S, ∑ j, |c.1 * c.2.2.1 j| ≤ N * E := fun c hc => by
    calc ∑ j, |c.1 * c.2.2.1 j| ≤ ∑ _j : Fin N, E := Finset.sum_le_sum fun j _ => by
          grind [Finset.single_le_sum]
      _ = N * E := by simp
  -- uniform decay rate at the roots
  have hne : ∀ c ∈ S, c.1 ≠ 0 := fun c hc => (hadmInf c hc).1.ne'
  have hconton : ∀ f : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) → ℝ,
      (∀ c ∈ S, ContinuousAt f c) → ContinuousOn f S := fun f hf c hc =>
    (hf c hc).continuousWithinAt
  have hζr : ∀ k, ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ c ∈ S,
      κ ≤ c.1 * (Q c.1 - max (c.2.2.1 k) 0) * tst - c.1 ^ 2 * tst ^ 2 / 2 := by
    intro k
    refine eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => ?_) fun c hc => ?_
    · have h := hne c hc
      simp only [Q]
      fun_prop
    · have h := (weightedCutoffSlack_pos_iff).mp (hrootp c hc k)
      obtain ⟨hγ0, -, -, -, ht⟩ := h
      have ht2 := (lt_min_iff.mp ht).2
      have h1 : c.1 * tst / 2 < Q c.1 - max (c.2.2.1 k) 0 := by
        have h := mul_lt_mul_of_pos_left ht2 (by positivity : (0 : ℝ) < c.1 / 2)
        have hl : c.1 / 2 * (2 / c.1 * (Q c.1 - max (c.2.2.1 k) 0)) =
            Q c.1 - max (c.2.2.1 k) 0 := by
          field_simp
        linarith
      have hexp : c.1 * (Q c.1 - max (c.2.2.1 k) 0) * tst - c.1 ^ 2 * tst ^ 2 / 2 =
          c.1 * tst * ((Q c.1 - max (c.2.2.1 k) 0) - c.1 * tst / 2) := by ring
      rw [hexp]
      positivity
  obtain ⟨κr, hκr, hκr0⟩ := ((eventually_all.mpr hζr).and self_mem_nhdsWithin).exists
  have hκrpos : 0 < κr := hκr0
  -- the far exterior
  set R0 : ℝ := 2 * Zs + 2 with hR0def
  have hR02 : 2 ≤ R0 := by linarith
  obtain ⟨Ae, hAe, κe, hκe, hfarb⟩ := cutoffUI_far_exterior_moment_le hX hXc N hS htst hinf hE hEinf hR02
  set κ : ℝ := min κr κe with hκdef
  have hκpos : 0 < κ := lt_min hκrpos hκe
  -- the uniform weighted cutoff bounds at the roots, for the nonnegative parts of the charges
  have hCk : ∀ k : Fin N, ∃ C : ℝ, 0 < C ∧ ∀ c ∈ S, ∀ δ R : ℝ, 0 < δ → δ ≤ R → R ≤ 1 →
      (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc c.1 (max (c.2.2.1 k) 0) (c.2.1 k) R δ
        ω) tst ∂P) ≤ ENNReal.ofReal (C * Real.rpow R
          (c.1 * (Q c.1 - max (c.2.2.1 k) 0) * tst - c.1 ^ 2 * tst ^ 2 / 2)) := by
    intro k
    have hcont : ContinuousOn (fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) =>
        (c.1, max (c.2.2.1 k) 0, tst)) S := by
      refine (continuous_fst.continuousOn).prodMk (ContinuousOn.prodMk ?_ continuousOn_const)
      exact (Continuous.max (continuous_apply k |>.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))) continuous_const).continuousOn
    obtain ⟨C, hC, hCb⟩ := weightedCutoff_bound_uniform_compact hX hXc (hS.image_of_continuousOn hcont) (by
        rintro _ ⟨c, hc, rfl⟩
        exact hrootp c hc k) (isCompact_closedBall _ _) 1 one_pos
    refine ⟨C, hC, fun c hc δ R hδ hδR hR1 => ?_⟩
    have hzk : c.2.1 k ∈ closedBall (0 : ℂ) Zs := by
      rw [mem_closedBall, dist_zero_right]
      exact (Finset.single_le_sum (f := fun j => ‖c.2.1 j‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ k)).trans (hZc c hc)
    exact hCb _ ⟨c, hc, rfl⟩ _ hzk δ R hδ hδR hR1
  choose Ck hCkpos hCkb using hCk
  -- the uniform constant
  set CRl : ℝ := ((2 + 2 * Zs) / ρs) ^ ((N + 1) * E) with hCRl
  set CEl : ℝ := (2 : ℝ) ^ (N * E) with hCEl
  set A : ℝ≥0∞ := 2 ^ tst * (2 ^ tst * ((N : ℝ≥0∞) ^ tst *
      ∑ k, ENNReal.ofReal CRl ^ tst * ENNReal.ofReal (Ck k)) + ENNReal.ofReal CEl ^ tst * Ae)
    with hA
  have hfin : ∀ x : ℝ≥0∞, x ≠ ⊤ → x ^ tst < ⊤ := fun x hx =>
    ENNReal.rpow_lt_top_of_nonneg htst.le hx
  refine ⟨min ρs (1 / R0), by positivity, A, ?_, κ, hκpos, ?_⟩
  · refine ENNReal.mul_lt_top (hfin _ (by norm_num)) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.mul_lt_top (hfin _ (by norm_num)) (ENNReal.mul_lt_top
        (hfin _ (ENNReal.natCast_ne_top N)) (ENNReal.sum_lt_top.mpr fun k _ =>
          ENNReal.mul_lt_top (hfin _ ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top))
    grind [ENNReal.mul_lt_top, ENNReal.ofReal_ne_top]
  intro c hc ρ hρ hρ1
  obtain ⟨hγ0, hγ2⟩ := hadmInf c hc
  have hρs' : ρ ≤ ρs := hρ1.trans (by simp)
  have hρR0 : ρ ≤ 1 / R0 := hρ1.trans (by simp)
  have hρ1' : ρ ≤ 1 := hρs'.trans hρs1
  have hinvρ : R0 ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ]
    rw [le_div_iff₀ (by linarith)] at hρR0
    linarith
  set M : Ω → Measure ℂ := Mfam c.1 with hMdef
  have hM : IsGMCOf P X c.1 M := hMfam c.1 ⟨hγ0, hγ2⟩
  have hatoms  :=
    ae_all_iff.mpr fun k => gmc_singleton_mass_eq_zero_ae P X hX c.1 hγ0 hγ2 M hM (c.2.1 k)
  set W : Fin N → Ω → ℝ≥0∞ := fun k ω =>
    weightedGmcBallMass c.1 (M ω) (max (c.2.2.1 k) 0) (c.2.1 k) ρ with hW
  set V : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in {x : ℂ | 1 / ρ ≤ ‖x‖},
    ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0) ∂M ω with hV
  -- constants are uniform
  have hS0 : 0 ≤ ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2| :=
    add_nonneg (by positivity) (abs_nonneg _)
  have hSE : ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2| ≤ (N + 1) * E := by
    linarith [hSα c hc, hEinf c hc]
  have hCRle : ENNReal.ofReal (((2 + 2 * ∑ j, ‖c.2.1 j‖) / ρs) ^
      (∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2|)) ≤ ENNReal.ofReal CRl := by
    refine ENNReal.ofReal_le_ofReal (real_rpow_le_rpow_of_le_of_le ?_ ?_ hS0 hSE)
    · rw [le_div_iff₀ hρs]
      linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => norm_nonneg (c.2.1 j))]
    · apply div_le_div_of_nonneg_right <;> grind
  have hCEle : ENNReal.ofReal ((2 : ℝ) ^ (∑ j, |c.1 * c.2.2.1 j|)) ≤ ENNReal.ofReal CEl :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hSα c hc))
  have hzR : ∀ j, 2 * ‖c.2.1 j‖ ≤ 1 / ρ := fun j => by
    have := (Finset.single_le_sum (f := fun j => ‖c.2.1 j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ j)).trans (hZc c hc)
    linarith
  -- the pointwise bound
  have hpt : ∀ᵐ ω ∂P, (∫⁻ x in coulombBadRegion c.2.1 ρ,
      coulombWeight c.1 c.2.2.1 c.2.1 c.2.2.2 x ∂M ω) ≤
        ∑ k, ENNReal.ofReal CRl * W k ω + 0 * 0 + ENNReal.ofReal CEl * V ω := by
    filter_upwards [hatoms] with ω hω
    refine (lintegral_coulombBadRegion_le c.2.1 ρ (M ω) (measurable_coulombWeight _ _ _ _)).trans
      ?_
    rw [mul_zero, add_zero]
    refine add_le_add (Finset.sum_le_sum fun k _ => ?_) ?_
    · have hw : Measurable fun x : ℂ =>
          ENNReal.rpow (ENNReal.ofReal ‖x - c.2.1 k‖) (-c.1 * max (c.2.2.1 k) 0) :=
        (ENNReal.continuous_rpow_const (y := -c.1 * max (c.2.2.1 k) 0)).measurable.comp
          (ENNReal.measurable_ofReal.comp (measurable_id.sub_const _).norm)
      rw [hW]
      simp only []
      rw [weightedGmcBallMass, ← lintegral_const_mul _ hw]
      have hne' : ∀ᵐ x ∂(M ω).restrict (Metric.ball (c.2.1 k) ρ), x ≠ c.2.1 k :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hω k))
      refine lintegral_mono_ae ?_
      filter_upwards [hne', ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxk hx
      have hroot := coulombWeight_le_root c.2.2.1 c.1 c.2.1 hρs c.2.2.2 _ hρs1 (fun j hj => hsep c hc j k hj) (Metric.ball_subset_ball hρs' hx) hxk
      refine hroot.trans (mul_le_mul' hCRle ?_)
      have hxz : ENNReal.ofReal ‖x - c.2.1 k‖ ≤ 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        exact ENNReal.ofReal_le_one.mpr (by linarith)
      refine ENNReal.rpow_le_rpow_of_exponent_ge hxz ?_
      have := mul_le_mul_of_nonneg_left (le_max_left (c.2.2.1 k) 0) hγ0.le
      linarith only [this]
    · rw [hV]
      simp only []
      have hpow : Measurable fun x : ℂ => ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0) :=
        ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)
      rw [← lintegral_const_mul _ hpow]
      exact LE.le.trans (by
              refine setLIntegral_mono' (measurableSet_lt measurable_const measurable_norm)
                fun x hx => ?_
              have hx1 : 1 ≤ ‖x‖ := by
                have : (1 : ℝ) ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
                exact this.trans (le_of_lt hx)
              refine (coulombWeight_le_exterior c.2.2.1 c.1 c.2.1 c.2.2.2 _ (by linarith) hzR hx).trans
                (mul_le_mul' hCEle ?_)
              grind [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos, ENNReal.ofReal_le_ofReal, Real.rpow_le_rpow_of_exponent_le, le_max_left]) (lintegral_mono_set fun x hx =>
              (le_of_lt (show 1 / ρ < ‖x‖ from hx) : 1 / ρ ≤ ‖x‖))
  have hWm : ∀ k, AEMeasurable (W k) P := fun k =>
    gmc_weighted_mass_aemeasurable hX hγ0 hγ2 hM _ _ _
  have hVm : AEMeasurable V P :=
    gmc_setLIntegral_aemeasurable hX hγ0 hγ2 hM (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)) (measurableSet_le measurable_const measurable_norm)
  have hmom := lintegral_rpow_le_of_le_pieces hWm aemeasurable_const hVm hpt htst
  refine hmom.trans ?_
  -- the piece moments
  have hWb : ∀ k, ∫⁻ ω, W k ω ^ tst ∂P ≤ ENNReal.ofReal (Ck k) * ENNReal.ofReal (ρ ^ κ) := by
    intro k
    have h := weightedGmcBallMoment_le_of_cutoff hX hγ0 hγ2 (c.2.1 k) (le_max_right _ _) hM hXc ρ (ENNReal.ofReal (Ck k) * ENNReal.ofReal (ρ ^ κ)) hρ htst fun δ hδ hδρ => by
       refine (hCkb k c hc δ ρ hδ hδρ hρ1').trans ?_
       rw [← ENNReal.ofReal_mul (hCkpos k).le]
       refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hCkpos k).le)
       exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1' ((min_le_left _ _).trans (hκr k c hc))
    exact h
  have hVb : ∫⁻ ω, V ω ^ tst ∂P ≤ Ae * ENNReal.ofReal (ρ ^ κ) := by
    have h := gmc_exterior_power_moment_le_of_cutoff (R := 1 / ρ) hX _ hXc c.1 hγ0 hγ2 M hM (by positivity) htst (Ae * ENNReal.ofReal (ρ ^ κe)) fun r hr => hfarb c hc ρ hρ hρR0 r hr
    refine h.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1' (min_le_right _ _)
  simp only [ENNReal.zero_rpow_of_pos htst, zero_mul, add_zero]
  rw [hA]
  calc 2 ^ tst * (2 ^ tst * ((N : ℝ≥0∞) ^ tst *
        ∑ k, ENNReal.ofReal CRl ^ tst * ∫⁻ ω, W k ω ^ tst ∂P) +
        ENNReal.ofReal CEl ^ tst * ∫⁻ ω, V ω ^ tst ∂P)
      ≤ 2 ^ tst * (2 ^ tst * ((N : ℝ≥0∞) ^ tst *
        ∑ k, ENNReal.ofReal CRl ^ tst * (ENNReal.ofReal (Ck k) * ENNReal.ofReal (ρ ^ κ))) +
        ENNReal.ofReal CEl ^ tst * (Ae * ENNReal.ofReal (ρ ^ κ))) := by
        gcongr with k hk
        exact hWb k
    _ = _ := by
        rw [show ∑ k, ENNReal.ofReal CRl ^ tst * (ENNReal.ofReal (Ck k) *
            ENNReal.ofReal (ρ ^ κ)) = (∑ k, ENNReal.ofReal CRl ^ tst * ENNReal.ofReal (Ck k)) *
              ENNReal.ofReal (ρ ^ κ) by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring]
        ring

end DOZZ.Proofs
