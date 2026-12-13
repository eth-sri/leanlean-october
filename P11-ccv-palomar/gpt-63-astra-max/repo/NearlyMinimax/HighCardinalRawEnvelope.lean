module

public import NearlyMinimax.HigherFieldMomentL2
public import NearlyMinimax.HighDesignScoreTransfer
public import NearlyMinimax.LowerActivityHierarchy

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

/-! Raw numerator of the genuine ordinary cardinal packet. Its alias and
Taylor pieces are evaluated before a likelihood denominator is introduced. -/

section
variable {d n F : ℕ} (ad bd lam T : ℝ) (m D q : ℕ) (C a V η : ℝ)

def highCardinalRawNumerator
    (U : Fin n → Covariate d) (p g w : Fin n → ℝ)
    (c : HighFrameIndex d F → ℝ) (y : Fin n → Fin 3) : ℝ :=
  (∫ᵛ e, highPacketObservable ad bd C c
    (fun ζ z eps => ∏ i, highCardinalDensityReset ad bd lam U p ζ z eps i)
    (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) e
    ∂<•highPacketSignedMeasure (cardinalSeparatedMeasure d n T) ad bd m n D q C
      (cardinalSeparatedAmplitude lam)) -
    η^2 * (∏ i, p i) * ∑ i, (w i)^2 *
      highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i

theorem highCardinalRawNumerator_eq_alias_defect
    (haD : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam)
    {T : ℝ} (hT : 1 ≤ T) {m D q : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hnD : n ≤ D) (hnF : n ≤ F) {C a V η : ℝ} (hC : C ≠ 0)
    {U : Fin n → Covariate d} (hU : ∀ i l, |U i l| ≤ 2)
    {p g w : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd)
    {c : HighFrameIndex d F → ℝ} {y : Fin n → Fin 3} :
    highCardinalRawNumerator ad bd lam T m D q C a V η U p g w c y =
      η^2 * (∏ i, p i) * ∑ i, (w i)^2 * (integratedCardinalWeight lam T U i-1) *
        highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i +
      (∏ i, p i) * highResponseDefect q C a V η (integratedCardinalMatrix lam T U)
        g w (fun i => highFrameFeature (U i)) c y := by
  letI := cardinal_separated_measure_finite d n hT
  have hb (ζ : CardinalSeparatedMark d n) (e : HighDensityMarkIndex m n D) (i : Fin n) :
      |highCardinalDensityReset ad bd lam U p ζ (densityPacketAtom ad bd m n D e).1
        (densityPacketAtom ad bd m n D e).2 i| ≤ bd := by
    have he := densityPacketAtom_mem ad bd hab.le m n D e
    have h := localDensityReset_mem_interval ad bd haD hab n hn he.1 he.2 p
      (fun i l => cardinalSeparatedFactor lam ζ l (U i)) i (hp i)
      (fun l => cardinal_separated_factor_abs_le_one lam (hU i))
    change |localDensityReset ad bd _ _ p _ i| ≤ _
    grind
  unfold highCardinalRawNumerator
  rw [highPacketSignedMeasure_factor_integral ad bd C
    (cardinal_separated_amplitude_measurable lam) (cardinal_separated_cost_integrable lam hT)
    (fun z eps => Finset.measurable_fun_prod _ (fun i _ => by
      unfold highCardinalDensityReset localDensityReset
      exact (Finset.measurable_fun_sum _ (fun l _ =>
        (cardinal_separated_factor_measurable lam l).const_mul (eps l))).const_mul _ |>.const_add z)) (pow_nonneg (haD.trans hab).le n)
    (fun ζ e => finite_density_product_abs_bound (haD.trans hab).le (hb ζ e)) (finePairResponseAtomBound_le q C c _)]
  have high_cardinal_packet_action_exact (Φ : (HighFrameIndex d F → ℝ) → ℝ) :
      highSeparatedPacketAction (cardinalSeparatedMeasure d n T) ad bd m n D q C
        (cardinalSeparatedAmplitude lam) c
        (fun ζ z ε => ∏ i, highCardinalDensityReset ad bd lam U p ζ z ε i) Φ =
          (∏ i, p i) * responseMatrixAction q C (integratedCardinalMatrix lam T U) c Φ := by
    have h := highSeparatedPacketAction_count_selector haD hab
      m n D q hn (hn.trans hnD) (Finset.univ : Finset (Fin n)) (by simpa using hnD)
      (by simpa using hnm) (by simp) p
      (fun i l => cardinal_separated_factor_measurable lam l)
      (fun ζ i l => cardinal_separated_factor_abs_le_one lam (hU i)) C (cardinal_separated_amplitude_measurable lam)
      (cardinal_separated_cost_integrable lam hT) c Φ
    simp only [highCardinalDensityReset] at ⊢
    rw [h]
    have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    simp only [Finset.card_univ, Fintype.card_fin, ite_true, hpow,
      Finset.sum_singleton, cardinalSeparatedSubsetMatrix_univ lam hlam hT U hU]
  rw [high_cardinal_packet_action_exact,
    integrated_cardinal_response_heat hnF hC hT]
  simp only [mul_sub, sub_mul, mul_one, Finset.sum_sub_distrib]
  ring

end

section
variable (n q : ℕ) (bd C a ρ η : ℝ)

def cardinalRawAliasCoefficient : ℝ := η^2 * bd^n / a^2

def cardinalRawTaylorCoefficient : ℝ :=
  bd^n * highResponseRemainderConstant q C a ρ * (n : ℝ)^(2*q+2) * η^(2*q+2)

end

section
variable {d n F : ℕ} {ad bd lam : ℝ} (haD : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam)
  {T : ℝ} (hT : 1 ≤ T) {m D q : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hnD : n ≤ D) (hnF : n ≤ F)
  (hq : 1 ≤ q) {C a V η ρ : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
  (hηρ : η ≤ ρ/2) {U : Fin n → Covariate d} (hU : ∀ i l, |U i l| ≤ 2) {p g w : Fin n → ℝ}
  (hpD : ∀ i, p i ∈ Icc ad bd) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
  {c : HighFrameIndex d F → ℝ} (hc : ∑ γ, |c γ| ≤ C⁻¹)
  (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ u, 0 ≤ ternaryMass a f V u) (y : Fin n → Fin 3)
include haD hab hlam hT hn hnm hnD hnF hq hC ha hη hρ hηρ hU hpD hg hw hc hp

theorem highCardinalRawNumerator_abs_bound_of_chart :
    |highCardinalRawNumerator ad bd lam T m D q C a V η U p g w c y| ≤
      cardinalRawAliasCoefficient n bd a η * (∑ i, cardinalWeightDefect i lam T U) +
        cardinalRawTaylorCoefficient n q bd C a ρ η * spatialMatrixL1 (integratedCardinalMatrix (D := F) lam T U) := by
  have hCpos := lt_of_lt_of_le zero_lt_one hC
  have hpabs (i : Fin n) : |p i| ≤ bd := by
    grind
  have hMass (i : Fin n) (u : Fin 3) :=
    hp _ (show |coefficientRegression η g w (fun i => highFrameFeature (U i)) c i| ≤ ρ by
      have hprof := highFrameProfile_abs_le_one hC (hU i) hc
      have hterm : |η*w i*(∑ γ, highFrameFeature (U i) γ * c γ)| ≤ η := by
        rw [abs_mul]
        refine (mul_le_mul ?_ hprof (abs_nonneg _) hη).trans_eq (mul_one _)
        rw [abs_mul, abs_of_nonneg hη]
        exact (mul_le_mul_of_nonneg_left (hw i) hη).trans_eq (mul_one _)
      unfold coefficientRegression
      grind) u
  have hAlias :
      |η^2 * (∏ i, p i) * ∑ i, (w i)^2 * (integratedCardinalWeight lam T U i-1) *
        highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i| ≤
        (η^2 * bd^n / a^2) * ∑ i, cardinalWeightDefect i lam T U := by
    have hbd := (haD.trans hab).le
    have hterm (i : Fin n) :
        |(w i)^2 * (integratedCardinalWeight lam T U i-1) *
          highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i| ≤
        cardinalWeightDefect i lam T U * (1/a^2) := by
      have hd := cardinalWeightDefect_mem_unit i hlam T U
      have hw2 : (w i)^2 ≤ 1 := by simp [*]
      rw [abs_mul, abs_mul, abs_sq, abs_sub_comm]
      change (w i)^2 * |cardinalWeightDefect i lam T U| *
        |highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i| ≤ _
      rw [abs_of_nonneg hd.1]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hw2 hd.1)
        (high_response_variance_term_abs_bound ha hMass) (abs_nonneg _)
        (by grind)).trans_eq (by ring)
    rw [abs_mul, abs_mul, abs_sq]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left (finite_density_product_abs_bound hbd hpabs)
      (sq_nonneg η))
        ((Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum (fun i _ => hterm i))) (abs_nonneg _) (mul_nonneg (sq_nonneg η) (pow_nonneg hbd n))
    exact hh.trans_eq (by rw [← Finset.sum_mul]; ring)
  have hTaylor : |(∏ i, p i) * highResponseDefect q C a V η (integratedCardinalMatrix lam T U)
      g w (fun i => highFrameFeature (U i)) c y| ≤
      cardinalRawTaylorCoefficient n q bd C a ρ η * spatialMatrixL1 (integratedCardinalMatrix (D := F) lam T U) := by
    rw [abs_mul]
    have hh := mul_le_mul (finite_density_product_abs_bound (haD.trans hab).le hpabs)
      (high_response_defect_abs_bound q hq C a V η ρ hCpos ha hη hρ hηρ
        (integratedCardinalMatrix lam T U) g w c y hc hg hw
        (fun v hv i => highFrameProfile_abs_le_one hC (hU i) hv) hp)
      (abs_nonneg _) (pow_nonneg (haD.trans hab).le n)
    exact hh.trans_eq (by unfold cardinalRawTaylorCoefficient spatialMatrixL1; ring)
  rw [highCardinalRawNumerator_eq_alias_defect ad bd lam haD hab hlam hT hn hnm hnD hnF hCpos.ne' hU hpD]
  exact (abs_add_le _ _).trans (add_le_add hAlias hTaylor)

end

section
/-! Genuine spatial energy of the higher even-field action. All moment
bounds here concern the actual time-integrated hyperplane field law. -/

attribute [local instance] Classical.propDecidable

theorem finite_sum_abs_square_integrable {X I : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Finset I} {f : I → X → ℝ}
    (hm : ∀ i ∈ s, Measurable (f i))
    (hi : ∀ i ∈ s, Integrable (fun x => f i x ^ 2) μ) :
    Integrable (fun x => (∑ i ∈ s, |f i x|)^2) μ := by
  apply ((integrable_finsetSum s hi).const_mul _).mono' ((Finset.measurable_sum s (fun i hi => (hm i hi).abs)).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_sq]
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : I => (1 : ℝ)) (fun i => |f i x|))

def finePairEvenActionSpatialBudget (d n M q : ℕ) (ad bd C a ρ η T0 : ℝ) : ℝ :=
  (finePairDensityCoefficientBudget ad bd M n *
    (finePairResponseActionBudget d q C a ρ * (n : ℝ)^2 * η^2))^2 *
      fineFieldSubsetEnergyBase d ^ n * (n : ℝ)^8 * (T0 ^ (2-(d : ℝ)))^2
end

/-! Full spatial energy of the genuine matched cardinal packet numerator.
The two deterministic envelopes are integrated against the actual Q^n law. -/

def cardinalRawSpatialEnergyBudget (d n q : ℕ) (bd C a ρ η T : ℝ) : ℝ :=
  2 * cardinalRawAliasCoefficient n bd a η ^ 2 *
      ((n : ℝ)^2 * (2 : ℝ)^d * cardinalDefectSquareBudget d n T) +
    2 * cardinalRawTaylorCoefficient n q bd C a ρ η ^ 2 *
      ((n : ℝ)^2 * (2 : ℝ)^d *
        ((100*(d : ℝ))^2*16*spatialScaleIntegralConstant d)^(n-1))

/-! Genuine bounded-domain pair integration of the actual fine-alias
Laplace kernel, including the real Fin2 product coordinate law. -/

/-- A nonnegative whole-space kernel with a uniform true section bound has
an actual finite-domain product integral bound. -/
theorem finite_pair_kernel_integrable_and_integral_le {X : Type*}
    [MeasurableSpace X] {ν : Measure X} [SigmaFinite ν] (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ ≤ ν) {f : X × X → ℝ} (hm : Measurable f) (hn : ∀ z, 0 ≤ f z) {K : ℝ}
    (hi : ∀ x, Integrable (fun y => f (x,y)) ν)
    (hb : ∀ x, (∫ y, f (x,y) ∂ν) ≤ K) :
    Integrable f (μ.prod μ) ∧ (∫ z, f z ∂μ.prod μ) ≤ μ.real univ * K := by
  have hsection (x : X) := (hi x).mono_measure hμ
  have hsectionBound (x : X) :=
    (integral_mono_measure hμ (Filter.Eventually.of_forall fun y => hn (x,y)) (hi x)).trans (hb x)
  have hinner : Integrable (fun x => ∫ y, ‖f (x,y)‖ ∂μ) μ := by
    apply (integrable_const K).mono' hm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact hsectionBound x
  have hf :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hsection, hinner⟩
  refine ⟨hf, ?_⟩
  rw [integral_prod _ hf]
  simpa only [integral_const, smul_eq_mul] using
    integral_mono hf.integral_prod_left (integrable_const K) hsectionBound

section
variable {d : ℕ} (hd : 4 < d) {T0 N : ℝ} (hT0 : 0 < T0) (hN : T0 ≤ N)
include hd hT0 hN

/-- The same genuine fine-alias estimate in the paper's Fin2 tuple coordinates. -/
theorem fineAlias_fullSpatialPatchDesign_squared_integrable_and_integral_le :
    Integrable (fun U : Fin 2 → Covariate d =>
      (fineAliasLaplaceKernel T0 N (exactEuclideanDistance (U 0) (U 1)))^2)
      (fullSpatialPatchDesign d 2) ∧
    (∫ U : Fin 2 → Covariate d,
      (fineAliasLaplaceKernel T0 N (exactEuclideanDistance (U 0) (U 1)))^2
      ∂fullSpatialPatchDesign d 2) ≤
      6 * (2 : ℝ)^d * spatialInverseFourConstant d / T0^(d-4) := by
  have h :
      Integrable (fun xy : Covariate d × Covariate d =>
        (fineAliasLaplaceKernel T0 N (exactEuclideanDistance xy.1 xy.2))^2)
        ((volume.restrict (spatialPatchBox d)).prod (volume.restrict (spatialPatchBox d))) ∧
      (∫ xy : Covariate d × Covariate d,
        (fineAliasLaplaceKernel T0 N (exactEuclideanDistance xy.1 xy.2))^2
        ∂(volume.restrict (spatialPatchBox d)).prod (volume.restrict (spatialPatchBox d))) ≤
        6 * (2 : ℝ)^d * spatialInverseFourConstant d / T0^(d-4) := by
    have h := finite_pair_kernel_integrable_and_integral_le (volume.restrict (spatialPatchBox d))
      Measure.restrict_le_self
        (((fineAliasLaplaceKernel_measurable hN).comp
          (exactEuclideanDistance_continuous (d := d)).measurable).pow_const 2) (fun _ => sq_nonneg _)
      (fun x => (fineAlias_spatial_squared_integrable_and_integral_le hd hT0 hN x).1)
      (fun x => (fineAlias_spatial_squared_integrable_and_integral_le hd hT0 hN x).2)
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [measureReal_def, Measure.restrict_apply_univ]
    change volume.real (spatialPatchBox d) * _ = _
    rw [spatialPatchBox_real_volume]
    ring
  have hp := measurePreserving_finTwoArrow (volume.restrict (spatialPatchBox d))
  refine ⟨?_, ?_⟩
  · exact hp.integrable_comp_of_integrable h.1
  · exact (hp.integral_comp (MeasurableEquiv.finTwoArrow : (Fin 2 → Covariate d) ≃ᵐ (Covariate d × Covariate d)).measurableEmbedding _).trans_le h.2

end

section
/-! The actual card-two fine-field alias is the Laplace kernel Wfi.
Its selected-subset spatial energy includes the exact unused-volume factor. -/

attribute [local instance] Classical.propDecidable

section
variable {d n j : ℕ} [NeZero d] (hd : 4 < d) {lo hi : ℝ}

include hd

theorem finePairTimeSubsetMoment_pair_square_integrable_and_le
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hj : j = 2) :
    Integrable (fun U : Fin j → Covariate d => finePairTimeSubsetMoment lo hi U Finset.univ ^ 2)
      (fullSpatialPatchDesign d j) ∧
    (∫ U : Fin j → Covariate d, finePairTimeSubsetMoment lo hi U Finset.univ ^ 2
      ∂fullSpatialPatchDesign d j) ≤ 6 * (2 : ℝ)^d * spatialInverseFourConstant d / lo^(d-4) := by
  subst j
  have he : (fun U : Fin 2 → Covariate d => finePairTimeSubsetMoment lo hi U Finset.univ ^ 2) =ᵐ[fullSpatialPatchDesign d 2]
      (fun U => fineAliasLaplaceKernel lo hi (exactEuclideanDistance (U 0) (U 1)) ^ 2) := by
    filter_upwards [(show ∀ᵐ U ∂fullSpatialPatchDesign d 2, ∀ i, U i ∈ hyperplaneCube d by
        have hU : ∀ᵐ U ∂fullSpatialPatchDesign d 2, ∀ i, U i ∈ spatialPatchBox d := by
          apply ae_all_iff.mpr
          intro i
          exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 2 => volume.restrict (spatialPatchBox d))
            (i := i)).eventually (ae_restrict_mem measurableSet_Icc)
        filter_upwards [hU] with U hU i r
        exact abs_le.mpr ⟨(hU i).1 r, (hU i).2 r⟩)] with U hU
    have finePairTimeSubsetMoment_univ_pair :
        finePairTimeSubsetMoment lo hi U Finset.univ =
          fineAliasLaplaceKernel lo hi (exactEuclideanDistance (U 0) (U 1)) := by
      unfold finePairTimeSubsetMoment
      simp only [Fin.prod_univ_two]
      rw [finePairTimeFieldValue_weighted_covariance hlo.le (hU 0) (hU 1),
          exactEuclideanDistance_eq_euclideanNorm]
      unfold fineAliasLaplaceKernel
      rw [intervalIntegral.integral_of_le hhi, ← integral_Icc_eq_integral_Ioc]
      simp
    rw [finePairTimeSubsetMoment_univ_pair]
  have h := fineAlias_fullSpatialPatchDesign_squared_integrable_and_integral_le hd hlo hhi
  refine ⟨h.1.congr he.symm, ?_⟩
  exact (integral_congr_ae he).trans_le h.2

theorem finePairTimeSubsetMoment_two_subset_square_integrable_and_le
    (hlo : 0 < lo) (hhi : lo ≤ hi)
    {S : Finset (Fin n)} (hS : S.card = 2) :
    Integrable (fun U : Fin n → Covariate d => finePairTimeSubsetMoment lo hi U S ^ 2)
      (fullSpatialPatchDesign d n) ∧
    (∫ U : Fin n → Covariate d, finePairTimeSubsetMoment lo hi U S ^ 2
      ∂fullSpatialPatchDesign d n) ≤
      (2 : ℝ)^(d*(n-2)) * (6*(2 : ℝ)^d*spatialInverseFourConstant d / lo^(d-4)) := by
  have h := finePairTimeSubsetMoment_pair_square_integrable_and_le hd hlo hhi hS
  refine ⟨?_, ?_⟩
  · simp_rw [finePairTimeSubsetMoment_reindex (S := S)]
    exact spatial_subset_square_integrable_enumerated h.1
  · rw [finePairTimeSubsetMoment_square_integral_reindex]
    simp [*]

end

def finePairAliasActionSpatialBudget (d n M q : ℕ) (ad bd C a ρ η T0 : ℝ) : ℝ :=
  (finePairDensityCoefficientBudget ad bd M n *
    (finePairResponseActionBudget d q C a ρ * (n : ℝ)^2 * η^2))^2 *
      (n.choose 2 : ℝ)^2 * (2 : ℝ)^(d*(n-2)) *
        (6*(2 : ℝ)^d*spatialInverseFourConstant d / T0^(d-4))
end

/-! Actual spatial energy of the complete three-row count-two numerator,
including the single heat correction and the true radial defect. -/

def finePairCountTwoSpatialBudget (d : ℕ) (bd a ρ η N : ℝ) : ℝ :=
  (η^2*bd^2*((2*ρ+a)/a^2)^2)^2 * (6*(2 : ℝ)^d*spatialExponentialConstant d/N^d)

section
/-! Universal deterministic spatial envelopes for the actual signed
response numerators. These depend only on the local chart and fixed caps. -/

attribute [local instance] Classical.propDecidable

section
variable {d n F : ℕ} {ad : ℝ} (hd : 5 ≤ d) (hn : 2 ≤ n) (q : ℕ) (bd C a ρ η T : ℝ)
  (U : Fin n → Covariate d)

def cardinalGeometryEnvelope : ℝ :=
  (3 : ℝ)^n * (2*cardinalRawAliasCoefficient n bd a η^2 *
    (∑ i, cardinalWeightDefect i (spatialInterpolationLambda d) T U)^2 +
    2*cardinalRawTaylorCoefficient n q bd C a ρ η^2 *
      spatialMatrixL1 (integratedCardinalMatrix (D := F) (spatialInterpolationLambda d) T U)^2)

include hd hn in
theorem cardinalGeometryEnvelope_integrable_and_le
    {T : ℝ} (hT : 1 ≤ T) :
    Integrable (cardinalGeometryEnvelope (d := d) (n := n) (F := F) q bd C a ρ η T)
      (fullSpatialPatchDesign d n) ∧
    (∫ U, cardinalGeometryEnvelope (F := F) q bd C a ρ η T U ∂fullSpatialPatchDesign d n) ≤
      (3 : ℝ)^n * cardinalRawSpatialEnergyBudget d n q bd C a ρ η T := by
  have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
  have hZ : Integrable (fun U => (∑ i : Fin n, cardinalWeightDefect i (spatialInterpolationLambda d) T U)^2)
      (fullSpatialPatchDesign d n) := by
    simpa only [abs_of_nonneg (cardinalWeightDefect_mem_unit _ hlam T _).1] using finite_sum_abs_square_integrable
        (fun i _ => cardinalWeightDefect_measurable i _ hT)
        (fun i _ => cardinalWeightDefect_square_integrable hlam hT)
  have hE :
      Integrable (fun U => spatialMatrixL1 (integratedCardinalMatrix (D := F)
        (spatialInterpolationLambda d) T U) ^ 2) (fullSpatialPatchDesign d n) := by
    have he (U : Fin n → Covariate d) : globalCardinalBandMatrix (D := F)
        (spatialInterpolationLambda d) 1 T U =
        integratedCardinalMatrix (spatialInterpolationLambda d) T U := by
      unfold globalCardinalBandMatrix
      rw [integrated_cardinal_matrix_one_eq_zero hn]
      simp
    have hi := globalCardinalBandMatrix_square_integrable (D := F) hd hn (le_refl 1) hT hT
    grind
  refine ⟨((hZ.const_mul _).add (hE.const_mul _)).const_mul _, ?_⟩
  unfold cardinalGeometryEnvelope
  rw [integral_const_mul, integral_add (hZ.const_mul _) (hE.const_mul _), integral_const_mul, integral_const_mul]
  have h := add_le_add (mul_le_mul_of_nonneg_left (by
      have h := finite_sum_square_integral_le (s := Finset.univ)
        (f := fun i => cardinalWeightDefect i (spatialInterpolationLambda d) T)
        (fun i _ => cardinalWeightDefect_measurable i _ hT)
        (fun i _ => cardinalWeightDefect_square_integrable
          (by unfold spatialInterpolationLambda; positivity) hT)
        (fun i _ => cardinalWeightDefect_full_square_integral_le (by omega) hn hT)
      simpa only [Finset.card_univ, Fintype.card_fin, ← mul_assoc] using h)
    (by positivity : 0 ≤ 2*cardinalRawAliasCoefficient n bd a η^2))
    (mul_le_mul_of_nonneg_left (by
        have he (U : Fin n → Covariate d) : globalCardinalBandMatrix (D := F)
            (spatialInterpolationLambda d) 1 T U =
            integratedCardinalMatrix (spatialInterpolationLambda d) T U := by
          unfold globalCardinalBandMatrix
          rw [integrated_cardinal_matrix_one_eq_zero hn]
          simp
        have hb := globalCardinalBandMatrix_square_integral_le (D := F) hd hn (le_refl 1) hT hT
        simp_rw [he] at hb
        simpa only [cardinalBandSquareBudget, Real.one_rpow, Real.log_one, add_zero, one_pow, mul_one] using hb)
      (by positivity : 0 ≤ 2*cardinalRawTaylorCoefficient n q bd C a ρ η^2))
  bound

theorem highCardinalRawNumerator_sum_square_le_geometry
    (haD : 0 < ad) (hab : ad < bd) {T : ℝ} (hT : 1 ≤ T)
    {m D q : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hnD : n ≤ D) (hnF : n ≤ F) (hq : 1 ≤ q)
    {C a V η ρ : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hηρ : η ≤ ρ/2) {U : Fin n → Covariate d} (hU : ∀ i l, |U i l| ≤ 2)
    {p g w : Fin n → ℝ} (hpD : ∀ i, p i ∈ Icc ad bd)
    (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    {c : HighFrameIndex d F → ℝ} (hc : ∑ γ, |c γ| ≤ C⁻¹)
    (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ u, 0 ≤ ternaryMass a f V u) :
    (∑ y : Fin n → Fin 3, highCardinalRawNumerator ad bd (spatialInterpolationLambda d) T m D q
      C a V η U p g w c y^2) ≤ cardinalGeometryEnvelope (F := F) q bd C a ρ η T U := by
  have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
    show highCardinalRawNumerator ad bd (spatialInterpolationLambda d) T m D q C a V η U p g w c y ^ 2 ≤
      2 * cardinalRawAliasCoefficient n bd a η ^ 2 * (∑ i, cardinalWeightDefect i (spatialInterpolationLambda d) T
        U)^2 +
      2 * cardinalRawTaylorCoefficient n q bd C a ρ η ^ 2 *
        spatialMatrixL1 (integratedCardinalMatrix (D := F) (spatialInterpolationLambda d) T U)^2 by
      let lam := spatialInterpolationLambda d
      have hbd := (haD.trans hab).le
      have hh := (sq_le_sq₀ (abs_nonneg _) (add_nonneg (mul_nonneg (by
          unfold cardinalRawAliasCoefficient
          positivity)
        (Finset.sum_nonneg (fun i _ => (cardinalWeightDefect_mem_unit i hlam T U).1))) (mul_nonneg (by
          unfold cardinalRawTaylorCoefficient highResponseRemainderConstant
          have hDer :=
            zero_le_one.trans (highResponseDerivativeBudget_guards a ρ).1
          positivity) (by
          unfold spatialMatrixL1
          exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)))))).mpr
        (highCardinalRawNumerator_abs_bound_of_chart haD hab hlam hT
          hn hnm hnD hnF hq hC ha hη hρ hηρ hU hpD hg hw hc hp y)
      rw [sq_abs] at hh
      nlinarith only [hh, sq_nonneg (cardinalRawAliasCoefficient n bd a η * (∑ i, cardinalWeightDefect i lam T U) -
        cardinalRawTaylorCoefficient n q bd C a ρ η * spatialMatrixL1 (integratedCardinalMatrix (D := F) lam T U))])
  exact h.trans_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; rfl)

end

section
variable {d n : ℕ} (ad bd T0 N : ℝ) (M q : ℕ) (C a ρ η : ℝ) (U : Fin n → Covariate d)

def fineFieldGeometryEnvelope : ℝ :=
  (3 : ℝ)^n * (finePairDensityCoefficientBudget ad bd M n *
    (finePairResponseActionBudget d q C a ρ*(n : ℝ)^2*η^2))^2 *
      (∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset).filter (fun S => 4 ≤ S.card ∧ Even S.card),
        |finePairTimeSubsetMoment T0 N U S|)^2

def finePairAliasGeometryEnvelope : ℝ :=
  (3 : ℝ)^n * (finePairDensityCoefficientBudget ad bd M n *
    (finePairResponseActionBudget d q C a ρ*(n : ℝ)^2*η^2))^2 *
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, |finePairTimeSubsetMoment T0 N U S|)^2

theorem fineFieldGeometryEnvelope_integrable_and_le [NeZero d] (hd : 3 ≤ d)
    (ad bd T0 N : ℝ) (hT0 : 0 < T0) (M q : ℕ) (C a ρ η : ℝ) :
    Integrable (fineFieldGeometryEnvelope (d := d) (n := n) ad bd T0 N M q C a ρ η) (fullSpatialPatchDesign d n) ∧
    (∫ U, fineFieldGeometryEnvelope ad bd T0 N M q C a ρ η U ∂fullSpatialPatchDesign d n) ≤
      (3 : ℝ)^n*finePairEvenActionSpatialBudget d n M q ad bd C a ρ η T0 := by
  let s := ((Finset.univ : Finset (Fin n)).powerset).filter (fun S => 4 ≤ S.card ∧ Even S.card)
  have hs (S) (hS : S ∈ s) := (Finset.mem_filter.mp hS).2.1
  refine ⟨(finite_sum_abs_square_integrable
      (fun S _ => finePairTimeSubsetMoment_measurable T0 N S)
      (fun S hS => finePairTimeSubsetMoment_square_integrable hd hT0 (hs S hS))).const_mul _, ?_⟩
  unfold fineFieldGeometryEnvelope
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (finePairTimeSubsetMoment_sum_abs_square_integral_le hd (hi := N) hT0 hs)
    (by positivity : 0 ≤ (3 : ℝ)^n*(finePairDensityCoefficientBudget ad bd M n *
      (finePairResponseActionBudget d q C a ρ*(n : ℝ)^2*η^2))^2)).trans_eq (by unfold finePairEvenActionSpatialBudget; ring)

theorem finePairAliasGeometryEnvelope_integrable_and_le [NeZero d] (hd : 4 < d)
    (ad bd : ℝ) {T0 N : ℝ} (hT0 : 0 < T0) (hN : T0 ≤ N) (M q : ℕ) (C a ρ η : ℝ) :
    Integrable (finePairAliasGeometryEnvelope (d := d) (n := n) ad bd T0 N M q C a ρ η) (fullSpatialPatchDesign d n) ∧
    (∫ U, finePairAliasGeometryEnvelope ad bd T0 N M q C a ρ η U ∂fullSpatialPatchDesign d n) ≤
      (3 : ℝ)^n*finePairAliasActionSpatialBudget d n M q ad bd C a ρ η T0 := by
  let s := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hs (S) (hS : S ∈ s) := (Finset.mem_powersetCard.mp hS).2
  refine ⟨(finite_sum_abs_square_integrable
      (fun S _ => finePairTimeSubsetMoment_measurable T0 N S)
      (fun S hS => (finePairTimeSubsetMoment_two_subset_square_integrable_and_le hd hT0 hN
        (hs S hS)).1)).const_mul _, ?_⟩
  unfold finePairAliasGeometryEnvelope
  rw [integral_const_mul]
  have h := finite_sum_square_integral_le
    (fun S _ => (finePairTimeSubsetMoment_measurable T0 N S).abs)
    (fun S hS => by simpa only [sq_abs] using (finePairTimeSubsetMoment_two_subset_square_integrable_and_le hd hT0 hN (hs S hS)).1)
    (fun S hS => by simpa only [sq_abs] using (finePairTimeSubsetMoment_two_subset_square_integrable_and_le hd hT0 hN (hs S hS)).2)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (3 : ℝ)^n*(finePairDensityCoefficientBudget ad bd M n *
    (finePairResponseActionBudget d q C a ρ*(n : ℝ)^2*η^2))^2)).trans_eq (by
      dsimp [s]
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      unfold finePairAliasActionSpatialBudget
      ring)

end

section
variable {d n F : ℕ} (ad bd T0 N : ℝ) (haD : 0 < ad) (hab : ad < bd) (M q : ℕ)
  (hn : 1 ≤ n) {C a V η ρ : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
  (hηρ : η ≤ ρ/2) {U : Fin n → Covariate d} (hU : ∀ i l, |U i l| ≤ 2) {p g w : Fin n → ℝ}
  (hpD : ∀ i, p i ∈ Icc ad bd) {c : HighFrameIndex d F → ℝ} (hc : ∑ γ, |c γ| ≤ C⁻¹)
  (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
  (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y)
include haD hab hn hC ha hη hρ hηρ hU hpD hc hg hw hp

theorem finePairEvenFieldAction_sum_square_le_geometry :
    (∑ y : Fin n → Fin 3, finePairEvenFieldAction ad bd T0 N M q C U p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y)^2) ≤
        fineFieldGeometryEnvelope ad bd T0 N M q C a ρ η U := by
  let K := finePairDensityCoefficientBudget ad bd M n *
    (finePairResponseActionBudget d q C a ρ*(n : ℝ)^2*η^2)
  let s := ((Finset.univ : Finset (Fin n)).powerset).filter (fun S => 4 ≤ S.card ∧ Even S.card)
  let Z := ∑ S ∈ s, |finePairTimeSubsetMoment T0 N U S|
  have hy (y : Fin n → Fin 3) : finePairEvenFieldAction ad bd T0 N M q C U p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y)^2 ≤ K^2*Z^2 := by
    have h :
        |finePairEvenFieldAction ad bd T0 N M q C U p c
          (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y)| ≤
          finePairDensityCoefficientBudget ad bd M n *
            (finePairResponseActionBudget d q C a ρ * (n : ℝ)^2 * η^2) *
              ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
                if 4 ≤ W.card ∧ Even W.card then |finePairTimeSubsetMoment T0 N U W| else 0 := by
      unfold finePairEvenFieldAction
      exact fine_pair_filtered_sum_abs_bound
        (finePairDensityCoefficientBudget_nonneg ad bd (haD.trans hab).le M n)
        (fun W _ => finePairCountCoefficient_product_bound haD hab hpD)
        (finePairDistance_response_bound_of_chart q hn hC ha hη hρ hηρ hU y hc hg hw hp)
    have he : (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        if 4 ≤ S.card ∧ Even S.card then |finePairTimeSubsetMoment T0 N U S| else 0) = Z := by
      dsimp [Z, s]
      rw [Finset.sum_filter]
    rw [he] at h
    change |_| ≤ K*Z at h
    simpa only [sq_abs, mul_pow] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h)).mpr h
  exact (Finset.sum_le_sum (s := Finset.univ) (fun y _ => hy y)).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    unfold fineFieldGeometryEnvelope
    ring)

end

variable {d : ℕ} (hd : 0 < d) (bd a ρ η N : ℝ) (U : Fin 2 → Covariate d)

def finePairCountTwoGeometryEnvelope : ℝ :=
  9*(η^2*bd^2*((2*ρ+a)/a^2)^2)^2*finePairDistanceFactor N (U 0) (U 1)^2

include hd in
theorem finePairCountTwoGeometryEnvelope_integrable_and_le
    {N : ℝ} (hN : 0 < N) :
    Integrable (finePairCountTwoGeometryEnvelope (d := d) bd a ρ η N) (fullSpatialPatchDesign d 2) ∧
    (∫ U, finePairCountTwoGeometryEnvelope bd a ρ η N U ∂fullSpatialPatchDesign d 2) ≤
      9*finePairCountTwoSpatialBudget d bd a ρ η N := by
  have hp := measurePreserving_finTwoArrow (volume.restrict (spatialPatchBox d))
  refine ⟨(hp.integrable_comp_of_integrable (finePairDistanceFactor_square_integrable hN)).const_mul _, ?_⟩
  unfold finePairCountTwoGeometryEnvelope
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left
    ((hp.integral_comp (MeasurableEquiv.finTwoArrow : (Fin 2 → Covariate d) ≃ᵐ (Covariate d × Covariate
      d)).measurableEmbedding _).trans_le
      (finePairDistanceFactor_square_integral_le hd hN)) (by positivity : 0 ≤ 9*(η^2*bd^2*((2*ρ+a)/a^2)^2)^2)).trans_eq
    (by unfold finePairCountTwoSpatialBudget; ring)
theorem finePairCountTwoRawNumerator_sum_square_le_geometry {F : ℕ} [NeZero d] (hF : 3 ≤ F)
    {ad bd T0 N : ℝ} (haD : 0 < ad) (hab : ad < bd) (hT0 : 0 ≤ T0) (hN : T0 ≤ N)
    (D M q : ℕ) (hD : 2 ≤ D) (hM : 2 ≤ M) (hq : 2 ≤ q)
    (C a V η ρ : ℝ) (hC : C ≠ 0) (ha : 0 < a) (hρ : 0 ≤ ρ)
    (U : Fin 2 → Covariate d) (hU : ∀ i, U i ∈ hyperplaneCube d)
    {p g w : Fin 2 → ℝ} (hp : ∀ i, p i ∈ Icc ad bd) (hw : ∀ i, |w i| ≤ 1)
    {c : HighFrameIndex d F → ℝ}
    (hf : ∀ i, |coefficientRegression η g w (fun i => highFrameFeature (U i)) c i| ≤ ρ) :
    (∑ y : Fin 2 → Fin 3, (finePairCountTwoRawNumerator ad bd T0 N D M q C a V η U p g w c y)^2) ≤
      finePairCountTwoGeometryEnvelope bd a ρ η N U :=
    finePairCountTwoRawNumerator_sum_square_le hF ad bd T0 N haD hab hT0 hN D M q hD hM hq
      C a V η ρ hC ha hρ U hU p g w hp hw c hf
end

/-! Fixed geometric count envelopes for the actual pair component budgets.
Constants are chosen before the exterior degree and the selected count. -/

section
variable (d n M q : ℕ) (aD bD ad bd C a ρ c0 η T0 : ℝ) (haD : 0 < ad) (hab : ad < bd)

def finePairSpatialEnergyPrefactor : ℝ :=
  |finePairDensityPrefactor ad bd|^2 * finePairResponseActionBudget d q C a ρ ^ 2 *
    Real.exp (4*exteriorTau ((ad+bd)/(bd-ad)))

theorem finePairSpatialEnergyPrefactor_nonneg :
    0 ≤ finePairSpatialEnergyPrefactor d q ad bd C a ρ := by
  unfold finePairSpatialEnergyPrefactor
  positivity

include haD hab in
theorem finePairResponseCoefficient_square_le :
    (finePairDensityCoefficientBudget ad bd M n *
      (finePairResponseActionBudget d q C a ρ * (n : ℝ)^2 * η^2))^2 ≤
      finePairSpatialEnergyPrefactor d q ad bd C a ρ * (bd^2)^n * (n : ℝ)^4 * η^4 *
        Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) := by
  let tau := exteriorTau ((ad+bd)/(bd-ad))
  have hc : Real.cosh ((M+2 : ℕ)*tau) ≤ Real.exp ((M+2 : ℕ)*tau) := by
    dsimp [tau]
    rw [← exterior_rule_variation haD hab (by omega)]
    exact exterior_rule_variation_le_exp haD hab (by omega)
  have h := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (Real.cosh_pos _).le (Real.exp_pos _).le).mpr hc)
    (sq_nonneg (|finePairDensityPrefactor ad bd| *bd^n*
      (finePairResponseActionBudget d q C a ρ*(n : ℝ)^2*η^2)))
  refine Eq.trans_le ?_ <| LE.le.trans_eq h ?_
  · unfold finePairDensityCoefficientBudget
    ring
  · rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [Nat.cast_add, Nat.cast_ofNat]
    have he : 2*(((M : ℝ)+2)*tau) = 4*tau + 2*tau*M := by ring
    rw [he, Real.exp_add]
    unfold finePairSpatialEnergyPrefactor
    ring

def finePairFieldGeometricBase : ℝ :=
  1 + bd^2 * fineFieldSubsetEnergyBase d

theorem finePairFieldGeometricBase_nonneg :
    0 ≤ finePairFieldGeometricBase d bd := by
  unfold finePairFieldGeometricBase fineFieldSubsetEnergyBase
  positivity

theorem spatialInverseFourConstant_nonneg : 0 ≤ spatialInverseFourConstant d := by
  unfold spatialInverseFourConstant
  positivity

def finePairAliasGeometricBase : ℝ := 1 + bd^2*(2 : ℝ)^d

theorem finePairAliasGeometricBase_nonneg :
    0 ≤ finePairAliasGeometricBase d bd := by unfold finePairAliasGeometricBase; positivity

/-! The constants in the genuine pair energy bounds are uniform over all
legal interior density intervals and therefore precede M and its shrinking. -/

def finePairUniformSpatialPrefactor : ℝ :=
  ((bD-aD)/aD)^4 * finePairResponseActionBudget d q C a ρ ^ 2 * Real.exp (4*c0)

theorem finePairUniformSpatialPrefactor_nonneg :
    0 ≤ finePairUniformSpatialPrefactor d q aD bD C a ρ c0 := by
  unfold finePairUniformSpatialPrefactor
  positivity

end

section
variable {aD bD ad bd c0 : ℝ} (haD : 0 < aD) (ha : aD ≤ ad) (hb : bd ≤ bD) (hab : ad < bd)
  (htau : exteriorTau ((ad+bd)/(bd-ad)) ≤ c0) (d R n M q J : ℕ) (C a ρ η T0 : ℝ)
include haD ha hb hab htau in
theorem finePairSpatialEnergyPrefactor_uniform_le :
    finePairSpatialEnergyPrefactor d q ad bd C a ρ ≤
      finePairUniformSpatialPrefactor d q aD bD C a ρ c0 := by
  have had := haD.trans_le ha
  have hratio : (bd-ad)/ad ≤ (bD-aD)/aD := by
    apply (div_le_div_iff₀ had haD).mpr
    have hbD : 0 < bD := (had.trans hab).trans_le hb
    nlinarith only [ha, hb, haD, had, hbD, mul_nonneg (sub_nonneg.mpr ha) hbD.le,
      mul_nonneg (sub_nonneg.mpr hb) haD.le]
  have hp := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hab.le) had.le) hratio 4
  have h := mul_le_mul (mul_le_mul_of_nonneg_right hp
    (sq_nonneg (finePairResponseActionBudget d q C a ρ)))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htau (by norm_num : (0 : ℝ) ≤ 4))) (Real.exp_pos _).le
      (by positivity : 0 ≤ ((bD-aD)/aD)^4*finePairResponseActionBudget d q C a ρ^2)
  unfold finePairSpatialEnergyPrefactor finePairUniformSpatialPrefactor
  have finePairDensityPrefactor_eq : finePairDensityPrefactor ad bd = ((bd-ad)/ad)^2 := by
    unfold finePairDensityPrefactor densityMargin
    field_simp [had.ne', (had.trans hab).ne', (sub_pos.mpr hab).ne']
    ring
  rw [finePairDensityPrefactor_eq, abs_of_nonneg (sq_nonneg _)]
  linarith

theorem finePairAliasGeometricBase_mono {bD : ℝ} (hbd : 0 ≤ bd) (hb : bd ≤ bD) {d : ℕ} :
    finePairAliasGeometricBase d bd ≤ finePairAliasGeometricBase d bD := by
  unfold finePairAliasGeometricBase
  gcongr

include haD ha hb hab htau

theorem finePairEvenActionSpatialBudget_uniform_geometric_le :
    finePairEvenActionSpatialBudget d n M q ad bd C a ρ η T0 ≤
      finePairUniformSpatialPrefactor d q aD bD C a ρ c0 * finePairFieldGeometricBase d bD ^ n *
        (n : ℝ)^12 * η^4 * Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) * (T0^(2-(d : ℝ)))^2 := by
  have had := haD.trans_le ha
  have h :
      finePairEvenActionSpatialBudget d n M q ad bd C a ρ η T0 ≤
        finePairSpatialEnergyPrefactor d q ad bd C a ρ * finePairFieldGeometricBase d bd ^ n *
          (n : ℝ)^12 * η^4 * Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) *
            (T0^(2-(d : ℝ)))^2 := by
    have hpow : (bd^2*fineFieldSubsetEnergyBase d)^n ≤ finePairFieldGeometricBase d bd ^ n :=
      pow_le_pow_left₀ (by unfold fineFieldSubsetEnergyBase; positivity)
        (by unfold finePairFieldGeometricBase; linarith only []) n
    unfold finePairEvenActionSpatialBudget
    have hh := (mul_le_mul_of_nonneg_right (finePairResponseCoefficient_square_le d n M q ad bd C a ρ η had hab)
        (by unfold fineFieldSubsetEnergyBase; positivity : 0 ≤ fineFieldSubsetEnergyBase d ^ n *
          (n : ℝ)^8*(T0^(2-(d : ℝ)))^2)).trans (by
      convert mul_le_mul_of_nonneg_right hpow
          (by positivity [finePairSpatialEnergyPrefactor_nonneg d q ad bd C a ρ] :
            0 ≤ finePairSpatialEnergyPrefactor d q ad bd C a ρ * (n : ℝ)^12 * η^4 *
              Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M)*(T0^(2-(d : ℝ)))^2) using 1 <;> simp only [mul_pow] <;> ring)
    linarith
  have hmul := mul_le_mul (finePairSpatialEnergyPrefactor_uniform_le haD ha hb hab htau d q C a ρ)
    (pow_le_pow_left₀ (finePairFieldGeometricBase_nonneg d bd)
      (show finePairFieldGeometricBase d bd ≤ finePairFieldGeometricBase d bD by
        have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (had.trans hab).le hb 2)
          (by unfold fineFieldSubsetEnergyBase; positivity : 0 ≤ fineFieldSubsetEnergyBase d)
        unfold finePairFieldGeometricBase
        gcongr) n) (pow_nonneg (finePairFieldGeometricBase_nonneg d bd) n)
    (finePairUniformSpatialPrefactor_nonneg d q aD bD C a ρ c0)
  have hh := mul_le_mul_of_nonneg_right hmul
    (by positivity : 0 ≤ (n : ℝ)^12*η^4*Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M)*(T0^(2-(d : ℝ)))^2)
  linarith

theorem finePairAliasActionSpatialBudget_uniform_geometric_le
    (hT0 : 0 < T0) :
    finePairAliasActionSpatialBudget d n M q ad bd C a ρ η T0 ≤
      (finePairUniformSpatialPrefactor d q aD bD C a ρ c0 * 6*(2 : ℝ)^d*spatialInverseFourConstant d) *
        finePairAliasGeometricBase d bD ^ n * (n : ℝ)^8 * η^4 *
          Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) / T0^(d-4) := by
  have had := haD.trans_le ha
  have h :
      finePairAliasActionSpatialBudget d n M q ad bd C a ρ η T0 ≤
        (finePairSpatialEnergyPrefactor d q ad bd C a ρ * 6*(2 : ℝ)^d*spatialInverseFourConstant d) *
          finePairAliasGeometricBase d bd ^ n * (n : ℝ)^8 * η^4 *
            Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) / T0^(d-4) := by
    have hPref := finePairSpatialEnergyPrefactor_nonneg d q ad bd C a ρ
    have hc : (n.choose 2 : ℝ)^2 ≤ (n : ℝ)^4 := by
      have h : (n.choose 2 : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
      nlinarith
    have hv : (2 : ℝ)^(d*(n-2)) ≤ (2 : ℝ)^(d*n) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d (Nat.sub_le _ _))
    have hk : 0 ≤ 6*(2 : ℝ)^d*spatialInverseFourConstant d / T0^(d-4) := by
      have hi := spatialInverseFourConstant_nonneg d
      positivity

    have h := mul_le_mul (mul_le_mul
      (finePairResponseCoefficient_square_le d n M q ad bd C a ρ η had hab) hc (sq_nonneg _) (by positivity)) hv (by positivity)
      (by positivity)
    have hpow : (bd^2*(2 : ℝ)^d)^n ≤ finePairAliasGeometricBase d bd ^ n :=
      pow_le_pow_left₀ (by positivity) (by unfold finePairAliasGeometricBase; linarith) n
    apply (mul_le_mul_of_nonneg_right h hk).trans
    convert mul_le_mul_of_nonneg_right hpow
        (by positivity :
          0 ≤ finePairSpatialEnergyPrefactor d q ad bd C a ρ*(n : ℝ)^8*η^4*
            Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M)*
              (6*(2 : ℝ)^d*spatialInverseFourConstant d/T0^(d-4))) using 1 <;> (try simp only [mul_pow, ← pow_mul]) <;> ring
  have hmul := mul_le_mul (finePairSpatialEnergyPrefactor_uniform_le haD ha hb hab htau d q C a ρ)
    (pow_le_pow_left₀ (finePairAliasGeometricBase_nonneg d bd)
      (finePairAliasGeometricBase_mono (had.trans hab).le hb) n) (pow_nonneg (finePairAliasGeometricBase_nonneg d bd) n)
    (finePairUniformSpatialPrefactor_nonneg d q aD bD C a ρ c0)
  have hi := spatialInverseFourConstant_nonneg d
  have hh := mul_le_mul_of_nonneg_right hmul
    (by positivity : 0 ≤ 6*(2 : ℝ)^d*spatialInverseFourConstant d*(n : ℝ)^8*η^4*
      Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M)/T0^(d-4))
  grind

/-! Genuine finite factorial sums of the computed pair spatial budgets.
Every constant is fixed before the degree, count cutoff and density shrinking. -/

def finePairFieldFactorialConstant (aD bD C a ρ c0 Csharp : ℝ) : ℝ :=
  finePairUniformSpatialPrefactor d q aD bD C a ρ c0 *
    fieldTailConstant Csharp (finePairFieldGeometricBase d bD * 2^12)

/-! Fixed-constant scale reduction for actual active fine interpolation bands.
Only the alias factorial tail receives exp(L*M); the local activity exponent
is unaffected. -/

def cardinalBandDimensionConstant : ℝ :=
  (100 * (d : ℝ))^2 * 16 * spatialScaleIntegralConstant d

omit haD ha hb hab htau

theorem cardinalBandDimensionConstant_nonneg :
    0 ≤ cardinalBandDimensionConstant d := by
  unfold cardinalBandDimensionConstant spatialScaleIntegralConstant
  positivity

def lowerAliasSpatialA : ℝ :=
  (R : ℝ)^2 * (2 : ℝ)^d * (1+cardinalBandDimensionConstant d)^R

def lowerAliasSpatialL (c0 K : ℝ) : ℝ :=
  c0*K*((d : ℝ)-4) + R

end

def lowerAliasSpatialFixedL (d : ℕ) (θ c0 : ℝ) : ℝ :=
  lowerAliasSpatialL d (lowerAliasFineTargetBound d θ c0) c0 (((d : ℝ)+8)/4+1)

section
variable {d M : ℕ} (hd : 4 ≤ d) {aD bD ad bd N ell tau : ℝ} {θ : ℝ} {c0 D K : ℝ}
  (hN : 0 < N) (hell : ell=N*Real.exp (-c0*D)) (hc0 : 0 ≤ c0)
include hd hc0

theorem lowerAliasSpatialFixedL_nonneg : 0 ≤ lowerAliasSpatialFixedL d θ c0 :=
  show 0 ≤ lowerAliasSpatialL d (lowerAliasFineTargetBound (↑d) θ c0) c0 ((((↑d) + 8) / 4) + 1) by
    unfold lowerAliasSpatialL
    have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
    positivity

/-! The actual fine-pair alias cutoff loses a fixed exp(L M), which is
absorbed into the factorial-tail constant before the saddle shift is chosen. -/

omit hc0
include hN hell

def finePairSaddleAliasExponent (d : ℕ) (c0 K : ℝ) : ℝ :=
  2*c0+c0*K*((d : ℝ)-4)

include hc0

theorem fine_pair_alias_cutoff_scale_le
    (hK : 0 ≤ K) (htau : tau ≤ c0) (hD : D ≤ K*M) :
    Real.exp (2*tau*M)/ell^(d-4) ≤
      N^(4-(d : ℝ))*Real.exp (finePairSaddleAliasExponent d c0 K*M) := by
  have fine_pair_alias_cutoff_inverse :
      1/ell^(d-4) = N^(4-(d : ℝ))*Real.exp (c0*D*((d : ℝ)-4)) := by
    have hnat : ((d-4 : ℕ) : ℝ) = (d : ℝ)-4 := by
      exact_mod_cast (Nat.cast_sub hd : ((d-4 : ℕ) : ℤ) = (d : ℤ)-4)
    rw [hell, mul_pow, ← Real.exp_nat_mul, show (4 : ℝ)-d = -((d : ℝ)-4) by ring, Real.rpow_neg hN.le,
  ← hnat, Real.rpow_natCast, one_div, mul_inv_rev, ← Real.exp_neg,
      mul_comm]
    grind
  rw [div_eq_mul_inv, ← one_div, fine_pair_alias_cutoff_inverse,
      ← mul_assoc, mul_comm (Real.exp _) (N^_), mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hN.le _)
  apply Real.exp_le_exp.mpr
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hT := mul_le_mul_of_nonneg_right htau (by positivity : 0 ≤ (2 : ℝ)*M)
  have hDK := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ c0*((d : ℝ)-4))
  unfold finePairSaddleAliasExponent
  linarith

def finePairSaddleAliasFactorialConstant (d q : ℕ) (aD bD C a rho c0 K Cs : ℝ) : ℝ :=
  aliasTailConstant
    (finePairUniformSpatialPrefactor d q aD bD C a rho c0 * 6*(2 : ℝ)^d*spatialInverseFourConstant d)
    Cs (finePairAliasGeometricBase d bD*2^8) (finePairSaddleAliasExponent d c0 K)

omit hN hell hc0

end

/-! Geometric count envelopes for the actual matched cardinal component
budgets, with fixed density upper bound before the density shrinking. -/

section
variable (B κ : ℝ) (d n q : ℕ) (bd C a ρ η T : ℝ)

def cardinalAliasSpatialComponent : ℝ :=
  2*cardinalRawAliasCoefficient n bd a η^2 * (n : ℝ)^2*(2 : ℝ)^d*cardinalDefectSquareBudget d n T

def cardinalTaylorSpatialComponent : ℝ :=
  2*cardinalRawTaylorCoefficient n q bd C a ρ η^2 * (n : ℝ)^2*(2 : ℝ)^d*
    ((100*(d : ℝ))^2*16*spatialScaleIntegralConstant d)^(n-1)

theorem cardinalRawSpatialEnergyBudget_split :
    cardinalRawSpatialEnergyBudget d n q bd C a ρ η T =
      cardinalAliasSpatialComponent d n bd a η T + cardinalTaylorSpatialComponent d n q bd C a ρ η := by
  unfold cardinalRawSpatialEnergyBudget cardinalAliasSpatialComponent cardinalTaylorSpatialComponent
  ring

def cardinalSpatialGeometricBase : ℝ := 1+B^2*max 1 κ

theorem cardinalSpatialGeometricBase_nonneg : 0 ≤ cardinalSpatialGeometricBase B κ := by
  unfold cardinalSpatialGeometricBase
  positivity

theorem cardinal_monomial_geometric_le {b B κ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hκ : 0 ≤ κ) (n : ℕ) :
    (b^2)^n*κ^(n-1) ≤ cardinalSpatialGeometricBase B κ^n := by
  have hM : 1 ≤ max (1 : ℝ) κ := le_max_left _ _
  have h := mul_le_mul (pow_le_pow_left₀ (sq_nonneg b) (pow_le_pow_left₀ hb hbB 2) n)
    ((pow_le_pow_left₀ hκ (le_max_right (1 : ℝ) κ) (n-1)).trans
      (pow_le_pow_right₀ hM (Nat.sub_le n 1))) (pow_nonneg hκ (n-1)) (pow_nonneg (sq_nonneg B) n)
  have h2 : (B^2*max 1 κ)^n ≤ cardinalSpatialGeometricBase B κ^n :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg B) (zero_le_one.trans hM))
      (by unfold cardinalSpatialGeometricBase; linarith) n
  exact h.trans (by simpa only [mul_pow] using h2)

def cardinalInterpolationEnergyPrefactor : ℝ := 2*(2 : ℝ)^d/a^4
def cardinalTaylorEnergyPrefactor : ℝ :=
  2*(2 : ℝ)^d*highResponseRemainderConstant q C a ρ^2

end

variable {bd B : ℝ} (hbd : 0 ≤ bd) (hB : bd ≤ B) (d n q J : ℕ) (C a ρ η : ℝ)
include hbd hB

theorem cardinalAliasSpatialComponent_geometric_le {T : ℝ} (ha : 0 < a) (hT : 1 ≤ T) :
    cardinalAliasSpatialComponent d n bd a η T ≤
      cardinalInterpolationEnergyPrefactor d a * cardinalSpatialGeometricBase B (16*spatialUnaryIntegralConstant d)^n *
        (n : ℝ)^2*η^4*T^(-(d : ℝ))*(1+Real.log T)^(n-2) := by
  have hκ : 0 ≤ 16*spatialUnaryIntegralConstant d := by unfold spatialUnaryIntegralConstant; positivity
  have hp := cardinal_monomial_geometric_le hbd hB hκ n
  have hA : 0 ≤ cardinalInterpolationEnergyPrefactor d a := by unfold cardinalInterpolationEnergyPrefactor; positivity
  have hlog : 0 ≤ 1+Real.log T := by bound
  convert mul_le_mul_of_nonneg_right hp
      (by positivity : 0 ≤ cardinalInterpolationEnergyPrefactor d a*(n : ℝ)^2*η^4*T^(-(d : ℝ))*(1+Real.log
        T)^(n-2)) using 1 <;> dsimp only [cardinalAliasSpatialComponent, cardinalRawAliasCoefficient, cardinalDefectSquareBudget, cardinalInterpolationEnergyPrefactor]
  · ring
  · ring

/-! Actual computed matched-row interpolation and Taylor budgets at the
paper's cutoffs, including omitted cutoffs below one. -/

omit hbd hB

theorem target_max_one_defect_budget_le {d : ℕ} (hd : 0 < d)
    {N μ : ℝ} (hN : 1 ≤ N) (hμ : 0 < μ) (hsmall : μ*(1+Real.log N) ≤ 1) (j : ℕ) :
    (max 1 (N*(μ*(1+Real.log N))^((j : ℝ)/d)))^(-(d : ℝ)) *
      (1+Real.log (max 1 (N*(μ*(1+Real.log N))^((j : ℝ)/d))))^j ≤ N^(-(d : ℝ))/μ^j := by
  have hNpos := lt_of_lt_of_le zero_lt_one hN
  have hH : 0 < 1+Real.log N := by linarith [Real.log_nonneg hN]
  by_cases hT : 1 ≤ (N*(μ*(1+Real.log N))^((j : ℝ)/d))
  · rw [max_eq_right hT]
    have hd' : d ≠ 0 := Nat.ne_of_gt hd
    have hTN : N * (μ * (1 + Real.log N)) ^ ((j : ℝ) / d) ≤ N := target_cutoff_le_base hd hNpos.le
      (mul_nonneg hμ.le hH.le) hsmall
    have hN1 := hT.trans hTN
    have hlog : 1 + Real.log (N * (μ * (1 + Real.log N)) ^ ((j : ℝ) / d)) ≤ 1 + Real.log N := by
      gcongr
    have hp : 0 ≤ (N * (μ * (1 + Real.log N)) ^ ((j : ℝ) / d)) ^ (-(d : ℝ)) :=
      Real.rpow_nonneg (by positivity) _
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (by norm_num) (Real.log_nonneg hT)) hlog j) hp
    refine h.trans_eq (target_cutoff_inverse_budget hd' hNpos hμ ?_)
    linarith [Real.log_nonneg hN1]
  · rw [max_eq_left (le_of_not_ge hT), Real.one_rpow, Real.log_one, add_zero, one_pow, mul_one]
    exact omitted_target_inverse_budget_ge_one (Nat.ne_of_gt hd) hN hμ (lt_of_not_ge hT)

def matchedCardinalTargetCutoff (j : ℕ) (N μ : ℝ) : ℝ := max 1 (N*(μ*(1+Real.log N))^((j : ℝ)/d))

include hbd hB

theorem cardinalAliasSpatialComponent_allocated_le
    {d : ℕ} (hd : 0 < d) (j : ℕ) (a η : ℝ) (ha : 0 < a)
    {N μ : ℝ} (hN : 1 ≤ N) (hμ : 0 < μ) (hsmall : μ*(1+Real.log N) ≤ 1) :
    cardinalAliasSpatialComponent d (2+j) bd a η (matchedCardinalTargetCutoff d j N μ) ≤
      cardinalInterpolationEnergyPrefactor d a *
        cardinalSpatialGeometricBase B (16*spatialUnaryIntegralConstant d)^(2+j) *
          (2+j : ℕ)^2 * η^4*N^(-(d : ℝ))/μ^j := by
  have hi := target_max_one_defect_budget_le hd hN hμ hsmall j
  have hA : 0 ≤ cardinalInterpolationEnergyPrefactor d a := by unfold cardinalInterpolationEnergyPrefactor; positivity
  have hBase := cardinalSpatialGeometricBase_nonneg B (16*spatialUnaryIntegralConstant d)
  apply
    (cardinalAliasSpatialComponent_geometric_le hbd hB d (2+j) a η ha
      (le_max_left _ _)).trans
  convert mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ cardinalInterpolationEnergyPrefactor d a *
        cardinalSpatialGeometricBase B (16*spatialUnaryIntegralConstant d)^(2+j)*(2+j : ℕ)^2*η^4) using 1 <;> (try dsimp [matchedCardinalTargetCutoff]) <;> (grind) <;> ring

theorem cardinalTaylorSpatialComponent_allocated_le
    {N : ℝ} (hN : 0 < N) (hsmall : η^(4*q)*N^d ≤ 1) :
    cardinalTaylorSpatialComponent d n q bd C a ρ η ≤
      cardinalTaylorEnergyPrefactor d q C a ρ *
        cardinalSpatialGeometricBase B ((100*(d : ℝ))^2*16*spatialScaleIntegralConstant d)^n *
          (n : ℝ)^(4*q+6)*η^4*N^(-(d : ℝ)) := by
  have h :
      cardinalTaylorSpatialComponent d n q bd C a ρ η ≤
        cardinalTaylorEnergyPrefactor d q C a ρ *
          cardinalSpatialGeometricBase B ((100*(d : ℝ))^2*16*spatialScaleIntegralConstant d)^n *
            (n : ℝ)^(4*q+6)*η^(4*q+4) := by
    have hκ : 0 ≤ (100*(d : ℝ))^2*16*spatialScaleIntegralConstant d := by
      unfold spatialScaleIntegralConstant
      positivity
    have hp := cardinal_monomial_geometric_le hbd hB hκ n
    have hA : 0 ≤ cardinalTaylorEnergyPrefactor d q C a ρ := by unfold cardinalTaylorEnergyPrefactor; positivity
    have hη : 0 ≤ η^(4*q+4) := by rw [show 4*q+4 = 2*(2*q+2) by omega, pow_mul]; positivity
    convert mul_le_mul_of_nonneg_right hp
        (by positivity : 0 ≤ cardinalTaylorEnergyPrefactor d q C a ρ*(n : ℝ)^(4*q+6)*η^(4*q+4)) using 1 <;> dsimp only [cardinalTaylorSpatialComponent, cardinalRawTaylorCoefficient,
      cardinalTaylorEnergyPrefactor]
    · ring
    · ring
  have hi : η ^ (4 * q + 4) ≤ η ^ 4 / N ^ d := by
    apply (le_div_iff₀ (pow_pos hN d)).mpr
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm, mul_one] using mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ η ^ 4)
  have hA : 0 ≤ cardinalTaylorEnergyPrefactor d q C a ρ := by unfold cardinalTaylorEnergyPrefactor; positivity
  have hBase := cardinalSpatialGeometricBase_nonneg B ((100*(d : ℝ))^2*16*spatialScaleIntegralConstant d)
  apply h.trans
  apply
    (mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ cardinalTaylorEnergyPrefactor d q C a ρ *
        cardinalSpatialGeometricBase B ((100*(d : ℝ))^2*16*spatialScaleIntegralConstant
          d)^n*(n : ℝ)^(4*q+6))).trans_eq
  rw [Real.rpow_neg hN.le, Real.rpow_natCast]
  ring

def cardinalInterpolationFactorialConstant (B a Csharp : ℝ) : ℝ :=
  cardinalInterpolationEnergyPrefactor d a *
    defectTailConstant Csharp (cardinalSpatialGeometricBase B (16*spatialUnaryIntegralConstant d)*2^2)

theorem finite_cardinal_interpolation_budget_le
    {d : ℕ} (hd : 0 < d) {J : ℕ} {a η Csharp : ℝ} (ha : 0 < a) (hCs : 0 ≤ Csharp)
    {N μ : ℝ} (hN : 1 ≤ N) (hμ : 0 < μ) (hsmall : μ*(1+Real.log N) ≤ 1) :
    (∑ j ∈ Finset.range J, poissonCountWeight (Csharp*μ) (2+j) *
      cardinalAliasSpatialComponent d (2+j) bd a η (matchedCardinalTargetCutoff d j N μ)) ≤
      cardinalInterpolationFactorialConstant d B a Csharp * η^4*N^(-(d : ℝ))*μ^2 := by
  let P := cardinalInterpolationEnergyPrefactor d a * η^4*N^(-(d : ℝ))
  have hP : 0 ≤ P := by dsimp [P, cardinalInterpolationEnergyPrefactor]; positivity
  have hBase := cardinalSpatialGeometricBase_nonneg B (16*spatialUnaryIntegralConstant d)
  have h := finite_interpolation_defect_tail_le hP hCs
    (by positivity : 0 ≤ cardinalSpatialGeometricBase B (16*spatialUnaryIntegralConstant d)*2^2) hμ J
    (fun n => cardinalAliasSpatialComponent d n bd a η (matchedCardinalTargetCutoff d (n-2) N μ)) (by
      intro j hj
      have hp := @polynomial_count_factor_le (2+j) 2
      rw [show 2+j-2=j by omega]
      apply (cardinalAliasSpatialComponent_allocated_le hbd hB hd j a η ha hN hμ hsmall).trans
      convert mul_le_mul_of_nonneg_left hp
          (by positivity : 0 ≤ P*cardinalSpatialGeometricBase B (16*spatialUnaryIntegralConstant d)^(2+j)/μ^j) using 1 <;> dsimp [P] <;> (ring) <;> ring)
  simpa only [show ∀ j : ℕ, 2+j-2=j from fun j => by omega] using
    h.trans_eq (by unfold cardinalInterpolationFactorialConstant; ring)

def cardinalTaylorFactorialConstant (B C a ρ Csharp : ℝ) : ℝ :=
  cardinalTaylorEnergyPrefactor d q C a ρ * defectTailConstant Csharp
    (cardinalSpatialGeometricBase B ((100*(d : ℝ))^2*16*spatialScaleIntegralConstant d)*2^(4*q+6))

theorem finite_cardinal_taylor_budget_le {Csharp : ℝ} (hCs : 0 ≤ Csharp)
    {N μ : ℝ} (hN : 0 < N) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hsmall : η^(4*q)*N^d ≤ 1) :
    (∑ j ∈ Finset.range J, poissonCountWeight (Csharp*μ) (2+j) *
      cardinalTaylorSpatialComponent d (2+j) q bd C a ρ η) ≤
      cardinalTaylorFactorialConstant d q B C a ρ Csharp * η^4*N^(-(d : ℝ))*μ^2 := by
  let P := cardinalTaylorEnergyPrefactor d q C a ρ * η^4*N^(-(d : ℝ))
  have hP : 0 ≤ P := by dsimp [P, cardinalTaylorEnergyPrefactor]; positivity
  exact (finite_taylor_count_energy_tail_le hP hCs
    (cardinalSpatialGeometricBase_nonneg B ((100*(d : ℝ))^2*16*spatialScaleIntegralConstant d)) hμ hμ1
      (4*q+6) J
    (fun n => cardinalTaylorSpatialComponent d n q bd C a ρ η)
    (fun j _ => (cardinalTaylorSpatialComponent_allocated_le hbd hB d (2+j) q C a ρ η hN hsmall).trans_eq
      (by ring))).trans_eq (by unfold cardinalTaylorFactorialConstant; ring)

end NearlyMinimax
