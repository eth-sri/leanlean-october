module

public import NearlyMinimax.FinePairScoreBounds

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

/-! Actual spatial L² moments of the constructed bounded hyperplane field.
The estimate derives from its fair-sign occupancy law and genuine independent
spatial-coordinate integration. -/

def boundedHyperplaneSpatialMoment (d : ℕ) (T : ℝ) (j : ℕ)
    (U : Fin j → Covariate d) : ℝ :=
  ∫ z, ∏ l, boundedHyperplaneFieldValue z (U l) ∂boundedHyperplaneFieldLaw d T

section
variable {d : ℕ} [NeZero d] {T : ℝ} (j : ℕ)

theorem boundedHyperplaneSpatialMoment_abs_le_one
    {U : Fin j → Covariate d} :
    |boundedHyperplaneSpatialMoment d T j U| ≤ 1 := by
  unfold boundedHyperplaneSpatialMoment
  apply LE.le.trans_eq abs_integral_le_integral_abs
  simp only [Finset.abs_prod, boundedHyperplaneFieldValue_abs,
    Finset.prod_const_one, integral_const, probReal_univ, smul_eq_mul, one_mul]

end

section
variable {d j : ℕ} (q : CellMomentQuadruple j) (U : Fin j → Covariate d)

def spatialQuadDistance : ℝ :=
  exactEuclideanDistance (U (q.val 0)) (U (q.val 1)) +
    exactEuclideanDistance (U (q.val 2)) (U (q.val 3))

theorem spatialQuadDistance_continuous :
    Continuous (spatialQuadDistance (d := d) q) := by
  have hm01 : Continuous (fun U : Fin j → Covariate d => (U (q.val 0), U (q.val 1))) :=
    (continuous_apply (q.val 0)).prodMk (continuous_apply (q.val 1))
  have hm23 : Continuous (fun U : Fin j → Covariate d => (U (q.val 2), U (q.val 3))) :=
    (continuous_apply (q.val 2)).prodMk (continuous_apply (q.val 3))
  have h01 : Continuous (fun U : Fin j → Covariate d =>
      exactEuclideanDistance (U (q.val 0)) (U (q.val 1))) := by
    simpa only [Function.comp_def] using (exactEuclideanDistance_continuous (d := d)).comp hm01
  apply h01.add
  simpa only [Function.comp_def] using (exactEuclideanDistance_continuous (d := d)).comp hm23

end

section
variable (d : ℕ)

theorem spatialPatchBox_eq_hyperplaneCube :
    spatialPatchBox d = hyperplaneCube d := by
  ext x
  simp only [spatialPatchBox, mem_Icc, Pi.le_def, hyperplaneCube, mem_ofPred_eq, abs_le]
  grind

/-- The true independent local-cube law has every coordinate in the source cube almost surely. -/
theorem spatialPatchProbability_pi_ae_cube (j : ℕ) :
    ∀ᵐ U ∂Measure.pi (fun _ : Fin j => spatialPatchProbability d),
      ∀ l, U l ∈ hyperplaneCube d := by
  apply ae_all_iff.mpr
  intro l
  exact (measurePreserving_eval (fun _ : Fin j => spatialPatchProbability d) l).quasiMeasurePreserving.tendsto_ae.eventually
    (by
      rw [spatialPatchProbability, ← spatialPatchBox_eq_hyperplaneCube]
      exact (ae_restrict_mem measurableSet_Icc).filter_mono (Measure.ae_smul_measure_le _))

end

section
variable (d : ℕ) [NeZero d] (T : ℝ) (hT : 0 < T) {j : ℕ} (hj : 4 ≤ j)
include hT hj in
/-- Genuine squared higher-moment bound under normalized independent spatial coordinates. -/
theorem boundedHyperplaneSpatialMoment_squared_probability_integral_le :
    (∫ U : Fin j → Covariate d, (boundedHyperplaneSpatialMoment d T j U)^2
      ∂Measure.pi (fun _ : Fin j => spatialPatchProbability d)) ≤
      (j : ℝ)^8 * (spatialExponentialConstant d / T^d)^2 := by
  classical
  let π := spatialPatchProbability d
  let μ := Measure.pi (fun _ : Fin j => π)
  let a : ℝ := Fintype.card (CellMomentQuadruple j)
  let E : CellMomentQuadruple j → (Fin j → Covariate d) → ℝ :=
    fun q U => Real.exp (-(T * spatialQuadDistance q U))
  have hei (q : CellMomentQuadruple j) : Integrable (E q) μ :=
    Integrable.of_bound (spatialQuadDistance_continuous q |>.const_mul T |>.neg |>.rexp).measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hT.le (add_nonneg (exactEuclideanDistance_nonneg _ _) (exactEuclideanDistance_nonneg _ _)))))
  have boundedHyperplaneSpatialMoment_measurable :
      Measurable (boundedHyperplaneSpatialMoment d T j) := by
    have hm : Measurable (fun Uz : (Fin j → Covariate d) × partitionFieldMark (Covariate d × ℝ) =>
        ∏ l, boundedHyperplaneFieldValue Uz.2 (Uz.1 l)) :=
      Finset.measurable_prod _ (fun l _ =>
        (boundedHyperplaneFieldValue_measurable d).comp
          (measurable_snd.prodMk ((measurable_pi_apply l).comp measurable_fst)))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hpoint : ∀ᵐ U ∂μ, (boundedHyperplaneSpatialMoment d T j U)^2 ≤ a * ∑ q, E q U := by
    filter_upwards [spatialPatchProbability_pi_ae_cube d j] with U hU
    have hb :
        |∫ z, ∏ l, boundedHyperplaneFieldValue z (U l) ∂boundedHyperplaneFieldLaw d T| ≤
          ∑ q : CellMomentQuadruple j, Real.exp (-T / 2 *
            (euclideanNorm (fun r => U (q.val 0) r - U (q.val 1) r) +
              euclideanNorm (fun r => U (q.val 2) r - U (q.val 3) r))) := by
      have hb := poissonCellField_product_moment_abs_le_two_pairs (gaussianHyperplaneLaw d)
        (Real.toNNReal (2 * d * T)) hyperplaneHalfspace hyperplaneHalfspace_measurable hj U
      change |∫ z, ∏ l, boundedHyperplaneFieldValue z (U l) ∂boundedHyperplaneFieldLaw d T| ≤ _ at hb
      apply hb.trans_eq
      apply Finset.sum_congr rfl
      intro q _
      rw [gaussianHyperplaneLaw_same_complement, gaussianHyperplaneLaw_same_complement,
        gaussianHyperplaneLaw_separation_real (hU _) (hU _),
        gaussianHyperplaneLaw_separation_real (hU _) (hU _),
        Real.coe_toNNReal (2 * (d : ℝ) * T) (by positivity)]
      congr 1
      have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      field_simp
    simp_rw [← exactEuclideanDistance_eq_euclideanNorm] at hb
    change |boundedHyperplaneSpatialMoment d T j U| ≤
      ∑ q : CellMomentQuadruple j, Real.exp (-T / 2 * spatialQuadDistance q U) at hb
    have hsum : 0 ≤ ∑ q : CellMomentQuadruple j, Real.exp (-T / 2 * spatialQuadDistance q U) :=
      Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
    have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun q : CellMomentQuadruple j => Real.exp (-T / 2 * spatialQuadDistance q U))
    have hsq : (boundedHyperplaneSpatialMoment d T j U)^2 ≤
        (∑ q : CellMomentQuadruple j, Real.exp (-T / 2 * spatialQuadDistance q U))^2 := by
      nlinarith [sq_abs (boundedHyperplaneSpatialMoment d T j U), abs_nonneg (boundedHyperplaneSpatialMoment d T j U)]
    have heq (q : CellMomentQuadruple j) :
        Real.exp (-T / 2 * spatialQuadDistance q U)^2 = E q U := by
      rw [← Real.exp_nat_mul]
      apply congrArg Real.exp
      dsimp [E]
      ring
    grind
  have hpair (q : CellMomentQuadruple j) : (∫ U, E q U ∂μ) ≤ (spatialExponentialConstant d / T^d)^2 := by
    rw [show (∫ U, E q U ∂μ) =
        (∫ xy : Covariate d × Covariate d, Real.exp (-(T*exactEuclideanDistance xy.1 xy.2)) ∂π.prod π)^2 from
      by
        have hpair : Measurable (fun xy : Covariate d × Covariate d => Real.exp (-(T*exactEuclideanDistance xy.1
          xy.2))) :=
          (exactEuclideanDistance_continuous (d := d) |>.const_mul T |>.neg |>.rexp).measurable
        have he := spatialPi_two_pair_functions_factor π ⟨q.val,q.property⟩ hpair
        simp_rw [← Real.exp_add] at he
        simp_rw [show ∀ a b : ℝ, -(T*a) + -(T*b) = -(T*(a+b)) by intros; ring] at he
        exact he]
    have hb :
        (∫ xy : Covariate d × Covariate d, Real.exp (-(T * exactEuclideanDistance xy.1 xy.2)) ∂π.prod π) ≤
          spatialExponentialConstant d / T^d := by
      have hi : Integrable (fun xy : Covariate d × Covariate d =>
          Real.exp (-(T * exactEuclideanDistance xy.1 xy.2))) (π.prod π) :=
        Integrable.of_bound
          (exactEuclideanDistance_continuous (d := d) |>.const_mul
            T |>.neg |>.rexp).measurable.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun xy => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hT.le (exactEuclideanDistance_nonneg _ _))))
      rw [integral_prod _ hi]
      have hb (x : Covariate d) :=
        (integral_mono_measure (spatialPatchProbability_le_volume) (Filter.Eventually.of_forall fun _ =>
          (Real.exp_pos _).le)
          (exactEuclideanDistance_exponential_integrable (NeZero.pos d) hT x)).trans_eq
            (exactEuclideanDistance_exponential_integral (NeZero.pos d) hT x)
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono hi.integral_prod_left (integrable_const _) hb
    gcongr
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hac : a ≤ (j : ℝ)^4 := by
    dsimp [a]
    exact_mod_cast show Fintype.card (CellMomentQuadruple j) ≤ j^4 by
      simpa only [Fintype.card_fun, Fintype.card_fin] using
        Fintype.card_subtype_le (fun q : Fin 4 → Fin j => Function.Injective q)
  calc
    _ ≤ _ :=
      integral_mono_ae
        (Integrable.of_bound (boundedHyperplaneSpatialMoment_measurable.pow_const 2).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun U => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            nlinarith [@boundedHyperplaneSpatialMoment_abs_le_one d _ T j U, abs_nonneg
              (boundedHyperplaneSpatialMoment d T j U),
              sq_abs (boundedHyperplaneSpatialMoment d T j U)])) ((integrable_finsetSum _ (fun q _ => hei q)).const_mul a) hpoint
    _ = a * ∑ q, ∫ U, E q U ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun q _ => hei q)]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun q _ => hpair q)) ha
    _ = a^2 * (spatialExponentialConstant d / T^d)^2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, a]; ring
    _ ≤ _ := by
      have hb : a^2 ≤ (j : ℝ)^8 := by
        simpa only [← pow_mul] using pow_le_pow_left₀ ha hac 2
      gcongr

/-- The actual source cube volume is its volume times the genuine uniform law. -/
theorem spatialPatchVolume_eq_smulProbability (d : ℕ) :
    volume.restrict (spatialPatchBox d) = (2 : ℝ≥0∞)^d • spatialPatchProbability d := by
  rw [spatialPatchProbability, smul_smul, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_smul]

/-- A fixed dimension constant for the actual higher-moment spatial L² estimate. -/
def hyperplaneSpatialMomentConstant (d : ℕ) : ℝ :=
  (2 : ℝ)^d * (1 + spatialExponentialConstant d)

theorem hyperplaneSpatialMomentConstant_positive (d : ℕ) :
    0 < hyperplaneSpatialMomentConstant d := by
  unfold hyperplaneSpatialMomentConstant
  have := spatialExponentialConstant_nonneg d
  positivity

include hT hj

/-- The paper's higher-moment L² estimate for the genuinely constructed field,
with no spatial-moment or integral bound as a premise. -/
theorem boundedHyperplaneSpatialMoment_L2_le :
    Real.sqrt (∫ U : Fin j → Covariate d, (boundedHyperplaneSpatialMoment d T j U)^2
      ∂Measure.pi (fun _ : Fin j => volume.restrict (spatialPatchBox d))) ≤
      (hyperplaneSpatialMomentConstant d)^j * (j : ℝ)^4 / T^d := by
  let C := spatialExponentialConstant d
  have hC := spatialExponentialConstant_nonneg d
  have hC1 : 1 ≤ 1+C := by linarith
  have hV : (2 : ℝ)^(d*j) ≤ ((2 : ℝ)^d)^(2*j) := by
    rw [pow_mul]
    bound
  have hCp : C^2 ≤ (1+C)^(2*j) := by
    exact le_trans (pow_le_pow_left₀ hC (by linarith) 2) (pow_le_pow_right₀ hC1 (by omega))
  have hconstant : (2 : ℝ)^(d*j) * C^2 ≤ (hyperplaneSpatialMomentConstant d)^(2*j) := by
    unfold hyperplaneSpatialMomentConstant
    rw [mul_pow]
    gcongr
  have hb :
      (∫ U : Fin j → Covariate d, (boundedHyperplaneSpatialMoment d T j U)^2
        ∂Measure.pi (fun _ : Fin j => volume.restrict (spatialPatchBox d))) ≤
        (2 : ℝ)^(d*j) * (j : ℝ)^8 * (spatialExponentialConstant d / T^d)^2 := by
    let : IsFiniteMeasure ((2 : ℝ≥0∞)^d • spatialPatchProbability d) := by
      rw [← spatialPatchVolume_eq_smulProbability]
      infer_instance
    have he : Measure.pi (fun _ : Fin j => volume.restrict (spatialPatchBox d)) =
        ((2 : ℝ≥0∞)^d)^j • Measure.pi (fun _ : Fin j => spatialPatchProbability d) := by
      simp only [spatialPatchVolume_eq_smulProbability]
      simpa only [Fintype.card_fin] using spatialPi_const_smul (J := Fin j)
    rw [he, integral_smul_measure]
    simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul, ← pow_mul]
    convert mul_le_mul_of_nonneg_left
      (boundedHyperplaneSpatialMoment_squared_probability_integral_le d T hT hj) (by positivity : 0 ≤ (2 : ℝ)^(d*j)) using 1; ring
  refine Real.sqrt_le_iff.mpr ⟨by positivity [hyperplaneSpatialMomentConstant_positive d], hb.trans ?_⟩
  have ht := mul_le_mul_of_nonneg_right hconstant (show 0 ≤ (j : ℝ)^8 / (T^d)^2 by positivity)
  convert ht using 1 <;> simp only [div_pow, mul_pow, ← pow_mul] <;> ring

end

/-! Integration of the genuine higher field moments over the fine-row scale. -/

/-- The constructed field moment is jointly Borel in its scale and spatial tuple. -/
theorem boundedHyperplaneSpatialMoment_joint_measurable {d j : ℕ} [NeZero d] :
    Measurable (fun z : ℝ × (Fin j → Covariate d) => boundedHyperplaneSpatialMoment d z.1 j z.2) := by
  have hm : Measurable (fun z : (ℝ × (Fin j → Covariate d)) × FinePairFieldMark d =>
      ∏ l, boundedHyperplaneFieldValue z.2 (z.1.2 l)) :=
    Finset.measurable_prod _ (fun l _ => (boundedHyperplaneFieldValue_measurable d).comp
      (measurable_snd.prodMk ((measurable_pi_apply l).comp (measurable_snd.comp measurable_fst))))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := (finePairFieldKernel d).comap (Prod.fst : ℝ × (Fin j → Covariate d) → ℝ) measurable_fst)).measurable

def fineFieldScaleWeight (d : ℕ) (T : ℝ) : ℝ := T / T ^ d

section
variable {d : ℕ} (hd : 3 ≤ d) {lo hi : ℝ} (hlo : 0 < lo)
include hlo

theorem fineFieldScaleWeight_continuousOn :
    ContinuousOn (fineFieldScaleWeight d) (Icc lo hi) := by
  apply continuousOn_id.div (continuous_pow d).continuousOn
  intro T hT
  exact (pow_pos (hlo.trans_le hT.1) d).ne'

omit hlo

include hd hlo

theorem fineFieldScaleWeight_integral_le :
    (∫ T in Icc lo hi, fineFieldScaleWeight d T) ≤ lo ^ (2 - (d : ℝ)) / (d - 2 : ℝ) := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdec : (1 : ℝ) - d < -1 := by linarith only [hdR]
  have he : (∫ T in Icc lo hi, fineFieldScaleWeight d T) =
      ∫ T in Icc lo hi, T ^ (1 - (d : ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro T hT
    change fineFieldScaleWeight d T = T ^ (1 - (d : ℝ))
    unfold fineFieldScaleWeight
    rw [Real.rpow_sub (hlo.trans_le hT.1), Real.rpow_one, Real.rpow_natCast]
  rw [he]
  apply (integral_mono_measure (Measure.restrict_mono_set volume Icc_subset_Ici_self)
    (by filter_upwards [ae_restrict_mem measurableSet_Ici] with T hT; exact Real.rpow_nonneg (hlo.le.trans hT) _)
      (by
        change Integrable (fun T : ℝ => T ^ (1 - (d : ℝ))) (volume.restrict (Ici lo))
        rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
        exact integrableOn_Ioi_rpow_of_lt hdec hlo)).trans_eq
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt hdec hlo]
  grind

end

/-- Weighted Cauchy--Schwarz and genuine Fubini exchange for a bounded
jointly Borel spatial moment, integrated over a finite positive scale band. -/
theorem weighted_scale_square_energy_le {X : Type*} [MeasurableSpace X]
    {mu : Measure X} [IsFiniteMeasure mu] (d : ℕ) {lo hi K : ℝ}
    (hlo : 0 < lo) (hK : 0 ≤ K) {F : ℝ × X → ℝ} (hF : Measurable F)
    (hFb : ∀ z, |F z| ≤ 1)
    (hE : ∀ T ∈ Icc lo hi, (∫ x, F (T,x) ^ 2 ∂mu) ≤ K ^ 2 / (T ^ d) ^ 2) :
    Integrable (fun x => (∫ T in Icc lo hi, T * F (T,x)) ^ 2) mu ∧
      (∫ x, (∫ T in Icc lo hi, T * F (T,x)) ^ 2 ∂mu) ≤
        K ^ 2 * (∫ T in Icc lo hi, fineFieldScaleWeight d T) ^ 2 := by
  let nu := volume.restrict (Icc lo hi)
  let W := ∫ T, fineFieldScaleWeight d T ∂nu
  let f := fun z => z.1 * F z
  let g := fun z => z.1 * z.1 ^ d * F z ^ 2
  have hw : Integrable (fineFieldScaleWeight d) nu := (fineFieldScaleWeight_continuousOn hlo).integrableOn_compact isCompact_Icc
  have hfi : Integrable f (nu.prod mu) :=
    (((continuous_id.continuousOn.integrableOn_compact isCompact_Icc).comp_fst mu).mul_bdd
      hF.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using hFb z))
  have hgi : Integrable g (nu.prod mu) := by
    apply (((continuous_id.mul (continuous_pow d)).continuousOn.integrableOn_compact isCompact_Icc).comp_fst mu).mul_bdd (c := 1) (hF.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_sq]
      nlinarith only [hFb z, sq_abs (F z), abs_nonneg (F z)])
  have hcs : ∀ᵐ x ∂mu, (∫ T, f (T,x) ∂nu) ^ 2 ≤ W * ∫ T, g (T,x) ∂nu := by
    filter_upwards [hfi.prod_left_ae, hgi.prod_left_ae] with x hfx hgx
    apply integral_square_le_weight_mass_mul hfx hw hgx
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
      exact div_nonneg (hlo.le.trans hT.1) (pow_nonneg (hlo.le.trans hT.1) _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
      exact mul_nonneg (mul_nonneg (hlo.le.trans hT.1)
        (pow_nonneg (hlo.le.trans hT.1) _)) (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
      have hp : T ^ d ≠ 0 := (pow_pos (hlo.trans_le hT.1) d).ne'
      dsimp [f, g, fineFieldScaleWeight]
      field_simp
      exact le_refl _
  have hsi : Integrable (fun x => (∫ T, f (T,x) ∂nu) ^ 2) mu := by
    apply (hgi.integral_prod_right.const_mul W).mono'
      ((measurable_fst.mul hF).stronglyMeasurable.integral_prod_left'.measurable.pow_const 2).aestronglyMeasurable
    filter_upwards [hcs] with x hx
    rw [Real.norm_eq_abs, abs_sq]
    exact hx
  have hbound := integral_mono_ae hsi (hgi.integral_prod_right.const_mul W) hcs
  rw [integral_const_mul] at hbound
  rw [(integral_integral_swap hgi).symm] at hbound
  have hi : (∫ T, ∫ x, g (T,x) ∂mu ∂nu) ≤ K ^ 2 * W := by
    have hm : (∫ T, ∫ x, g (T,x) ∂mu ∂nu) ≤ ∫ T, K ^ 2 * fineFieldScaleWeight d T ∂nu := by
      apply integral_mono_ae hgi.integral_prod_left (hw.const_mul (K ^ 2))
      filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
      dsimp [g]
      rw [integral_const_mul]
      have hp : 0 < T := hlo.trans_le hT.1
      apply
        (mul_le_mul_of_nonneg_left (hE T hT)
          (mul_nonneg hp.le (pow_nonneg hp.le d))).trans_eq
      dsimp [fineFieldScaleWeight]
      field_simp
    exact hm.trans_eq (integral_const_mul _ _)
  have hfinal := hbound.trans (mul_le_mul_of_nonneg_left hi
    (integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
      exact div_nonneg (hlo.le.trans hT.1) (pow_nonneg (hlo.le.trans hT.1) _))))
  grind

theorem finePairTimeSubsetMoment_univ_eq {d j : ℕ} [NeZero d]
    (lo hi : ℝ) (U : Fin j → Covariate d) :
    finePairTimeSubsetMoment lo hi U Finset.univ =
      ∫ T in Icc lo hi, T * boundedHyperplaneSpatialMoment d T j U := by
  rw [finePairTimeSubsetMoment_actual]
  rfl

section
variable {d k j : ℕ} [NeZero d] (hd : 3 ≤ d) (hj : 4 ≤ j) {lo hi : ℝ} (hlo : 0 < lo)
include hd hj hlo

/-- The actual time-mark integral is genuinely square integrable over Q^j. -/
theorem finePairTimeSubsetMoment_univ_square_integrable :
    Integrable (fun U : Fin j → Covariate d =>
      finePairTimeSubsetMoment lo hi U Finset.univ ^ 2) (fullSpatialPatchDesign d j) := by
  let K := hyperplaneSpatialMomentConstant d ^ j * (j : ℝ) ^ 4
  have hK : 0 ≤ K := by positivity [hyperplaneSpatialMomentConstant_positive d]
  have hh := weighted_scale_square_energy_le d (lo := lo) (hi := hi) (K := K) hlo hK
    (boundedHyperplaneSpatialMoment_joint_measurable)
    (fun z => boundedHyperplaneSpatialMoment_abs_le_one j) (fun T hT => by
      have hp := hlo.trans_le hT.1
      have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ K / T ^ d)).mpr
        (boundedHyperplaneSpatialMoment_L2_le d T hp hj)
      change Real.sqrt (∫ U : Fin j → Covariate d,
        boundedHyperplaneSpatialMoment d T j U ^ 2 ∂fullSpatialPatchDesign d j) ^ 2 ≤
          (K / T ^ d) ^ 2 at hs
      simpa only [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)), div_pow] using hs)
  simp_rw [finePairTimeSubsetMoment_univ_eq]
  exact hh.1

/-- True spatial decay after scale integration, for the fine row's actual
carrier and field law, rather than an assumed moment or time-energy bound. -/
theorem finePairTimeSubsetMoment_univ_L2_le :
    Real.sqrt (∫ U : Fin j → Covariate d,
      finePairTimeSubsetMoment lo hi U Finset.univ ^ 2 ∂fullSpatialPatchDesign d j) ≤
      hyperplaneSpatialMomentConstant d ^ j * (j : ℝ) ^ 4 * lo ^ (2 - (d : ℝ)) := by
  let K := hyperplaneSpatialMomentConstant d ^ j * (j : ℝ) ^ 4
  have hK : 0 ≤ K := by positivity [hyperplaneSpatialMomentConstant_positive d]
  have hh := weighted_scale_square_energy_le d (lo := lo) (hi := hi) (K := K) hlo hK
    (boundedHyperplaneSpatialMoment_joint_measurable)
    (fun z => boundedHyperplaneSpatialMoment_abs_le_one j) (fun T hT => by
      have hp : 0 < T := hlo.trans_le hT.1
      have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ K / T ^ d)).mpr
        (boundedHyperplaneSpatialMoment_L2_le d T hp hj)
      change Real.sqrt (∫ U : Fin j → Covariate d,
        boundedHyperplaneSpatialMoment d T j U ^ 2 ∂fullSpatialPatchDesign d j) ^ 2 ≤
          (K / T ^ d) ^ 2 at hs
      simpa only [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)), div_pow] using hs)
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hw :=
    (fineFieldScaleWeight_integral_le hd hlo (hi := hi)).trans (div_le_self (Real.rpow_nonneg hlo.le _) (by linarith only [hdR]))
  have hsq := pow_le_pow_left₀ (by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
      exact div_nonneg (hlo.le.trans hT.1) (pow_nonneg (hlo.le.trans hT.1) _)) hw 2
  have ht := mul_le_mul_of_nonneg_left hsq (sq_nonneg K)
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hK (Real.rpow_nonneg hlo.le _), ?_⟩
  simp_rw [finePairTimeSubsetMoment_univ_eq]
  linarith

/-! Exact subset reindexing and genuine full-design energies of fine-field
moments, including all unused spatial coordinates. -/

omit hd hj hlo

theorem finePairTimeSubsetMoment_reindex {d k : ℕ} (lo hi : ℝ)
    (U : Fin k → Covariate d) (S : Finset (Fin k)) :
    finePairTimeSubsetMoment lo hi U S =
      finePairTimeSubsetMoment lo hi (spatialSubsetConfiguration S U) Finset.univ := by
  unfold finePairTimeSubsetMoment
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun e => by
    change e.1 * (∏ i ∈ S, finePairTimeFieldValue e (U i)) =
      e.1 * (∏ j : Fin S.card, finePairTimeFieldValue e (spatialSubsetConfiguration S U j))
    let f := finePairTimeFieldValue e
    have spatial_subset_product_reindex :
        (∏ i ∈ S, f (U i)) = ∏ j : Fin S.card, f (spatialSubsetConfiguration S U j) := by
      classical
      rw [← Finset.prod_coe_sort]
      exact (((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).symm.prod_comp (fun i : S => f (U i.val))).symm
    rw [spatial_subset_product_reindex])

theorem finePairTimeSubsetMoment_univ_measurable (lo hi : ℝ) :
    Measurable (fun U : Fin j → Covariate d => finePairTimeSubsetMoment lo hi U Finset.univ) := by
  have h : Measurable (fun U : Fin j → Covariate d =>
      ∫ T in Icc lo hi, T * boundedHyperplaneSpatialMoment d T j U) :=

      (measurable_fst.mul (boundedHyperplaneSpatialMoment_joint_measurable)).stronglyMeasurable.integral_prod_left'.measurable
  simp_rw [finePairTimeSubsetMoment_univ_eq]
  fun_prop

theorem finePairTimeSubsetMoment_measurable (lo hi : ℝ)
    (S : Finset (Fin k)) :
    Measurable (fun U : Fin k → Covariate d => finePairTimeSubsetMoment lo hi U S) := by
  simp_rw [finePairTimeSubsetMoment_reindex (S := S)]
  exact (finePairTimeSubsetMoment_univ_measurable lo hi).comp (spatialSubsetConfiguration_measurable)

include hd hlo in
theorem finePairTimeSubsetMoment_square_integrable
    {S : Finset (Fin k)} (hS : 4 ≤ S.card) :
    Integrable (fun U : Fin k → Covariate d => finePairTimeSubsetMoment lo hi U S ^ 2)
      (fullSpatialPatchDesign d k) := by
  simp_rw [finePairTimeSubsetMoment_reindex (S := S)]
  exact spatial_subset_square_integrable_enumerated
    (finePairTimeSubsetMoment_univ_square_integrable hd hS hlo)

theorem finePairTimeSubsetMoment_square_integral_reindex {d k : ℕ}
    (lo hi : ℝ) (S : Finset (Fin k)) :
    (∫ U : Fin k → Covariate d, finePairTimeSubsetMoment lo hi U S ^ 2
      ∂fullSpatialPatchDesign d k) = (2 : ℝ) ^ (d * (k - S.card)) *
        ∫ V : Fin S.card → Covariate d, finePairTimeSubsetMoment lo hi V Finset.univ ^ 2
          ∂fullSpatialPatchDesign d S.card := by
  simp_rw [finePairTimeSubsetMoment_reindex (S := S)]
  exact spatial_subset_square_integral_enumerated (d := d)
    (fun V => finePairTimeSubsetMoment lo hi V Finset.univ)

include hd hlo

end

/-! Summation of actual time-integrated higher field moments over all
selected subsets, with a geometric count envelope. -/

section
variable (d : ℕ)

def fineFieldSubsetEnergyBase : ℝ :=
  4 * (2 : ℝ) ^ d * hyperplaneSpatialMomentConstant d ^ 2

end

variable {d k : ℕ} [NeZero d] (hd : 3 ≤ d) {lo hi : ℝ} (hlo : 0 < lo)
include hd hlo

theorem finePairTimeSubsetMoment_uniform_square_integral_le
    {S : Finset (Fin k)} (hS : 4 ≤ S.card) :
    (∫ U : Fin k → Covariate d, finePairTimeSubsetMoment lo hi U S ^ 2
      ∂fullSpatialPatchDesign d k) ≤
      (2 : ℝ) ^ (d * k) * hyperplaneSpatialMomentConstant d ^ (2 * k) *
        (k : ℝ) ^ 8 * (lo ^ (2 - (d : ℝ))) ^ 2 := by
  have hc : S.card ≤ k := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ S)
  have hv : (2 : ℝ) ^ (d * (k - S.card)) ≤ (2 : ℝ) ^ (d * k) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d (Nat.sub_le _ _))
  have hj : (S.card : ℝ) ^ 8 ≤ (k : ℝ) ^ 8 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hc) 8
  have h :
      (∫ U : Fin k → Covariate d, finePairTimeSubsetMoment lo hi U S ^ 2
        ∂fullSpatialPatchDesign d k) ≤
        (2 : ℝ) ^ (d * (k - S.card)) *
          (hyperplaneSpatialMomentConstant d ^ S.card * (S.card : ℝ) ^ 4 * lo ^ (2 - (d : ℝ))) ^ 2 := by
    rw [finePairTimeSubsetMoment_square_integral_reindex]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity [hyperplaneSpatialMomentConstant_positive d])).mpr
      (finePairTimeSubsetMoment_univ_L2_le (d := d) hd hS (hi := hi) hlo)
    grind
  apply h.trans
  have hC := (hyperplaneSpatialMomentConstant_positive d).le
  have h2 := mul_le_mul hv
    (pow_le_pow_right₀ (show 1 ≤ hyperplaneSpatialMomentConstant d by
        unfold hyperplaneSpatialMomentConstant
        have hp : 1 ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        have hc := spatialExponentialConstant_nonneg d
        nlinarith) (Nat.mul_le_mul_left 2 hc)) (pow_nonneg hC _) (by positivity)
  have h3 := mul_le_mul h2 hj (pow_nonneg (Nat.cast_nonneg S.card) 8)
    (mul_nonneg (by positivity) (pow_nonneg hC _))
  convert mul_le_mul_of_nonneg_right h3 (sq_nonneg (lo ^ (2 - (d : ℝ)))) using 1 <;> simp only [mul_pow, ← pow_mul] <;> ring

/-- Any family of higher subsets has the same geometric count envelope;
the concrete even-subset field family is a particular case. -/
theorem finePairTimeSubsetMoment_sum_abs_square_integral_le
    {s : Finset (Finset (Fin k))}
    (hs : ∀ S ∈ s, 4 ≤ S.card) :
    (∫ U : Fin k → Covariate d, (∑ S ∈ s, |finePairTimeSubsetMoment lo hi U S|) ^ 2
      ∂fullSpatialPatchDesign d k) ≤
      fineFieldSubsetEnergyBase d ^ k * (k : ℝ) ^ 8 * (lo ^ (2 - (d : ℝ))) ^ 2 := by
  classical
  let K := (2 : ℝ) ^ (d * k) * hyperplaneSpatialMomentConstant d ^ (2 * k) *
    (k : ℝ) ^ 8 * (lo ^ (2 - (d : ℝ))) ^ 2
  have hK : 0 ≤ K := by
    dsimp [K]
    have hC := (hyperplaneSpatialMomentConstant_positive d).le
    positivity
  have h := finite_sum_square_integral_le
    (fun S _ => (finePairTimeSubsetMoment_measurable lo hi S).abs)
    (fun S hS => by simpa only [sq_abs] using finePairTimeSubsetMoment_square_integrable hd hlo (hs S hS))
    (fun S hS => by simpa only [sq_abs] using finePairTimeSubsetMoment_uniform_square_integral_le hd hlo (hs S hS))
  have hcNat : s.card ≤ 2 ^ k := by
    have hsub : s ⊆ (Finset.univ : Finset (Fin k)).powerset := by simp
    simpa only [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub
  have hc : (s.card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcNat) 2
  apply (h.trans (mul_le_mul_of_nonneg_right hc hK)).trans_eq
  dsimp [K, fineFieldSubsetEnergyBase]
  simp only [mul_pow, pow_mul]
  have hfour : (4 : ℝ) ^ k = (2 : ℝ) ^ (k * 2) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, Nat.mul_comm]
  rw [hfour]
  ring

end NearlyMinimax
