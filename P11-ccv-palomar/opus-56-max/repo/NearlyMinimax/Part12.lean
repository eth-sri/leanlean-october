module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part09
public import NearlyMinimax.Part10
public import NearlyMinimax.Part11

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax

theorem spatial_centered_cardinal_matrix_joint_continuous (i lam)
    (β β' : HighFrameIndex d D) :
    Continuous fun z : (Fin n → Covariate d) × SpatialScaleVector i =>
      spatialCenteredCardinalMatrix i lam z.1 z.2 β β' := by
  have hc (γ : HighFrameIndex d D) : Continuous fun z : (Fin n → Covariate d) × SpatialScaleVector i =>
      highFrameCoefficients _ γ :=
    (spatial_cardinal_polynomial_coefficients_continuous i _).comp continuous_fst
  exact (((by
    simp_rw [spatial_cardinal_scale_product]
    unfold spatialSquaredDistance
    fun_prop : Continuous fun z : (Fin n → Covariate d) × SpatialScaleVector i =>
    spatialCardinalScale lam (spatialScaleExtend i z.2) z.1 i)).mul (hc β)).mul (hc β')

theorem integrated_cardinal_matrix_continuous (lam) (hT : 1 ≤ T)
    (β β' : HighFrameIndex d D) :
    Continuous fun U : Fin n → Covariate d => integratedCardinalMatrix lam T U β β' := by
  apply continuous_finsetSum
  intro i hi
  exact continuous_parametric_integral_of_continuous
    (spatial_centered_cardinal_matrix_joint_continuous i lam β β')
    (spatial_scale_domain_isCompact i T hT)

theorem integrated_cardinal_band_continuous (lam) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (β β' : HighFrameIndex d D) :
    Continuous fun U : Fin n → Covariate d =>
      integratedCardinalMatrix lam T U β β' - integratedCardinalMatrix lam L U β β' :=
  (integrated_cardinal_matrix_continuous lam hT β β').sub
    (integrated_cardinal_matrix_continuous lam hL β β')

def cardinalHeadSplit {d n } (i : Fin n) :
    (Fin n → Covariate d) ≃ᵐ Covariate d × (SpatialScaleIndex i → Covariate d) where
  toFun U := (U i, fun j => U j.val)
  invFun z := anchoredPatchConfiguration i z.1 z.2
  left_inv U := by
    funext j
    change (if h : j ≠ i then U j else U i) = U j
    grind
  right_inv z := by
    apply Prod.ext
    · exact anchored_configuration_same i z.1 z.2
    · funext j
      exact anchored_configuration_other i z.1 z.2 j
  measurable_toFun := (measurable_pi_apply i).prodMk
    (Measurable.of_eval fun j => measurable_pi_apply j.val)
  measurable_invFun := by
    apply Measurable.of_eval
    intro j
    change Measurable fun z : Covariate d × (SpatialScaleIndex i → Covariate d) =>
      if h : j ≠ i then z.2 _ else z.1
    measurability

theorem cardinalHeadSplit_measurePreserving (i)
    (μ : Measure (Covariate d)) [SigmaFinite μ] :
    MeasurePreserving (cardinalHeadSplit i) (Measure.pi fun _ : Fin n => μ)
      (μ.prod (Measure.pi fun _ => μ)) := by
  have hs := measurePreserving_piEquivPiSubtypeProd (fun _ => μ) fun j => j = i
  have heq : @Measure.pi _ _
      (Subtype.fintype _) _ (fun _ => μ) =
      Measure.pi fun _ : {j : Fin n // j = i} => μ := by
    congr 1
    exact Subsingleton.elim _ _
  rw [heq] at hs
  exact ((measurePreserving_funUnique μ {j : Fin n // j = i}).prod
    (MeasurePreserving.id (Measure.pi fun _ : SpatialScaleIndex i => μ))).comp hs

def fullSpatialPatchDesign (d n) : Measure (Fin n → Covariate d) :=
  Measure.pi fun _ => volume.restrict (spatialPatchBox d)

instance fullSpatialPatchDesign_finite (d n : ℕ) : IsFiniteMeasure (fullSpatialPatchDesign d n) := by
  unfold fullSpatialPatchDesign
  infer_instance

theorem fullSpatialPatchDesign_split (i)
    (f : (Fin n → Covariate d) → ℝ) :
    ∫ U, f U ∂fullSpatialPatchDesign d n =
      ∫ z : Covariate d × (SpatialScaleIndex i → Covariate d),
        f (anchoredPatchConfiguration i z.1 z.2)
        ∂(volume.restrict (spatialPatchBox d)).prod (spatialPatchDesignMeasure i d) := ((cardinalHeadSplit_measurePreserving i _).symm.integral_comp' f).symm

theorem pi_finset_subtype_instance_eq [Fintype I] [DecidableEq I]
    [MeasurableSpace E] (μ : Measure E) (s : Finset I) :
    @Measure.pi s _ (Subtype.fintype fun i => i ∈ s)
      (fun _ => inferInstance) (fun _ => μ) = Measure.pi fun _ => μ := by
  congr 1
  exact Subsingleton.elim _ _

theorem finite_pi_subset_integral [Fintype I] [DecidableEq I]
    [MeasurableSpace E] (μ) [IsFiniteMeasure μ]
    (s : Finset I) (f : (s → E) → ℝ) :
    ∫ U : I → E, f fun j => U j.val ∂Measure.pi (fun _ => μ) =
      μ.real univ ^ (Fintype.card I - s.card) * ∫ V, f V ∂Measure.pi fun _ => μ := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ => E) fun i => i ∈ s
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ => μ) fun i => i ∈ s
  rw [pi_finset_subtype_instance_eq μ s] at hp
  have he : ∫ U : I → E, f fun j => U j.val ∂Measure.pi (fun _ => μ) =
      ∫ z : (s → E) × ({i : I // i ∉ s} → E), f z.1
        ∂(Measure.pi fun _ : s => μ).prod (Measure.pi fun _ => μ) := by
    have h := hp.symm.integral_comp' fun U => f fun j => U j.val
    simp_all
  rw [he, integral_fun_fst]
  have hc : (Measure.pi fun _ : {i : I // i ∉ s} => μ).real univ =
      μ.real univ ^ (Fintype.card I - s.card) := by
    simp only [measureReal_def, Measure.pi_univ, Finset.prod_const, Finset.card_univ,
      ENNReal.toReal_pow]
    simp
  simp_all

theorem finite_pi_subset_integrable [Fintype I] [DecidableEq I]
    [MeasurableSpace E] (μ) [IsFiniteMeasure μ]
    (s : Finset I) (f : (s → E) → ℝ) (hf : Integrable f (Measure.pi fun _ => μ)) :
    Integrable (fun U : I → E => f fun j => U j.val) (Measure.pi fun _ => μ) := by
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ => μ) fun i => i ∈ s
  rw [pi_finset_subtype_instance_eq μ s] at hp
  exact hp.integrable_comp_of_integrable (hf.comp_fst _)

def spatialSubsetConfiguration (s : Finset (Fin k))
    (U : Fin k → Covariate d) : Fin s.card → Covariate d :=
  fun j => U ((Fintype.equivFin s).symm (Fin.cast (Fintype.card_coe s).symm j)).val

theorem spatialSubsetConfiguration_measurable (s : Finset (Fin k)) :
    Measurable (spatialSubsetConfiguration (d := d) s) := by
  apply Measurable.of_eval
  intro j
  exact measurable_pi_apply _

theorem finite_pi_reindex_integral [Fintype I] [Fintype J]
    [MeasurableSpace E] (μ) [SigmaFinite μ] (e : I ≃ J) (f : (J → E) → ℝ) :
    ∫ U : I → E, f fun j => U (e.symm j) ∂Measure.pi (fun _ => μ) =
      ∫ V, f V ∂Measure.pi fun _ => μ := by
  have h := (measurePreserving_piCongrLeft (fun _ => μ) e).integral_comp' f
  have he U : Equiv.piCongrLeft (fun _ => E) e U =
      fun j => U (e.symm j) := by
    funext j
    simp [Equiv.piCongrLeft_apply_eq_cast]
  simp [MeasurableEquiv.coe_piCongrLeft] at h
  grind

theorem spatial_subset_square_integral_enumerated (s)
    (f : (Fin s.card → Covariate d) → ℝ) :
    ∫ U : Fin k → Covariate d, f (spatialSubsetConfiguration s U) ^ 2
      ∂fullSpatialPatchDesign d k = 2 ^ (d * (k - s.card)) *
        ∫ V, f V ^ 2 ∂fullSpatialPatchDesign d s.card := by
  let e := (Fintype.equivFin s).trans (finCongr (Fintype.card_coe s))
  have he (U : Fin k → Covariate d) : spatialSubsetConfiguration s U =
      fun j => (fun l => U l.val) (e.symm j) := by
    rfl
  simp_rw [he]
  have spatial_subset_square_integral (f : (s → Covariate d) → ℝ) : ∫ U : Fin k → Covariate d, f (fun j => U j.val) ^ 2 ∂fullSpatialPatchDesign d k =
    2 ^ (d * (k - s.card)) *
      ∫ V, f V ^ 2 ∂Measure.pi fun _ => volume.restrict (spatialPatchBox d) := by
    rw [fullSpatialPatchDesign, finite_pi_subset_integral
      _ s fun V => f V ^ 2]
    simp only [measureReal_def, Measure.restrict_apply_univ, Fintype.card_fin]
    change volume.real _ ^ (k - s.card) * _ = _
    rw [spatialPatchBox_real_volume, ← pow_mul]
  rw [spatial_subset_square_integral fun V => f fun j => V (e.symm j), finite_pi_reindex_integral _ e fun V => f V ^ 2]
  rfl

theorem finite_pi_reindex_integrable [Fintype I] [Fintype J]
    [MeasurableSpace E] (μ) [SigmaFinite μ] (e : I ≃ J) (f : (J → E) → ℝ)
    (hf : Integrable f (Measure.pi fun _ => μ)) :
    Integrable (fun U : I → E => f fun j => U (e.symm j)) (Measure.pi fun _ => μ) := by
  have hp := measurePreserving_piCongrLeft (fun _ => μ) e
  have he U : Equiv.piCongrLeft (fun _ => E) e U =
      fun j => U (e.symm j) := by
    funext j
    simp [Equiv.piCongrLeft_apply_eq_cast]
  simpa [Function.comp_def, MeasurableEquiv.coe_piCongrLeft, he] using hp.integrable_comp_of_integrable hf

theorem spatial_subset_square_integrable_enumerated (s)
    (f : (Fin s.card → Covariate d) → ℝ)
    (hf : Integrable (fun V => f V ^ 2) (fullSpatialPatchDesign d s.card)) :
    Integrable (fun U => f (spatialSubsetConfiguration s U) ^ 2)
      (fullSpatialPatchDesign d k) := by
  let e := (Fintype.equivFin s).trans (finCongr (Fintype.card_coe s))
  have h := finite_pi_subset_integrable (volume.restrict _) s
    _ (finite_pi_reindex_integrable (volume.restrict _) e
    _ hf)
  fun_prop

theorem finite_sum_square_integral_le {I X } [MeasurableSpace X]
    (μ : Measure X) (s) (f : I → X → ℝ) (K)
    (hm : ∀ i ∈ s, Measurable (f i))
    (hi : ∀ i ∈ s, Integrable (fun x => f i x ^ 2) μ)
    (hK : ∀ i ∈ s, ∫ x, f i x ^ 2 ∂μ ≤ K) :
    ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ ≤ s.card ^ 2 * K := by
  classical
  have hb x : (∑ i ∈ s, f i x) ^ 2 ≤ s.card * ∑ i ∈ s, f i x ^ 2 := by
    simpa using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) _
  have hu : Integrable (fun x => s.card * ∑ i ∈ s, f i x ^ 2) μ :=
    by fun_prop
  have h := integral_mono (by
    apply hu.mono' (by fun_prop)
    simp_all) hu hb
  rw [integral_const_mul, integral_finsetSum _ hi] at h
  apply h.trans
  simpa [sq, ← mul_assoc] using mul_le_mul_of_nonneg_left (Finset.sum_le_sum hK) (Nat.cast_nonneg s.card)

/-- This is the exact binomial and unused-coordinate factor in the paper's
subset lift; each selected kernel is integrated over its genuine Q^r law. -/
theorem spatial_subset_sum_square_integral_le
    (f : (s : Finset _) → (Fin s.card → Covariate d) → ℝ) (K)
    (hm : ∀ s ∈ Finset.univ.powersetCard r, Measurable (f s))
    (hi : ∀ s ∈ Finset.univ.powersetCard r,
      Integrable (fun V => f s V ^ 2) (fullSpatialPatchDesign d s.card))
    (hK : ∀ s ∈ Finset.univ.powersetCard r,
      ∫ V, f s V ^ 2 ∂fullSpatialPatchDesign d s.card ≤ K) :
    ∫ U, (∑ s ∈ Finset.univ.powersetCard r,
      f s (spatialSubsetConfiguration s U)) ^ 2 ∂fullSpatialPatchDesign d k ≤
      k.choose r ^ 2 * 2 ^ (d * (k - r)) * K := by
  classical
  simpa [← mul_assoc] using finite_sum_square_integral_le _
    _
    (fun s U => f s _) (2 ^ (d * (k - r)) * K)
    (fun s hs => (hm s hs).comp (spatialSubsetConfiguration_measurable s))
    (fun s hs => spatial_subset_square_integrable_enumerated s _ (by fun_prop))
    fun s hs => by
      rw [spatial_subset_square_integral_enumerated]
      simp_all

def cardinalWeightDefect (i lam T)
    (U : Fin n → Covariate d) := 1 - integratedCardinalWeight lam T U i

def cardinalDefectSquareBudget (d n T) :=
  (16 * spatialUnaryIntegralConstant d) ^ (n - 1) *
    T ^ (-(d : ℝ)) * (1 + Real.log T) ^ (n - 2)

theorem cardinalWeightDefect_measurable (i : Fin n) (lam)
     (hT : 1 ≤ T) : Measurable (cardinalWeightDefect (d := d) i lam T) :=
  measurable_const.sub ((continuous_parametric_integral_of_continuous
      ((by
      simp_rw [spatial_cardinal_weight_scale_product]
      unfold spatialUnaryWeight spatialSquaredDistance
      fun_prop)) (spatial_scale_domain_isCompact i T hT))).measurable

theorem cardinalWeightDefect_mem_unit (i)
    (hlam : 0 ≤ lam) (T) (U : Fin n → Covariate d) :
    cardinalWeightDefect i lam T U ∈ Icc 0 1 := by
  have h := integrated_cardinal_weight_mem_unit i lam T hlam U
  grind [cardinalWeightDefect]

theorem cardinalWeightDefect_square_integrable (i)
    (hlam : 0 ≤ lam) (hT : 1 ≤ T) :
    Integrable (fun U => cardinalWeightDefect i lam T U ^ 2) (fullSpatialPatchDesign d n) := by
  apply Integrable.of_bound ((cardinalWeightDefect_measurable i lam hT).pow_const 2).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun U => by
    rw [Real.norm_eq_abs, abs_sq]
    have h := cardinalWeightDefect_mem_unit i hlam T U
    nlinarith [h.1, h.2]

theorem cardinalWeightDefect_sum_square_integral_le (hd : 0 < d)
    (hn : 2 ≤ n) (hT : 1 ≤ T) :
    ∫ U, (∑ i : Fin n, cardinalWeightDefect i (spatialInterpolationLambda d) T U) ^ 2
      ∂fullSpatialPatchDesign d n ≤
      n ^ 2 * 2 ^ d * cardinalDefectSquareBudget d n T := by
  simpa [← mul_assoc] using finite_sum_square_integral_le _ Finset.univ
    _
    _
    (by grind [cardinalWeightDefect_measurable])
    (fun i _ => cardinalWeightDefect_square_integrable i
      (by unfold spatialInterpolationLambda; positivity) hT)
    fun i _ => (by
      have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
      have hj : Integrable (fun z =>
        anchoredCardinalDefect i (spatialInterpolationLambda d) T z.1 z.2 ^ 2)
        ((volume.restrict (spatialPatchBox d)).prod (spatialPatchDesignMeasure i d)) := ((cardinalHeadSplit_measurePreserving i (volume.restrict (spatialPatchBox d))).symm).integrable_comp_of_integrable (cardinalWeightDefect_square_integrable i hlam hT)
      rw [fullSpatialPatchDesign_split i _]
      change ∫ z : Covariate d × (SpatialScaleIndex i → Covariate d),
        anchoredCardinalDefect i _ T z.1 z.2 ^ 2
          ∂(volume.restrict _).prod _ ≤ _
      rw [integral_prod _ hj]
      apply (integral_mono_ae hj.integral_prod_left (integrable_const _) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact anchored_cardinal_defect_square_integral_le hd hn i x hx hT)).trans_eq
      simp only [integral_const, measureReal_def, Measure.restrict_apply_univ]
      change volume.real _ * cardinalDefectSquareBudget d n T = _
      rw [spatialPatchBox_real_volume] : ∫ U, cardinalWeightDefect i (spatialInterpolationLambda d) T U ^ 2
      ∂fullSpatialPatchDesign d n ≤ 2 ^ d * cardinalDefectSquareBudget d n T)

theorem centeredCardinalBandMatrix_eq_difference (i lam)
     (hL : 1 ≤ L) (hT : 1 ≤ T) (hLT : L ≤ T)
    (U : Fin n → Covariate d) (β β' : HighFrameIndex d D) :
    centeredCardinalBandMatrix i lam L T U β β' =
      ∫ t, spatialCenteredCardinalMatrix i lam U t β β' ∂spatialScaleMeasure i T -
      ∫ t, spatialCenteredCardinalMatrix i lam U t β β' ∂spatialScaleMeasure i L := setIntegral_sdiff (spatial_scale_domain_isClosed i L).measurableSet
    (spatial_centered_cardinal_matrix_integrable i lam T hT U β β')
    ((by
      intro t ht
      use ht.1
      exact (show spatialScaleLogSum i t ≤ 2 * Real.log L from ht.2).trans
        (by gcongr)))

theorem centeredCardinalBandMatrix_l1_square_measurable (i lam)
     (hL : 1 ≤ L) (hT : 1 ≤ T) (hLT : L ≤ T) :
    Measurable fun U : Fin n → Covariate d => spatialMatrixL1 (centeredCardinalBandMatrix (D := D) i lam L T U) ^ 2 := (Finset.measurable_fun_sum _ fun β _ => Finset.measurable_fun_sum _
    fun β' _ => ((by
      simp_rw [centeredCardinalBandMatrix_eq_difference i lam hL hT hLT]
      exact (continuous_parametric_integral_of_continuous
        (spatial_centered_cardinal_matrix_joint_continuous i lam β β')
        (spatial_scale_domain_isCompact i T hT)).sub
          (continuous_parametric_integral_of_continuous
            (spatial_centered_cardinal_matrix_joint_continuous i lam β β')
            (spatial_scale_domain_isCompact i L hL)) : Continuous fun U => centeredCardinalBandMatrix i lam L T U β β')).measurable.abs).pow_const 2

def cardinalBandSquareBudget (d n L) :=
  ((100 * d) ^ 2 * 16 * spatialScaleIntegralConstant d) ^ (n - 1) *
    L ^ (4 - (d : ℝ)) * (1 + Real.log L) ^ (n - 2)

theorem centeredCardinalBandMatrix_joint_integrable (hd : 5 ≤ d) (hn : 2 ≤ n)
    (i : Fin n) (hL : 1 ≤ L) (hT : 1 ≤ T) (hLT : L ≤ T) :
    Integrable (fun z =>
      spatialMatrixL1 (anchoredCenteredCardinalBandMatrix (D := D) i
        (spatialInterpolationLambda d) L T z.1 z.2) ^ 2)
      ((volume.restrict (spatialPatchBox d)).prod (spatialPatchDesignMeasure i d)) := by
  let f : Covariate d × (SpatialScaleIndex i → Covariate d) → ℝ := fun z =>
    spatialMatrixL1 (anchoredCenteredCardinalBandMatrix (D := D) i
      (spatialInterpolationLambda d) L T z.1 z.2) ^ 2
  have hm : Measurable f := (centeredCardinalBandMatrix_l1_square_measurable
     i _ hL hT hLT).comp (cardinalHeadSplit i).symm.measurable
  have hx : ∀ᵐ x ∂volume.restrict _, x ∈ spatialPatchBox d :=
    ae_restrict_mem measurableSet_Icc
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  use hx.mono fun x hx => anchored_centered_band_matrix_l1_square_integrable i
    (by unfold spatialInterpolationLambda; positivity) hT L x hx
  apply (integrable_const _).mono' hm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  filter_upwards [hx] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp [f]
  exact anchored_centered_band_matrix_l1_square_integral_le hd hn i x hx hL hT

theorem centeredCardinalBandMatrix_full_integrable (hd : 5 ≤ d) (hn : 2 ≤ n)
    (i) (hL : 1 ≤ L) (hT : 1 ≤ T) (hLT : L ≤ T) :
    Integrable (fun U => spatialMatrixL1 (centeredCardinalBandMatrix (D := D) i
      (spatialInterpolationLambda d) L T U) ^ 2) (fullSpatialPatchDesign d n) := (((cardinalHeadSplit_measurePreserving i (volume.restrict (spatialPatchBox d))).symm).integrable_comp_emb (cardinalHeadSplit i).symm.measurableEmbedding).mp
      (centeredCardinalBandMatrix_joint_integrable hd hn i hL hT hLT)

def globalCardinalBandMatrix (lam L T) (U : Fin n → Covariate d)
    (β β' : HighFrameIndex d D) :=
  integratedCardinalMatrix lam T U β β' - integratedCardinalMatrix lam L U β β'

theorem globalCardinalBandMatrix_eq_sum (lam)
     (hL : 1 ≤ L) (hT : 1 ≤ T) (hLT : L ≤ T)
    (U : Fin n → Covariate d) (β β' : HighFrameIndex d D) :
    globalCardinalBandMatrix lam L T U β β' = ∑ i, centeredCardinalBandMatrix i lam L T U β β' := by
  simp [globalCardinalBandMatrix, integratedCardinalMatrix, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (by grind [centeredCardinalBandMatrix_eq_difference])

theorem globalCardinalBandMatrix_square_le_sum (lam)
     (hL : 1 ≤ L) (hT : 1 ≤ T) (hLT : L ≤ T) (U : Fin n → Covariate d) :
    spatialMatrixL1 (globalCardinalBandMatrix (D := D) lam L T U) ^ 2 ≤
      n * ∑ i, spatialMatrixL1 (centeredCardinalBandMatrix (D := D) i lam L T U) ^ 2 := by
  have he : globalCardinalBandMatrix (D := D) lam L T U =
      fun β β' => ∑ i, centeredCardinalBandMatrix i lam L T U β β' := by
    grind [globalCardinalBandMatrix_eq_sum]
  rw [he]
  apply ((sq_le_sq₀ (spatial_matrix_l1_nonnegative _)
    (Finset.sum_nonneg fun i _ => spatial_matrix_l1_nonnegative _)).mpr ((by
      calc
        _ ≤ _ :=
          Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun β' _ => Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          congr! with β
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm : spatialMatrixL1 (fun β β' => ∑ i, (fun i =>
    centeredCardinalBandMatrix (D := D) i lam L T U) i β β') ≤ ∑ i, spatialMatrixL1 ((fun i =>
    centeredCardinalBandMatrix (D := D) i lam L T U) i)))).trans
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) _

theorem globalCardinalBandMatrix_square_integrable (hd : 5 ≤ d) (hn : 2 ≤ n)
     (hL : 1 ≤ L) (hT : 1 ≤ T) (hLT : L ≤ T) :
    Integrable (fun U =>
      spatialMatrixL1 (globalCardinalBandMatrix (D := D) (spatialInterpolationLambda d) L T U) ^ 2)
      (fullSpatialPatchDesign d n) := by
  have hm : Measurable fun U : Fin n → Covariate d =>
      spatialMatrixL1 (globalCardinalBandMatrix (D := D) (spatialInterpolationLambda d) L T U) ^ 2 := by
    exact (Finset.measurable_fun_sum _ fun β _ => Finset.measurable_fun_sum _
      fun β' _ => (integrated_cardinal_band_continuous _ hL hT β β').measurable.abs).pow_const 2
  apply ((integrable_finsetSum Finset.univ fun i _ =>
    centeredCardinalBandMatrix_full_integrable (D := D) hd hn i hL hT hLT).const_mul n).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun U => by
    simpa using globalCardinalBandMatrix_square_le_sum (spatialInterpolationLambda d) hL hT hLT U

theorem globalCardinalBandMatrix_square_integral_le (hd : 5 ≤ d) (hn : 2 ≤ n)
     (hL : 1 ≤ L) (hT : 1 ≤ T) (hLT : L ≤ T) :
    ∫ U, spatialMatrixL1 (globalCardinalBandMatrix (D := D) (spatialInterpolationLambda d) L T U) ^ 2
      ∂fullSpatialPatchDesign d n ≤ n ^ 2 * 2 ^ d * cardinalBandSquareBudget d n L := by
  have hh := integral_mono (globalCardinalBandMatrix_square_integrable hd hn hL hT hLT)
    ((integrable_finsetSum Finset.univ fun i _ =>
    centeredCardinalBandMatrix_full_integrable (D := D) hd hn i hL hT hLT).const_mul n) (globalCardinalBandMatrix_square_le_sum _ hL hT hLT)
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    centeredCardinalBandMatrix_full_integrable hd hn i hL hT hLT] at hh
  apply hh.trans
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (by
      rw [fullSpatialPatchDesign_split i _]
      change ∫ z : Covariate d × (SpatialScaleIndex i → Covariate d),
        spatialMatrixL1 (anchoredCenteredCardinalBandMatrix i
          _ L T z.1 z.2) ^ 2
          ∂(volume.restrict _).prod _ ≤ _
      rw [integral_prod _ (centeredCardinalBandMatrix_joint_integrable hd hn i hL hT hLT)]
      apply (integral_mono_ae (centeredCardinalBandMatrix_joint_integrable (D := D) hd hn i hL hT hLT).integral_prod_left (integrable_const _) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact anchored_centered_band_matrix_l1_square_integral_le hd hn i x hx hL hT)).trans_eq
      simp only [integral_const, measureReal_def, Measure.restrict_apply_univ]
      change volume.real _ * cardinalBandSquareBudget d n L = _
      rw [spatialPatchBox_real_volume] : ∫ U, spatialMatrixL1 (centeredCardinalBandMatrix (D := D) i
      (spatialInterpolationLambda d) L T U) ^ 2 ∂fullSpatialPatchDesign d n ≤
      2 ^ d * cardinalBandSquareBudget d n L)
  convert mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n) using 1 <;> simp <;> ring

def highCardinalRawNumerator (ad bd lam T m D q C a V η U p g w)
    (c : HighFrameIndex d F → ℝ) (y : Fin n → Fin 3) :=
  ∫ᵛ e, highPacketObservable ad bd m n D q C c
    (fun ζ z eps => ∏ i, highCardinalDensityReset ad bd lam U p ζ z eps i)
    (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) e
    ∂<•highPacketSignedMeasure (cardinalSeparatedMeasure d n T) ad bd m n D q C
      (cardinalSeparatedAmplitude lam) -
    η^2 * (∏ i, p i) * ∑ i, w i^2 *
      highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i

theorem highCardinalRawNumerator_eq_alias_defect
    (ad bd lam) (haD : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam)
     (hT : 1 ≤ T) (m D q) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hnD : n ≤ D) (hnF : n ≤ F) (C a V η) (hC : C ≠ 0)
    (U) (hU : ∀ i l, |U i l| ≤ 2)
    (p g w) (hp : ∀ i, p i ∈ Icc ad bd)
    (c : HighFrameIndex d F → ℝ) (y : Fin n → Fin 3) :
    highCardinalRawNumerator ad bd lam T m D q C a V η U p g w c y =
      η^2 * (∏ i, p i) * ∑ i, w i^2 * (integratedCardinalWeight lam T U i-1) *
        highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i +
      (∏ i, p i) * highResponseDefect q C a V η (integratedCardinalMatrix lam T U)
        g w (fun i => highFrameFeature (U i)) c y := by
  letI := cardinal_separated_measure_finite d n hT
  have hm z eps i :
      Measurable fun ζ => highCardinalDensityReset ad bd lam U p ζ z eps i := by
    exact (Finset.measurable_fun_sum _ fun l _ =>
      (cardinal_separated_factor_measurable lam l _).const_mul _).const_mul _ |>.const_add z
  have hb ζ e i :
      |highCardinalDensityReset ad bd lam U p ζ (densityPacketAtom ad bd m n D e).1
        (densityPacketAtom ad bd m n D e).2 i| ≤ bd := by
    have he := densityPacketAtom_mem ad bd hab.le m n D e
    have h := localDensityReset_mem_interval ad bd haD hab n hn _ he.1 _ he.2 p
      (fun i l => cardinalSeparatedFactor lam ζ l (U i)) i (hp i)
      fun l => cardinal_separated_factor_abs_le_one lam ζ l _ (hU i)
    change |localDensityReset ad bd n _ _ p _ i| ≤ _
    grind
  unfold highCardinalRawNumerator
  rw [highPacketSignedMeasure_factor_integral _ ad bd m n D q C _
    (cardinal_separated_amplitude_measurable lam) (cardinal_separated_cost_integrable lam hT) c _
    (by fun_prop)
    _ (pow_nonneg (by linarith) n)
    (fun ζ e => finite_density_product_abs_bound _ bd (by linarith) (by grind))
    _ _ (finePairResponseAtomBound_le q C c _), high_cardinal_packet_action_exact ad bd lam haD hab hlam hT m D q hn hnm hnD C U hU p c,
    integrated_cardinal_response_heat hnF q C a V η lam T hC hT U g w c y]
  simp [mul_sub, sub_mul]
  ring

theorem high_cardinal_alias_abs_bound (lam T a V η bd)
    (hlam : 0 ≤ lam) (ha : 0 < a) (hbd : 0 ≤ bd)
    (U) (p g w : Fin n → ℝ)
    (hp : ∀ i, |p i| ≤ bd) (hw : ∀ i, |w i| ≤ 1)
    (c : HighFrameIndex d F → ℝ)
    (hMass : ∀ i u, 0 ≤ ternaryMass a (coefficientRegression η g w (fun i => highFrameFeature (U i)) c i) V u)
    (y) :
    |η^2 * (∏ i, p i) * ∑ i, w i^2 * (integratedCardinalWeight lam T U i-1) *
      highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i| ≤
      η^2 * bd^n / a^2 * ∑ i, cardinalWeightDefect i lam T U := by
  have hterm i :
      |w i^2 * (integratedCardinalWeight lam T U i-1) *
        highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i| ≤
      cardinalWeightDefect i lam T U * (1/a^2) := by
    have hd := cardinalWeightDefect_mem_unit i hlam T U
    have hw2 : w i^2 ≤ 1 := by simp_all
    rw [abs_mul, abs_mul, abs_sq, abs_sub_comm]
    change w i^2 * |cardinalWeightDefect i lam T U| *
      |highResponseVarianceTerm a V η g w _ c y i| ≤ _
    rw [abs_of_nonneg hd.1]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hw2 hd.1) (high_response_variance_term_abs_bound a V η ha g w _ c hMass y i) (abs_nonneg _)
      (by grind)).trans_eq (by ring)
  have hsum : |∑ i, w i^2 * (integratedCardinalWeight lam T U i-1) *
      highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i| ≤
      ∑ i, cardinalWeightDefect i lam T U * (1/a^2) :=
    (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum (by grind))
  rw [abs_mul, abs_mul, abs_sq]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (finite_density_product_abs_bound p bd hbd hp)
    (sq_nonneg η)) hsum (abs_nonneg _) (by positivity)).trans_eq (by rw [← Finset.sum_mul]; ring)

def cardinalRawAliasCoefficient (n) (bd a η : ℝ) := η^2 * bd^n / a^2

def cardinalRawTaylorCoefficient (n q : ℕ) (bd C a ρ η) :=
  bd^n * highResponseRemainderConstant q C a ρ * n^(2*q+2) * η^(2*q+2)

theorem highCardinalRawNumerator_square_bound_of_chart
    (ad bd lam) (haD : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam)
     (hT : 1 ≤ T) (m D q) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hnD : n ≤ D) (hnF : n ≤ F) (hq : 1 ≤ q)
    (C a V η ρ) (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hηρ : η ≤ ρ/2) (U) (hU : ∀ i l, |U i l| ≤ 2)
    (p g w) (hpD : ∀ i, p i ∈ Icc ad bd)
    (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (c : HighFrameIndex d F → ℝ) (hc : ∑ γ, |c γ| ≤ C⁻¹)
    (hp : ∀ f, |f| ≤ ρ → ∀ u, 0 ≤ ternaryMass a f V u) (y : Fin n → Fin 3) :
    highCardinalRawNumerator ad bd lam T m D q C a V η U p g w c y ^ 2 ≤
      2 * cardinalRawAliasCoefficient n bd a η ^ 2 * (∑ i, cardinalWeightDefect i lam T U)^2 +
      2 * cardinalRawTaylorCoefficient n q bd C a ρ η ^ 2 *
        spatialMatrixL1 (integratedCardinalMatrix (D := F) lam T U)^2 := by
  have hsum : 0 ≤ ∑ i, cardinalWeightDefect i lam T U :=
    Finset.sum_nonneg fun i _ => (cardinalWeightDefect_mem_unit i hlam T U).1
  have hbd : 0 ≤ bd := by linarith
  have hA : 0 ≤ cardinalRawAliasCoefficient n bd a η := by
    unfold cardinalRawAliasCoefficient
    positivity
  have hh := (sq_le_sq₀ (abs_nonneg _) (add_nonneg (by positivity) (mul_nonneg (by
    unfold cardinalRawTaylorCoefficient highResponseRemainderConstant
    have hDer :=
      zero_le_one.trans (highResponseDerivativeBudget_guards a ρ).1
    positivity) (by
    unfold spatialMatrixL1
    positivity)))).mpr ((by
      have hCpos := lt_of_lt_of_le zero_lt_one hC
      have hpabs i : |p i| ≤ bd := by
        grind
      have hMass i u :=
        hp _ ((by
          have hprof := highFrameProfile_abs_le_one C hC _ (hU i) c hc
          have hwη : |η*w i| ≤ η := by
            rw [abs_mul, abs_of_nonneg hη]
            exact (mul_le_mul_of_nonneg_left (hw i) hη).trans_eq (mul_one _)
          have hterm : |η*w i*∑ γ, highFrameFeature (U i) γ * c γ| ≤ η := by
            simpa using (mul_le_mul hwη hprof (abs_nonneg _) hη).trans_eq (mul_one _)
          unfold coefficientRegression
          grind : |coefficientRegression η g w (fun i => highFrameFeature (U i)) c i| ≤ ρ)) u
      have hRem := high_response_defect_abs_bound q hq C a V η ρ hCpos ha hη hρ hηρ
        (integratedCardinalMatrix lam T U) g w _ c y hc hg hw
        (fun v hv i => highFrameProfile_abs_le_one C hC _ (hU i) v hv) hp
      exact highCardinalRawNumerator_eq_alias_defect ad bd lam haD hab hlam hT m D q hn hnm hnD hnF
        C a V η hCpos.ne' U hU p g w hpD c y ▸ (abs_add_le _ _).trans (add_le_add (high_cardinal_alias_abs_bound lam T a V η bd hlam ha (by linarith)
        U p g w hpabs hw c hMass y) (by
        rw [abs_mul]
        exact (mul_le_mul (finite_density_product_abs_bound p bd (by linarith) hpabs) hRem
          (abs_nonneg _) (pow_nonneg (by linarith) n)).trans_eq (by unfold cardinalRawTaylorCoefficient spatialMatrixL1; ring))) : |highCardinalRawNumerator ad bd lam T m D q C a V η U p g w c y| ≤
      cardinalRawAliasCoefficient n bd a η * ∑ i, cardinalWeightDefect i lam T U +
        cardinalRawTaylorCoefficient n q bd C a ρ η * spatialMatrixL1 (integratedCardinalMatrix (D := F) lam T U)))
  rw [sq_abs] at hh
  nlinarith only [hh, sq_nonneg (cardinalRawAliasCoefficient n bd a η * ∑ i, cardinalWeightDefect i lam T U -
    cardinalRawTaylorCoefficient n q bd C a ρ η * spatialMatrixL1 (integratedCardinalMatrix (D := F) lam T U))]

section
open MvPolynomial
theorem finePairCoordinatePolynomial_monomial (l : Fin d) :
    finePairCoordinatePolynomial l = monomial (Finsupp.single l 1) 8 := C_mul_X_eq_monomial

theorem finePairUnitCoefficients_l1_le (d F) :
    ∑ β : HighFrameIndex d F, |highFrameCoefficients 1 β| ≤ 1 :=
  (highFrameCoefficients_sum_abs_le _).trans_eq frameCoefficientL1_one

theorem spatial_matrix_l1_outer (u v : HighFrameIndex d F → ℝ) :
    spatialMatrixL1 (fun β β' => u β * v β') =
      (∑ β, |u β|) * ∑ β, |v β| := by
  simp [spatialMatrixL1, ← Finset.mul_sum, ← Finset.sum_mul]

theorem finePairUnitMatrix_l1_le (d F) :
    spatialMatrixL1 (finePairUnitMatrix d F) ≤ 1 := by
  unfold finePairUnitMatrix
  rw [spatial_matrix_l1_outer]
  simpa using mul_le_mul (finePairUnitCoefficients_l1_le d F)
    (finePairUnitCoefficients_l1_le d F) (by positivity)
    (by simp)

private def finePairMatrixEntryCost [Fintype κ] (A : κ → κ → ℝ) :=
  ∑ i, ∑ j, |A i j|

private theorem fine_pair_entry_cost_sub_le [Fintype κ] (A B : κ → κ → ℝ) :
    finePairMatrixEntryCost (fun i j => A i j - B i j) ≤ finePairMatrixEntryCost A + finePairMatrixEntryCost B := by
  simp [finePairMatrixEntryCost, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum (by grind)

private theorem fine_pair_entry_cost_scalar [Fintype κ] (t) (A : κ → κ → ℝ) :
    finePairMatrixEntryCost (fun i j => t * A i j) = |t| * finePairMatrixEntryCost A := by
  simp [finePairMatrixEntryCost, ← Finset.mul_sum]

private theorem finite_quadratic_matrix_cost [Fintype κ] (d)
    (c0 cs : κ → ℝ) (cl : Fin d → κ → ℝ)
    (h0 : ∑ β, |c0 β| ≤ 1) (hs : ∑ β, |cs β| ≤ 64 * d)
    (hl : ∀ l, ∑ β, |cl l β| ≤ 8) :
    finePairMatrixEntryCost (fun β β' => ∑ l, 2 * cl l β * cl l β' -
      cs β * c0 β' - c0 β * cs β') ≤ 256 * d := by
  let B β β' := ∑ l, 2 * cl l β * cl l β'
  have fine_pair_entry_cost_outer (u v : κ → ℝ) : finePairMatrixEntryCost (fun i j => u i * v j) = (∑ i, |u i|) * ∑ j, |v j| := by simp [finePairMatrixEntryCost, ← Finset.mul_sum, ← Finset.sum_mul]
  have houterS : finePairMatrixEntryCost (fun β β' => cs β * c0 β') ≤ 64 * d := by
    rw [fine_pair_entry_cost_outer]
    exact (mul_le_mul hs h0
      (by positivity) (by positivity)).trans_eq (mul_one _)
  have houterS' : finePairMatrixEntryCost (fun β β' => c0 β * cs β') ≤ 64 * d := by
    rw [fine_pair_entry_cost_outer, mul_comm]
    exact (mul_le_mul hs h0
      (by positivity) (by positivity)).trans_eq (mul_one _)
  have hB : finePairMatrixEntryCost B ≤ 128 * d := by
    have fine_pair_entry_cost_sum_le (A : (Fin d) → κ → κ → ℝ) : finePairMatrixEntryCost (fun i j => ∑ l, A l i j) ≤ ∑ l, finePairMatrixEntryCost (A l) := by
      unfold finePairMatrixEntryCost
      apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum
        fun j _ => Finset.abs_sum_le_sum_abs _ _).trans_eq
      simp_rw [Finset.sum_comm (f := fun j l => |A l _ j|)]
      rw [Finset.sum_comm]
    apply (fine_pair_entry_cost_sum_le _).trans
    calc
      _ ≤ ∑ _l : Fin d, (128 : ℝ) := by
        gcongr with l
        have he : (fun β β' : κ => 2 * cl l β * cl l β') =
            (fun β β' => 2 * (cl l β * cl l β')) := by ring
        rw [he, fine_pair_entry_cost_scalar, fine_pair_entry_cost_outer]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (hl l) (hl l)
          (by positivity) (by simp)) (by simp)).trans_eq (by norm_num)
      _ = _ := by simp; ring
  have hsub : finePairMatrixEntryCost (fun β β' => B β β' - cs β * c0 β') ≤
      finePairMatrixEntryCost B + finePairMatrixEntryCost fun β β' => cs β * c0 β' :=
    by simp [fine_pair_entry_cost_sub_le]
  have hsub' : finePairMatrixEntryCost (fun β β' => B β β' - cs β * c0 β' - c0 β * cs β') ≤
      finePairMatrixEntryCost (fun β β' => B β β' - cs β * c0 β') +
        finePairMatrixEntryCost fun β β' => c0 β * cs β' :=
    by simp [fine_pair_entry_cost_sub_le]
  linarith

theorem finePairDistanceMatrix_l1_le (d F) :
    spatialMatrixL1 (finePairDistanceMatrix d F) ≤ 256 * d :=
  finite_quadratic_matrix_cost d (highFrameCoefficients 1) (highFrameCoefficients (finePairSquarePolynomial d)) (fun l => highFrameCoefficients (finePairCoordinatePolynomial l)) (finePairUnitCoefficients_l1_le d F) (((by
        apply (highFrameCoefficients_sum_abs_le _).trans
        rw [(by
          unfold finePairSquarePolynomial
          simp [finePairCoordinatePolynomial_monomial, pow_two]
          norm_num : finePairSquarePolynomial d = ∑ l : Fin d,
          monomial (Finsupp.single l 1 + Finsupp.single l 1) 64)]
        apply (frameCoefficientL1_sum_monomial_le _ _).trans_eq
        simp
        ring))) ((fun l => (by
        apply (highFrameCoefficients_sum_abs_le _).trans
        rw [finePairCoordinatePolynomial_monomial]
        simp [frameCoefficientL1, MvPolynomial.support_monomial])))
end

section
attribute [local instance] Classical.propDecidable
def finePairEvenSelector (j : ℕ) : ℝ := if j = 0 then 0 else if Even j then 1 else 0

theorem finePairEvenSelector_split (j) :
    finePairEvenSelector j = (if j = 2 then 1 else 0) +
      if 4 ≤ j ∧ Even j then 1 else 0 := by
  grind [finePairEvenSelector]

def finePairTimeSubsetMoment (lo hi) (U : Fin n → Covariate d)
    (S) :=
  ∫ e : ℝ × FinePairFieldMark d,
    e.1 * ∏ i ∈ S, finePairTimeFieldValue e (U i) ∂finePairTimeFieldMeasure d lo hi

section Generic
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Z]

end Generic

def finePairPairAliasAction (ad bd T0 N M q C)
    (U : Fin n → Covariate d) (p : Fin n → ℝ) (c)
    (Φ : (HighFrameIndex d F → ℝ) → ℝ) :=
  ∑ W ∈ Finset.univ.powerset,
    finePairCountCoefficient ad bd M n W.card * (∏ i ∈ W, p i) * (if W.card = 2 then 1 else 0) *
      finePairTimeSubsetMoment T0 N U W * responseMatrixAction q C (finePairDistanceMatrix d F) c Φ

def finePairEvenFieldAction (ad bd T0 N M q C)
    (U : Fin n → Covariate d) (p : Fin n → ℝ) (c)
    (Φ : (HighFrameIndex d F → ℝ) → ℝ) :=
  ∑ W ∈ Finset.univ.powerset,
    finePairCountCoefficient ad bd M n W.card * (∏ i ∈ W, p i) *
      (if 4 ≤ W.card ∧ Even W.card then 1 else 0) *
        finePairTimeSubsetMoment T0 N U W * responseMatrixAction q C (finePairDistanceMatrix d F) c Φ

theorem finePairFineFirstAction_alias_even_field [NeZero d]
    (ad bd T0 N) (ha : 0 < ad) (hab : ad < bd) (M q C U) (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd)
    (c) (Φ : (HighFrameIndex d F → ℝ) → ℝ) :
    finePairFineFirstAction ad bd T0 N M q C U p c Φ =
      finePairPairAliasAction ad bd T0 N M q C U p c Φ +
        finePairEvenFieldAction ad bd T0 N M q C U p c Φ := by
  rw [(by
    have finePairPacket_even_subset_expansion (σ) [IsFiniteMeasure σ] (A) (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ) (ψ : (ℝ × FinePairFieldMark d) → Fin n → ℝ) (hmψ : ∀ i, Measurable fun ζ => ψ ζ i) (hbψ : ∀ ζ i, |ψ ζ i| ≤ 1) : ∫ᵛ e, finePairPacketObservable ad bd M q C c
      (fun ζ z eps => ∏ i, finePairDensityReset ad bd z eps p (ψ ζ) i) Φ e
      ∂<•finePairPacketSignedMeasure σ ad bd M q C A =
      ∑ W ∈ Finset.univ.powerset,
        finePairCountCoefficient ad bd M n W.card * (∏ i ∈ W, p i) * finePairEvenSelector W.card *
          ∫ ζ, (∏ i ∈ W, ψ ζ i) * responseMatrixAction q C (A ζ) c Φ ∂σ := by
      have hm z eps i :
          Measurable fun ζ => finePairDensityReset ad bd z eps p (ψ ζ) i := by
        unfold finePairDensityReset
        fun_prop
      rw [finePairPacketSignedMeasure_factor_integral σ ad bd M q C A hA hcost c _
        (by fun_prop)
        _ (pow_nonneg (by linarith) n) (fun ζ e =>
          finite_density_product_abs_bound _ bd (by linarith)
            (fun i => finePairFieldReset_abs_le ad bd ha hab M p hp ψ hbψ (ζ,e) i))
        Φ _ (finePairResponseAtomBound_le q C c Φ)]
      have hi W :
          Integrable (fun ζ => (∏ i ∈ W, ψ ζ i) * responseMatrixAction q C (A ζ) c Φ) σ := by
        apply (responseMatrixAction_integrable σ q C A (separatedMatrix_entry_integrable σ A hA hcost) c Φ).bdd_mul
          (by fun_prop)
        exact Filter.Eventually.of_forall fun ζ => by
          rw [Real.norm_eq_abs, Finset.abs_prod]
          exact (Finset.prod_le_prod₀ (by simp) (by grind)).trans_eq
            Finset.prod_const_one
      have hsubset ζ :
          ∫ᵛ e, ∏ i, finePairDensityReset ad bd e.1 e.2 p (ψ ζ) i
            ∂<•finePairDensitySignedRule ad bd M =
          ∑ W ∈ Finset.univ.powerset,
            finePairCountCoefficient ad bd M n W.card * ((∏ i ∈ W, p i) * ∏ i ∈ W, ψ ζ i) *
              finePairEvenSelector W.card := by
        simpa only [Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, finePairEvenSelector] using
          finePairDensitySignedRule_product_expansion ad bd M Finset.univ p _
      simp_rw [hsubset]
      have he W ζ :
          finePairCountCoefficient ad bd M n W.card * ((∏ i ∈ W, p i) * ∏ i ∈ W, ψ ζ i) *
            finePairEvenSelector W.card * responseMatrixAction q C (A ζ) c Φ =
          finePairCountCoefficient ad bd M n W.card * (∏ i ∈ W, p i) * finePairEvenSelector W.card *
            ((∏ i ∈ W, ψ ζ i) * responseMatrixAction q C (A ζ) c Φ) := by ring
      simp_rw [Finset.sum_mul, he]
      rw [integral_finsetSum _ (by fun_prop)]
      simp [integral_const_mul]
    rw [finePairFineFirstAction, finePairPacket_even_subset_expansion _ _
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T0 N _)
         (fun ζ i => finePairTimeFieldValue ζ _)
      (fun i => (boundedHyperplaneFieldValue_section_measurable d (U i)).comp measurable_snd)
      fun ζ i => (finePairTimeFieldValue_abs ζ _).le]
    congr with W
    change _ * ∫ e : ℝ × FinePairFieldMark d, (∏ i ∈ W, finePairTimeFieldValue e _) *
      responseMatrixAction q C (fun i j => e.1 * finePairDistanceMatrix d F i j) c Φ
      ∂finePairTimeFieldMeasure d T0 N = _
    simp_rw [responseMatrixAction_scalar_matrix]
    have he e :
        (∏ i ∈ W, finePairTimeFieldValue e (U i)) *
          (e.1 * responseMatrixAction q C (finePairDistanceMatrix d F) c Φ) =
        e.1 * (∏ i ∈ W, finePairTimeFieldValue e (U i)) *
          responseMatrixAction q C (finePairDistanceMatrix d F) c Φ := by ring
    simp_rw [he]
    rw [integral_mul_const]
    unfold finePairTimeSubsetMoment
    ring : finePairFineFirstAction ad bd T0 N M q C U p c Φ =
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
      finePairCountCoefficient ad bd M n W.card * (∏ i ∈ W, p i) * finePairEvenSelector W.card *
        finePairTimeSubsetMoment T0 N U W * responseMatrixAction q C (finePairDistanceMatrix d F) c Φ)]
  simp [finePairEvenSelector_split, finePairPairAliasAction, finePairEvenFieldAction,
    mul_add, add_mul, Finset.sum_add_distrib]

theorem finePairPairAliasAction_zero_selected_count
    (ad bd T0 N) (ha : 0 < ad) (hab : ad < bd) (M q)
    (hn : 3 ≤ n) (hM : n ≤ M) (C U) (p : Fin n → ℝ) (c)
    (Φ : (HighFrameIndex d F → ℝ) → ℝ) :
    finePairPairAliasAction ad bd T0 N M q C U p c Φ = 0 := by
  apply Finset.sum_eq_zero
  intro W _
  by_cases hW : W.card = 2
  · rw [hW, finePairCountCoefficient_two_exact ad bd ha hab M n (by omega) hM]
    grind
  grind

end

def finePairResponseActionBudget (d q : ℕ) (C a ρ) :=
  512 * d * C^2 * (∑ j : Fin _, |responseWeight q j|) * highSeparatedDerivativeBudget a ρ

def finePairDensityCoefficientBudget (ad bd M n) :=
  |finePairDensityPrefactor ad bd| * bd^n *
    Real.cosh ((M+2 : ℕ) * exteriorTau ((ad+bd)/(bd-ad)))

theorem finePairDensityCoefficientBudget_nonneg (ad bd) (hbd : 0 ≤ bd) (M n) :
    0 ≤ finePairDensityCoefficientBudget ad bd M n := by
  unfold finePairDensityCoefficientBudget
  positivity

theorem finePairCountCoefficient_product_bound
    (ad bd) (ha : 0 < ad) (hab : ad < bd) (M)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd) (S) :
    |finePairCountCoefficient ad bd M n S.card * ∏ i ∈ S, p i| ≤
      finePairDensityCoefficientBudget ad bd M n := by
  have hb := ha.trans hab
  have hprod : |∏ i ∈ S, p i| ≤ bd^S.card := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (by simp) (by grind)).trans_eq
      (Finset.prod_const _)
  have hr0 : 0 ≤ (bd-ad)/(4*bd) := by positivity
  have hr1 : (bd-ad)/(4*bd) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith
  have he : |finePairDensityPrefactor ad bd| *
      (bd^(n-S.card) * ((bd-ad)/(4*bd))^S.card) *
      Real.cosh ((M+2 : ℕ)*exteriorTau ((ad+bd)/(bd-ad))) * bd^S.card =
      finePairDensityCoefficientBudget ad bd M n * ((bd-ad)/(4*bd))^S.card := by
    unfold finePairDensityCoefficientBudget
    have hpow : bd^(n-S.card) * bd^S.card = bd^n := by
      rw [← pow_add, Nat.sub_add_cancel (by simpa using Finset.card_le_univ S)]
    grind
  rw [abs_mul]
  apply (mul_le_mul ((by
    have hb := ha.trans hab
    have hterm h :
        |exteriorNode ad bd _ h ^ (n - S.card) *
          (densityMargin ad bd (exteriorNode ad bd (M + 2) h) / bd) ^ S.card| ≤
        bd ^ (n - S.card) * ((bd - ad) / (4 * bd)) ^ S.card := by
      have hz := exteriorNode_mem ad bd hab.le _ h
      have ht := densityMargin_bounds ad bd hab _ hz
      have ht0 := div_nonneg ht.1 hb.le
      have htle : densityMargin ad bd (exteriorNode ad bd _ h) / bd ≤ (bd - ad) / (4 * bd) := (div_le_div_of_nonneg_right ht.2.2.2 hb.le).trans_eq (by ring)
      rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (ha.le.trans hz.1), abs_of_nonneg ht0]
      exact mul_le_mul (pow_le_pow_left₀ (ha.le.trans hz.1) hz.2 _)
        (by gcongr) (by positivity) (by positivity)
    unfold finePairCountCoefficient
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans
    calc
      _ ≤ |finePairDensityPrefactor ad bd| *
          ∑ h : Fin _, |exteriorWeight ad bd (M + 2) h| *
            (bd ^ (n - S.card) * ((bd - ad) / (4 * bd)) ^ S.card) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply Finset.sum_le_sum
        intro h _
        simpa using mul_le_mul_of_nonneg_left (hterm h) (abs_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul, exterior_rule_variation ad bd ha hab _ (by omega)]
        ring : |finePairCountCoefficient ad bd M n S.card| ≤
    |finePairDensityPrefactor ad bd| * (bd ^ (n - S.card) * ((bd - ad) / (4 * bd)) ^ S.card) *
      Real.cosh ((M + 2 : ℕ) * exteriorTau ((ad + bd) / (bd - ad))))) hprod (abs_nonneg _) (by positivity)).trans
  exact he ▸ (mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1)
    (finePairDensityCoefficientBudget_nonneg ad bd hb.le M n)).trans_eq (mul_one _)

section
attribute [local instance] Classical.propDecidable
theorem fine_pair_filtered_sum_abs_bound (s P) [DecidablePred P]
    (c H : I → ℝ) (R B K) (hB : 0 ≤ B)
    (hc : ∀ i ∈ s, |c i| ≤ B) (hR : |R| ≤ K) :
    |∑ i ∈ s, c i * (if P i then 1 else 0) * H i * R| ≤
      B*K * ∑ i ∈ s, if P i then |H i| else 0 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  gcongr with i hi
  by_cases hP : P i
  · simp only [if_pos hP]
    calc
      _ = |c i| * |R| * |H i| := by grind
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (by grind) hR (abs_nonneg _) hB) (abs_nonneg _)
  simp_all

section Actual
variable {d n F : ℕ}

theorem finePairDistance_response_bound_of_chart (q) (hn : 1 ≤ n)
    (C a V η ρ) (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hηρ : η ≤ ρ/2) (U : Fin n → Covariate d) (hU : ∀ i l, |U i l| ≤ 2)
    (g w c y)
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (hp : ∀ f, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) :
    |responseMatrixAction q C (finePairDistanceMatrix d F) c
      fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y| ≤
        finePairResponseActionBudget d q C a ρ * n^2 * η^2 :=
  by
  have hA := finePairDistanceMatrix_l1_le d F
  have hnonneg : 0 ≤ (∑ j : Fin _, |responseWeight q j|) *
      (4 * (((2*ρ+a)/a^2)^2 + 2/a^2) * n^2 * η^2) := by positivity
  exact ((high_response_matrix_all_count_bound q hn C a V η ρ (by positivity) ha hη hρ hηρ
    (finePairDistanceMatrix d F) g w _ c y hc hg hw ((fun v hv i => highFrameProfile_abs_le_one C hC _ (hU i) v hv)) hp).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2*C^2)) hnonneg)).trans_eq (by
    unfold finePairResponseActionBudget highSeparatedDerivativeBudget
    ring)

theorem finePairPairAliasAction_abs_bound_of_chart
    (ad bd T0 N) (haD : 0 < ad) (hab : ad < bd) (M q) (hn : 1 ≤ n)
    (C a V η ρ) (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hηρ : η ≤ ρ/2) (U) (hU : ∀ i l, |U i l| ≤ 2)
    (p g w) (hpD : ∀ i, p i ∈ Icc ad bd)
    (c : HighFrameIndex d F → ℝ) (y)
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (hp : ∀ f, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) :
    |finePairPairAliasAction ad bd T0 N M q C U p c
      fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y| ≤
      finePairDensityCoefficientBudget ad bd M n *
        (finePairResponseActionBudget d q C a ρ * n^2 * η^2) *
          ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
            if W.card = 2 then |finePairTimeSubsetMoment T0 N U W| else 0 := fine_pair_filtered_sum_abs_bound _ _
    _
    _ _ _ _
    (finePairDensityCoefficientBudget_nonneg ad bd (by linarith) M n)
    (fun W _ => finePairCountCoefficient_product_bound ad bd haD hab M p hpD W)
    (finePairDistance_response_bound_of_chart q hn C a V η ρ hC ha hη hρ hηρ U hU g w c y hc hg hw hp)

theorem finePairEvenFieldAction_abs_bound_of_chart
    (ad bd T0 N) (haD : 0 < ad) (hab : ad < bd) (M q) (hn : 1 ≤ n)
    (C a V η ρ) (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hηρ : η ≤ ρ/2) (U) (hU : ∀ i l, |U i l| ≤ 2)
    (p g w) (hpD : ∀ i, p i ∈ Icc ad bd)
    (c : HighFrameIndex d F → ℝ) (y)
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (hp : ∀ f, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) :
    |finePairEvenFieldAction ad bd T0 N M q C U p c
      fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y| ≤
      finePairDensityCoefficientBudget ad bd M n *
        (finePairResponseActionBudget d q C a ρ * n^2 * η^2) *
          ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
            if 4 ≤ W.card ∧ Even W.card then |finePairTimeSubsetMoment T0 N U W| else 0 := fine_pair_filtered_sum_abs_bound _ _
    _
    _ _ _ _
    (finePairDensityCoefficientBudget_nonneg ad bd (by linarith) M n)
    (fun W _ => finePairCountCoefficient_product_bound ad bd haD hab M p hpD W)
    (finePairDistance_response_bound_of_chart q hn C a V η ρ hC ha hη hρ hηρ U hU g w c y hc hg hw hp)

end Actual

end

/-- Scaling each genuine finite coordinate measure scales its product by the cardinal power. -/
theorem spatialPi_const_smul [Fintype J] [MeasurableSpace E]
    (π : Measure E) [SigmaFinite π] (c : ℝ≥0∞) [SigmaFinite (c • π)] :
    Measure.pi (fun _ => c • π) = c^Fintype.card J • Measure.pi fun _ : J => π := by
  classical
  apply Measure.pi_eq
  simp [Finset.prod_mul_distrib]

/-- The actual uniform probability law on the source local cube. -/
def spatialPatchProbability (d) : Measure (Covariate d) :=
  ((2 : ℝ≥0∞)^d)⁻¹ • volume.restrict (spatialPatchBox d)

instance spatialPatchProbability_isProbability (d : ℕ) : IsProbabilityMeasure (spatialPatchProbability d) := by
  constructor
  rw [spatialPatchProbability, Measure.smul_apply, Measure.restrict_apply_univ, spatialPatchBox_volume]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

/-- Genuine factorization of functions of two disjoint iid coordinate pairs. -/
theorem spatialPi_two_pair_functions_factor [Fintype J] [MeasurableSpace E]
    (π) [IsProbabilityMeasure π] (q : Fin 4 ↪ J)
    (F : E × E → ℝ) (hF : Measurable F) :
    ∫ U : J → E, F (U (q 0), U (q 1)) * F (U (q 2), U (q 3))
      ∂Measure.pi (fun _ => π) = (∫ xy, F xy ∂π.prod π)^2 := by
  have hc : iIndepFun (fun j (U : J → E) => U j) (Measure.pi fun _ => π) :=
    iIndepFun_pi (X := fun _ => id) (by fun_prop)
  have hind0 := hc.indepFun_prodMk_prodMk (by fun_prop)
    (q 0) (q 1) (q 2) (q 3)
    (by simp) (by simp)
    (by simp) (by simp)
  have hfm : Measurable fun U : J → E => F (U (q 0), U (q 1)) :=
    by fun_prop
  have hgm : Measurable fun U : J → E => F (U (q 2), U (q 3)) :=
    by fun_prop
  have he := (hind0.comp hF hF).integral_mul_eq_mul_integral hfm.aestronglyMeasurable hgm.aestronglyMeasurable
  simp at he
  have spatialPi_pair_integral (i j) (hij : i ≠ j) : ∫ U : J → E, F (U i, U j) ∂Measure.pi (fun _ => π) = ∫ z, F z ∂π.prod π := by
    have hp : MeasurePreserving (fun U : J → E => (U i, U j))
      (Measure.pi fun _ => π) (π.prod π) := by
      classical
      have spatialPi_projection_preserving (e : (Fin (Nat.succ 0).succ) ↪ J) : MeasurePreserving (fun U : J → E => fun i => U (e i))
        (Measure.pi fun _ => π) (Measure.pi fun _ => π) := by
        have hc : iIndepFun _ (Measure.pi fun _ => π) :=
          iIndepFun_pi (X := fun _ : J => id) (by fun_prop)
        have hs := iIndepFun.precomp e.injective hc
        use by fun_prop
        simpa [(measurePreserving_eval _ _).map_eq] using (iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply _).aemeasurable).mp hs
      convert (measurePreserving_finTwoArrow π).comp (spatialPi_projection_preserving ⟨![i,j], by
        simp_all⟩) using 1
      rfl
    exact (integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ z, F z ∂μ) hp.map_eq)
  rw [spatialPi_pair_integral _ _ (by simp),
    spatialPi_pair_integral _ _ (by simp)] at he
  linarith

def boundedHyperplaneSpatialMoment (d T j)
    (U : Fin j → Covariate d) :=
  ∫ z, ∏ l, boundedHyperplaneFieldValue z (U l) ∂boundedHyperplaneFieldLaw d T

theorem boundedHyperplaneSpatialMoment_abs_le_one (d) [NeZero d]
    (T j U) :
    |boundedHyperplaneSpatialMoment d T j U| ≤ 1 := abs_integral_le_integral_abs.trans_eq (by simp [Finset.abs_prod, boundedHyperplaneFieldValue_abs])

def spatialQuadDistance (q : CellMomentQuadruple j)
    (U : Fin j → Covariate d) :=
  exactEuclideanDistance (U (q.val 0)) (U (q.val 1)) +
    exactEuclideanDistance (U (q.val 2)) (U (q.val 3))

/-- A fixed dimension constant for the actual higher-moment spatial L² estimate. -/
def hyperplaneSpatialMomentConstant (d) :=
  2^d * (1 + spatialExponentialConstant d)

theorem hyperplaneSpatialMomentConstant_positive (d) :
    0 < hyperplaneSpatialMomentConstant d := by
  unfold hyperplaneSpatialMomentConstant
  have := spatialExponentialConstant_nonneg d
  positivity

/-- The paper's higher-moment L² estimate for the genuinely constructed field,
with no spatial-moment or integral bound as a premise. -/
theorem boundedHyperplaneSpatialMoment_L2_le
    (d) [NeZero d] (T) (hT : 0 < T) (j) (hj : 4 ≤ j) :
    Real.sqrt (∫ U : Fin j → Covariate d, boundedHyperplaneSpatialMoment d T j U^2
      ∂Measure.pi fun _ => volume.restrict (spatialPatchBox d)) ≤
      hyperplaneSpatialMomentConstant d^j * j^4 / T^d := by
  let C := spatialExponentialConstant d
  have hC := spatialExponentialConstant_nonneg d
  have hV : 2^(d*j) ≤ ((2 : ℝ)^d)^(2*j) := by
    rw [pow_mul]
    exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
  have hCp : C^2 ≤ (1+C)^(2*j) := by
    calc _ ≤ (1+C)^2 := by linarith
         _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hconstant : 2^(d*j) * C^2 ≤ hyperplaneSpatialMomentConstant d^(2*j) := by
    unfold hyperplaneSpatialMomentConstant
    rw [mul_pow]
    gcongr
  exact Real.sqrt_le_iff.mpr ⟨by positivity [hyperplaneSpatialMomentConstant_positive d], ((by
    have spatialPatchVolume_eq_smulProbability : volume.restrict (spatialPatchBox d) = (2 : ℝ≥0∞)^d • spatialPatchProbability d := by rw [spatialPatchProbability, smul_smul, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_smul]
    let : IsFiniteMeasure ((2 : ℝ≥0∞)^d • spatialPatchProbability d) := by
      rw [← spatialPatchVolume_eq_smulProbability]
      infer_instance
    have he : Measure.pi (fun _ => volume.restrict (spatialPatchBox d)) =
        ((2 : ℝ≥0∞)^d)^j • Measure.pi fun _ : Fin j => spatialPatchProbability d := by
      simpa [spatialPatchVolume_eq_smulProbability] using spatialPi_const_smul (J := Fin j) (spatialPatchProbability d) ((2 : ℝ≥0∞)^d)
    rw [he, integral_smul_measure]
    simp [← pow_mul]
    have boundedHyperplaneSpatialMoment_squared_probability_integral_le : ∫ U : Fin j → Covariate d, boundedHyperplaneSpatialMoment d T j U^2
      ∂Measure.pi (fun _ => spatialPatchProbability d) ≤
      j^8 * (spatialExponentialConstant d / T^d)^2 := by
      classical
      let π := spatialPatchProbability d
      let μ := Measure.pi fun _ : Fin j => π
      let a : ℝ := Fintype.card (CellMomentQuadruple j)
      let E : CellMomentQuadruple j → (Fin j → Covariate d) → ℝ :=
        fun q U => Real.exp (-(T * spatialQuadDistance q U))
      have hem q : Measurable (E q) :=
        (by
          have hm01 : Continuous fun U : Fin j → Covariate d => (U (q.val 0), U (q.val 1)) :=
            by fun_prop
          have hm23 : Continuous fun U : Fin j → Covariate d => (U (q.val 2), U (q.val 3)) :=
            by fun_prop
          exact (exactEuclideanDistance_continuous (d := d).comp hm01).add (exactEuclideanDistance_continuous (d := d).comp hm23) : Continuous (spatialQuadDistance (d := d) q)) |>.const_mul T |>.neg |>.rexp.measurable
      have hei q : Integrable (E q) μ :=
        Integrable.of_bound (by fun_prop) 1
          (Filter.Eventually.of_forall fun U => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hT.le ((add_nonneg (exactEuclideanDistance_nonneg _ _) (exactEuclideanDistance_nonneg _ _))))))
      have hpoint : ∀ᵐ U ∂μ, boundedHyperplaneSpatialMoment d T j U^2 ≤ a * ∑ q, E q U := by
        filter_upwards [(by
          apply ae_all_iff.mpr
          intro l
          exact (measurePreserving_eval _ l).quasiMeasurePreserving.tendsto_ae.eventually
            ((by
              rw [← (by
                ext x
                simp [spatialPatchBox, Pi.le_def, hyperplaneCube, abs_le]
                grind : spatialPatchBox d = hyperplaneCube d)]
              exact (ae_restrict_mem measurableSet_Icc).filter_mono (Measure.ae_smul_measure_le _))) : ∀ᵐ U ∂Measure.pi fun _ : Fin j => spatialPatchProbability d,
          ∀ l, U l ∈ hyperplaneCube d)] with U hU
        have hb := boundedHyperplaneField_higher_moment_envelope d T hT.le j hj U hU
        simp_rw [← exactEuclideanDistance_eq_euclideanNorm] at hb
        change |boundedHyperplaneSpatialMoment d T j U| ≤
          ∑ q : CellMomentQuadruple j, Real.exp (-T / 2 * spatialQuadDistance q U) at hb
        have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun q => Real.exp (-T / 2 * spatialQuadDistance q U))
        have hsq : boundedHyperplaneSpatialMoment d T j U^2 ≤
            (∑ q : CellMomentQuadruple j, Real.exp (-T / 2 * spatialQuadDistance q U))^2 := by
          nlinarith [sq_abs (boundedHyperplaneSpatialMoment d T j U), abs_nonneg (boundedHyperplaneSpatialMoment d T j U)]
        have heq q :
            Real.exp (-T / 2 * spatialQuadDistance q U)^2 = E q U := by
          rw [← Real.exp_nat_mul]
          grind
        grind
      have hpair q : ∫ U, E q U ∂μ ≤ (spatialExponentialConstant d / T^d)^2 := by
        have spatialPi_two_pairs_integral_factor (q : Fin 4 ↪ (Fin j)) : ∫ U : (Fin j) → Covariate d,
          Real.exp (-(T * (exactEuclideanDistance (U (q 0)) (U (q 1)) +
            exactEuclideanDistance (U (q 2)) (U (q 3))))) ∂Measure.pi (fun _ => π) =
          (∫ xy : Covariate d × Covariate d, Real.exp (-(T * exactEuclideanDistance xy.1 xy.2)) ∂π.prod π)^2 := by
          have hpair : Measurable fun xy : Covariate d × Covariate d => Real.exp (-(T*exactEuclideanDistance xy.1 xy.2)) :=
            exactEuclideanDistance_continuous |>.const_mul T |>.neg |>.rexp.measurable
          have he := spatialPi_two_pair_functions_factor π q _ hpair
          simp_rw [← Real.exp_add] at he
          simp_rw [show ∀ a b : ℝ, -(T*a) + -(T*b) = -(T*(a+b)) by grind] at he
          linarith
        rw [show ∫ U, E q U ∂μ =
            (∫ xy : Covariate d × Covariate d, Real.exp _ ∂π.prod π)^2 from
          spatialPi_two_pairs_integral_factor ⟨q.val,q.property⟩]
        have hb : ∫ xy : Covariate d × Covariate d, Real.exp (-(T * exactEuclideanDistance xy.1 xy.2)) ∂π.prod π ≤
          spatialExponentialConstant d / T^d := by
          have hd := (NeZero.pos d)
          have hm :=
            exactEuclideanDistance_continuous (d := d) |>.const_mul T |>.neg |>.rexp.measurable
          have hi : Integrable (fun xy : Covariate d × Covariate d =>
              Real.exp (-(T * exactEuclideanDistance xy.1 xy.2))) (π.prod π) :=
            Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun xy => by
              simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hT.le (exactEuclideanDistance_nonneg _ _))))
          rw [integral_prod _ hi]
          have hb x :=
            (integral_mono_measure (((by
              have hc : ((2 : ℝ≥0∞)^d)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
              intro S
              simpa [spatialPatchProbability] using (mul_le_of_le_one_left (show 0 ≤ (volume.restrict (spatialPatchBox d)) S from zero_le) hc).trans (Measure.restrict_le_self S) : spatialPatchProbability d ≤ volume))) (Filter.Eventually.of_forall fun _ => by positivity)
              (exactEuclideanDistance_exponential_integrable hd hT x)).trans_eq
                (exactEuclideanDistance_exponential_integral hd hT x)
          simpa using
            integral_mono hi.integral_prod_left (integrable_const _) hb
        gcongr
      have ha : 0 ≤ a := Nat.cast_nonneg _
      have hac : a ≤ j^4 := by
        unfold a
        exact_mod_cast (by
          simpa only [Fintype.card_fun, Fintype.card_fin] using
            Fintype.card_subtype_le fun q : Fin 4 → Fin j => Function.Injective q)
      calc
        _ ≤ _ :=
          integral_mono_ae (Integrable.of_bound (((by
            have hm : Measurable fun Uz : (Fin j → Covariate d) × partitionFieldMark _ =>
                ∏ l, boundedHyperplaneFieldValue Uz.2 (Uz.1 l) :=
              Finset.measurable_prod _ fun l _ =>
                (boundedHyperplaneFieldValue_measurable d).comp
                  (measurable_snd.prodMk (by fun_prop))
            exact hm.stronglyMeasurable.integral_prod_right'.measurable : Measurable (boundedHyperplaneSpatialMoment d T j))).pow_const 2).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun U => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            nlinarith [boundedHyperplaneSpatialMoment_abs_le_one d T j U, abs_nonneg (boundedHyperplaneSpatialMoment d T j U),
              sq_abs (boundedHyperplaneSpatialMoment d T j U)])) (by fun_prop) hpoint
        _ = _ := by
          rw [integral_const_mul, integral_finsetSum _ (by fun_prop)]
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hpair q) ha
        _ = a^2 * (spatialExponentialConstant d / T^d)^2 := by simp ; ring
        _ ≤ _ := by
          have hb : a^2 ≤ j^8 := by
            nlinarith
          gcongr
    convert mul_le_mul_of_nonneg_left (boundedHyperplaneSpatialMoment_squared_probability_integral_le) (by positivity : 0 ≤ (2 : ℝ)^(d*j)) using 1; ring : ∫ U : Fin j → Covariate d, boundedHyperplaneSpatialMoment d T j U^2
    ∂Measure.pi (fun _ => volume.restrict (spatialPatchBox d)) ≤
    2^(d*j) * j^8 * (spatialExponentialConstant d / T^d)^2)).trans (by
    convert mul_le_mul_of_nonneg_right hconstant (show 0 ≤ j^8 / (T^d)^2 by positivity) using 1 <;> simp [← pow_mul] <;> ring)⟩

/-- The constructed field moment is jointly Borel in its scale and spatial tuple. -/
theorem boundedHyperplaneSpatialMoment_joint_measurable (d j) [NeZero d] :
    Measurable fun z : ℝ × (Fin j → Covariate d) => boundedHyperplaneSpatialMoment d z.1 j z.2 := by
  let κ : Kernel _ _ := (finePairFieldKernel d).comap (Prod.fst : ℝ × (Fin j → Covariate d) → ℝ) measurable_fst
  have hm : Measurable fun z : (ℝ × (Fin j → Covariate d)) × FinePairFieldMark d =>
      ∏ l, boundedHyperplaneFieldValue z.2 (z.1.2 l) :=
    Finset.measurable_prod _ fun l _ => (boundedHyperplaneFieldValue_measurable d).comp
      (measurable_snd.prodMk (by fun_prop))
  exact hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ).measurable

def fineFieldScaleWeight (d) (T : ℝ) := T / T ^ d

/-- Weighted Cauchy--Schwarz and genuine Fubini exchange for a bounded
jointly Borel spatial moment, integrated over a finite positive scale band. -/
theorem weighted_scale_square_energy_le [MeasurableSpace X]
    (mu : Measure X) [IsFiniteMeasure mu] (d)
    (hlo : 0 < lo) (hK : 0 ≤ K) (F) (hF : Measurable F)
    (hFb : ∀ z, |F z| ≤ 1)
    (hE : ∀ T ∈ Icc lo hi, ∫ x, F (T,x) ^ 2 ∂mu ≤ K ^ 2 / (T ^ d) ^ 2) :
    Integrable (fun x => (∫ T in Icc lo hi, T * F (T,x)) ^ 2) mu ∧
      ∫ x, (∫ T in Icc lo hi, T * F (T,x)) ^ 2 ∂mu ≤
        K ^ 2 * (∫ T in Icc lo hi, fineFieldScaleWeight d T) ^ 2 := by
  let nu : Measure ℝ := volume.restrict (Icc lo hi)
  let W := ∫ T, fineFieldScaleWeight d T ∂nu
  let f := fun z => z.1 * F z
  let g := fun z => z.1 * z.1 ^ d * F z ^ 2
  have hw : Integrable (fineFieldScaleWeight d) nu := ((by
      apply continuousOn_id.div (by fun_prop)
      intro T hT
      exact (pow_pos (hlo.trans_le hT.1) d).ne' : ContinuousOn (fineFieldScaleWeight d) (Icc lo hi))).integrableOn_compact isCompact_Icc
  have hfm : Measurable f := measurable_fst.mul hF
  have hfi : Integrable f (nu.prod mu) :=
    ((continuous_id.continuousOn.integrableOn_compact isCompact_Icc).comp_fst mu).mul_bdd
      hF.aestronglyMeasurable (Filter.Eventually.of_forall fun z => hFb z)
  have hgi : Integrable g (nu.prod mu) := by
    apply (((continuous_id.mul (continuous_pow d)).continuousOn.integrableOn_compact isCompact_Icc).comp_fst mu).mul_bdd (c := 1) (by fun_prop)
    simp_all
  have hcs : ∀ᵐ x ∂mu, (∫ T, f (T,x) ∂nu) ^ 2 ≤ W * ∫ T, g (T,x) ∂nu := by
    filter_upwards [hfi.prod_left_ae, hgi.prod_left_ae] with x hfx hgx
    apply integral_square_le_weight_mass_mul nu _
      _ _ hfx hw hgx
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
      exact div_nonneg (hlo.le.trans hT.1) (pow_nonneg (hlo.le.trans hT.1) _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
      exact mul_nonneg (mul_nonneg (hlo.le.trans hT.1)
        (pow_nonneg (hlo.le.trans hT.1) _)) (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
      have hp : T ^ d ≠ 0 := (pow_pos (hlo.trans_le hT.1) d).ne'
      dsimp [f, g, fineFieldScaleWeight]
      field_simp
      rfl
  have hsi : Integrable (fun x => (∫ T, f (T,x) ∂nu) ^ 2) mu := by
    apply (hgi.integral_prod_right.const_mul W).mono'
      (hfm.stronglyMeasurable.integral_prod_left'.measurable.pow_const 2).aestronglyMeasurable
    simp_all
  have hbound := integral_mono_ae hsi (hgi.integral_prod_right.const_mul W) hcs
  rw [integral_const_mul] at hbound
  rw [(integral_integral_swap hgi).symm] at hbound
  have hfinal := hbound.trans (mul_le_mul_of_nonneg_left (by
    have hm : ∫ T, ∫ x, g (T,x) ∂mu ∂nu ≤ ∫ T, K ^ 2 * fineFieldScaleWeight d T ∂nu := by
      apply integral_mono_ae hgi.integral_prod_left (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
      dsimp [g]
      rw [integral_const_mul]
      have hp := hlo.trans_le hT.1
      apply (mul_le_mul_of_nonneg_left (hE T hT)
        (mul_nonneg hp.le (pow_nonneg hp.le d))).trans_eq
      unfold fineFieldScaleWeight
      field_simp
    exact hm.trans_eq (integral_const_mul _ _)) (integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
    exact div_nonneg (hlo.le.trans hT.1) (pow_nonneg (hlo.le.trans hT.1) _))))
  grind

theorem finePairTimeSubsetMoment_univ_eq [NeZero d]
    (lo hi U) :
    finePairTimeSubsetMoment lo hi U Finset.univ =
      ∫ T in Icc lo hi, T * boundedHyperplaneSpatialMoment d T j U := by
  rw [(by
    rw [finePairTimeSubsetMoment, finePairTimeFieldMeasure_integral d lo hi _
      (((finePairTimeFieldMeasure_fst_integrable d lo hi).mul_bdd
          ((Finset.measurable_fun_prod Finset.univ fun i _ =>
              (boundedHyperplaneFieldValue_section_measurable d _).comp measurable_snd)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun e => by
            rw [Real.norm_eq_abs, (by
              rw [Finset.abs_prod]
              simp [finePairTimeFieldValue_abs] : |∏ i ∈ Finset.univ, finePairTimeFieldValue e (U i)| = 1)]) : Integrable (fun e =>
        e.1 * ∏ i ∈ Finset.univ, finePairTimeFieldValue e (U i)) (finePairTimeFieldMeasure d lo hi)))]
    simp [finePairTimeFieldValue, integral_const_mul] : finePairTimeSubsetMoment lo hi U Finset.univ =
    ∫ T in Icc lo hi, T * ∫ z, ∏ i ∈ Finset.univ, boundedHyperplaneFieldValue z (U i)
      ∂boundedHyperplaneFieldLaw d T)]
  rfl

theorem finePairTimeSubsetMoment_reindex (lo hi)
    (U : Fin k → Covariate d) (S) :
    finePairTimeSubsetMoment lo hi U S =
      finePairTimeSubsetMoment lo hi (spatialSubsetConfiguration S U) Finset.univ := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun e => by
    change e.1 * ∏ i ∈ S, finePairTimeFieldValue e _ =
      e.1 * ∏ j : Fin S.card, finePairTimeFieldValue e _
    rw [(by
      classical
      rw [← Finset.prod_coe_sort S _]
      exact (((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).symm.prod_comp _).symm : ∏ i ∈ S, (finePairTimeFieldValue e) (U i) = ∏ j : Fin S.card, (finePairTimeFieldValue e) (spatialSubsetConfiguration S U j))]

theorem finePairTimeSubsetMoment_measurable [NeZero d] (lo hi S) :
    Measurable fun U : Fin k → Covariate d => finePairTimeSubsetMoment lo hi U S := by
  simp_rw [finePairTimeSubsetMoment_reindex (S := S)]
  exact ((by
    have h : Measurable fun U =>
        ∫ T in Icc lo hi, T * boundedHyperplaneSpatialMoment d T S.card U :=
      (measurable_fst.mul (boundedHyperplaneSpatialMoment_joint_measurable d S.card)).stronglyMeasurable.integral_prod_left'.measurable
    simp_rw [finePairTimeSubsetMoment_univ_eq]
    fun_prop : Measurable fun U : Fin S.card → Covariate d => finePairTimeSubsetMoment lo hi U Finset.univ)).comp (spatialSubsetConfiguration_measurable S)

theorem finePairTimeSubsetMoment_square_integrable [NeZero d]
    (hd : 3 ≤ d) (hlo : 0 < lo) (S) (hS : 4 ≤ S.card) :
    Integrable (fun U => finePairTimeSubsetMoment lo hi U S ^ 2)
      (fullSpatialPatchDesign d k) := by
  simp_rw [finePairTimeSubsetMoment_reindex (S := S)]
  exact spatial_subset_square_integrable_enumerated S
    (fun V => finePairTimeSubsetMoment lo hi V Finset.univ)
    ((by
      let K := hyperplaneSpatialMomentConstant d ^ S.card * S.card ^ 4
      have hK : 0 ≤ K := by positivity [hyperplaneSpatialMomentConstant_positive d]
      have hh := weighted_scale_square_energy_le _ d (hi := hi) hlo hK
        _
        (boundedHyperplaneSpatialMoment_joint_measurable d S.card)
        (fun z => boundedHyperplaneSpatialMoment_abs_le_one d z.1 S.card z.2) fun T hT => by
          have hp := hlo.trans_le hT.1
          have hn : 0 ≤ ∫ U : Fin S.card → Covariate d,
              boundedHyperplaneSpatialMoment d T S.card U ^ 2 ∂fullSpatialPatchDesign d S.card :=
            by positivity
          have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr (boundedHyperplaneSpatialMoment_L2_le d T hp S.card hS)
          change Real.sqrt (∫ U : Fin S.card → Covariate d,
            boundedHyperplaneSpatialMoment d T S.card U ^ 2 ∂fullSpatialPatchDesign d S.card) ^ 2 ≤
              (K / T ^ d) ^ 2 at hs
          simpa [Real.sq_sqrt hn, div_pow] using hs
      simp_rw [finePairTimeSubsetMoment_univ_eq]
      measurability))

theorem finePairTimeSubsetMoment_square_integral_reindex
    (lo hi S) :
    ∫ U : Fin k → Covariate d, finePairTimeSubsetMoment lo hi U S ^ 2
      ∂fullSpatialPatchDesign d k = 2 ^ (d * (k - S.card)) *
        ∫ V : Fin S.card → Covariate d, finePairTimeSubsetMoment lo hi V Finset.univ ^ 2
          ∂fullSpatialPatchDesign d S.card := by
  simp_rw [finePairTimeSubsetMoment_reindex (S := S)]
  exact spatial_subset_square_integral_enumerated S
    fun V => finePairTimeSubsetMoment lo hi V Finset.univ

def fineFieldSubsetEnergyBase (d) :=
  4 * 2 ^ d * hyperplaneSpatialMomentConstant d ^ 2

/-- Any family of higher subsets has the same geometric count envelope;
the concrete even-subset field family is a particular case. -/
theorem finePairTimeSubsetMoment_sum_abs_square_integral_le [NeZero d]
    (hd : 3 ≤ d) (hlo : 0 < lo) (s)
    (hs : ∀ S ∈ s, 4 ≤ S.card) :
    ∫ U : Fin k → Covariate d, (∑ S ∈ s, |finePairTimeSubsetMoment lo hi U S|) ^ 2
      ∂fullSpatialPatchDesign d k ≤
      fineFieldSubsetEnergyBase d ^ k * k ^ 8 * (lo ^ (2 - (d : ℝ))) ^ 2 := by
  classical
  let K := 2 ^ (d * k) * hyperplaneSpatialMomentConstant d ^ (2 * k) *
    k ^ 8 * (lo ^ (2 - (d : ℝ))) ^ 2
  have hK : 0 ≤ K := by
    have hC := (hyperplaneSpatialMomentConstant_positive d).le
    positivity
  have hc : s.card ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by
    have hsub : s ⊆ Finset.univ.powerset := by simp
    simpa using Finset.card_le_card hsub)) 2
  apply ((finite_sum_square_integral_le _ s
    _ K
    (fun S _ => (finePairTimeSubsetMoment_measurable lo hi S).abs)
    fun S hS => by simpa using finePairTimeSubsetMoment_square_integrable hd hlo S (by grind)
    fun S hS => by simpa using (by
      have hc := by
        simpa using Finset.card_le_card (Finset.subset_univ S)
      have hv : 2 ^ (d * (k - S.card)) ≤ (2 : ℝ) ^ (d * k) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d (by simp))
      have hconst : hyperplaneSpatialMomentConstant d ^ (2 * S.card) ≤
          hyperplaneSpatialMomentConstant d ^ (2 * k) :=
        pow_le_pow_right₀ ((by
          unfold hyperplaneSpatialMomentConstant
          have hp : 1 ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          have hc := spatialExponentialConstant_nonneg d
          nlinarith)) (by omega)
      have hj : S.card ^ 8 ≤ (k : ℝ) ^ 8 :=
        by gcongr
      apply ((by
        rw [finePairTimeSubsetMoment_square_integral_reindex]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity [hyperplaneSpatialMomentConstant_positive d])).mpr ((by
          let K := hyperplaneSpatialMomentConstant d ^ S.card * S.card ^ 4
          have hK : 0 ≤ K := by positivity [hyperplaneSpatialMomentConstant_positive d]
          have hh := weighted_scale_square_energy_le _ d (hi := hi) hlo hK
            _
            (boundedHyperplaneSpatialMoment_joint_measurable d S.card)
            (fun z => boundedHyperplaneSpatialMoment_abs_le_one d z.1 S.card z.2) fun T hT => by
              have hp := hlo.trans_le hT.1
              have hn : 0 ≤ ∫ U : Fin S.card → Covariate d,
                  boundedHyperplaneSpatialMoment d T S.card U ^ 2 ∂fullSpatialPatchDesign d S.card :=
                by positivity
              have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr (boundedHyperplaneSpatialMoment_L2_le d T hp S.card (by grind))
              change Real.sqrt (∫ U : Fin S.card → Covariate d,
                boundedHyperplaneSpatialMoment d T S.card U ^ 2 ∂fullSpatialPatchDesign d S.card) ^ 2 ≤
                  (K / T ^ d) ^ 2 at hs
              simpa [Real.sq_sqrt hn, div_pow] using hs
          have hW0 : 0 ≤ ∫ T in Icc lo hi, fineFieldScaleWeight d T := by
            apply integral_nonneg_of_ae
            filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
            exact div_nonneg (hlo.le.trans hT.1) (pow_nonneg (hlo.le.trans hT.1) _)
          have hdR : (3 : ℝ) ≤ d := by simp_all
          have hw : ∫ T in Icc lo hi, fineFieldScaleWeight d T ≤ lo ^ (2 - (d : ℝ)) :=
            ((by
              have hdR : (3 : ℝ) ≤ d := by simp_all
              have hdec : (1 : ℝ) - d < -1 := by linarith
              have he : ∫ T in Icc lo hi, fineFieldScaleWeight d T =
                  ∫ T in Icc lo hi, T ^ (1 - (d : ℝ)) := by
                apply setIntegral_congr_fun measurableSet_Icc
                intro T hT
                have fineFieldScaleWeight_eq_rpow : fineFieldScaleWeight d T = T ^ (1 - (d : ℝ)) := by
                  unfold fineFieldScaleWeight
                  rw [Real.rpow_sub (hlo.trans_le hT.1), Real.rpow_one, Real.rpow_natCast]
                exact fineFieldScaleWeight_eq_rpow
              rw [he]
              apply (integral_mono_measure (Measure.restrict_mono_set volume Icc_subset_Ici_self)
                (by filter_upwards [ae_restrict_mem measurableSet_Ici] with T hT; exact Real.rpow_nonneg (hlo.le.trans hT) _) (by
                change Integrable _ _
                rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
                exact integrableOn_Ioi_rpow_of_lt hdec hlo)).trans_eq
              rw [integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt hdec hlo]
              grind : ∫ T in Icc lo hi, fineFieldScaleWeight d T ≤ lo ^ (2 - (d : ℝ)) / (d - 2))).trans (div_le_self (by positivity) (by linarith))
          have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW0 hw 2) (sq_nonneg K)
          apply Real.sqrt_le_iff.mpr
          use by positivity
          simp_rw [finePairTimeSubsetMoment_univ_eq]
          linarith : Real.sqrt (∫ U : Fin S.card → Covariate d,
          finePairTimeSubsetMoment lo hi U Finset.univ ^ 2 ∂fullSpatialPatchDesign d S.card) ≤
          hyperplaneSpatialMomentConstant d ^ S.card * S.card ^ 4 * lo ^ (2 - (d : ℝ))))
        grind : ∫ U : Fin k → Covariate d, finePairTimeSubsetMoment lo hi U S ^ 2
        ∂fullSpatialPatchDesign d k ≤
        2 ^ (d * (k - S.card)) *
          (hyperplaneSpatialMomentConstant d ^ S.card * S.card ^ 4 * lo ^ (2 - (d : ℝ))) ^ 2)).trans
      have hC := (hyperplaneSpatialMomentConstant_positive d).le
      have h3 := mul_le_mul (mul_le_mul hv hconst (by positivity) (by positivity)) hj (by simp)
        (by positivity)
      convert mul_le_mul_of_nonneg_right h3 (sq_nonneg (lo ^ (2 - (d : ℝ)))) using 1 <;> simp [mul_pow] <;> ring)).trans (mul_le_mul_of_nonneg_right hc hK)).trans_eq
  unfold K fineFieldSubsetEnergyBase
  simp [mul_pow]
  have hfour : 4 ^ k = (2 : ℝ) ^ (k * 2) := by
    rw [show 4 = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, Nat.mul_comm]
  rw [hfour]
  ring

section
attribute [local instance] Classical.propDecidable
theorem finite_sum_abs_square_integrable [MeasurableSpace X]
    (μ : Measure X) (s) (f : I → X → ℝ)
    (hm : ∀ i ∈ s, Measurable (f i))
    (hi : ∀ i ∈ s, Integrable (fun x => f i x ^ 2) μ) :
    Integrable (fun x => (∑ i ∈ s, |f i x|)^2) μ := by
  have hupper : Integrable (fun x => s.card * ∑ i ∈ s, f i x ^ 2) μ :=
    by fun_prop
  apply hupper.mono' (by fun_prop)
  exact Filter.Eventually.of_forall fun x => by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : I => (1 : ℝ)) (fun i => |f i x|)

def finePairEvenActionSpatialBudget (d n M q ad bd C a ρ η T0) :=
  (finePairDensityCoefficientBudget ad bd M n *
    (finePairResponseActionBudget d q C a ρ * n^2 * η^2))^2 *
      fineFieldSubsetEnergyBase d ^ n * n^8 * (T0 ^ (2-(d : ℝ)))^2

end

def cardinalRawSpatialEnergyBudget (d n q bd C a ρ η T) :=
  2 * cardinalRawAliasCoefficient n bd a η ^ 2 *
      (n^2 * 2^d * cardinalDefectSquareBudget d n T) +
    2 * cardinalRawTaylorCoefficient n q bd C a ρ η ^ 2 *
      (n^2 * 2^d *
        ((100*d)^2*16*spatialScaleIntegralConstant d)^(n-1))

end NearlyMinimax
