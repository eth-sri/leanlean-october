module

public import NearlyMinimax.SourceRows
public import NearlyMinimax.FinePairRowSource
public import NearlyMinimax.HigherBandRowSource
public import NearlyMinimax.HighUnionDensityCancellation
public import NearlyMinimax.HighUnionInvariantMass
public import NearlyMinimax.HighUnionTiltedTail
public import NearlyMinimax.HighMassTailScale
public import NearlyMinimax.HighUnionScorePrimitives
public import NearlyMinimax.HighUnionRawFisher
public import NearlyMinimax.HighPriorRisk
public import NearlyMinimax.HighParameterPath
public import NearlyMinimax.HighUnionSourceUniformModel
public import NearlyMinimax.HighUnionObservationGuards
public import NearlyMinimax.TernaryEffectiveInterval
public import NearlyMinimax.ScoreEnergyIntegral
public import NearlyMinimax.HighPathBudget
public import NearlyMinimax.HighMarkedSpatialDesign
public import NearlyMinimax.HighSelectedScoreEnergy
public import NearlyMinimax.AliasTailSummation
public import NearlyMinimax.CardinalProductDesign

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

theorem fullSpatialPatchDesign_real_univ (d n : ℕ) :
    (fullSpatialPatchDesign d n).real univ = (2 : ℝ) ^ (d * n) := by
  simp only [fullSpatialPatchDesign, measureReal_def, Measure.pi_univ,
    Measure.restrict_apply_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  change (volume.real (spatialPatchBox d)) ^ n = _
  rw [spatialPatchBox_real_volume, pow_mul]

theorem high_source_interval_numeric {d : ℕ} (C : ModelConstants d) (M : ℝ)
    (hM : highCenterResolutionThreshold C ≤ M) :
    0 < C.densityLower + 1 / M ∧ C.densityLower + 1 / M < C.densityUpper - 1 / M := by
  have hg := highCenterResolution_guards C M hM
  have hM0 : 0 < M := by linarith [hg.1]
  exact ⟨by linarith [C.densityLower_pos, one_div_pos.mpr hM0],
    by linarith [hg.2, highCenterRadius_pos C, (highCenterRadius_le_margins C).1, (highCenterRadius_le_margins C).2]⟩

def completeSourceRows {d : ℕ} (C : ModelConstants d) (k D M q : ℕ) (Cfr lam ℓ N μ : ℝ) :=
  sourceRowData d k D M q (C.densityLower + 1 / (M : ℝ)) (C.densityUpper - 1 / (M : ℝ)) Cfr lam ℓ N μ

abbrev HighCompleteSourceHistory {d : ℕ} (C : ModelConstants d) (k D M q : ℕ)
    [NeZero k] [LinearOrder (HighWindowLabels d k)] (Cfr lam ell N mu : ℝ) :=
  HistoryMarked (fun i j => j ∈ highNeighborLabels d k i)
    (HighUnionMark (SourceRowMark d D M q (C.densityLower + 1 / (M : ℝ))
      (C.densityUpper - 1 / (M : ℝ)) Cfr lam ell N mu))

theorem HighUnionSourceGuards.restrict {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] {C : ModelConstants d} {M Cfr : ℝ}
    {R : HighUnionRowData d k F I E} (G : HighUnionSourceGuards C M Cfr R)
    (i : I) (hpos : 0 < R.rowMass i) :
    HighUnionSourceGuards C M Cfr (highUnionRowRestrict R i) where
  resolution := G.resolution; frame := G.frame
  row_probability _ := G.row_probability i; mass_nonneg _ := G.mass_nonneg i
  total_positive := by simpa [highRowTotalMass, highUnionRowRestrict] using hpos
  activation_measurable _ := G.activation_measurable i
  activation_bound _ := G.activation_bound i; activation_centered _ := G.activation_centered i
  slope_measurable j _ := G.slope_measurable j i; slope_integrable j x _ := G.slope_integrable j x i
  slope_centered j x _ := G.slope_centered j x i; intercept_measurable _ := G.intercept_measurable i
  intercept_interval _ := G.intercept_interval i; row_reset_interval j _ := G.row_reset_interval j i
  vector_measurable _ := G.vector_measurable i; time_measurable _ := G.time_measurable i
  vector_ball _ := G.vector_ball i; time_interval _ := G.time_interval i

theorem completeSourceRows_guards {d : ℕ} (C : ModelConstants d) [NeZero d]
    (k D M q : ℕ) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (Cfr lam ℓ N μ : ℝ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N) :
    HighUnionSourceGuards C (M : ℝ) Cfr (completeSourceRows C k D M q Cfr lam ℓ N μ) := by
  let a := C.densityLower + 1 / (M : ℝ); let b := C.densityUpper - 1 / (M : ℝ)
  obtain ⟨ha, hab⟩ := high_source_interval_numeric C (M : ℝ) hM
  have hCf : 0 < Cfr := by linarith
  have hcomp (i : SourceRowIndex d D M q a b Cfr lam ℓ N μ) :
      HighUnionSourceGuards C (M : ℝ) Cfr (sourceRowComponent d k D M q a b Cfr lam ℓ N μ i) := by
    cases i with
    | inl p =>
      exact (finePairSourceRows_guards C k D M q hD hq hM Cfr hCfr ℓ N hℓ hℓN).restrict p
        (finePairRowMass_positive d D hD M q hq a b ha hab Cfr hCf ℓ N hℓ hℓN p)
    | inr i =>
      cases i with
      | inl _ =>
        have hpos := singletonRowMass_positive d D q hq a b ha hab Cfr hCf
        let A := fun _ : Unit => finePairUnitMatrix d D
        have hA : ∀ u v, Measurable (fun ζ : Unit => A ζ u v) := fun _ _ => measurable_const
        have hc : Integrable (separatedMatrixCost A) (Measure.dirac ()) := by simp [A]
        exact {
          resolution := hM, frame := hCfr
          row_probability _ := singletonRow_probability d k D q hq a b ha hab Cfr hCf
          mass_nonneg _ := hpos.le
          total_positive := by simpa [highRowTotalMass, sourceRowComponent, singletonRowData, a, b] using hpos
          activation_measurable _ := absoluteActivation_measurable _ _ (highPacketMarkWeight_measurable a b D 1 D q Cfr A hA)
          activation_bound _ := highPacketActivation_bound (Measure.dirac ()) a b D 1 D q Cfr A
          activation_centered _ := highPacketActivation_centered (Measure.dirac ()) a b D 1 D q Cfr A hA hc hpos
          slope_measurable _ _ := (highPacketSlope_measurable a b D 1 D q (fun _ : Unit => fun _ => (1 : ℝ)) fun _ => measurable_const).comp measurable_fst
          slope_integrable _ _ _ := highPacketSlope_integrable (Measure.dirac ()) a b ha hab D 1 D q (by norm_num) Cfr A hA hc hpos
            (fun _ : Unit => fun _ => (1 : ℝ)) (fun _ => measurable_const) fun _ _ => by norm_num
          slope_centered _ _ _ := highPacketAbsoluteLaw_slope_integral_zero (Measure.dirac ()) a b ha hab D 1 D q (by norm_num) Cfr A hA hc hpos
            (fun _ : Unit => fun _ => (1 : ℝ)) (fun _ => measurable_const) fun _ _ => by norm_num
          intercept_measurable _ := highPacketIntercept_measurable a b D 1 D q
          intercept_interval _ e := (densityPacketAtom_mem a b hab.le D 1 D e.2.1).1
          row_reset_interval _ _ e _ v hv := by
            have hh := localDensityReset_mem_interval a b ha hab 1 (by norm_num)
              (densityPacketAtom a b D 1 D e.2.1).1 (densityPacketAtom_mem a b hab.le D 1 D e.2.1).1
              (densityPacketAtom a b D 1 D e.2.1).2 (densityPacketAtom_mem a b hab.le D 1 D e.2.1).2
              (fun _ : Unit => v) (fun _ _ => (1 : ℝ)) () hv fun _ => by norm_num
            convert hh using 1 <;> dsimp [sourceRowComponent, singletonRowData, highPacketSlope, highPacketIntercept, localDensityReset] <;> ring
          vector_measurable _ γ := (measurable_of_countable (fun h : HighPacketMarkIndex (HighFrameIndex d D) D 1 D q => (highResponseMarkAtom Cfr q h.2).2 γ)).comp measurable_snd
          time_measurable _ := (measurable_of_countable (fun h : HighPacketMarkIndex (HighFrameIndex d D) D 1 D q => (highResponseMarkAtom (ι := HighFrameIndex d D) 0 q h.2).1)).comp measurable_snd
          vector_ball _ _ := covarianceAtom_mem_ball Cfr hCf _ _ _ _
          time_interval _ _ := responseNode_mem_unit q _ }
      | inr i =>
        exact higherBandSourceRow_guards C k (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q
          (by have := (higherBandFamily_target_bounds d D M q a b Cfr lam ℓ N μ i).1; omega)
          (M : ℝ) Cfr lam ℓ (higherBandFamilyUpper d ℓ N μ i.val) i.val.2 hM hCfr i.property.1 i.property.2.2.2
  exact {
    resolution := hM, frame := hCfr
    row_probability i := (hcomp i).row_probability (), mass_nonneg i := (hcomp i).mass_nonneg ()
    total_positive := sourceRowTotalMass_positive d k D M q hq a b ha hab Cfr hCf lam ℓ N μ
    activation_measurable i := (hcomp i).activation_measurable ()
    activation_bound i := (hcomp i).activation_bound (), activation_centered i := (hcomp i).activation_centered ()
    slope_measurable j i := (hcomp i).slope_measurable j (), slope_integrable j x i := (hcomp i).slope_integrable j x ()
    slope_centered j x i := (hcomp i).slope_centered j x (), intercept_measurable i := (hcomp i).intercept_measurable ()
    intercept_interval i := (hcomp i).intercept_interval (), row_reset_interval j i := (hcomp i).row_reset_interval j ()
    vector_measurable i := (hcomp i).vector_measurable (), time_measurable i := (hcomp i).time_measurable ()
    vector_ball i := (hcomp i).vector_ball (), time_interval i := (hcomp i).time_interval () }

abbrev SourceRowDensityMark (d D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    SourceRowIndex d D M q a b C lam ℓ N μ → Type
  | .inl p => FinePairRowDensityMark d D M p
  | .inr (.inl _) => Unit × HighDensityMarkIndex D 1 D
  | .inr (.inr i) => HigherBandCarrier d (higherBandFamilyTarget i.val) i.val.2 ×
      HighDensityMarkIndex (higherBandFamilyGuardDegree M i.val) (higherBandFamilyTarget i.val) D

instance sourceRowDensityMark_measurable (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) :
    MeasurableSpace (SourceRowDensityMark d D M q a b C lam ℓ N μ i) := by
  cases i with
  | inl _ => infer_instance
  | inr i => cases i <;> dsimp [SourceRowDensityMark] <;> infer_instance

def sourceRowDensityProj (d D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) →
      SourceRowMark d D M q a b C lam ℓ N μ i → SourceRowDensityMark d D M q a b C lam ℓ N μ i
  | .inl p => finePairRowDensityProj d D M q p
  | .inr (.inl _) => fun e => (e.1, e.2.1)
  | .inr (.inr _) => fun e => (e.1, e.2.1)

def sourceRowDensityLift (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (r : HighResponseMarkIndex (HighFrameIndex d D) q) :
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) →
      SourceRowDensityMark d D M q a b C lam ℓ N μ i → SourceRowMark d D M q a b C lam ℓ N μ i
  | .inl p => finePairRowWithResponse d D M q p r
  | .inr (.inl _) => fun e => (e.1, (e.2, r))
  | .inr (.inr _) => fun e => (e.1, (e.2, r))

theorem sourceRowDensityLift_measurable (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (r : HighResponseMarkIndex (HighFrameIndex d D) q)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) :
    Measurable (sourceRowDensityLift d D M q a b C lam ℓ N μ r i) := by
  cases i with
  | inl p => exact finePairRowWithResponse_measurable d D M q p r
  | inr i => cases i <;> exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

theorem sourceRow_density_projection_slope (d k D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (r : HighResponseMarkIndex (HighFrameIndex d D) q) (j : HighWindowLabels d k)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ)
    (e : SourceRowMark d D M q a b C lam ℓ N μ i) (x : Covariate d) :
    (sourceRowData d k D M q a b C lam ℓ N μ).rowSlope j i e x =
    (sourceRowData d k D M q a b C lam ℓ N μ).rowSlope j i
      (sourceRowDensityLift d D M q a b C lam ℓ N μ r i (sourceRowDensityProj d D M q a b C lam ℓ N μ i e)) x := by
  cases i with | inl p => cases p <;> rfl | inr i => cases i <;> rfl

theorem sourceRow_density_projection_intercept (d k D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (r : HighResponseMarkIndex (HighFrameIndex d D) q)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ)
    (e : SourceRowMark d D M q a b C lam ℓ N μ i) :
    (sourceRowData d k D M q a b C lam ℓ N μ).rowIntercept i e =
    (sourceRowData d k D M q a b C lam ℓ N μ).rowIntercept i
      (sourceRowDensityLift d D M q a b C lam ℓ N μ r i (sourceRowDensityProj d D M q a b C lam ℓ N μ i e)) := by
  cases i with | inl p => cases p <;> rfl | inr i => cases i <;> rfl

theorem sourceRow_density_observable_zero (d : ℕ) [NeZero d] (k D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (hpos : ∀ i, 0 < (sourceRowData d k D M q a b C lam ℓ N μ).rowMass i)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ)
    (H : SourceRowDensityMark d D M q a b C lam ℓ N μ i → ℝ) (hH : Measurable H) (B : ℝ) (hB : ∀ z, ‖H z‖ ≤ B) :
    (∫ e, (sourceRowData d k D M q a b C lam ℓ N μ).rowActivation i e *
      H (sourceRowDensityProj d D M q a b C lam ℓ N μ i e)
      ∂(sourceRowData d k D M q a b C lam ℓ N μ).rowLaw i) = 0 := by
  cases i with
  | inl p => exact finePairRow_density_observable_zero d D M q a b C ℓ N (fun p => hpos (.inl p)) p H hH B hB
  | inr i =>
    cases i with
    | inl _ =>
      exact highPacketAbsoluteLaw_density_observable_zero (Measure.dirac (() : Unit)) a b D 1 D q C
        (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _) (hpos (.inr (.inl ()))) H hH B hB
    | inr i =>
      exact higherBandRow_density_observable_zero d (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val)
        D q a b C lam ℓ (higherBandFamilyUpper d ℓ N μ i.val) i.val.2 i.property.1 (hpos (.inr (.inr i))) H hH B hB

theorem sourceRowMass_positive_actual (d : ℕ) [NeZero d] (k D M q : ℕ)
    (hD : 3 ≤ D) (hq : 1 ≤ q) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (C : ℝ) (hC : 0 < C) (lam ℓ N μ : ℝ) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) :
    0 < (sourceRowData d k D M q a b C lam ℓ N μ).rowMass i := by
  cases i with
  | inl p => exact finePairRowMass_positive d D hD M q hq a b ha hab C hC ℓ N hℓ hℓN p
  | inr i =>
    cases i with
    | inl _ => exact singletonRowMass_positive d D q hq a b ha hab C hC
    | inr i => exact higherBandFamily_mass_positive d k D M q a b C lam ℓ N μ i

theorem completeSourceRows_mass_positive {d k D M q : ℕ} [NeZero d]
    (C : ModelConstants d) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (Cfr lam ℓ N μ : ℝ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    (i : SourceRowIndex d D M q
      (C.densityLower + 1 / (M : ℝ)) (C.densityUpper - 1 / (M : ℝ)) Cfr lam ℓ N μ) :
    0 < (completeSourceRows C k D M q Cfr lam ℓ N μ).rowMass i := by
  obtain ⟨ha, hab⟩ := high_source_interval_numeric C (M : ℝ) hM
  exact sourceRowMass_positive_actual d k D M q hD hq _ _ ha hab Cfr (by linarith) lam ℓ N μ hℓ hℓN i

section CompletePointwise
variable {d k D M q : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (Cfr lam ℓ N μ : ℝ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
include hD hq hM hCfr hℓ hℓN

theorem completeSourcePrior_probability (T : ℝ) (hT : 0 ≤ T)
    (hsmall : T * (highRowTotalMass (completeSourceRows C k D M q Cfr lam ℓ N μ).rowMass /
      highCenterMix C) / historyReferenceRho (3 ^ d) ≤ 1 / (2 + 8 * ((3 ^ d : ℕ) : ℝ) ^ 2))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    IsProbabilityMeasure (historyMarkedPrior (fun i j => j ∈ highNeighborLabels d k i) (3 ^ d) t
      (highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))
      (highUnionActivation (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))) :=
  highUnionSourcePrior_probability C _
    (completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN)
    (completeSourceRows_mass_positive (k := k) C hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN) T hT hsmall t ht

theorem completeSourceMass_prior_law (T : ℝ) (hT : 0 ≤ T)
    (hsmall : T * (highRowTotalMass (completeSourceRows C k D M q Cfr lam ℓ N μ).rowMass /
      highCenterMix C) / historyReferenceRho (3 ^ d) ≤ 1 / (2 + 8 * ((3 ^ d : ℕ) : ℝ) ^ 2))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Measure.map (highUnionSourceMass C (completeSourceRows C k D M q Cfr lam ℓ N μ))
      (historyMarkedPrior (fun i j => j ∈ highNeighborLabels d k i) (3 ^ d) t
        (highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))
        (highUnionActivation (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))) =
    Measure.map (highUnionSourceMass C (completeSourceRows C k D M q Cfr lam ℓ N μ))
      (historyMarkedReference (fun i j => j ∈ highNeighborLabels d k i) (3 ^ d)
        (highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))) := by
  let a := C.densityLower + 1 / (M : ℝ); let b := C.densityUpper - 1 / (M : ℝ)
  let R := completeSourceRows C k D M q Cfr lam ℓ N μ
  have G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  have hpos := completeSourceRows_mass_positive (k := k) C hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  let β₀ : HighFrameIndex d D := ⟨fun _ => 0, by simp⟩
  let r₀ : HighResponseMarkIndex (HighFrameIndex d D) q := ((β₀, β₀), (false, false), 0)
  exact highUnionSourceMass_prior_law_of_append_annihilation C R G hpos T hT hsmall
    (highUnionSourceMass_append_indicator_zero_of_density_projection C R G hpos
      (SourceRowDensityMark d D M q a b Cfr lam ℓ N μ) (sourceRowDensityProj d D M q a b Cfr lam ℓ N μ)
      (sourceRowDensityLift d D M q a b Cfr lam ℓ N μ r₀) (sourceRowDensityLift_measurable d D M q a b Cfr lam ℓ N μ r₀)
      (sourceRow_density_projection_slope d k D M q a b Cfr lam ℓ N μ r₀)
      (sourceRow_density_projection_intercept d k D M q a b Cfr lam ℓ N μ r₀)
      (sourceRow_density_observable_zero d k D M q a b Cfr lam ℓ N μ hpos)) t ht

theorem completeSourceMass_prior_tilted_tail (hk : 2 ≤ k) (T : ℝ) (hT : 0 ≤ T)
    (hsmall : T * (highRowTotalMass (completeSourceRows C k D M q Cfr lam ℓ N μ).rowMass /
      highCenterMix C) / historyReferenceRho (3 ^ d) ≤ 1 / (2 + 8 * ((3 ^ d : ℕ) : ℝ) ^ 2))
    (n : ℕ) (epsilon : ℝ)
    (hepsilon : 8 * highHistoryMassParameter d k C.densityLower C.densityUpper * (n : ℝ) ≤ epsilon)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (massPowerTilt
      (historyMarkedPrior (fun i j => j ∈ highNeighborLabels d k i) (3 ^ d) t
        (highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C))
        (highUnionActivation (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C)))
      (highUnionSourceMass C (completeSourceRows C k D M q Cfr lam ℓ N μ)) n).real
      {h | epsilon < |highUnionSourceMass C (completeSourceRows C k D M q Cfr lam ℓ N μ) h - 1|} ≤
      2 * Real.exp (-epsilon ^ 2 / (8 * highHistoryMassParameter d k C.densityLower C.densityUpper)) := by
  have G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  rw [massPowerTilt_abs_event_eq_of_massLaw _ _ _ (highUnionSourceMass_measurable C _ G) n
    (completeSourceMass_prior_law C hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN T hT hsmall t ht) epsilon]
  exact highUnionSourceMass_reference_tilted_tail C _ G hk n epsilon hepsilon

set_option backward.isDefEq.respectTransparency true in
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend in
theorem completeSourceDensity_product_zero (j : HighWindowLabels d k)
    (h : HighCompleteSourceHistory C k D M q Cfr lam ℓ N μ) (n : ℕ) (x : Fin n → Covariate d) :
    (∫ e, highUnionActivation (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C) e *
      ∏ i, highUnionSourceResetDensity C (completeSourceRows C k D M q Cfr lam ℓ N μ)
        j h e (x i) ∂highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C)) = 0 := by
  let a := C.densityLower + 1 / (M : ℝ); let b := C.densityUpper - 1 / (M : ℝ)
  let R := completeSourceRows C k D M q Cfr lam ℓ N μ
  have G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  have hpos := completeSourceRows_mass_positive (k := k) C hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  let β₀ : HighFrameIndex d D := ⟨fun _ => 0, by simp⟩
  let r₀ : HighResponseMarkIndex (HighFrameIndex d D) q := ((β₀, β₀), (false, false), 0)
  let Fobs : HighUnionMark (SourceRowMark d D M q a b Cfr lam ℓ N μ) → ℝ := fun e => ∏ i, highUnionSourceResetDensity C R j h e (x i)
  have hF : Measurable Fobs := Finset.measurable_fun_prod _ fun i _ =>
    (highUnionSourceResetDensity_measurable C R G j h).comp (measurable_id.prodMk measurable_const)
  have hFb (e) : ‖Fobs e‖ ≤ C.densityUpper ^ n := by
    simpa only [Real.norm_eq_abs, Fobs] using finite_density_product_abs_bound
      (fun i => highUnionSourceResetDensity C R j h e (x i)) C.densityUpper
      (by linarith [C.one_lt_densityUpper]) (fun i => highUnionSourceResetDensity_abs_le C R G j h e (x i))
  change (∫ e, highUnionActivation R (highCenterMix C) e * Fobs e ∂highUnionLaw R (highCenterMix C)) = 0
  rw [highUnionSource_bounded_action C R G hpos Fobs hF (C.densityUpper ^ n) hFb]
  refine Finset.sum_eq_zero fun i _ => ?_
  let Hi : SourceRowDensityMark d D M q a b Cfr lam ℓ N μ i → ℝ :=
    fun z => Fobs (Sum.inl ⟨i, sourceRowDensityLift d D M q a b Cfr lam ℓ N μ r₀ i z⟩)
  have hHi : Measurable Hi := hF.comp (measurable_inl.comp ((rowSigmaMk_measurable i).comp
    (sourceRowDensityLift_measurable d D M q a b Cfr lam ℓ N μ r₀ i)))
  have he (e : SourceRowMark d D M q a b Cfr lam ℓ N μ i) : Fobs (Sum.inl ⟨i, e⟩) = Hi (sourceRowDensityProj d D M q a b Cfr lam ℓ N μ i e) := by
    refine Finset.prod_congr rfl fun l _ => ?_
    unfold highUnionSourceResetDensity highUnionSourceDensity
    rw [highUnionSourceState_append, highUnionSourceState_append]
    change (if x l ∈ highTorusPatch d k j then R.rowSlope j i e (x l) * _ + R.rowIntercept i e else _) =
      (if x l ∈ highTorusPatch d k j then R.rowSlope j i (sourceRowDensityLift d D M q a b Cfr lam ℓ N μ r₀ i
        (sourceRowDensityProj d D M q a b Cfr lam ℓ N μ i e)) (x l) * _ +
        R.rowIntercept i (sourceRowDensityLift d D M q a b Cfr lam ℓ N μ r₀ i
          (sourceRowDensityProj d D M q a b Cfr lam ℓ N μ i e)) else _)
    dsimp only [R, completeSourceRows]
    rw [sourceRow_density_projection_slope d k D M q a b Cfr lam ℓ N μ r₀ j i e (x l),
      sourceRow_density_projection_intercept d k D M q a b Cfr lam ℓ N μ r₀ i e]
  exact (integral_congr_ae (Filter.Eventually.of_forall fun e => congrArg _ (he e))).trans
    (sourceRow_density_observable_zero d k D M q a b Cfr lam ℓ N μ hpos i Hi hHi (C.densityUpper ^ n) fun _ => hFb _)

end CompletePointwise

def highCompleteSourceSaddleCoefficient {d : ℕ} (C : ModelConstants d) : ℝ :=
  lowerSaddleCoefficient C.smoothness d (densityIntervalExponent C.densityLower C.densityUpper)

def highCompleteSourceSaddleTheta {d : ℕ} (C : ModelConstants d) : ℝ :=
  lowerSaddleTheta C.smoothness d (densityIntervalExponent C.densityLower C.densityUpper)

def highCompleteSourceSaddleTail {d : ℕ} (C : ModelConstants d) (Cω cm : ℝ) (n : ℕ) : ℝ :=
  lowerSaddleExceptionalTail d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω
    (cm ^ 2 / (8 * highHistoryMassMomentConstant d C.densityLower C.densityUpper)) n

def completeSourceSaddleRows {d : ℕ} (C : ModelConstants d) (q : ℕ) (Cfr lam Cω x : ℝ) :=
  let m := highCompleteSourceSaddleCoefficient C; let theta := highCompleteSourceSaddleTheta C
  completeSourceRows C (lowerSaddleGrid d m theta Cω x) (lowerSaddleD d m x) (lowerSaddleM m x) q Cfr lam
    (lowerAliasCutoff C.smoothness d m theta Cω (densityIntervalExponent C.densityLower C.densityUpper + 1)
      (shrunkDensityExponent C.densityLower C.densityUpper) x)
    (lowerSaddleN C.smoothness d m theta Cω (shrunkDensityExponent C.densityLower C.densityUpper) x)
    (lowerSaddleMu d m theta Cω x)

def completeSourceSaddleActivity {d : ℕ} (C : ModelConstants d) (q : ℕ) (Cfr lam Cω x : ℝ) : ℝ :=
  highRowTotalMass (completeSourceSaddleRows C q Cfr lam Cω x).rowMass / highCenterMix C

def completeSourceSaddleActivityConstant {d : ℕ} (C : ModelConstants d) (q : ℕ) (Cfr lam : ℝ) : ℝ :=
  sourceSaddleActivityConstant d q C.densityLower C.densityUpper Cfr lam / highCenterMix C

theorem completeSourceSaddleActivityConstant_pos {d : ℕ} (C : ModelConstants d) (q : ℕ) (Cfr lam : ℝ) :
    0 < completeSourceSaddleActivityConstant C q Cfr lam :=
  div_pos (sourceSaddleActivityConstant_positive d q _ _ _ _ C.densityLower_pos
    (C.densityLower_lt_one.trans C.one_lt_densityUpper)) (highCenterMix_mem C).1

attribute [local irreducible] sourceRowData highRowTotalMass in
theorem completeSourceSaddleActivity_eventually_bound {d : ℕ} [NeZero d]
    (C : ModelConstants d) (hs : 1 < C.smoothness) (hd : 4 * C.smoothness < (d : ℝ))
    (q : ℕ) (Cfr lam Cω : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      completeSourceSaddleActivity C q Cfr lam Cω x ≤
        completeSourceSaddleActivityConstant C q Cfr lam *
          lowerSaddleActivity C.smoothness d (highCompleteSourceSaddleCoefficient C)
            (highCompleteSourceSaddleTheta C) Cω (shrunkDensityExponent C.densityLower C.densityUpper) x := by
  filter_upwards [sourceSaddleTotalMass_eventually_bound d q C.smoothness C.densityLower C.densityUpper Cfr lam Cω hs hd
    C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper)] with x hx
  let m := highCompleteSourceSaddleCoefficient C; let theta := highCompleteSourceSaddleTheta C
  let M := lowerSaddleM m x; let D := lowerSaddleD d m x; let k := lowerSaddleGrid d m theta Cω x
  let N := lowerSaddleN C.smoothness d m theta Cω (shrunkDensityExponent C.densityLower C.densityUpper) x
  let ell := lowerAliasCutoff C.smoothness d m theta Cω (densityIntervalExponent C.densityLower C.densityUpper + 1)
    (shrunkDensityExponent C.densityLower C.densityUpper) x
  let mu := lowerSaddleMu d m theta Cω x
  have hmass : highRowTotalMass (completeSourceSaddleRows C q Cfr lam Cω x).rowMass =
      sourceSaddleTotalMass d k q C.smoothness C.densityLower C.densityUpper Cfr lam Cω x := by
    dsimp only [completeSourceSaddleRows, completeSourceRows, sourceSaddleTotalMass,
      m, theta, M, D, k, N, ell, mu, highCompleteSourceSaddleCoefficient, highCompleteSourceSaddleTheta]
    exact @congrArg (ℝ × ℝ) ℝ (C.densityLower + 1 / (M : ℝ), C.densityUpper - 1 / (M : ℝ))
      (C.densityLower + (M : ℝ)⁻¹, C.densityUpper - (M : ℝ)⁻¹)
      (fun z => highRowTotalMass (sourceRowData d k D M q z.1 z.2 Cfr lam ell N mu).rowMass)
      (by simp only [one_div])
  have h := div_le_div_of_nonneg_right (hmass.trans_le (hx k)) (highCenterMix_mem C).1.le
  exact (show completeSourceSaddleActivity C q Cfr lam Cω x ≤ _ from h).trans_eq (by
    dsimp only [completeSourceSaddleActivityConstant, lowerSaddleActivity,
      highCompleteSourceSaddleCoefficient, highCompleteSourceSaddleTheta]; ring)

theorem completeSourceSaddle_eta_eq {d : ℕ} (C : ModelConstants d) (Cω cf x : ℝ) :
    cf * (lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω x : ℝ) ^ (-C.smoothness) =
      lowerSaddleEta C.smoothness d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω cf x := by
  unfold lowerSaddleEta lowerSaddleH
  rw [Real.inv_rpow (lowerSaddleGrid_positive _ _ _ _ _).le, Real.rpow_neg (lowerSaddleGrid_positive _ _ _ _ _).le]

theorem completeSourceSaddle_inverse_volume {d : ℕ} (C : ModelConstants d) (Cω x : ℝ) :
    (lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω x : ℝ) ^ d =
      (lowerSaddleH d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω x) ^ (-(d : ℝ)) := by
  unfold lowerSaddleH; rw [Real.rpow_neg (inv_nonneg.mpr (Nat.cast_nonneg _)), Real.rpow_natCast, inv_pow, inv_inv]

theorem eventually_completeSourceSaddle_parameters {d : ℕ} [NeZero d]
    (C : ModelConstants d) (hs : 1 < C.smoothness) (hd : 4 * C.smoothness < (d : ℝ))
    {cf eta0 cm : ℝ} (_hcf : 0 < cf) (heta0 : 0 < eta0) (hcm : 0 < cm) (Cω : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      let m := highCompleteSourceSaddleCoefficient C; let theta := highCompleteSourceSaddleTheta C
      let k := lowerSaddleGrid d m theta Cω x; let M := lowerSaddleM m x; let D := lowerSaddleD d m x
      let N := lowerSaddleN C.smoothness d m theta Cω (shrunkDensityExponent C.densityLower C.densityUpper) x
      let ell := lowerAliasCutoff C.smoothness d m theta Cω (densityIntervalExponent C.densityLower C.densityUpper + 1)
        (shrunkDensityExponent C.densityLower C.densityUpper) x
      4 ≤ k ∧ 3 ≤ D ∧ highCenterResolutionThreshold C ≤ (M : ℝ) ∧ 0 < ell ∧ ell < N ∧
      cf * (k : ℝ) ^ (-C.smoothness) ≤ eta0 ∧
      8 * highHistoryMassParameter d k C.densityLower C.densityUpper * x ≤ cm / (M : ℝ) ∧
      1 ≤ lowerSaddleActivity C.smoothness d m theta Cω (shrunkDensityExponent C.densityLower C.densityUpper) x := by
  let m := highCompleteSourceSaddleCoefficient C; let theta := highCompleteSourceSaddleTheta C
  let tau := densityIntervalExponent C.densityLower C.densityUpper
  have hab := C.densityLower_lt_one.trans C.one_lt_densityUpper
  have htau : 0 < tau := densityIntervalExponent_pos C.densityLower_pos hab
  have hm : 0 < m := lowerSaddleCoefficient_pos hs hd htau
  have htheta : 0 < theta := lowerSaddleTheta_pos hs hd htau
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨_, _, hcontrol⟩ := exists_actual_lowerExponentControl C.densityLower_pos hab
  filter_upwards [(tendsto_natCast_atTop_iff.mp (lowerSaddleGrid_tendsto_atTop hd0 hm htheta Cω)).eventually (eventually_ge_atTop 4),
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_ge_atTop (max (highCenterResolutionThreshold C) 3)),
    (lowerSaddleN_tendsto_atTop hs hd hm htheta hcontrol Cω).eventually (eventually_ge_atTop (1 : ℝ)),
    (lowerSaddleEta_tends_zero C.smoothness_pos hd0 hm htheta Cω cf).eventually (gt_mem_nhds heta0),
    eventually_highHistoryMass_saddle_guard (NeZero.pos d) hm htheta hcm Cω C.densityLower C.densityUpper hab,
    (lowerSaddleM_nat_tendsto_atTop hm).eventually hcontrol] with x hk hM hN heta heps htauMx
  dsimp only
  have hM3 : (3 : ℝ) ≤ lowerSaddleM m x := (le_max_right _ _).trans hM
  have hD : 3 ≤ lowerSaddleD d m x := by
    have hceil := Nat.le_ceil (((d : ℝ) + 8) / 4 * (lowerSaddleM m x : ℝ))
    exact_mod_cast (show (3 : ℝ) ≤ lowerSaddleD d m x by dsimp only [lowerSaddleD]; nlinarith)
  have hDpos : (0 : ℝ) < lowerSaddleD d m x := by exact_mod_cast (by omega : 0 < lowerSaddleD d m x)
  have hcut : Real.exp (-(tau + 1) * (lowerSaddleD d m x : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hell : 0 < lowerAliasCutoff C.smoothness d m theta Cω (tau + 1) (shrunkDensityExponent C.densityLower C.densityUpper) x :=
    mul_pos (lowerSaddleN_positive _ _ _ _ _ _ _) (Real.exp_pos _)
  have hellN : lowerAliasCutoff C.smoothness d m theta Cω (tau + 1) (shrunkDensityExponent C.densityLower C.densityUpper) x <
      lowerSaddleN C.smoothness d m theta Cω (shrunkDensityExponent C.densityLower C.densityUpper) x := by
    unfold lowerAliasCutoff; simpa only [mul_one] using mul_lt_mul_of_pos_left hcut (lowerSaddleN_positive _ _ _ _ _ _ _)
  have hB : 1 ≤ lowerSaddleActivity C.smoothness d m theta Cω (shrunkDensityExponent C.densityLower C.densityUpper) x :=
    one_le_mul_of_one_le_of_one_le (by nlinarith only [hN])
      (Real.one_le_exp_iff.mpr (mul_nonneg (htau.le.trans htauMx.1) (Nat.cast_nonneg _)))
  exact ⟨hk, hD, (le_max_left _ _).trans hM, hell, hellN, (completeSourceSaddle_eta_eq C Cω cf x).trans_le heta.le, heps.2, hB⟩

end NearlyMinimax
