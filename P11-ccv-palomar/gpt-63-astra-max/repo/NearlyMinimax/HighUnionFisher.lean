module

public import NearlyMinimax.HighDesignScoreTransfer
public import NearlyMinimax.CompleteSourceRows
public import NearlyMinimax.HighPriorRisk

@[expose] public section

noncomputable section
set_option maxHeartbeats 2000000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
attribute [local instance] Classical.propDecidable

namespace NearlyMinimax

section
/-! Exact global likelihood-score decomposition for the actual complete
marked source. The squared window partition counts the variance correction once. -/

set_option backward.isDefEq.respectTransparency false

theorem highLocalFieldWithout_update (d k D : ℕ) [NeZero k] (η : ℝ)
    (c : HighWindowLabels d k → HighFrameIndex d D → ℝ)
    (j : HighWindowLabels d k) (u : HighFrameIndex d D → ℝ) (x : Covariate d) :
    highLocalFieldWithout η (Function.update c j u) j x =
      highLocalFieldWithout η c j x := by
  unfold highLocalFieldWithout
  apply congrArg (fun v : ℝ => η*v)
  apply Finset.sum_congr rfl
  grind

theorem highFrameField_update_coefficientRegression {d k D n : ℕ} [NeZero k] (hk : 4 ≤ k)
    {η : ℝ} {c : HighWindowLabels d k → HighFrameIndex d D → ℝ}
    {j : HighWindowLabels d k} {u : HighFrameIndex d D → ℝ}
    {x : Fin n → Covariate d} :
    coefficientRegression η (fun i => highLocalFieldWithout η c j (x i))
      (fun i => highPeriodicTensor j (x i))
      (fun i => highLocalFrameFeature j (x i)) u =
      fun i => highFrameField d k η (fun l => highFramePolynomial (Function.update c j u l)) (x i) := by
  simpa only [Function.update_self, highLocalFieldWithout_update] using highFrameField_coefficientRegression hk η (Function.update c j u) j x

section ActualSource
variable {d k D : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] [NeZero k] [LinearOrder (HighWindowLabels d k)]
  (C : ModelConstants d) (R : HighUnionRowData d k D I E)

theorem highUnionSourceRegression_append (n : ℕ) (hk : 4 ≤ k) (η : ℝ)
    (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E))
    (e : HighUnionMark E) (x : Fin n → Covariate d) :
    coefficientRegression η
      (fun i => highLocalFieldWithout η (highUnionSourceState C R h).2 j (x i))
      (fun i => highPeriodicTensor j (x i))
      (fun i => highLocalFrameFeature j (x i))
      (highUnionResponseReset R e ((highUnionSourceState C R h).2 j)) =
      fun i => highUnionSourceRegression C R η
        (historyMarkedAppend
          (fun {_ _} h => highNeighborLabels_symmetric h) j (h,e)) (x i) := by
  unfold highUnionSourceRegression
  have highUnionSourceState_append_coefficients :
      (highUnionSourceState C R (historyMarkedAppend
        (fun {_ _} h => highNeighborLabels_symmetric h) j (h,e))).2 =
        Function.update (highUnionSourceState C R h).2 j
          (highUnionResponseReset R e ((highUnionSourceState C R h).2 j)) := by
    rw [highUnionSourceState_append]
    rfl
  rw [highUnionSourceState_append_coefficients]
  exact highFrameField_update_coefficientRegression hk

/-- The true local score, evaluated on the actual canonical history and
its actual appended reset states. -/
def highUnionSourceLocalScore {n : ℕ} (a V η : ℝ)
    (h : HistoryMarked (fun i j => j ∈ @highNeighborLabels d k i) (HighUnionMark E))
    (x : Fin n → Covariate d) (j : HighWindowLabels d k) (y : Fin n → Fin 3) : ℝ :=
  highFrameMarkedScore
    (fun _ => highUnionLaw R (highCenterMix C))
    (fun _ => highUnionActivation R (highCenterMix C)) a V η
    (fun i => highUnionSourceDensity C R h (x i))
    (fun l e i => highUnionSourceDensity C R
      (historyMarkedAppend
        (fun {_ _} h => highNeighborLabels_symmetric h) l (h,e)) (x i))
    (fun l e => highUnionResponseReset R e ((highUnionSourceState C R h).2 l))
    (highUnionSourceState C R h).2 x j y

theorem highUnionSourceAppendLikelihoodAction_eq_responseAction {n : ℕ} (hk : 4 ≤ k)
    {a V η : ℝ} (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E))
    (x : Fin n → Covariate d) (y : Fin n → Fin 3) :
    highAppendLikelihoodAction
      (fun {_ _} h => highNeighborLabels_symmetric h)
      (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C)) a V (highUnionSourceDensity C R) (highUnionSourceRegression C R η) j h (x,y) =
    highMarkedResponseAction (highUnionLaw R (highCenterMix C))
      (highUnionActivation R (highCenterMix C)) a V η
      (fun e i => highUnionSourceDensity C R
        (historyMarkedAppend
          (fun {_ _} h => highNeighborLabels_symmetric h) j (h,e)) (x i))
      (fun e => highUnionResponseReset R e ((highUnionSourceState C R h).2 j))
      (fun i => highLocalFieldWithout η (highUnionSourceState C R h).2 j (x i))
      (fun i => highPeriodicTensor j (x i))
      (fun i => highLocalFrameFeature j (x i)) y := by
  unfold highAppendLikelihoodAction highMarkedResponseAction
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun e => by
    dsimp only
    unfold highRawSampleLikelihood
    rw [Finset.prod_mul_distrib]
    unfold highResponseProduct
    rw [highUnionSourceRegression_append C R n hk η j h e x]
    ring

end ActualSource
end

section
/-! Genuine Borel reset primitives for the canonical full-union source. -/

set_option backward.isDefEq.respectTransparency true

attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

variable {d k D : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (R : HighUnionRowData d k D I E)
    {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)

section
variable (j : HighWindowLabels d k)
  (h : HistoryMarked (fun i j => j ∈ @highNeighborLabels d k i) (HighUnionMark E))
  (e : HighUnionMark E)

/-- The actual density after appending the mark at the given window. -/
def highUnionSourceResetDensity
    (x : Covariate d) : ℝ :=
  highUnionSourceDensity C R (historyMarkedAppend
    (fun {_ _} h => highNeighborLabels_symmetric h) j (h,e)) x

/-- The actual reset coefficient vector at the selected window. -/
def highUnionSourceResetCoefficient : HighFrameIndex d D → ℝ :=
  highUnionResponseReset R e ((highUnionSourceState C R h).2 j)

end

include G in
theorem highUnionSourceDensity_coarse_interval
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E))
    (x : Covariate d) : C.densityLower ≤ highUnionSourceDensity C R h x ∧
      highUnionSourceDensity C R h x ≤ C.densityUpper := by
  have hb := highUnionSourceDensity_interval C R G h x
  have hM : 0 < M := by linarith [(highCenterResolution_guards C G.resolution).1]
  constructor <;> linarith [hb.1,hb.2,one_div_pos.mpr hM]

include G in
theorem highUnionSourceResetDensity_measurable (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E)) :
    Measurable (Function.uncurry (highUnionSourceResetDensity C R j h)) := by
  letI : StandardBorelSpace (HighUnionMark E) := highUnionMark_standardBorel
  exact (highUnionSourceDensity_joint_measurable C R G).comp (((historyMarkedAppend_measurable (E := HighUnionMark E)
    (fun {_ _} h => highNeighborLabels_symmetric h) j).comp
      (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)

include G in
theorem highUnionSourceResetDensity_abs_le {j : HighWindowLabels d k}
    {h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E)}
    (e : HighUnionMark E) (x : Covariate d) :
    |highUnionSourceResetDensity C R j h e x| ≤ C.densityUpper := by
  have hb := highUnionSourceDensity_coarse_interval C R G
    (historyMarkedAppend
      (fun {_ _} h => highNeighborLabels_symmetric h) j (h,e)) x
  rw [highUnionSourceResetDensity,abs_of_nonneg (C.densityLower_pos.le.trans hb.1)]
  order

include G in
theorem highUnionSourceResetCoefficient_measurable (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E))
    (γ : HighFrameIndex d D) :
    Measurable (fun e => highUnionSourceResetCoefficient C R j h e γ) := by
  unfold highUnionSourceResetCoefficient highUnionResponseReset coefficientReset
  exact (measurable_const.sub (highUnionResponseTime_measurable R G.time_measurable)).mul
    measurable_const |>.add ((highUnionResponseTime_measurable R G.time_measurable).mul
      (highUnionResponseVector_measurable R G.vector_measurable γ))

theorem highUnionSourceResetDensity_outside (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E))
    (e : HighUnionMark E) (x : Covariate d) (hx : x ∉ highTorusPatch d k j) :
    highUnionSourceResetDensity C R j h e x = highUnionSourceDensity C R h x :=
  highUnionSourceDensity_append_of_not_mem hx
end

section
/-! Genuine canonical-source Fisher integrability and spatial factorial
energy from actual local numerator envelopes under the original sample law. -/

set_option backward.isDefEq.respectTransparency true

attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
  highUnionSourceRegression highHistoryLikelihoodScore highSampleIndexKernel

variable {d k D : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (R : HighUnionRowData d k D I E)
    {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
    (hpos : ∀ i, 0 < R.rowMass i)

def highUnionSourceRawNumerator (r : ℕ) (a V η : ℝ)
    (h : HistoryMarked (fun i j => j ∈ @highNeighborLabels d k i) (HighUnionMark E))
    (j : HighWindowLabels d k) (x : Fin r → Covariate d) (y : Fin r → Fin 3) : ℝ :=
  highMarkedSampleNumerator r (highUnionLaw R (highCenterMix C))
    (highUnionActivation R (highCenterMix C)) a V η (highUnionSourceDensity C R h)
    (highUnionSourceResetDensity C R j h) (highUnionSourceResetCoefficient C R j h)
    (highLocalFieldWithout η (highUnionSourceState C R h).2 j)
    (highPeriodicTensor j) (fun x => highLocalFrameFeature j x)
    ((highUnionSourceState C R h).2 j) x y

include G hpos in
/-- The genuine sample-kernel score has square integrability and the
original factorial spatial budget, derived from local raw numerators. -/
theorem highUnionSource_sample_fisher_bound {n : ℕ} (hk : 4 ≤ k)
    {a V η cMass : ℝ} (ha : a ≠ 0) (hcMass : 0 < cMass)
    (hq : ∀ h x y, cMass ≤ ternaryMass a (highUnionSourceRegression C R η h x) V y)
    (hDensity : ∀ j h (x : Fin n → Covariate d),
      (∫ e, highUnionActivation R (highCenterMix C) e *
        ∏ i, highUnionSourceResetDensity C R j h e (x i) ∂highUnionLaw R (highCenterMix C)) = 0)
    {h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E)}
    {H : HighWindowLabels d k → (r : ℕ) → (Fin r → Covariate d) → ℝ}
    (hH : ∀ j r, Integrable (H j r) (Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d))))
    (hH0 : ∀ j r u, 0 ≤ H j r u)
    (hdom : ∀ j r x, (∀ i, x i ∈ highTorusPatch d k j) →
      selectedRawSquareEnergy (highUnionSourceRawNumerator C R r a V η h j) x ≤
        H j r (@highPatchProductChart _ d k j x)) :
    let hp := highUnionSourceDensity_joint_measurable C R G
    let hF := highUnionSourceRegression_joint_measurable C R G η
    let S := highHistoryLikelihoodScore (dependent := fun i j => j ∈ @highNeighborLabels d k i)
      (fun {_ _} h => @highNeighborLabels_symmetric d k _ _ h)
      (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C))
      n a V η (highUnionSourceDensity C R) (highUnionSourceRegression C R η) h
    Integrable (fun z => S z ^ 2)
      (highSampleIndexKernel n a V (p := highUnionSourceDensity C R) (F := highUnionSourceRegression C R η) hp hF h) ∧
    (∫ z, S z ^ 2 ∂highSampleIndexKernel n a V
      (p := highUnionSourceDensity C R) (F := highUnionSourceRegression C R η) hp hF h) ≤
      (3 ^ d : ℕ) * ∑ j : HighWindowLabels d k, ∑ r ∈ Finset.range (n + 1),
        ((n : ℝ) * highFixedScoreDenominator C.densityLower cMass * (2 / (k : ℝ)) ^ d) ^ r /
          (r.factorial : ℝ) * ∫ u, H j r u
            ∂Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d)) := by
  letI : StandardBorelSpace (HighUnionMark E) := highUnionMark_standardBorel
  letI := highUnionSourceLaw_probability C R G
  let π := highUnionLaw R (highCenterMix C)
  let act := highUnionActivation R (highCenterMix C)
  let p := highUnionSourceDensity C R
  let F := highUnionSourceRegression C R η
  have hp : Measurable (Function.uncurry p) := highUnionSourceDensity_joint_measurable C R G
  have hF : Measurable (Function.uncurry F) := highUnionSourceRegression_joint_measurable C R G η
  have ham := highUnionActivation_measurable R G.activation_measurable (highCenterMix C)
  let c := (highUnionSourceState C R h).2
  let Fh := highFrameField d k η (fun l => highFramePolynomial (c l))
  have hFh_eq : F h = Fh := by
    simp only [F,Fh,c]
    funext x
    unfold highUnionSourceRegression
    rfl
  have hreg (j : HighWindowLabels d k) (e : HighUnionMark E) (x : Covariate d) (y : Fin 3) :
      highMarkedResponseMass a V η (@highLocalFieldWithout d k D _ η c j)
        (@highPeriodicTensor d k j) (fun x => @highLocalFrameFeature _ _ k j x)
        (highUnionSourceResetCoefficient C R j h e) x y =
      ternaryMass a (F (historyMarkedAppend
        (dependent := fun i j => j ∈ @highNeighborLabels d k i)
        (fun {_ _} h => @highNeighborLabels_symmetric d k _ _ h) j (h,e)) x) V y := by
    unfold highMarkedResponseMass
    exact congrArg (fun t : ℝ => ternaryMass a t V y)
      (congrFun (highUnionSourceRegression_append C R 1 hk η j h e (fun _ => x)) 0)
  have hs := @high_frame_complete_design_spatial_series _ _ d k D n _ hk
    (fun _ => π) _ (fun _ => act) (fun _ => ham) (fun _ => Integrable.of_bound ham.aestronglyMeasurable
        (highRowTotalMass R.rowMass / highCenterMix C)
        (Filter.Eventually.of_forall (fun e => by simpa only [Real.norm_eq_abs] using
          (highUnionSourceActivation_bound C R G hpos e))))
    a V η C.densityLower C.densityUpper cMass ha C.densityLower_pos
    (by linarith [C.one_lt_densityUpper]) hcMass (p h) hp.of_uncurry_left
    (highUnionSourceDensity_coarse_interval C R G h)
    (fun j => highUnionSourceResetDensity C R j h)
    (fun j => highUnionSourceResetDensity_measurable C R G j h)
    (fun j => highUnionSourceResetDensity_abs_le C R G (j := j) (h := h))
    (fun j => highUnionSourceResetDensity_outside C R j h)
    (fun j => highUnionSourceResetCoefficient C R j h)
    (fun j => highUnionSourceResetCoefficient_measurable C R G j h) c
    (by
      change ∀ x y, cMass ≤ ternaryMass a (Fh x) V y
      intro x y
      rw [← hFh_eq]
      bound) (by
      grind) (fun j x => hDensity j h x) H hH hH0 hdom
  have he : highSampleIndexKernel n a V (F := F) hp hF h =
      (Measure.pi (fun _ : Fin n => highNormalizedDesignLaw (p h))).compProd
        (@responseSampleIndexKernel _ _ n a V Fh (highFrameField_contDiff d k η _).continuous.measurable) := by
    have hd := high_normalized_design_probability hp.of_uncurry_left C.densityLower_pos
      (Filter.Eventually.of_forall (highUnionSourceDensity_coarse_interval C R G h))
    have hm := C.densityLower_pos.trans_le
      (highRawDensityMass_mem_Icc hp.of_uncurry_left C.densityLower_pos
        (Filter.Eventually.of_forall (highUnionSourceDensity_coarse_interval C R G h))).1
    rw [highSampleIndexKernel_apply]
    simpa only [hFh_eq,highSampleReference,highNormalizedDesignLaw] using (highSample_index_density hp.of_uncurry_left hF.of_uncurry_left hd
        (fun x => C.densityLower_pos.le.trans (highUnionSourceDensity_coarse_interval C R G h x).1)
        hm (fun x y => hcMass.le.trans (hq h x y))).symm
  have hS : highHistoryLikelihoodScore
      (fun {_ _} h => highNeighborLabels_symmetric h) π act n a V η p F h =
      highFrameFullMarkedScore n (fun _ => π) (fun _ => act) a V η (p h)
        (fun j => highUnionSourceResetDensity C R j h)
        (fun j => highUnionSourceResetCoefficient C R j h) c := by
    funext z
    obtain ⟨x,y⟩ := z
    change
      highHistoryLikelihoodScore
        (fun {_ _} h => highNeighborLabels_symmetric h)
        (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C))
        n a V η (highUnionSourceDensity C R) (highUnionSourceRegression C R η) h (x,y) =
        ∑ j, highUnionSourceLocalScore C R a V η h x j y
    simp only [highUnionSourceLocalScore, highFrameMarkedScore]
    rw [highMarkedLocalScore_sum_of_partition
      (hreg := fun j => highFrameField_coefficientRegression hk η
        (highUnionSourceState C R h).2 j x)
      (hpartition := fun i => highPeriodicTensor_sq_partition (by omega))]
    unfold highHistoryLikelihoodScore highHistoryLikelihoodDerivative
    simp_rw [highUnionSourceAppendLikelihoodAction_eq_responseAction C R hk]
    unfold highRawSampleLikelihood highRawSampleVarianceDerivative highUnionSourceRegression
    rw [Finset.prod_mul_distrib]
    grind
  dsimp only
  rw [hS,he]
  exact hs
end

section
/-! The genuine spatial factorial budget yields joint raw Fisher
integrability and the mass-normalized energy for the actual source prior. -/

set_option backward.isDefEq.respectTransparency true

attribute [local irreducible] highUnionSourceDensity highUnionSourceRegression highUnionSourceState
  historyMarkedAppend highRawSampleLikelihood massPowerNormalizer

/-- Exact spatial factorial series in the original normalized experiment. -/
def highSourceSpatialSeries {d k : ℕ} (n : ℕ) [NeZero k] (pMinus cMass : ℝ)
    (H : HighWindowLabels d k → (r : ℕ) → (Fin r → Covariate d) → ℝ) : ℝ :=
  (3^d : ℕ)*∑ j : HighWindowLabels d k, ∑ r ∈ Finset.range (n+1),
    ((n : ℝ)*highFixedScoreDenominator pMinus cMass*(2/(k : ℝ))^d)^r /
      (r.factorial : ℝ)*∫ u, H j r u
        ∂Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d))

variable {d k D : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (R : HighUnionRowData d k D I E)
    {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
    (hpos : ∀ i, 0 < R.rowMass i)

include G hpos in
theorem highUnionSource_raw_fisher_bound
    (ν : Measure (HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E)))
    [IsProbabilityMeasure ν] (n : ℕ) (hk : 4 ≤ k)
    (a V η cMass : ℝ) (ha : a ≠ 0) (hcMass : 0 < cMass)
    (hq : ∀ h x y, cMass ≤ ternaryMass a (highUnionSourceRegression C R η h x) V y)
    (hDensity : ∀ j h (x : Fin n → Covariate d),
      (∫ e, highUnionActivation R (highCenterMix C) e *
        ∏ i, highUnionSourceResetDensity C R j h e (x i) ∂highUnionLaw R (highCenterMix C)) = 0)
    (H : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E) →
      HighWindowLabels d k → (r : ℕ) → (Fin r → Covariate d) → ℝ)
    (hH : ∀ h j r, Integrable (H h j r)
      (Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d))))
    (hH0 : ∀ h j r u, 0 ≤ H h j r u)
    (hdom : ∀ h j r x, (∀ i, x i ∈ highTorusPatch d k j) →
      selectedRawSquareEnergy (highUnionSourceRawNumerator C R r a V η h j) x ≤
        H h j r (highPatchProductChart j x))
    (B : ℝ) (hB : 0 ≤ B)
    (hbudget : ∀ h, highSourceSpatialSeries n C.densityLower cMass (H h) ≤ B) :
    let D := highHistoryLikelihoodDerivative
      (fun {_ _} h => highNeighborLabels_symmetric h)
      (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C))
      n a V η (highUnionSourceDensity C R) (highUnionSourceRegression C R η)
    let L := fun h => highRawSampleLikelihood n a V
      (highUnionSourceDensity C R h) (highUnionSourceRegression C R η h)
    let m := fun h => highRawDensityMass (highUnionSourceDensity C R h)
    Integrable (fun z => D z.1 z.2 ^ 2 / L z.1 z.2) (ν.prod (highSampleReference d n)) ∧
    (massPowerNormalizer ν m n)⁻¹ *
      (∫ z, D z.1 z.2 ^ 2 / L z.1 z.2 ∂ν.prod (highSampleReference d n)) ≤ B := by
  letI : StandardBorelSpace (HighUnionMark E) := highUnionMark_standardBorel
  letI := highUnionSourceLaw_probability C R G
  let p := highUnionSourceDensity C R
  let F := highUnionSourceRegression C R η
  have hp := highUnionSourceDensity_joint_measurable C R G
  have hF := highUnionSourceRegression_joint_measurable C R G η
  have hs (h) := highUnionSource_sample_fisher_bound C R G hpos hk ha hcMass
    hq hDensity (hH h) (hH0 h) (hdom h)
  have hj := high_raw_joint_fisher_integrable_bound ν a V hp hF C.densityLower_pos
    (highUnionSourceDensity_coarse_interval C R G) (fun h x y => hcMass.trans_le (hq h x y))
      (highHistoryLikelihoodDerivative_measurable
        (highUnionActivation_measurable R G.activation_measurable _) n a V η p F hp hF) hB
    (fun h => by simpa only [highHistoryLikelihoodScore] using (hs h).1)
    (fun h => by
      have hb0 := hbudget h
      unfold highSourceSpatialSeries at hb0
      have hb := (hs h).2.trans hb0
      bound)
  have hG :=
    massPowerNormalizer_pos ν (highRawDensityMass_joint_measurable hp) n C.densityLower_pos
      (fun h => highRawDensityMass_mem_Icc hp.of_uncurry_left C.densityLower_pos
        (Filter.Eventually.of_forall (highUnionSourceDensity_coarse_interval C R G h)))
  refine ⟨hj.1, ?_⟩
  apply LE.le.trans_eq (mul_le_mul_of_nonneg_left hj.2 (inv_nonneg.mpr hG.le))
  grind
end

section
/-! Actual response-coordinate elimination makes every appended density
product annihilate under the full source activation, at every sample count. -/

set_option backward.isDefEq.respectTransparency true

attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

theorem highUnionSourceResetDensity_product_zero_of_density_projection
    {d k F : ℕ} [NeZero k] [LinearOrder (HighWindowLabels d k)]
    {I : Type*} [Fintype I] {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)] (C : ModelConstants d)
    (R : HighUnionRowData d k F I E) {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
    (hpos : ∀ i, 0 < R.rowMass i)
    (D : I → Type*) [∀ i, MeasurableSpace (D i)]
    (project : (i : I) → E i → D i) (lift : (i : I) → D i → E i)
    (hlift : ∀ i, Measurable (lift i))
    (hSlope : ∀ j i e x, R.rowSlope j i e x = R.rowSlope j i (lift i (project i e)) x)
    (hIntercept : ∀ i e, R.rowIntercept i e = R.rowIntercept i (lift i (project i e)))
    (hRowZero : ∀ i, ∀ H : D i → ℝ, Measurable H → ∀ L : ℝ,
      (∀ z, ‖H z‖ ≤ L) → (∫ e, R.rowActivation i e * H (project i e) ∂(R.rowLaw i)) = 0)
    (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E))
    (n : ℕ) (x : Fin n → Covariate d) :
    (∫ e, highUnionActivation R (highCenterMix C) e *
      ∏ i, highUnionSourceResetDensity C R j h e (x i) ∂highUnionLaw R (highCenterMix C)) = 0 := by
  let Fobs := fun e => ∏ i, highUnionSourceResetDensity C R j h e (x i)
  have hF : Measurable Fobs := Finset.measurable_fun_prod _ (fun i _ =>
    (highUnionSourceResetDensity_measurable C R G j h).comp (measurable_id.prodMk measurable_const))
  have hFb (e : HighUnionMark E) : ‖Fobs e‖ ≤ C.densityUpper^n := by
    simpa only [Real.norm_eq_abs,Fobs] using finite_density_product_abs_bound
      (by linarith [C.one_lt_densityUpper])
      (fun i => highUnionSourceResetDensity_abs_le C R G e (x i))
  have hp (i : I) (e : E i) (z : Covariate d) :
      highUnionSourceResetDensity C R j h (Sum.inl ⟨i,e⟩) z =
      highUnionSourceResetDensity C R j h (Sum.inl ⟨i,lift i (project i e)⟩) z := by
    unfold highUnionSourceResetDensity highUnionSourceDensity
    change (highUnionSourceState C R _).1 z = (highUnionSourceState C R _).1 z
    rw [highUnionSourceState_append,highUnionSourceState_append]
    change (if z ∈ highTorusPatch d k j then R.rowSlope j i e z * _ + R.rowIntercept i e else _) =
      (if z ∈ highTorusPatch d k j then R.rowSlope j i (lift i (project i e)) z * _ +
        R.rowIntercept i (lift i (project i e)) else _)
    rw [hSlope j i e z,hIntercept i e]
  have hrow (i : I) : (∫ e, R.rowActivation i e * Fobs (Sum.inl ⟨i,e⟩) ∂(R.rowLaw i)) = 0 := by
    let Hi : D i → ℝ := fun z => Fobs (Sum.inl ⟨i,lift i z⟩)
    calc
      _ = _ :=
        integral_congr_ae (Filter.Eventually.of_forall (fun e => congrArg _ (by
            apply Finset.prod_congr rfl
            intro l _
            exact hp i e (x l))))
      _ = 0 := hRowZero i Hi
        (hF.comp
          (measurable_inl.comp ((rowSigmaMk_measurable i).comp (hlift i)))) (C.densityUpper^n) (fun z => hFb _)
  change (∫ e, highUnionActivation R (highCenterMix C) e * Fobs e ∂highUnionLaw R (highCenterMix C)) = 0
  rw [highUnionSource_bounded_action C G hpos Fobs hF hFb]
  simp [*]

end

section
/-! Genuine exceptional-mass tails of the complete singleton/pair/higher
row prior, specialized to the actual rounded lower saddle. The deterministic
envelope is fixed before the extension domain and all source times. -/

set_option backward.isDefEq.respectTransparency false

section Pointwise
variable {d k D M q : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (Cfr lam ell N mu : ℝ) (hCfr : 1 ≤ Cfr) (hell : 0 < ell) (hellN : ell < N)
include hD hq hM hCfr hell hellN

end Pointwise

variable {d : ℕ} (C : ModelConstants d)

/-- The fixed canonical source coefficient; it depends only on model constants. -/
def highCompleteSourceSaddleCoefficient : ℝ :=
  lowerSaddleCoefficient C.smoothness d (densityIntervalExponent C.densityLower C.densityUpper)

def highCompleteSourceSaddleTheta : ℝ :=
  lowerSaddleTheta C.smoothness d (densityIntervalExponent C.densityLower C.densityUpper)

/-- The actual geometric envelope for the complete-row tilted bad mass. -/
def highCompleteSourceSaddleTail (Cω cm : ℝ) (n : ℕ) : ℝ :=
  lowerSaddleExceptionalTail d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω
    (cm^2/(8*highHistoryMassMomentConstant d C.densityLower C.densityUpper)) n
end

section
/-! The true complete source, canonical reset law and local spatial
numerators imply the original minimax path lower bound uniformly over
extension domains. Mass-law invariance, exceptional tails, model legality
and all score/path assumptions are conclusions of the actual construction. -/

set_option backward.isDefEq.respectTransparency true

attribute [local irreducible] highUnionSourceDensity highUnionSourceRegression highUnionSourceState
  historyMarkedPrior massPowerNormalizer highRawDensityMass highMarginalRealScore highRealSampleKernel

abbrev HighCompleteSourceHistory {d : ℕ} (C : ModelConstants d) (k D M q : ℕ)
    [NeZero k] [LinearOrder (HighWindowLabels d k)] (Cfr lam ell N mu : ℝ) :=
  HistoryMarked (fun i j => j ∈ @highNeighborLabels d k i)
    (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/(M : ℝ))
      (C.densityUpper-1/(M : ℝ)) Cfr lam ell N mu))
end

section
/-! Flexible complete-source path and cost bounds. A requested fixed frame
threshold is imposed before the extension domain and statistical parameters. -/

set_option backward.isDefEq.respectTransparency true

attribute [local irreducible] highUnionSourceDensity highUnionSourceRegression highUnionSourceState
  historyMarkedPrior massPowerNormalizer highRawDensityMass highMarginalRealScore highRealSampleKernel

variable {d : ℕ} [NeZero d] {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C)
  (CfrMin : ℝ)

/-- All constants imposing model legality and the response floor are fixed
before the extension domain and every statistical parameter. The only energy
inputs are genuine raw local numerator envelopes and their factorial sum. -/
theorem highCompleteSource_minimax_path_bound_uniform_above :
    ∃ Cfr eta0 : ℝ, 1 ≤ Cfr ∧ CfrMin ≤ Cfr ∧ 0 < eta0 ∧
      ∀ U : ExtensionDomain d, ∀ k D M q : ℕ,
      ∀ (_ : NeZero k) (_ : LinearOrder (HighWindowLabels d k)),
      ∀ hk : 4 ≤ k, ∀ hD : 3 ≤ D, ∀ hq : 1 ≤ q,
      ∀ hM : highCenterResolutionThreshold C ≤ (M : ℝ),
      ∀ lam ell N mu : ℝ, ∀ hell : 0 < ell, ∀ hellN : ell < N,
      let R := completeSourceRows C k D M q Cfr lam ell N mu
      let Ω := HighCompleteSourceHistory C k D M q Cfr lam ell N mu
      ∀ cf : ℝ, 0 ≤ cf → highWindowHolderConstant C*cf ≤ C.holderBound →
      let eta := cf*(k : ℝ)^(-C.smoothness)
      eta ≤ eta0 →
      ∀ cm : ℝ, 0 ≤ cm → cm ≤ 1/C.densityUpper →
      ∀ n : ℕ, ∀ T B : ℝ, ∀ hT : 0 ≤ T, 0 ≤ B →
      T*(highRowTotalMass R.rowMass/highCenterMix C)/historyReferenceRho (3^d) ≤
        1/(2+8*((3^d:ℕ):ℝ)^2) →
      eta^2*T ≤ Q.ρ →
      8*highHistoryMassParameter d k C.densityLower C.densityUpper*(n:ℝ) ≤ cm/(M:ℝ) →
      ∀ H : ℝ → Ω → HighWindowLabels d k → (r : ℕ) → (Fin r → Covariate d) → ℝ,
      (∀ t ∈ Icc 0 T, ∀ h j r, Integrable (H t h j r)
        (Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d)))) →
      (∀ t ∈ Icc 0 T, ∀ h j r u, 0 ≤ H t h j r u) →
      (∀ t ∈ Icc 0 T, ∀ h j r x, (∀ i, x i ∈ highTorusPatch d k j) →
        selectedRawSquareEnergy (highUnionSourceRawNumerator C R r Q.a (Q.v-eta^2*t) eta h j) x ≤
          H t h j r (@highPatchProductChart _ d k j x)) →
      (∀ t ∈ Icc 0 T, ∀ h, @highSourceSpatialSeries d k n _ C.densityLower Q.c (H t h) ≤ B) →
      ENNReal.ofReal (eta^4*T^2/(2+T*Real.sqrt B)^2-
        (effectiveVarianceUpper C-C.varianceLower)^2 *
          (2*Real.exp (-(cm/(M:ℝ))^2/(8*highHistoryMassParameter d k C.densityLower C.densityUpper)))) ≤
        minimaxRisk (C.withDomain U) n := by
  obtain ⟨Cfm,etam,hCfm,hetam,hmodel⟩ := highUnionSource_original_model_uniform C Q
  obtain ⟨Cfq,etaq,hCfq,hetaq,hfloor⟩ := highUnionSource_ternary_floor_uniform C Q
  let Cfr := max (max Cfm Cfq) CfrMin
  have hCfr : 1 ≤ Cfr := (hCfm.trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨Cfr,min etam etaq,hCfr,le_max_right _ _,lt_min hetam hetaq,?_⟩
  intro U k D M q hk0 horder hk hD hq hM lam ell N mu hell hellN
  letI := hk0
  letI := horder
  let R := completeSourceRows C k D M q Cfr lam ell N mu
  let Ω := HighCompleteSourceHistory C k D M q Cfr lam ell N mu
  let E := SourceRowMark d D M q (C.densityLower+1/(M:ℝ)) (C.densityUpper-1/(M:ℝ)) Cfr lam ell N mu
  have G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hCfr hell hellN
  have hpos := completeSourceRows_mass_positive (k := k) C hD hq hM Cfr lam ell N mu hCfr hell hellN
  letI : StandardBorelSpace (HighUnionMark E) := highUnionMark_standardBorel
  letI := highUnionSourceLaw_probability C R G
  dsimp only
  intro cf hcf hcfH
  let eta := cf*(k : ℝ)^(-C.smoothness)
  intro heta cm hcm hcmU n T B hT hB hsmall hVbudget heps H hH hH0 hdom hbudget
  let p := highUnionSourceDensity C R
  let F := highUnionSourceRegression C R eta
  have hp := highUnionSourceDensity_joint_measurable C R G
  have hF := highUnionSourceRegression_joint_measurable C R G eta
  let π := highUnionLaw R (highCenterMix C)
  let act := highUnionActivation R (highCenterMix C)
  let Ba := highRowTotalMass R.rowMass/highCenterMix C
  let ν (t : ℝ) := historyMarkedPrior (fun i j => j ∈ @highNeighborLabels d k i) (3^d) t π act
  have hBa := div_nonneg G.total_positive.le (highCenterMix_mem C).1.le
  have hν (t : ℝ) (ht : t ∈ Icc 0 T) :=
    highUnionSourcePrior_probability C _
      (completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hCfr hell hellN)
      (completeSourceRows_mass_positive C hD hq hM Cfr lam ell N mu hCfr hell hellN) T hT hsmall t ht
  have hV (t : ℝ) (ht : t ∈ Icc 0 T) : |(Q.v-eta^2*t)-Q.v| ≤ Q.ρ := by
    simp only [sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg eta),abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg eta)).trans hVbudget
  have hqFloor (t : ℝ) (ht : t ∈ Icc 0 T) (h : Ω) (x : Covariate d) (y : Fin 3) :=
    hfloor k D hk0 horder hk _ inferInstance E inferInstance R (M:ℝ)
      (G.mono_frame hCfq ((le_max_right _ _).trans (le_max_left _ _))) cf hcf
      (heta.trans (min_le_right _ _)) h _ (hV t ht) x y
  have hqPos (t : ℝ) (ht : t ∈ Icc 0 T) (h : Ω) (x : Covariate d) (y : Fin 3) := Q.c_pos.trans_le (hqFloor t ht h x y)
  have hqNonneg := fun t ht h x y => (hqPos t ht h x y).le
  let θ := highNormalizedParameterPath T hT Q.a Q.v eta Q.a_pos.ne' p F hF hqNonneg
  let bad : ℝ → Set Ω := fun _ => {h | cm/(M:ℝ) < |highUnionSourceMass C R h-1|}
  let eps := 2*Real.exp (-(cm/(M:ℝ))^2/(8*highHistoryMassParameter d k C.densityLower C.densityUpper))
  have hbad (t : ℝ) (_ : t ∈ Icc 0 T) : MeasurableSet (bad t) :=
    measurableSet_lt measurable_const (((highUnionSourceMass_measurable C R G).sub_const 1).abs)
  have hlegal (t : ℝ) (ht : t ∈ Icc 0 T) (h : Ω) (hh : h ∉ bad t) :
      Admissible (C.withDomain U) (θ t h) := by
    obtain ⟨_,hlegal⟩ := hmodel U k D hk0 horder hk _ inferInstance E inferInstance inferInstance
      R (M:ℝ) (G.mono_frame hCfm ((le_max_left _ _).trans (le_max_left _ _))) cf hcf hcfH
      (heta.trans (min_le_left _ _)) cm hcm hcmU h (le_of_not_gt hh) _ (hV t ht)
    change Admissible (C.withDomain U)
      (highNormalizedParameterPath T hT Q.a Q.v eta Q.a_pos.ne' p F hF hqNonneg t h)
    rw [highNormalizedParameterPath_apply T hT Q.a Q.v eta Q.a_pos.ne' p F hF hqNonneg t ht h]
    exact hlegal
  have hmassEq : (fun h => highRawDensityMass (p h)) = highUnionSourceMass C R := by
    funext h
    simp only [p,highRawDensityMass,highUnionSourceMass]
  have hmass (t : ℝ) (ht : t ∈ Icc 0 T) :
      Measure.map (fun h => highRawDensityMass (p h)) (ν t) =
      Measure.map (fun h => highRawDensityMass (p h)) (ν 0) := by
    rw [hmassEq]
    exact (completeSourceMass_prior_law C hD hq hM Cfr lam ell N mu hCfr hell hellN T hT hsmall t ht).trans
      (completeSourceMass_prior_law C hD hq hM Cfr lam ell N mu hCfr hell hellN T hT hsmall 0 ⟨le_rfl,hT⟩).symm
  have hbadmass (t : ℝ) (ht : t ∈ Icc 0 T) :
      (massPowerTilt (ν t) (fun h => highRawDensityMass (p h)) n).real (bad t) ≤ eps := by
    rw [hmassEq]
    let epsilon := (cm/(M:ℝ))
    have G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hCfr hell hellN
    rw [massPowerTilt_abs_event_eq_of_massLaw _ _ _ (highUnionSourceMass_measurable C _ G) n
      (completeSourceMass_prior_law C hD hq hM Cfr lam ell N mu hCfr hell hellN T hT hsmall t ht) epsilon]
    exact highUnionSourceMass_reference_tilted_tail C _ G (by omega) n epsilon heps
  have hfisher (t : ℝ) (ht : t ∈ Icc 0 T) := by
    letI := hν t ht
    exact highUnionSource_raw_fisher_bound C R G hpos (ν t) n hk Q.a (Q.v-eta^2*t) eta Q.c
      Q.a_pos.ne' Q.c_pos (hqFloor t ht)
      (fun j h x => by
        let a := C.densityLower+1/(M : ℝ)
        let b := C.densityUpper-1/(M : ℝ)
        obtain ⟨ha,hab⟩ := @high_source_interval_numeric _ C (M : ℝ) hM
        have hpos := sourceRowMass_positive_actual d k D M q hD hq a b ha hab Cfr
          (by linarith) lam ell N mu hell hellN
        let β₀ : HighFrameIndex d D := ⟨fun _ => 0,by simp⟩
        let r₀ : HighResponseMarkIndex (HighFrameIndex d D) q := ((β₀,β₀),(false,false),0)
        exact highUnionSourceResetDensity_product_zero_of_density_projection C
          (completeSourceRows C k D M q Cfr lam ell N mu)
          (completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hCfr hell hellN) hpos
          (SourceRowDensityMark d D M q a b Cfr lam ell N mu)
          (sourceRowDensityProj d D M q a b Cfr lam ell N mu)
          (@sourceRowDensityLift d D M q a b Cfr lam ell N mu r₀)
          (sourceRowDensityLift_measurable d D M q a b Cfr lam ell N mu r₀)
          (sourceRow_density_projection_slope d k D M q a b Cfr lam ell N mu r₀)
          (sourceRow_density_projection_intercept d k D M q a b Cfr lam ell N mu r₀)
          (sourceRow_density_observable_zero d k D M q a b Cfr lam ell N mu hpos) j h n x)
      (H t) (hH t ht) (hH0 t ht) (hdom t ht) B hB (hbudget t ht)
  have hactm := highUnionActivation_measurable R G.activation_measurable (highCenterMix C)
  have hab := highUnionSourceActivation_bound C R G hpos
  have hh := historyMarkedPrior_original_minimax_path_bound
    (fun i j => j ∈ @highNeighborLabels d k i) (@highNeighborLabels_self_mem d k)
    (fun {_ _} h => @highNeighborLabels_symmetric d k _ _ h) (3^d)
    (one_le_pow₀ (by norm_num : (1:ℕ) ≤ 3)) (highNeighbor_dependency_card d k)
    π act hactm (highUnionSourceActivation_centered C R G hpos) Ba T hBa hT hab hsmall (C.withDomain U) n Q.a Q.v eta
    C.densityLower C.densityUpper B eps Q.a_pos C.densityLower_pos p F hp hF
    (highUnionSourceDensity_coarse_interval C R G) hqPos hmass θ
    (fun t ht h => highNormalizedParameterPath_apply T hT Q.a Q.v eta Q.a_pos.ne' p F hF hqNonneg t ht h)
    (fun t ht => Q.effective_interval (hV t ht)) bad hbad hlegal hbadmass
    (fun t ht => (hfisher t ht).1) (fun t ht => (hfisher t ht).2)
  let P (t : ℝ) := (highRealSampleKernel n Q.a (Q.v-eta^2*t) hp hF) ∘ₘ
    massPowerTilt (ν t) (fun h => highRawDensityMass (p h)) n
  let Score (t : ℝ) := highMarginalRealScore
    (fun {_ _} h => highNeighborLabels_symmetric h)
    (ν t) π act n Q.a (Q.v-eta^2*t) eta p F
  letI := historyMarkedReference_probability (dependent := fun i j => j ∈ @highNeighborLabels d k i)
    (highNeighborLabels_self_mem)
    (fun {_ _} h => highNeighborLabels_symmetric h)
    (one_le_pow₀ (by norm_num : (1:ℕ) ≤ 3)) (highNeighbor_dependency_card d k) π
  have hscore :
      (∫ t in (0 : ℝ)..T, Real.sqrt ((fun t => ∫ z, (Score t z)^2 ∂P t) t)) ≤ T * Real.sqrt B := by
    have h := intervalIntegral.integral_mono_on hT
      (highHistoryScore_sqrt_energy_intervalIntegrable hactm hBa hab Q.a_pos C.densityLower_pos
        hT hν (highUnionSourceDensity_coarse_interval C R G) hqPos
        (fun t ht => (hfisher t ht).1) (fun t ht => (hfisher t ht).2))
      (intervalIntegrable_const (c := Real.sqrt B))
      (fun t ht => Real.sqrt_le_sqrt (by
          letI := hν t ht
          exact ((highMarginalRealScore_memLp_energy hactm hBa hab Q.a_pos C.densityLower_pos hp hF (highUnionSourceDensity_coarse_interval C R G) (hqPos t ht)
            (hfisher t ht).1).2).trans (hfisher t ht).2))
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h
  have hsc0 : 0 ≤ ∫ t in (0:ℝ)..T, Real.sqrt (∫ z, (Score t z)^2 ∂P t) :=
    intervalIntegral.integral_nonneg hT (fun _ _ => Real.sqrt_nonneg _)
  have hfrac : eta^4*T^2/(2+T*Real.sqrt B)^2 ≤
      eta^4*T^2/(2+∫ t in (0:ℝ)..T, Real.sqrt (∫ z, (Score t z)^2 ∂P t))^2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact (sq_le_sq₀ (by linarith) (by positivity)).mpr (by linarith)
  have hout := (ENNReal.ofReal_le_ofReal (sub_le_sub_right hfrac _)).trans hh
  bound

theorem highCompleteSource_cost_risk_uniform_above :
    ∃ Cfr eta0 ctr : ℝ, 1 ≤ Cfr ∧ CfrMin ≤ Cfr ∧ 0 < eta0 ∧ 0 < ctr ∧
      ∀ U : ExtensionDomain d, ∀ k D M q : ℕ,
      ∀ (_ : NeZero k) (_ : LinearOrder (HighWindowLabels d k)),
      ∀ hk : 4 ≤ k, ∀ hD : 3 ≤ D, ∀ hq : 1 ≤ q,
      ∀ hM : highCenterResolutionThreshold C ≤ (M : ℝ),
      ∀ lam ell N mu : ℝ, ∀ hell : 0 < ell, ∀ hellN : ell < N,
      let R := completeSourceRows C k D M q Cfr lam ell N mu
      let Ω := HighCompleteSourceHistory C k D M q Cfr lam ell N mu
      ∀ cf : ℝ, 0 ≤ cf → highWindowHolderConstant C*cf ≤ C.holderBound →
      let eta := cf*(k : ℝ)^(-C.smoothness)
      eta ≤ eta0 →
      ∀ cm : ℝ, 0 ≤ cm → cm ≤ 1/C.densityUpper →
      ∀ n : ℕ, ∀ E : ℝ, 0 ≤ E →
      8*highHistoryMassParameter d k C.densityLower C.densityUpper*(n:ℝ) ≤ cm/(M:ℝ) →
      let Bl := highRowTotalMass R.rowMass/highCenterMix C
      let c := highPathConstant (3^d) Q.ρ eta0
      let I := Real.sqrt ((3^d:ℕ)*(k:ℝ)^d*E)
      let delta := localScorePathLength c Bl I
      ∀ H : ℝ → Ω → HighWindowLabels d k → (r : ℕ) → (Fin r → Covariate d) → ℝ,
      (∀ t ∈ Icc 0 delta, ∀ h j r, Integrable (H t h j r)
        (Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d)))) →
      (∀ t ∈ Icc 0 delta, ∀ h j r u, 0 ≤ H t h j r u) →
      (∀ t ∈ Icc 0 delta, ∀ h j r x, (∀ i, x i ∈ highTorusPatch d k j) →
        selectedRawSquareEnergy (highUnionSourceRawNumerator C R r Q.a (Q.v-eta^2*t) eta h j) x ≤
          H t h j r (highPatchProductChart j x)) →
      (∀ t ∈ Icc 0 delta, ∀ h,
        highSourceSpatialSeries n C.densityLower Q.c (H t h) ≤ (3^d:ℕ)*(k:ℝ)^d*E) →
      ENNReal.ofReal (ctr*eta^4/(1+Bl^2+(k:ℝ)^d*E)-
        (effectiveVarianceUpper C-C.varianceLower)^2 *
          (2*Real.exp (-(cm/(M:ℝ))^2/(8*highHistoryMassParameter d k C.densityLower C.densityUpper)))) ≤
        minimaxRisk (C.withDomain U) n := by
  obtain ⟨Cfr,eta0,hCfr,hmin,heta0,hpath⟩ := highCompleteSource_minimax_path_bound_uniform_above Q CfrMin
  let c := highPathConstant (3^d) Q.ρ eta0
  have hc := highPathConstant_pos (3^d) Q.ρ_pos heta0
  let ctr := c^2/(3*(3^d:ℕ)*(2+c)^2)
  refine ⟨Cfr,eta0,ctr,hCfr,hmin,heta0,div_pos (sq_pos_of_pos hc) (by positivity),?_⟩
  intro U k D M q hk0 horder hk hD hq hM lam ell N mu hell hellN
  letI := hk0
  letI := horder
  dsimp only
  intro cf hcf hcfH heta cm hcm hcmU n E hE heps H hH hH0 hdom hbudget
  let eta := cf*(k:ℝ)^(-C.smoothness)
  let Bl := highRowTotalMass (completeSourceRows C k D M q Cfr lam ell N mu).rowMass/highCenterMix C
  let level := Real.sqrt ((3^d:ℕ)*(k:ℝ)^d*E)
  let delta := localScorePathLength c Bl level
  have hBl := div_nonneg
    (completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hCfr hell hellN).total_positive.le (highCenterMix_mem C).1.le
  have hI : 0 ≤ level := Real.sqrt_nonneg _
  have hdelt := localScorePathLength_pos hc hBl hI
  have hbudget0 : 0 ≤ (3^d:ℕ)*(k:ℝ)^d*E := by positivity
  have hV := highPath_variance_budget (Δ := 3^d) Q.ρ_pos heta0 hBl hI
    (mul_nonneg hcf (Real.rpow_nonneg (Nat.cast_nonneg _) _)) heta
  have hh := hpath U k D M q hk0 horder hk hD hq hM lam ell N mu hell hellN
    cf hcf hcfH heta cm hcm hcmU n delta ((3^d:ℕ)*(k:ℝ)^d*E) hdelt.le hbudget0
    (highPath_update_budget Q.ρ_pos heta0 hBl hI) hV heps H hH hH0 hdom hbudget
  have hK : (1:ℝ) ≤ (3^d:ℕ) := by exact_mod_cast one_le_pow₀ (by norm_num : (1:ℕ) ≤ 3)
  have hn := score_cost_scaled_numeric (eta := eta) hc hBl hI (mul_nonneg hdelt.le hI)
    (show delta*level ≤ localScorePathLength c Bl level*level from le_rfl) hK
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hE) (by
        simpa only [level,mul_assoc] using Real.sq_sqrt hbudget0)
  have hout := (ENNReal.ofReal_le_ofReal (sub_le_sub_right hn _)).trans hh
  order
end

end NearlyMinimax
