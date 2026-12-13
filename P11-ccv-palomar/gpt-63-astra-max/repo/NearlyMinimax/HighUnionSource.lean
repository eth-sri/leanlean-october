module

public import NearlyMinimax.HistoryMassConcentration

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace NearlyMinimax

section
/-! Full-mark raw state updates for the actual ordinary/fine-pair union.
The data contain only the row laws and reset functions; all probability,
measurability, interval and coefficient conclusions are proved below. -/

open Function

structure HighUnionRowData (d k F : ℕ) (I : Type*) (E : I → Type*)
    [∀ i, MeasurableSpace (E i)] where
  rowLaw : (i : I) → Measure (E i)
  rowMass : I → ℝ
  rowActivation : (i : I) → E i → ℝ
  rowIntercept : (i : I) → E i → ℝ
  rowSlope : HighWindowLabels d k → (i : I) → E i → Covariate d → ℝ
  rowVector : (i : I) → E i → HighFrameIndex d F → ℝ
  rowTime : (i : I) → E i → ℝ

section
variable {I : Type*}

abbrev HighUnionMark (E : I → Type*) := (Sigma E) ⊕ Unit

theorem highUnionMark_standardBorel [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] :
    StandardBorelSpace (HighUnionMark E) := by
  letI : StandardBorelSpace (Sigma E) := highRowReferenceUnion_standardBorel
  letI := upgradeStandardBorel (Sigma E)
  letI : BorelSpace ((Sigma E) ⊕ Unit) := packetSum_borelSpace
  infer_instance

end

section Reset
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] (R : HighUnionRowData d k F I E)

section
variable (δ : ℝ)

def highUnionLaw : Measure (HighUnionMark E) :=
  highCenteredRowUnionLaw R.rowLaw R.rowMass δ

def highUnionActivation : HighUnionMark E → ℝ :=
  highCenteredRowUnionActivation R.rowMass R.rowActivation δ

def highUnionIntercept : HighUnionMark E → ℝ :=
  highCenteredRowUnionIntercept R.rowLaw R.rowMass R.rowIntercept δ

end

def highUnionSlope (j : HighWindowLabels d k) (e : HighUnionMark E) (x : Covariate d) : ℝ :=
  highCenteredRowUnionSlope (fun i e => R.rowSlope j i e x) e

def highUnionResponseVector : HighUnionMark E → HighFrameIndex d F → ℝ :=
  Sum.elim (fun e => R.rowVector e.1 e.2) (fun _ => 0)

def highUnionResponseTime : HighUnionMark E → ℝ :=
  Sum.elim (fun e => R.rowTime e.1 e.2) (fun _ => 0)

section
variable (hMass : ∀ i, 0 ≤ R.rowMass i) (hAct : ∀ i, Measurable (R.rowActivation i))
  (hiAct : ∀ i, Integrable (R.rowActivation i) (R.rowLaw i))
  (hcAct : ∀ i, (∫ e, R.rowActivation i e ∂(R.rowLaw i)) = 0) (δ : ℝ)
  (j : HighWindowLabels d k) (e : HighUnionMark E)

def highUnionResponseReset (c : HighFrameIndex d F → ℝ) :
    HighFrameIndex d F → ℝ :=
  coefficientReset c (highUnionResponseVector R e) (highUnionResponseTime R e)

def highUnionRawUpdate
    (θ : HighRawState d k F) : HighRawState d k F :=
  rawPatchUpdate j (highTorusPatch d k j) (highUnionSlope R j e)
    (fun _ => highUnionIntercept R δ e) (highUnionResponseReset R e) θ

theorem highUnionLaw_probability [∀ i, IsProbabilityMeasure (R.rowLaw i)]
    (hMass : ∀ i, 0 ≤ R.rowMass i) (hTotal : 0 < highRowTotalMass R.rowMass)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : IsProbabilityMeasure (highUnionLaw R δ) :=
  by
    letI := highRowReferenceUnion_probability R.rowLaw hMass hTotal
    exact balancedReferenceLaw_probability hδ0 hδ1

include hAct

theorem highUnionActivation_measurable :
    Measurable (highUnionActivation R δ) :=
  balancedActivation_measurable (highRowUnionActivation_measurable R.rowMass hAct) δ

include hMass hiAct hcAct

end

theorem highUnionIntercept_measurable (hOffset : ∀ i, Measurable (R.rowIntercept i)) (δ : ℝ) :
    Measurable (highUnionIntercept R δ) :=
  balancedIntercept_measurable (rowSigmaFunction_measurable hOffset)

theorem highUnionSlope_joint_measurable [∀ i, StandardBorelSpace (E i)]
    (hSlope : ∀ j i, Measurable (fun ex : E i × Covariate d => R.rowSlope j i ex.1 ex.2))
    (j : HighWindowLabels d k) :
    Measurable (fun ex : HighUnionMark E × Covariate d => highUnionSlope R j ex.1 ex.2) := by
  let G : Sigma (fun i => E i × Covariate d) → ℝ := fun ex =>
    R.rowSlope j ex.1 ex.2.1 ex.2.2
  have hSigma :=
    ((historySigma_measurable_iff G).mpr (hSlope j)).comp (historySigmaProdMeasurableEquiv E (Covariate d)).measurable
  convert (hSigma.sumElim (measurable_const (a := (0 : ℝ)))).comp
      (MeasurableEquiv.sumProdDistrib (Sigma E) Unit (Covariate d)).measurable using 1
  funext ⟨e,x⟩
  cases e <;> rfl

theorem highUnionResponseVector_measurable
    (hVector : ∀ i γ, Measurable (fun e => R.rowVector i e γ)) (γ : HighFrameIndex d F) :
    Measurable (fun e => highUnionResponseVector R e γ) :=
  (rowSigmaFunction_measurable (fun i => hVector i γ)).sumElim
    measurable_const

theorem highUnionResponseTime_measurable (hTime : ∀ i, Measurable (R.rowTime i)) :
    Measurable (highUnionResponseTime R) :=
  (rowSigmaFunction_measurable hTime).sumElim measurable_const

theorem highUnionResponseReset_ball {Cfr : ℝ} (hCfr : 0 < Cfr)
    (hVector : ∀ i e, (∑ γ, |R.rowVector i e γ|) ≤ Cfr⁻¹)
    (hTime : ∀ i e, R.rowTime i e ∈ Icc (0 : ℝ) 1)
    (e : HighUnionMark E) {c : HighFrameIndex d F → ℝ}
    (hc : (∑ γ, |c γ|) ≤ Cfr⁻¹) :
    (∑ γ, |highUnionResponseReset R e c γ|) ≤ Cfr⁻¹ := by
  have hτ : highUnionResponseTime R e ∈ Icc (0 : ℝ) 1 := by
    cases e with
    | inl e => solve_by_elim
    | inr e => simp [highUnionResponseTime]
  apply coefficientReset_mem_ball _ hτ hc
  cases e with
  | inl e => bound
  | inr e => simp [highUnionResponseVector, hCfr.le]

end Reset
end

section
/-! Genuine complete-union canonical histories: Borel raw states, legal
density and coefficient values, and pointwise/total reference mean one. -/

open Function

section Finite
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] (R : HighUnionRowData d k F I E)

def highUnionHistoryState (δ : ℝ) {n : ℕ} (labels : Fin n → HighWindowLabels d k)
    (initial : HighRawState d k F) (marks : Fin n → HighUnionMark E) : HighRawState d k F :=
  (List.ofFn (fun i : Fin n => i)).foldl
    (fun θ i => highUnionRawUpdate R δ (labels i) (marks i) θ) initial

theorem highUnionHistory_density_joint_measurable [∀ i, StandardBorelSpace (E i)]
    (hSlope : ∀ j i, Measurable (fun ex : E i × Covariate d => R.rowSlope j i ex.1 ex.2))
    (hOffset : ∀ i, Measurable (R.rowIntercept i)) {δ : ℝ}
    {n : ℕ} (labels : Fin n → HighWindowLabels d k)
    {initial : HighRawState d k F} (hi : Measurable initial.1) :
    Measurable (fun mx : (Fin n → HighUnionMark E) × Covariate d =>
      (highUnionHistoryState R δ labels initial mx.1).1 mx.2) := affinePatchFold_density_joint_measurable
    (highTorusPatch_measurableSet)
    (offset := fun _ e _ => highUnionIntercept R δ e)
    (fun j => highUnionSlope_joint_measurable R hSlope j)
    (fun _ => (highUnionIntercept_measurable R hOffset δ).comp measurable_fst)
    (fun _ => highUnionResponseReset R) (List.ofFn (fun i : Fin n => i))
    (fun _ => initial) (hi.comp measurable_snd)

/-- Finite independent complete-union marks preserve pointwise density
mean one. Raw row slopes are centered by their actual absolute-law reflection
rules; the single global correction gives offset mean one. -/
theorem highUnionHistory_density_mean_one [∀ i, IsProbabilityMeasure (R.rowLaw i)]
    (hMass : ∀ i, 0 ≤ R.rowMass i) (hTotal : 0 < highRowTotalMass R.rowMass)
    (hSlope : ∀ j x i, Measurable (fun e => R.rowSlope j i e x))
    (hiSlope : ∀ j x i, Integrable (fun e => R.rowSlope j i e x) (R.rowLaw i))
    (hcSlope : ∀ j x i, (∫ e, R.rowSlope j i e x ∂(R.rowLaw i)) = 0)
    (hOffset : ∀ i, Measurable (R.rowIntercept i))
    {a b : ℝ} (hOffsetBound : ∀ i e, R.rowIntercept i e ∈ Icc a b)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {n : ℕ} (labels : Fin n → HighWindowLabels d k)
    {initial : HighRawState d k F} (hinit : ∀ x, initial.1 x = 1) {x : Covariate d} :
    (∫ marks, (highUnionHistoryState R δ labels initial marks).1 x
      ∂Measure.pi (fun _ : Fin n => highUnionLaw R δ)) = 1 := by
  let π := highUnionLaw R δ
  letI : IsProbabilityMeasure π := highUnionLaw_probability R hMass hTotal hδ0 hδ1.le
  let s := fun (j : HighWindowLabels d k) (e : HighUnionMark E) =>
    if x ∈ highTorusPatch d k j then highUnionSlope R j e x else 1
  let o := fun (j : HighWindowLabels d k) (e : HighUnionMark E) =>
    if x ∈ highTorusPatch d k j then highUnionIntercept R δ e else 0
  have hs : ∀ j, Integrable (s j) π := by
    intro j
    by_cases hx : x ∈ highTorusPatch d k j
    · simp only [s, if_pos hx]
      exact balancedReferenceLaw_integrable
        (balancedSlope_measurable (rowSigmaFunction_measurable (hSlope j x)))
        (highRowReferenceUnion_integrable R.rowMass
          (rowSigmaFunction_measurable (hSlope j x)) (hiSlope j x))
    · simp only [s, if_neg hx]
      simp
  have ho : ∀ j, Integrable (o j) π := by
    intro j
    by_cases hx : x ∈ highTorusPatch d k j
    · simp only [o, if_pos hx]
      exact balancedReferenceLaw_integrable (highUnionIntercept_measurable R hOffset δ)
        (highRowReferenceUnion_integrable R.rowMass
          (rowSigmaFunction_measurable hOffset)
          (fun i => boundedIntercept_integrable
            (hOffset i) (hOffsetBound i)))
    · simp only [o, if_neg hx]
      simp
  have hmean : ∀ j, (∫ e, s j e ∂π) + (∫ e, o j e ∂π) = 1 := by
    intro j
    by_cases hx : x ∈ highTorusPatch d k j
    · simp only [s, o, if_pos hx]
      change (∫ e, highCenteredRowUnionSlope (fun i e => R.rowSlope j i e x) e
        ∂highCenteredRowUnionLaw R.rowLaw R.rowMass δ) +
        (∫ e, highCenteredRowUnionIntercept R.rowLaw R.rowMass R.rowIntercept δ e
          ∂highCenteredRowUnionLaw R.rowLaw R.rowMass δ) = 1
      have highCenteredRowUnionIntercept_integral_one :
          (∫ e, highCenteredRowUnionIntercept R.rowLaw R.rowMass R.rowIntercept δ e ∂highCenteredRowUnionLaw R.rowLaw
            R.rowMass δ) = 1 := by
        letI := highRowReferenceUnion_probability R.rowLaw hMass hTotal
        exact balancedIntercept_integral_one hδ0 hδ1
          (rowSigmaFunction_measurable hOffset)
          (boundedIntercept_integrable
            (rowSigmaFunction_measurable hOffset) (fun e => hOffsetBound e.1 e.2))
      rw [highCenteredRowUnionSlope_integral_zero R.rowLaw R.rowMass hMass hTotal (hSlope j x) (hiSlope j x) (hcSlope j x) hδ0 hδ1.le,
        highCenteredRowUnionIntercept_integral_one]
      norm_num
    · simp only [s, o, if_neg hx, integral_const, integral_zero,
        measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one, add_zero]
      norm_num
  convert finiteAffineHistory_integral_one hs ho hmean labels using 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro marks
  exact (affinePatchFold_density_eq (highTorusPatch d k) (highUnionSlope R)
    (fun _ e _ => highUnionIntercept R δ e) (fun _ => highUnionResponseReset R)
    labels marks (List.ofFn (fun i : Fin n => i)) initial x).trans (by rw [hinit]; rfl)

variable {δ Cfr : ℝ} (hCfr : 0 < Cfr)
  (hVector : ∀ i e, (∑ γ, |R.rowVector i e γ|) ≤ Cfr⁻¹)
  (hTime : ∀ i e, R.rowTime i e ∈ Icc (0 : ℝ) 1) (a b : ℝ)
  (hLegal : ∀ j e x v, v ∈ Icc a b →
      highUnionSlope R j e x * v + highUnionIntercept R δ e ∈ Icc a b) {n : ℕ}
  {labels : Fin n → HighWindowLabels d k} {initial : HighRawState d k F}
include hLegal

omit hLegal
include hCfr hVector hTime

theorem highUnionHistory_coefficient_ball
    (hi : ∀ j, (∑ γ, |initial.2 j γ|) ≤ Cfr⁻¹) {marks : Fin n → HighUnionMark E} :
    ∀ j, (∑ γ, |(highUnionHistoryState R δ labels initial marks).2 j γ|) ≤ Cfr⁻¹ := by
  have hf : ∀ indices : List (Fin n), ∀ initial : HighRawState d k F,
      (∀ j, (∑ γ, |initial.2 j γ|) ≤ Cfr⁻¹) → ∀ j,
      (∑ γ, |(indices.foldl (fun θ i => highUnionRawUpdate R δ (labels i) (marks i) θ)
        initial).2 j γ|) ≤ Cfr⁻¹ := by
    intro indices
    induction indices with
    | nil => intro initial hi j; exact hi j
    | cons i indices ih =>
      intro initial hi
      apply ih
      intro j
      by_cases hj : j = labels i
      · subst j
        change (∑ γ, |(Function.update initial.2 (labels i)
          (highUnionResponseReset R (marks i) (initial.2 (labels i)))) (labels i) γ|) ≤ _
        rw [Function.update_self]
        exact highUnionResponseReset_ball R hCfr hVector hTime _ (hi _)
      · simpa only [highUnionRawUpdate, rawPatchUpdate, responseCoordinateUpdate,
          Function.update_of_ne hj] using hi j
  solve_by_elim

end Finite

section Canonical
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] [NeZero k] [LinearOrder (HighWindowLabels d k)]
  (R : HighUnionRowData d k F I E)
  {dependent : HighWindowLabels d k → HighWindowLabels d k → Prop}

section
variable (δ : ℝ) (initial : HighRawState d k F)
  (h : HistoryMarked dependent (HighUnionMark E))

def highUnionMarkedState : HighRawState d k F :=
  historyMarkedRawState dependent (highUnionRawUpdate R δ) initial h

def highUnionMarkedDensity
    (x : Covariate d) : ℝ :=
  (highUnionMarkedState R δ initial h).1 x

def highUnionMarkedMass : ℝ :=
  ∫ x, highUnionMarkedDensity R δ initial h x ∂cubeVolume d

end

section
variable [∀ i, StandardBorelSpace (E i)]
  (hSlope : ∀ j i, Measurable (fun ex : E i × Covariate d => R.rowSlope j i ex.1 ex.2))
  (hOffset : ∀ i, Measurable (R.rowIntercept i)) {δ : ℝ} {initial : HighRawState d k F}
  (hi : Measurable initial.1)
include hSlope hOffset hi

theorem highUnionMarkedDensity_joint_measurable :
    Measurable (fun hx : HistoryMarked dependent (HighUnionMark E) × Covariate d =>
      highUnionMarkedDensity R δ initial hx.1 hx.2) := by
  letI : StandardBorelSpace (HighUnionMark E) := highUnionMark_standardBorel
  let X := fun g : HistoryShape (fun i j => ¬ dependent i j) =>
    Fin (historyShapeLength dependent g) → HighUnionMark E
  let G : Sigma (fun g => X g × Covariate d) → ℝ := fun hx =>
    highUnionMarkedDensity R δ initial ⟨hx.1,hx.2.1⟩ hx.2.2
  have hG : Measurable G := by
    apply (historySigma_measurable_iff G).mpr
    intro g
    exact highUnionHistory_density_joint_measurable R hSlope hOffset
      (n := historyShapeLength dependent g) (historyShapeCanonicalLabels g) hi
  exact hG.comp (historySigmaProdMeasurableEquiv X (Covariate d)).measurable

end

end Canonical
end

section
/-! Source constant specialization for complete-row canonical histories.
The guard fields are primitive actual row-law identities and finite atomic
reset bounds; history expectations and original-model legality are outputs. -/

open Function

structure HighUnionSourceGuards {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] (C : ModelConstants d) (M Cfr : ℝ)
    (R : HighUnionRowData d k F I E) : Prop where
  resolution : highCenterResolutionThreshold C ≤ M
  frame : 1 ≤ Cfr
  row_probability : ∀ i, IsProbabilityMeasure (R.rowLaw i)
  mass_nonneg : ∀ i, 0 ≤ R.rowMass i
  total_positive : 0 < highRowTotalMass R.rowMass
  activation_measurable : ∀ i, Measurable (R.rowActivation i)
  activation_bound : ∀ i e, |R.rowActivation i e| ≤ R.rowMass i
  activation_centered : ∀ i, (∫ e, R.rowActivation i e ∂(R.rowLaw i)) = 0
  slope_measurable : ∀ j i, Measurable (fun ex : E i × Covariate d => R.rowSlope j i ex.1 ex.2)
  slope_integrable : ∀ j x i, Integrable (fun e => R.rowSlope j i e x) (R.rowLaw i)
  slope_centered : ∀ j x i, (∫ e, R.rowSlope j i e x ∂(R.rowLaw i)) = 0
  intercept_measurable : ∀ i, Measurable (R.rowIntercept i)
  intercept_interval : ∀ i e, R.rowIntercept i e ∈
    Icc (C.densityLower + 1/M) (C.densityUpper - 1/M)
  row_reset_interval : ∀ j i e x v, v ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M) →
    R.rowSlope j i e x * v + R.rowIntercept i e ∈
      Icc (C.densityLower+1/M) (C.densityUpper-1/M)
  vector_measurable : ∀ i γ, Measurable (fun e => R.rowVector i e γ)
  time_measurable : ∀ i, Measurable (R.rowTime i)
  vector_ball : ∀ i e, (∑ γ, |R.rowVector i e γ|) ≤ Cfr⁻¹
  time_interval : ∀ i e, R.rowTime i e ∈ Icc (0 : ℝ) 1

section
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] [NeZero k] [LinearOrder (HighWindowLabels d k)]
  (C : ModelConstants d) (R : HighUnionRowData d k F I E)

def highUnionVacuum : HighRawState d k F := ((fun _ => 1), 0)

section
variable (h : HistoryMarked (fun i j => j ∈ @highNeighborLabels d k i) (HighUnionMark E))

def highUnionSourceState :
    HighRawState d k F :=
  highUnionMarkedState R (highCenterMix C)
    highUnionVacuum h

def highUnionSourceDensity
    (x : Covariate d) : ℝ := (highUnionSourceState C R h).1 x

def highUnionSourceMass : ℝ :=
  ∫ x, highUnionSourceDensity C R h x ∂cubeVolume d

end

variable {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
include G

theorem highUnionSourceLaw_probability : IsProbabilityMeasure (highUnionLaw R (highCenterMix C)) := by
  letI := G.row_probability
  exact highUnionLaw_probability R G.mass_nonneg G.total_positive
    (highCenterMix_mem C).1.le (highCenterMix_mem C).2.le

theorem highUnionSource_reset_interval (j : HighWindowLabels d k) (e : HighUnionMark E)
    (x : Covariate d) (v : ℝ) (hv : v ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M)) :
    highUnionSlope R j e x * v + highUnionIntercept R (highCenterMix C) e ∈
      Icc (C.densityLower+1/M) (C.densityUpper-1/M) := by
  letI := G.row_probability
  change
    highCenteredRowUnionSlope (fun i e => R.rowSlope j i e x) e*v+highCenteredRowUnionIntercept R.rowLaw R.rowMass
      R.rowIntercept (highCenterMix C) e ∈
      Icc (C.densityLower+1/M) (C.densityUpper-1/M)
  have hlegal := fun i e v hv => G.row_reset_interval j i e x v hv
  cases e with
  | inl e => solve_by_elim
  | inr u =>
    simpa only [highCenteredRowUnionSlope, balancedSlope, Sum.elim_inr, zero_mul, zero_add]
      using highCenteredRowUnionIntercept_source_interval G.mass_nonneg G.total_positive G.intercept_measurable G.resolution G.intercept_interval (Sum.inr u)

theorem highUnionSource_vacuum_interval :
    (1 : ℝ) ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M) := by
  have hm := highCenterResolution_guards C G.resolution
  have hr := highCenterRadius_le_margins C
  constructor <;> linarith [highCenterRadius_pos C]

section
variable (h : HistoryMarked (fun i j => j ∈ @highNeighborLabels d k i) (HighUnionMark E))

theorem highUnionSourceDensity_interval
    (x : Covariate d) :
    highUnionSourceDensity C R h x ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M) :=
  affineRawHistory_density_interval (fun _ => highUnionResponseReset R) h.2 (highUnionSource_reset_interval C R G) highUnionVacuum
      (fun _ => highUnionSource_vacuum_interval C R G) x

theorem highUnionSourceState_coefficient_ball :
    ∀ j, (∑ γ, |(highUnionSourceState C R h).2 j γ|) ≤ Cfr⁻¹ := highUnionHistory_coefficient_ball R
    (by linarith [G.frame]) G.vector_ball G.time_interval
    (fun _ => by simpa [highUnionVacuum] using
      (inv_nonneg.mpr (by linarith [G.frame] : 0 ≤ Cfr)))

end

section
variable [∀ i, StandardBorelSpace (E i)]

theorem highUnionSourceDensity_joint_measurable :
    Measurable (fun hx : HistoryMarked (fun i j => j ∈ highNeighborLabels i)
      (HighUnionMark E) × Covariate d => highUnionSourceDensity C R hx.1 hx.2) :=
  highUnionMarkedDensity_joint_measurable R
    G.slope_measurable G.intercept_measurable measurable_const

theorem highUnionSourceMass_measurable :
    Measurable (highUnionSourceMass C R) :=
  by
    letI := cubeVolume_isProbability d
    exact (highUnionMarkedDensity_joint_measurable R G.slope_measurable
      G.intercept_measurable
      measurable_const).stronglyMeasurable.integral_prod_right'.measurable

end

theorem highUnionSourceDensity_fiber_mean_one
    {g : HistoryShape (fun i j : HighWindowLabels d k => j ∉ highNeighborLabels i)}
    {x : Covariate d} :
    (∫ marks, highUnionSourceDensity C R ⟨g,marks⟩ x
      ∂Measure.pi (fun _ : Fin (historyShapeLength _ g) => highUnionLaw R (highCenterMix C))) = 1 := by
  letI := G.row_probability
  exact highUnionHistory_density_mean_one R G.mass_nonneg G.total_positive
    (fun j x i => (G.slope_measurable j i).comp (measurable_id.prodMk measurable_const))
    G.slope_integrable G.slope_centered G.intercept_measurable G.intercept_interval (highCenterMix_mem C).1.le (highCenterMix_mem C).2 (historyShapeCanonicalLabels g) (fun _ => rfl)

variable [∀ i, StandardBorelSpace (E i)] (hk : 2 ≤ k)
  (g : HistoryShape (fun i j : HighWindowLabels d k => j ∉ highNeighborLabels i))

theorem highUnionSourceMass_interval
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E)) :
    highUnionSourceMass C R h ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M) := by
  letI := cubeVolume_isProbability d
  exact boundedIntercept_mean_mem
    ((highUnionSourceDensity_joint_measurable C R G).comp (measurable_const.prodMk measurable_id)) (highUnionSourceDensity_interval C R G h)

theorem highUnionSourceMass_fiber_mean_one :
    (∫ marks, highUnionSourceMass C R ⟨g,marks⟩
      ∂Measure.pi (fun _ : Fin (historyShapeLength _ g) => highUnionLaw R (highCenterMix C))) = 1 := by
  letI := highUnionSourceLaw_probability C R G
  letI := cubeVolume_isProbability d
  let f := fun mx : (Fin (historyShapeLength _ g) → HighUnionMark E) × Covariate d =>
    highUnionSourceDensity C R ⟨g,mx.1⟩ mx.2
  have hm : Measurable f := highUnionHistory_density_joint_measurable R G.slope_measurable
    G.intercept_measurable
    (historyShapeCanonicalLabels g) measurable_const
  have hM0 : 0 < M := by
    have := (highCenterResolution_guards C G.resolution).1
    linarith
  have hi : Integrable f ((Measure.pi (fun _ : Fin (historyShapeLength _ g) =>
      highUnionLaw R (highCenterMix C))).prod (cubeVolume d)) := by
    apply (integrable_const C.densityUpper).mono' hm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro mx
    have hb := highUnionSourceDensity_interval C R G ⟨g,mx.1⟩ mx.2
    change ‖f mx‖ ≤ C.densityUpper
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      dsimp [f]; linarith [hb.1, C.densityLower_pos, one_div_pos.mpr hM0])]
    exact hb.2.trans (by linarith [one_div_pos.mpr hM0])
  change (∫ marks, ∫ x, f (marks,x) ∂cubeVolume d
    ∂Measure.pi (fun _ : Fin (historyShapeLength _ g) => highUnionLaw R (highCenterMix C))) = 1
  rw [integral_integral_swap hi]
  have he (x : Covariate d) :
      (∫ marks, f (marks,x) ∂Measure.pi (fun _ : Fin (historyShapeLength _ g) =>
        highUnionLaw R (highCenterMix C))) = 1 := highUnionSourceDensity_fiber_mean_one C R G
  simp_rw [he]
  simp

include hk

theorem highUnionSourceMass_block_oscillation
    (marks marks' : Fin (historyShapeLength _ g) → HighUnionMark E) (j : HighWindowLabels d k)
    (hMarks : ∀ i, historyShapeCanonicalLabels g i ≠ j → marks i = marks' i) :
    |highUnionSourceMass C R ⟨g,marks⟩ - highUnionSourceMass C R ⟨g,marks'⟩| ≤
      (2 / (k : ℝ))^d * (C.densityUpper-C.densityLower) := by
  have h := highAffineMarkedMass_block_oscillation hk (highUnionSlope R)
    (fun j e => (highUnionSlope_joint_measurable R G.slope_measurable j).comp
      (measurable_const.prodMk measurable_id)) (fun _ _ => measurable_const)
    (fun _ => highUnionResponseReset R)
    (by linarith [(highUnionSource_vacuum_interval C R G).1,
      (highUnionSource_vacuum_interval C R G).2])
    (highUnionSource_reset_interval C R G) highUnionVacuum measurable_const
    (fun _ => highUnionSource_vacuum_interval C R G) hMarks
  apply h.trans
  have hM0 : 0 < M := by
    have := (highCenterResolution_guards C G.resolution).1
    linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [one_div_pos.mpr hM0]

end
end

section
/-! Actual original-model legality of complete-row canonical raw histories.
The density is normalized by its true integrated mass, and the regression
uses the actual periodic polynomial field of the history's reset coefficients. -/

section
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] [NeZero k] [LinearOrder (HighWindowLabels d k)]
  (C : ModelConstants d) (R : HighUnionRowData d k F I E)

def highUnionSourceRegression (η : ℝ)
    (h : HistoryMarked (fun i j => j ∈ @highNeighborLabels d k i) (HighUnionMark E))
    (x : Covariate d) : ℝ :=
  highFrameField d k η (fun j => highFramePolynomial ((highUnionSourceState C R h).2 j)) x

variable [∀ i, StandardBorelSpace (E i)] {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
include G

theorem highUnionSourceState_measurable :
    Measurable (highUnionSourceState C R) :=
  historyMarkedRawState_measurable
    (fun j => by
      apply Measurable.prodMk
      · apply measurable_pi_lambda
        intro x
        by_cases hx : x ∈ highTorusPatch d k j
        · simp only [highUnionRawUpdate, rawPatchUpdate, affinePatchUpdate, if_pos hx]
          exact (((highUnionSlope_joint_measurable R G.slope_measurable j).comp
              (measurable_id.prodMk measurable_const)).comp measurable_fst).mul
            ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)) |>.add
            ((highUnionIntercept_measurable R G.intercept_measurable (highCenterMix C)).comp measurable_fst)
        · simp only [highUnionRawUpdate, rawPatchUpdate, affinePatchUpdate, if_neg hx]
          fun_prop
      · apply measurable_pi_lambda
        intro l
        apply measurable_pi_lambda
        intro γ
        by_cases hl : l = j
        · subst l
          simp only [highUnionRawUpdate, rawPatchUpdate, responseCoordinateUpdate,
            Function.update_self, highUnionResponseReset, coefficientReset]
          exact ((measurable_const.sub ((highUnionResponseTime_measurable R G.time_measurable).comp
              measurable_fst)).mul (by fun_prop)).add
            (((highUnionResponseTime_measurable R G.time_measurable).comp measurable_fst).mul
              ((highUnionResponseVector_measurable R G.vector_measurable γ).comp measurable_fst))
        · simp only [highUnionRawUpdate, rawPatchUpdate, responseCoordinateUpdate, Function.update_of_ne hl]
          fun_prop)

theorem highUnionSourceRegression_joint_measurable
    (η : ℝ) :
    Measurable (fun hx : HistoryMarked (fun i j => j ∈ highNeighborLabels i)
      (HighUnionMark E) × Covariate d => highUnionSourceRegression C R η hx.1 hx.2) :=
by
  let Ω := HistoryMarked (fun i j : HighWindowLabels d k => j ∈ highNeighborLabels i)
    (HighUnionMark E)
  have hcoef :=
    measurable_snd.comp (highUnionSourceState_measurable C R G)
  change
    Measurable (fun ωx : Ω × Covariate d =>
      highFrameField d k η (fun j => highFramePolynomial ((fun h : Ω => (highUnionSourceState C R h).2) ωx.1 j))
        ωx.2)
  let c := (fun h : Ω => (highUnionSourceState C R h).2)
  simp_rw [highFrameField_finite_evaluation]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro j hj
  apply Finset.measurable_sum
  intro γ hγ
  exact (((measurable_pi_apply γ).comp ((measurable_pi_apply j).comp hcoef)).comp measurable_fst).mul
    ((highPeriodizedChart_contDiff j (highFrameProfile_contDiff)
      (highFrameProfile_zero_of_window_zero)).continuous.measurable.comp
        measurable_snd)

end
end

section
/-! The original model constants are chosen before the extension domain.
All field norm bounds hold on every set, so the complete-row prior uses one
fixed frame radius and amplitude cutoff for all extension domains. -/

open scoped ContDiff

/-- Uniform original-model legality for actual complete-row canonical histories.
The coefficient radius and ternary amplitude cutoff precede `∀ U`, exactly
as required by the high-smoothness theorem in the manuscript. -/
theorem highUnionSource_original_model_uniform {d : ℕ} (C : ModelConstants d)
    (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr η0 : ℝ, 1 ≤ Cfr ∧ 0 < η0 ∧
      ∀ U : ExtensionDomain d,
      ∀ k F : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)), 4 ≤ k →
      ∀ (I : Type*) (_ : Fintype I) (E : I → Type*) (_ : (i : I) → MeasurableSpace (E i))
        (_ : (i : I) → StandardBorelSpace (E i))
        (R : HighUnionRowData d k F I E) (M : ℝ),
      HighUnionSourceGuards C M Cfr R →
      ∀ cf : ℝ, 0 ≤ cf → highWindowHolderConstant C * cf ≤ C.holderBound →
        cf * (k : ℝ)^(-C.smoothness) ≤ η0 →
      ∀ cm : ℝ, 0 ≤ cm → cm ≤ 1/C.densityUpper →
      ∀ h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E),
        |highUnionSourceMass C R h-1| ≤ cm/M →
      ∀ V : ℝ, |V-Q.v| ≤ Q.ρ →
      let p := highUnionSourceDensity C R h
      let f := highUnionSourceRegression C R (cf * (k : ℝ)^(-C.smoothness)) h
      ∃ hq : ∀ x y, 0 ≤ ternaryMass Q.a (f x) V y,
        Admissible (C.withDomain U) (normalizedDensityTernaryParameter p f
          (highFrameField_contDiff d k _ _).continuous.measurable Q.a_pos.ne' hq) := by
  obtain ⟨Cfr, hCfr, hbound⟩ := highFrameField_original_model_bounds C
  obtain ⟨η0, hη0, hguard⟩ := highFrame_ternary_amplitude_guards Q
  refine ⟨Cfr, η0, hCfr, hη0, ?_⟩
  intro U k F hk0 horder hk I hI E hE hEB R M G cf hcf hcfH hη cm hcm hcmU h hmass V hV
  letI := hk0
  letI := horder
  letI := hI
  letI := hE
  letI := hEB
  let η := cf * (k : ℝ)^(-C.smoothness)
  let P := fun j => highFramePolynomial ((highUnionSourceState C R h).2 j)
  let f := highFrameField d k η P
  let p := highUnionSourceDensity C R h
  have hP (j) :=
    (highFramePolynomial_coefficientL1_le _).trans (highUnionSourceState_coefficient_ball C R G h j)
  obtain ⟨_, hsupη⟩ := hguard η (by positivity) hη
  obtain ⟨hvalue, _, _, hnorm⟩ := hbound k hk0 hk cf hcf P hP
  have hlegal (x : Covariate d) := Q.legal (f x) V
    ((hvalue x).trans (hsupη.trans (by linarith [Q.ρ_pos]))) hV
  have hq :=
    fun x y => Q.c_pos.le.trans ((hlegal x).2.2.1 y)
  refine ⟨hq, ?_⟩
  have hF := highFrameField_contDiff d k η P
  have hp : Measurable p :=
    (highUnionSourceDensity_joint_measurable C R G).comp (measurable_const.prodMk measurable_id)
  have hraw : ∀ᵐ x ∂cubeVolume d,
      C.densityLower+1/M ≤ p x ∧ p x ≤ C.densityUpper-1/M :=
    Filter.Eventually.of_forall (fun x => highUnionSourceDensity_interval C R G h x)
  have hM := (highCenterResolution_guards C G.resolution).1
  have hM0 : 0 < M := by linarith
  have hint : Integrable p (cubeVolume d) := by
    have hfin : IsFiniteMeasure (cubeVolume d) := by
      constructor
      rw [cubeVolume_univ]
      exact ENNReal.one_lt_top
    apply (integrable_const C.densityUpper).mono' hp.aestronglyMeasurable
    filter_upwards [hraw] with x hx
    have hp0 : 0 ≤ p x := by linarith [C.densityLower_pos, one_div_pos.mpr hM0]
    rw [Real.norm_eq_abs, abs_of_nonneg hp0]
    linarith [one_div_pos.mpr hM0]
  refine ⟨highNormalizedDensity_measurable hp, hF.continuous.measurable,
    by
      filter_upwards [hraw] with x hx
      exact high_normalized_density_interval
        hM hcm hcmU hmass hx,
    highNormalizedDensity_normalized hint (by
        filter_upwards [hraw] with x hx
        change 0 ≤ p x
        linarith [C.densityLower_pos, one_div_pos.mpr hM0])
      (lt_of_lt_of_le (by norm_num)
        (high_raw_mass_lower hM hcm hcmU hmass)), ?_,
    (hlegal 0).1.le, (hlegal 0).2.1.le, ?_⟩
  · refine ⟨f, fun _ _ => rfl, (hF.of_le (by simp)).contDiffOn, ?_⟩
    exact (hnorm U.carrier).trans (ENNReal.ofReal_le_ofReal hcfH)
  · apply Filter.Eventually.of_forall
    intro x
    refine ⟨ternary_error_integrable Q.a V f hF.continuous.measurable x _,
      ternary_error_integrable Q.a V f hF.continuous.measurable x _,
      ternary_error_integrable Q.a V f hF.continuous.measurable x _,
      ternary_error_mean Q.a V f hF.continuous.measurable x Q.a_pos.ne' (hq x),
      ternary_error_variance Q.a V f hF.continuous.measurable x Q.a_pos.ne' (hq x), ?_⟩
    exact (ternary_error_fourth Q.a V f hF.continuous.measurable x Q.a_pos.ne' (hq x)).trans_le
      (by simpa only [ternary_fourth_central_moment Q.a_pos.ne', ModelConstants.withDomain] using (hlegal x).2.2.2)
end

/-! Genuine response probability floors on every raw history, including
mass-exceptional histories. The constants precede the extension domain. -/

/-- A larger frame constant imposes a smaller coefficient ball, and therefore
supplies every primitive guard for a smaller admissible frame constant. -/
theorem HighUnionSourceGuards.mono_frame {d k F : ℕ} {I : Type*} [Fintype I]
    {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    {C : ModelConstants d} {M Cfr Cfr' : ℝ} {R : HighUnionRowData d k F I E}
    (G : HighUnionSourceGuards C M Cfr R) (hfr : 1 ≤ Cfr') (hle : Cfr' ≤ Cfr) :
    HighUnionSourceGuards C M Cfr' R := by
  refine { G with frame := hfr, vector_ball := ?_ }
  intro i e
  exact (G.vector_ball i e).trans ((inv_le_inv₀ (by linarith : 0 < Cfr)
    (by linarith : 0 < Cfr')).mpr hle)

/-- The actual full-union polynomial regression gives a fixed strictly
positive ternary mass floor on all raw states, without a mass-good premise.
Thus mass-exceptional states still carry a genuine probability experiment. -/
theorem highUnionSource_ternary_floor_uniform {d : ℕ} (C : ModelConstants d)
    (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr η0 : ℝ, 1 ≤ Cfr ∧ 0 < η0 ∧
      ∀ k F : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)), 4 ≤ k →
      ∀ (I : Type*) (_ : Fintype I) (E : I → Type*) (_ : (i : I) → MeasurableSpace (E i))
        (R : HighUnionRowData d k F I E) (M : ℝ),
      HighUnionSourceGuards C M Cfr R →
      ∀ cf : ℝ, 0 ≤ cf → cf * (k : ℝ)^(-C.smoothness) ≤ η0 →
      ∀ h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E),
      ∀ V : ℝ, |V-Q.v| ≤ Q.ρ →
      ∀ x y, Q.c ≤ ternaryMass Q.a
        (highUnionSourceRegression C R (cf * (k : ℝ)^(-C.smoothness)) h x) V y := by
  obtain ⟨Cfr,hCfr,hbound⟩ := highFrameField_original_model_bounds C
  obtain ⟨η0,hη0,hguard⟩ := highFrame_ternary_amplitude_guards Q
  refine ⟨Cfr,η0,hCfr,hη0,?_⟩
  intro k F hk0 horder hk I hI E hE R M G cf hcf hη h V hV x y
  letI := hk0
  letI := horder
  letI := hI
  letI := hE
  let η := cf * (k : ℝ)^(-C.smoothness)
  have hP (j) :=
    (highFramePolynomial_coefficientL1_le _).trans (highUnionSourceState_coefficient_ball C R G h j)
  obtain ⟨_, hηsup⟩ := hguard η (by positivity) hη
  have hv := (hbound k hk0 hk cf hcf (fun j => highFramePolynomial ((highUnionSourceState C R h).2 j)) hP).1 x
  exact (Q.legal _ V (hv.trans (hηsup.trans (by linarith [Q.ρ_pos]))) hV).2.2.1 y

end NearlyMinimax
