module

public import NearlyMinimax.HighLocalFrame

@[expose] public section

noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Intercept bounds and actual absolute-packet slope centering, for source
reference-law mean-one balancing. -/

theorem finite_even_odd_sum_zero {I : Type*} [Fintype I]
    {e : Equiv.Perm I} {w f : I → ℝ}
    (hw : ∀ i, w (e i) = w i) (hf : ∀ i, f (e i) = -f i) :
    (∑ i, w i * f i) = 0 := by
  have he : (∑ i, w i * f i) = -(∑ i, w i * f i) := by
    trans ∑ i, w (e i) * f (e i)
    · symm
      apply Fintype.sum_equiv e
      simp
    trans ∑ i, -(w i * f i)
    · simp [*]
    exact Finset.sum_neg_distrib _
  linarith

section
variable (a b : ℝ) (ι : Type*) (m r D : ℕ)

def densityMarkReflection : Equiv.Perm (HighDensityMarkIndex m r D) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight (fun _ : Fin r => Fin.revPerm))

def packetMarkReflection (q : ℕ) : Equiv.Perm (HighPacketMarkIndex ι m r D q) :=
  Equiv.prodCongr (densityMarkReflection m r D) (Equiv.refl _)

end

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

section
variable (a b : ℝ) (ha : 0 < a) (hab : a < b) (m r D q : ℕ) {C : ℝ} {A : Z → ι → ι → ℝ}
  (hr : 1 ≤ r) (B : Z → Fin r → ℝ) (e : Z × HighPacketMarkIndex ι m r D q)

def highPacketIntercept : ℝ :=
  (densityPacketAtom a b m r D e.2.1).1

variable {r}

def highPacketSlope : ℝ :=
  densityMargin a b (highPacketIntercept a b m r D q e) / ((r : ℝ) * b) *
    ∑ l, (densityPacketAtom a b m r D e.2.1).2 l * B e.1 l

theorem highPacketIntercept_measurable :
    Measurable (highPacketIntercept (Z := Z) (ι := ι) a b m r D q) := by
  apply measurable_from_prod_countable_left
  intro h
  change Measurable (fun _ : Z => (densityPacketAtom a b m r D h.1).1)
  fun_prop

variable {B}

theorem highPacketSlope_measurable
    (hB : ∀ l, Measurable (fun ζ => B ζ l)) :
    Measurable (highPacketSlope (ι := ι) a b m D q B) := by
  apply measurable_from_prod_countable_left
  intro h
  unfold highPacketSlope highPacketIntercept
  measurability

include ha hab hr in
theorem highPacketSlope_bound
    (hB : ∀ ζ l, |B ζ l| ≤ 1)
    {e : Z × HighPacketMarkIndex ι m r D q} :
    |highPacketSlope a b m D q B e| ≤ (b - a) / (4 * b) :=
  localDensityReset_slope_bound a b ha hab r hr
    (densityPacketAtom_mem a b hab.le m r D e.2.1).1
    (densityPacketAtom_mem a b hab.le m r D e.2.1).2
    (fun _ l => B e.1 l) () (hB e.1)

theorem highPacketMarkWeight_abs_reflection
    {ζ : Z} (h : HighPacketMarkIndex ι m r D q) :
    |highPacketMarkWeight a b m r D q C A (ζ, packetMarkReflection ι m r D q h)| =
      |highPacketMarkWeight a b m r D q C A (ζ, h)| := by
  change |densityPacketWeight a b m r D (densityMarkReflection m r D h.1) *
      highResponseMarkWeight C q (A ζ) h.2| = _
  have densityPacketWeight_abs_reflection :
      |densityPacketWeight a b m r D (densityMarkReflection m r D h.1)| =
        |densityPacketWeight a b m r D h.1| := by
    change |densityPacketPrefactor a b r * exteriorWeight a b h.1.1 *
        (∏ l, densityDerivativeWeight (h.1.2 l).rev)| = _
    simp only [densityPacketWeight, abs_mul, Finset.abs_prod]
    have hp : (∏ l, |densityDerivativeWeight (h.1.2 l).rev|) =
        ∏ l, |densityDerivativeWeight (h.1.2 l)| := by
      apply Finset.prod_congr rfl
      intro l hl
      exact lobattoDerivativeWeight_abs_reflection
    rw [hp]
  rw [abs_mul, densityPacketWeight_abs_reflection, highPacketMarkWeight, abs_mul]

theorem highPacketSlope_reflection
    {ζ : Z} (h : HighPacketMarkIndex ι m r D q) :
    highPacketSlope a b m D q B (ζ, packetMarkReflection ι m r D q h) =
      -highPacketSlope a b m D q B (ζ, h) := by
  change densityMargin a b (exteriorNode a b (m + r) h.1.1) / ((r : ℝ) * b) *
      (∑ l, lobattoNode (derivativeOrder D) (h.1.2 l).rev * B ζ l) = _
  simp_rw [@lobattoNode_reflection (derivativeOrder D) (by unfold derivativeOrder; omega)]
  simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]
  rfl

theorem highPacketSlope_absolute_finite_sum_zero
    (ζ : Z) :
    (∑ h : HighPacketMarkIndex ι m r D q,
      |highPacketMarkWeight a b m r D q C A (ζ, h)| * highPacketSlope a b m D q B (ζ, h)) = 0 :=
  finite_even_odd_sum_zero
    (highPacketMarkWeight_abs_reflection a b m D q)
    (highPacketSlope_reflection a b m D q)

end

theorem absoluteMarkLaw_integral {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {w : E → ℝ} (hmw : Measurable w)
    (hpos : 0 < signedMarkMass μ w) (F : E → ℝ) :
    (∫ e, F e ∂absoluteMarkLaw μ w) = (∫ e, |w e| * F e ∂μ) / signedMarkMass μ w := by
  rw [absoluteMarkLaw, integral_withDensity_eq_integral_toReal_smul
    (hmw.abs.div_const _).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have he : (fun e => (ENNReal.ofReal (|w e| / signedMarkMass μ w)).toReal • F e) =
      (fun e => (|w e| * F e) / signedMarkMass μ w) := by
    funext e
    rw [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg (w e)) hpos.le), smul_eq_mul]
    ring
  rw [he, integral_div]

variable {σ : Measure Z} [IsFiniteMeasure σ] (a b : ℝ) (ha : 0 < a) (hab : a < b)
  (m r D q : ℕ) (hr : 1 ≤ r) (C : ℝ) (A : Z → ι → ι → ℝ)
  (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ)
  (hpos : 0 < highPacketMarkMass σ a b m r D q C A) {B : Z → Fin r → ℝ}
  (hmB : ∀ l, Measurable (fun ζ => B ζ l)) (hB : ∀ ζ l, |B ζ l| ≤ 1)
include ha hab hr hA hcost hpos hmB hB

theorem highPacketSlope_integrable :
    Integrable (highPacketSlope a b m D q B) (highPacketAbsoluteLaw σ a b m r D q C A) := by
  letI := highPacketAbsoluteLaw_probability hA hcost hpos
  apply (integrable_const ((b - a) / (4 * b))).mono'
    (highPacketSlope_measurable a b m D q hmB).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun e => by
    simpa only [Real.norm_eq_abs] using highPacketSlope_bound a b ha hab m D q hr hB)

/-- Absolute derivative-rule reflection kills the actual affine slope under
the genuine normalized absolute packet law. No desired slope mean is supplied. -/
theorem highPacketAbsoluteLaw_slope_integral_zero :
    (∫ e, highPacketSlope a b m D q B e ∂highPacketAbsoluteLaw σ a b m r D q C A) = 0 := by
  rw [highPacketAbsoluteLaw, absoluteMarkLaw_integral
    (highPacketMarkWeight_measurable D q C hA) hpos,
    integral_prod _
      ((highPacketMarkWeight_integrable a b m r D q C hA hcost).abs.mul_bdd
        (highPacketSlope_measurable a b m D q hmB).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun e => by
          simpa only [Real.norm_eq_abs] using highPacketSlope_bound a b ha hab m D q hr hB)))]
  simp only [integral_count, highPacketSlope_absolute_finite_sum_zero, integral_zero, zero_div]

end Packet
end

/-! The actual ordinary separated packet has a genuine centered reference
law; its slope centering follows from derivative-rule reflection. -/

section
variable {d : ℕ} (C : ModelConstants d)

def highCenterResolutionThreshold : ℝ :=
  max 2 (highCenterRadius C)⁻¹

theorem highCenterResolution_guards {M : ℝ}
    (hM : highCenterResolutionThreshold C ≤ M) : 2 ≤ M ∧ 1 / M ≤ highCenterRadius C := by
  have hM2 := (le_max_left _ _).trans hM
  refine ⟨hM2, ?_⟩
  apply (div_le_iff₀ (by linarith)).mpr
  have hh := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hM) (highCenterRadius_pos C).le
  rw [mul_inv_cancel₀ (highCenterRadius_pos C).ne'] at hh
  nlinarith

end

section
/-! A genuine finite tagged union of centered row references. Row selection
is weighted by its actual variation budget, preserving the source constant
and the signed generator action. Distinct zero-activation corrective tags are
allowed by the source and do not change the signed measure. -/

attribute [local instance] Classical.propDecidable

section
variable {J : Type*} [Fintype J] {E : J → Type*} [∀ j, MeasurableSpace (E j)]

section
variable (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (j : J)

theorem rowSigmaMk_measurable : Measurable (@Sigma.mk J E j) := by
  apply Measurable.of_le_map
  exact iInf_le _ j

theorem rowSigmaFunction_measurable {F : (j : J) → E j → ℝ}
    (hF : ∀ j, Measurable (F j)) : Measurable (fun e : Sigma E => F e.1 e.2) := by
  intro s hs
  change MeasurableSet[⨅ j, MeasurableSpace.map (Sigma.mk j)
    (inferInstance : MeasurableSpace (E j))] ((fun e : Sigma E => F e.1 e.2) ⁻¹' s)
  rw [MeasurableSpace.measurableSet_iInf]
  solve_by_elim

theorem highRowReferenceUnion_standardBorel [∀ j, StandardBorelSpace (E j)] :
    StandardBorelSpace (Sigma E) := by
  letI := fun j => upgradeStandardBorel (E j)
  letI : BorelSpace (Sigma E) := historySigma_borelSpace
  infer_instance

def highRowTotalMass : ℝ := ∑ j, B j

def highRowSelectionProbability : ℝ := B j / highRowTotalMass B

include hB in
theorem highRowSelectionProbability_nonneg :
    0 ≤ highRowSelectionProbability B j :=
  div_nonneg (hB j) (Finset.sum_nonneg (fun j _ => hB j))

theorem highRowSelectionProbability_pos (hB : ∀ j, 0 < B j)
    (hTotal : 0 < highRowTotalMass B) (j : J) : 0 < highRowSelectionProbability B j :=
  div_pos (hB j) hTotal

end

section
variable (π : (j : J) → Measure (E j)) (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) {F : Sigma E → ℝ}
  (hF : Measurable F) (hInt : ∀ j, Integrable (fun e => F ⟨j, e⟩) (π j))

theorem highRowSelectionProbability_sum (hTotal : highRowTotalMass B ≠ 0) :
    (∑ j, highRowSelectionProbability B j) = 1 := by
  unfold highRowSelectionProbability
  rw [← Finset.sum_div]
  exact div_self hTotal

/-- The actual positive reference law on the finite tagged mark union. -/
def highRowReferenceUnion : Measure (Sigma E) :=
  ∑ j, ENNReal.ofReal (highRowSelectionProbability B j) • (π j).map (Sigma.mk j)

theorem highRowReferenceUnion_probability
    [∀ j, IsProbabilityMeasure (π j)] {B : J → ℝ} (hB : ∀ j, 0 ≤ B j)
    (hTotal : 0 < highRowTotalMass B) : IsProbabilityMeasure (highRowReferenceUnion π B) := by
  constructor
  rw [highRowReferenceUnion, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.map_apply (rowSigmaMk_measurable _) MeasurableSet.univ,
    preimage_univ, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => highRowSelectionProbability_nonneg B hB j),
    highRowSelectionProbability_sum B hTotal.ne']
  norm_num

include hF hInt

variable {π}

theorem highRowReferenceUnion_integrable :
    Integrable F (highRowReferenceUnion π B) := by
  apply integrable_finsetSum_measure.mpr
  intro j _
  exact ((integrable_map_measure hF.aestronglyMeasurable (rowSigmaMk_measurable j).aemeasurable).mpr
    (hInt j)).smul_measure ENNReal.ofReal_ne_top

include hB

theorem highRowReferenceUnion_integral :
    (∫ e, F e ∂highRowReferenceUnion π B) =
      ∑ j, highRowSelectionProbability B j * ∫ e, F ⟨j, e⟩ ∂π j := by
  unfold highRowReferenceUnion
  rw [integral_finsetSum_measure (fun j _ =>
    ((integrable_map_measure hF.aestronglyMeasurable (rowSigmaMk_measurable j).aemeasurable).mpr
      (hInt j)).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_smul_measure, integral_map (rowSigmaMk_measurable j).aemeasurable hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal (highRowSelectionProbability_nonneg B hB j), smul_eq_mul]

end

variable {π : (j : J) → Measure (E j)} (B : J → ℝ) (hB : ∀ j, 0 ≤ B j)
  (w : (j : J) → E j → ℝ) (hw : ∀ j, Measurable (w j))
  (hInt : ∀ j, Integrable (w j) (π j))

def highRowUnionActivation (e : Sigma E) : ℝ :=
  w e.1 e.2 / highRowSelectionProbability B e.1

include hw

variable {w}

theorem highRowUnionActivation_measurable : Measurable (highRowUnionActivation B w) :=
  rowSigmaFunction_measurable (fun j => (hw j).div_const _)

include hInt

theorem highRowUnionActivation_integrable :
    Integrable (highRowUnionActivation B w) (highRowReferenceUnion π B) :=
  highRowReferenceUnion_integrable B (highRowUnionActivation_measurable B hw)
    (fun j => by simpa only [highRowUnionActivation] using
      (hInt j).div_const (highRowSelectionProbability B j))

include hB

/-- Every row is genuinely centered; hence so is the combined activation. -/
theorem highRowUnionActivation_centered
    (hCenter : ∀ j, (∫ e, w j e ∂π j) = 0) :
    (∫ e, highRowUnionActivation B w e ∂highRowReferenceUnion π B) = 0 := by
  rw [highRowReferenceUnion_integral B hB (highRowUnionActivation_measurable B hw)
    (fun j => by simpa only [highRowUnionActivation] using
      (hInt j).div_const (highRowSelectionProbability B j))]
  simp only [highRowUnionActivation, integral_div, hCenter, zero_div, mul_zero, Finset.sum_const_zero]

omit hB hw hInt

/-- The exact source activation budget is retained by the finite mixture. -/
theorem highRowUnionActivation_bound (hB : ∀ j, 0 < B j)
    (hTotal : 0 < highRowTotalMass B) (δ : ℝ) (hδ : 0 < δ)
    {w : (j : J) → E j → ℝ} (hw : ∀ j e, |w j e| ≤ B j / δ) {e : Sigma E} :
    |highRowUnionActivation B w e| ≤ highRowTotalMass B / δ := by
  have hα := highRowSelectionProbability_pos B hB hTotal e.1
  unfold highRowUnionActivation
  rw [abs_div, abs_of_pos hα]
  apply (div_le_iff₀ hα).mpr
  have he : highRowTotalMass B / δ * highRowSelectionProbability B e.1 = B e.1 / δ := by
    unfold highRowSelectionProbability
    field_simp
  simp [*]

include hB

end
end

section
/-! The paper's global tagged Xi reference construction: first mix the
absolute row laws with their true variation masses, then add exactly one
zero-weight corrective branch. The generator action and source activation
constant are preserved by actual positive-measure integral identities. -/

attribute [local instance] Classical.propDecidable

section
variable {J : Type*} [Fintype J] {E : J → Type*} [∀ j, MeasurableSpace (E j)]

section
variable (slope : (j : J) → E j → ℝ) (π : (j : J) → Measure (E j)) (B : J → ℝ)
  (hB : ∀ j, 0 ≤ B j) (intercept : (j : J) → E j → ℝ)
  (hIntercept : ∀ j, Measurable (intercept j)) (w : (j : J) → E j → ℝ)
  (hw : ∀ j, Measurable (w j)) (hInt : ∀ j, Integrable (w j) (π j))
  (hCenter : ∀ j, (∫ e, w j e ∂π j) = 0) (δ : ℝ)

def highCenteredRowUnionLaw :
    Measure ((Sigma E) ⊕ Unit) := balancedReferenceLaw (highRowReferenceUnion π B) δ

def highCenteredRowUnionActivation :
    (Sigma E) ⊕ Unit → ℝ := balancedActivation (highRowUnionActivation B w) δ

def highCenteredRowUnionIntercept : (Sigma E) ⊕ Unit → ℝ :=
  balancedIntercept (fun e : Sigma E => intercept e.1 e.2) δ
    (∫ e : Sigma E, intercept e.1 e.2 ∂highRowReferenceUnion π B)

def highCenteredRowUnionSlope : (Sigma E) ⊕ Unit → ℝ :=
  balancedSlope (fun e : Sigma E => slope e.1 e.2)

include hB hw hInt hCenter in
theorem highCenteredRowUnionActivation_centered
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ e, highCenteredRowUnionActivation B w δ e ∂highCenteredRowUnionLaw π B δ) = 0 :=
  show ∫ e, balancedActivation (highRowUnionActivation B w) δ e ∂balancedReferenceLaw (highRowReferenceUnion π B) δ = 0
  by
    have hc := highRowUnionActivation_centered B hB hw hInt hCenter
    have hh := balancedActivation_integral hδ hδ1
      (highRowUnionActivation_measurable B hw) (fun _ => 1) measurable_const
      (by simpa only [mul_one] using (highRowUnionActivation_integrable B hw hInt))
    grind

theorem highCenteredRowUnionActivation_bound (hB : ∀ j, 0 < B j)
    (hTotal : 0 < highRowTotalMass B) {w : (j : J) → E j → ℝ}
    (hw : ∀ j e, |w j e| ≤ B j) {δ : ℝ} (hδ : 0 < δ) {e : (Sigma E) ⊕ Unit} :
    |highCenteredRowUnionActivation B w δ e| ≤ highRowTotalMass B / δ := by
  apply balancedActivation_bound hδ hTotal.le
  intro e
  simpa only [div_one] using highRowUnionActivation_bound B hB hTotal 1 (by norm_num) (by simp [*])

include hIntercept

omit hIntercept
include hB

theorem highCenteredRowUnionSlope_integral_zero
    (hTotal : 0 < highRowTotalMass B)
    {slope : (j : J) → E j → ℝ} (hSlope : ∀ j, Measurable (slope j))
    (hiSlope : ∀ j, Integrable (slope j) (π j))
    (hCenter : ∀ j, (∫ e, slope j e ∂π j) = 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∫ e, highCenteredRowUnionSlope slope e ∂highCenteredRowUnionLaw π B δ) = 0 :=
  balancedSlope_integral_zero hδ0 hδ1 (rowSigmaFunction_measurable hSlope)
    (highRowReferenceUnion_integrable B (rowSigmaFunction_measurable hSlope) hiSlope)
    (by
      rw [highRowReferenceUnion_integral B hB (rowSigmaFunction_measurable hSlope) hiSlope]
      simp only [hCenter]
      rw [← Finset.sum_mul, highRowSelectionProbability_sum B hTotal.ne', one_mul])

end

variable {d : ℕ} {C : ModelConstants d} {π : (j : J) → Measure (E j)}
  [∀ j, IsProbabilityMeasure (π j)] {B : J → ℝ} (hB : ∀ j, 0 ≤ B j)
  (hTotal : 0 < highRowTotalMass B) {slope intercept : (j : J) → E j → ℝ}
  (hIntercept : ∀ j, Measurable (intercept j)) {M : ℝ}
  (hM : highCenterResolutionThreshold C ≤ M)
include hB hTotal hIntercept

include hM

/-- The source's single corrective intercept is legal at its uniform
resolution threshold, for the actual total union intercept mean. -/
theorem highCenteredRowUnionIntercept_source_interval
    (hBound : ∀ j e, intercept j e ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M)) :
    ∀ e, highCenteredRowUnionIntercept π B intercept (highCenterMix C) e ∈
      Icc (C.densityLower+1/M) (C.densityUpper-1/M) := by
  letI := highRowReferenceUnion_probability π hB hTotal
  have hg := highCenterResolution_guards C hM
  intro e
  cases e with
  | inl e => solve_by_elim
  | inr u =>
    exact sourceBalancedResetAnchor_mem C (by linarith) hg.2
      (boundedIntercept_mean_mem (rowSigmaFunction_measurable hIntercept) (fun e => hBound e.1 e.2))

end
end

section
/-! The actual full local signed-generator score. A genuine mark law acts
on the reset density and coefficient vector. The variance derivative occurs
exactly once, after the ordinary and fine-pair row actions are combined. -/

attribute [local instance] Classical.propDecidable

section
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

section
variable {n : ℕ} (π : Measure E) (activation : E → ℝ) (hAct : Integrable activation π)
  (a V η : ℝ) (ha : a ≠ 0) (pPlus : ℝ) (hpPlus : 0 ≤ pPlus) (p : Fin n → ℝ)
  (pReset : E → Fin n → ℝ) (hReset : ∀ i, Measurable (fun e => pReset e i))
  (hBound : ∀ e i, |pReset e i| ≤ pPlus) (cReset : E → ι → ℝ)
  (hc : ∀ γ, Measurable (fun e => cReset e γ)) (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ)
  {v : ι → ℝ} (hp : ∀ i b, 0 ≤ ternaryMass a (coefficientRegression η g w φ v i) V b)
  (c : ι → ℝ) (y : Fin n → Fin 3)

def highMarkedResponseAction : ℝ :=
  ∫ e, activation e * (∏ i, pReset e i) *
    highResponseProduct a V η g w φ (cReset e) y ∂π

def highMarkedLocalScore : ℝ :=
  (highMarkedResponseAction π activation a V η pReset cReset g w φ y -
    η ^ 2 * (∏ i, p i) * ∑ i, (w i) ^ 2 * highResponseVarianceTerm a V η g w φ c y i) /
    ((∏ i, p i) * highResponseProduct a V η g w φ c y)

include hc

variable {cReset φ}

theorem highMarkedResponseProduct_measurable :
    Measurable (fun e => highResponseProduct a V η g w φ (cReset e) y) := by
  unfold highResponseProduct
  apply Finset.measurable_fun_prod
  intro i _
  apply ternaryMass_measurable_comp
  unfold coefficientRegression
  fun_prop

omit hc
include ha hp

variable {g w}

theorem highMarkedResponseProduct_abs_le_one : |highResponseProduct a V η g w φ v y| ≤ 1 := by
  unfold highResponseProduct
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀
  · simp
  · intro i _
    rw [abs_of_nonneg (hp i (y i))]
    exact ternary_mass_le_one ha (hp i)

omit hp
include hAct hpPlus hReset hBound hc

omit hAct hpPlus hReset hBound hc

/-- The full marked score is conditionally centered whenever the actual
signed density action vanishes. For the source row union this primitive
comes from each row's proved conditional zero-mass rule. -/
theorem highMarkedLocalScore_centered
    (hpd : ∀ i, p i ≠ 0)
    (hp : ∀ i b, 0 < ternaryMass a (coefficientRegression η g w φ c i) V b)
    (hInt : ∀ y, Integrable (fun e => activation e * (∏ i, pReset e i) *
      highResponseProduct a V η g w φ (cReset e) y) π)
    (hDensity : (∫ e, activation e * ∏ i, pReset e i ∂π) = 0) :
    (∫ y, highMarkedLocalScore π activation a V η p pReset cReset g w φ c y
      ∂Measure.pi (fun i => ternaryIndexMeasure (coefficientRegression η g w φ c i) V
        ha (fun b => (hp i b).le))) = 0 := by
  rw [ternary_index_product_integral]
  change (∑ y, highResponseProduct a V η g w φ c y *
    highMarkedLocalScore π activation a V η p pReset cReset g w φ c y) = 0
  have he (y : Fin n → Fin 3) :
      highResponseProduct a V η g w φ c y *
        highMarkedLocalScore π activation a V η p pReset cReset g w φ c y =
      (highMarkedResponseAction π activation a V η pReset cReset g w φ y -
        η ^ 2 * (∏ i, p i) * ∑ i, (w i) ^ 2 *
          highResponseVarianceTerm a V η g w φ c y i) / (∏ i, p i) := by
    have hL : highResponseProduct a V η g w φ c y ≠ 0 :=
      ne_of_gt (Finset.prod_pos (fun i _ => hp i (y i)))
    unfold highMarkedLocalScore
    field_simp
  simp_rw [he]
  have highMarkedResponseAction_sum :
      (∑ y : Fin n → Fin 3, highMarkedResponseAction π activation a V η pReset cReset g w φ y) =
        ∫ e, activation e * ∏ i, pReset e i ∂π := by
    unfold highMarkedResponseAction
    rw [← integral_finsetSum Finset.univ (fun y _ => hInt y)]
    simp_rw [← Finset.mul_sum, high_response_product_normalized ha, mul_one]
  rw [← Finset.sum_div, Finset.sum_sub_distrib,
    highMarkedResponseAction_sum,
    hDensity, ← Finset.mul_sum, Finset.sum_comm]
  have high_response_variance_term_sum_zero
      (a V η : ℝ) (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ) (i : Fin n) :
      ∑ y : Fin n → Fin 3, highResponseVarianceTerm a V η g w φ c y i = 0 := by
    simpa only [highResponseVarianceTerm, patchVarianceTerm, zero_mul, add_zero] using
      patch_variance_term_sum_zero a V 0 (coefficientRegression η g w φ c) (fun _ => 0) 0 i
  simp only [← Finset.mul_sum, high_response_variance_term_sum_zero,
    mul_zero, Finset.sum_const_zero, sub_zero, zero_div]

end

theorem highMarkedLocalScore_depends_on_support {n : ℕ} {π : Measure E}
    {activation : E → ℝ} {a V η : ℝ} {p : Fin n → ℝ} {pReset : E → Fin n → ℝ}
    {cReset : E → ι → ℝ} {g w : Fin n → ℝ} {φ : Fin n → ι → ℝ} {c : ι → ℝ}
    {S : Finset (Fin n)} (hw : ∀ i, i ∉ S → w i = 0)
    {y y' : Fin n → Fin 3} (hyy : ∀ i ∈ S, y i = y' i)
    (hpd : ∀ i, p i ≠ 0)
    (hp : ∀ i b, 0 < ternaryMass a (coefficientRegression η g w φ c i) V b) :
    highMarkedLocalScore π activation a V η p pReset cReset g w φ c y =
      highMarkedLocalScore π activation a V η p pReset cReset g w φ c y' := by
  have hLy : highResponseProduct a V η g w φ c y ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun i _ => hp i (y i)))
  have hLy' : highResponseProduct a V η g w φ c y' ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun i _ => hp i (y' i)))
  have hfirst : highMarkedResponseAction π activation a V η pReset cReset g w φ y /
      highResponseProduct a V η g w φ c y =
    highMarkedResponseAction π activation a V η pReset cReset g w φ y' /
      highResponseProduct a V η g w φ c y' := by
    unfold highMarkedResponseAction
    rw [← integral_div, ← integral_div]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro e
    simp only [mul_div_assoc]
    let v := cReset e
    have high_response_ratio_depends_on_support :
        highResponseProduct a V η g w φ v y / highResponseProduct a V η g w φ c y =
          highResponseProduct a V η g w φ v y' / highResponseProduct a V η g w φ c y' := by
      let outside (z : Fin n → Fin 3) :=
        ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, ternaryMass a (g i) V (z i)
      let inside (z : Fin n → Fin 3) (u : ι → ℝ) :=
        ∏ i ∈ S, ternaryMass a (coefficientRegression η g w φ u i) V (z i)
      have hfactor (z : Fin n → Fin 3) (u : ι → ℝ) :
          highResponseProduct a V η g w φ u z = outside z * inside z u := by
        unfold highResponseProduct
        rw [← Finset.prod_sdiff (Finset.subset_univ S)]
        dsimp [outside, inside]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        simp [coefficientRegression, hw i (Finset.mem_sdiff.mp hi).2]
      have hout (z : Fin n → Fin 3) : outside z ≠ 0 := by
        apply ne_of_gt
        apply Finset.prod_pos
        intro i hi
        simpa [coefficientRegression, hw i (Finset.mem_sdiff.mp hi).2] using hp i (z i)
      have hs (u : ι → ℝ) : inside y u = inside y' u := by
        apply Finset.prod_congr rfl
        solve_by_elim
      rw [hfactor, hfactor, hfactor, hfactor, hs, hs]
      field_simp [hout y, hout y', ne_of_gt (Finset.prod_pos (fun i _ => hp i (y' i)))]
    rw [high_response_ratio_depends_on_support]
  have hvar :
      (∑ i, (w i) ^ 2 * highResponseVarianceTerm a V η g w φ c y i) /
        highResponseProduct a V η g w φ c y =
      (∑ i, (w i) ^ 2 * highResponseVarianceTerm a V η g w φ c y' i) /
        highResponseProduct a V η g w φ c y' := by
    simp_rw [Finset.sum_div, mul_div_assoc,
      high_response_variance_ratio (fun i => hp i (y i)),
      high_response_variance_ratio (fun i => hp i (y' i))]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · rw [hyy i hi]
    · simp [hw i hi]
  have hrep (z : Fin n → Fin 3) (hL : highResponseProduct a V η g w φ c z ≠ 0) :
      highMarkedLocalScore π activation a V η p pReset cReset g w φ c z =
      (highMarkedResponseAction π activation a V η pReset cReset g w φ z /
        highResponseProduct a V η g w φ c z) / (∏ i, p i) -
      η ^ 2 * ((∑ i, (w i) ^ 2 * highResponseVarianceTerm a V η g w φ c z i) /
        highResponseProduct a V η g w φ c z) := by
    unfold highMarkedLocalScore
    field_simp [Finset.prod_ne_zero_iff.mpr (fun i _ => hpd i), hL]
  simp [*]

end
end

section
/-! Disjoint-patch orthogonality and the exact torus overlap bound for the
complete marked local generator, with its variance correction counted once.
The final endpoint uses the actual polynomial field decomposition. -/

attribute [local instance] Classical.propDecidable

section GenericFamily
variable {J ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

theorem highMarkedLocalScores_orthogonal {n : ℕ}
    {π : J → Measure E} {activation : J → E → ℝ} {a V η : ℝ} {ha : a ≠ 0}
    {p : Fin n → ℝ} {pReset : J → E → Fin n → ℝ}
    {cReset : J → E → ι → ℝ} {g w : J → Fin n → ℝ}
    {φ : J → Fin n → ι → ℝ} {c : J → ι → ℝ} {f : Fin n → ℝ}
    (hreg : ∀ j, coefficientRegression η (g j) (w j) (φ j) (c j) = f)
    {S : J → Finset (Fin n)} (hw : ∀ j i, i ∉ S j → w j i = 0)
    (hpd : ∀ i, p i ≠ 0) (hp : ∀ i b, 0 < ternaryMass a (f i) V b)
    (hInt : ∀ j y, Integrable (fun e => activation j e * (∏ i, pReset j e i) *
      highResponseProduct a V η (g j) (w j) (φ j) (cReset j e) y) (π j))
    (hDensity : ∀ j, (∫ e, activation j e * ∏ i, pReset j e i ∂π j) = 0)
    {j l : J} (hST : Disjoint (S j) (S l)) :
    (∫ y, highMarkedLocalScore (π j) (activation j) a V η p (pReset j) (cReset j)
      (g j) (w j) (φ j) (c j) y *
      highMarkedLocalScore (π l) (activation l) a V η p (pReset l) (cReset l)
        (g l) (w l) (φ l) (c l) y
      ∂Measure.pi (fun i => ternaryIndexMeasure (f i) V ha (fun b => (hp i b).le))) = 0 := by
  have hp' (j : J) (i : Fin n) (b : Fin 3) :
      0 < ternaryMass a (coefficientRegression η (g j) (w j) (φ j) (c j) i) V b := by
    simp [*]
  apply local_response_scores_orthogonal hST
  · intro y y' hyy
    exact highMarkedLocalScore_depends_on_support (hw j) hyy hpd (hp' j)
  · intro y y' hyy
    exact highMarkedLocalScore_depends_on_support (hw l) hyy hpd (hp' l)
  · simpa only [hreg j] using highMarkedLocalScore_centered (π j) (activation j) a V η ha p
          (pReset j) (c j) hpd (hp' j) (hInt j) (hDensity j)

end GenericFamily

section ActualField
variable {E : Type*} [MeasurableSpace E]

variable {d k D n : ℕ} [NeZero k] (hk : 4 ≤ k) (π : HighWindowLabels d k → Measure E)
  (activation : HighWindowLabels d k → E → ℝ)
  (hAct : ∀ j, Integrable (activation j) (π j)) (a V η pPlus : ℝ) (ha : a ≠ 0)
  (hpPlus : 0 ≤ pPlus) (p : Fin n → ℝ) (pReset : HighWindowLabels d k → E → Fin n → ℝ)
  (hReset : ∀ j i, Measurable (fun e => pReset j e i))
  (hBound : ∀ j e i, |pReset j e i| ≤ pPlus)
  (cReset : HighWindowLabels d k → E → HighFrameIndex d D → ℝ)
  (hcReset : ∀ j γ, Measurable (fun e => cReset j e γ))
  (c : HighWindowLabels d k → HighFrameIndex d D → ℝ) (x : Fin n → Covariate d)
  (hpd : ∀ i, p i ≠ 0)
  (hp : ∀ i b, 0 < ternaryMass a
      (highFrameField d k η (fun l => highFramePolynomial (c l)) (x i)) V b)
  (hpReset : ∀ j e i b, 0 ≤ ternaryMass a
      (coefficientRegression η (fun i => highLocalFieldWithout η c j (x i))
        (fun i => highPeriodicTensor j (x i))
        (fun i => highLocalFrameFeature j (x i)) (cReset j e) i) V b)
  (hDensity : ∀ j, (∫ e, activation j e * ∏ i, pReset j e i ∂π j) = 0)
  (j : HighWindowLabels d k)

def highFrameMarkedScore
    (y : Fin n → Fin 3) : ℝ :=
  highMarkedLocalScore (π j) (activation j) a V η p (pReset j) (cReset j)
    (fun i => highLocalFieldWithout η c j (x i))
    (fun i => highPeriodicTensor j (x i))
    (fun i => highLocalFrameFeature j (x i)) (c j) y

include hk hAct hpPlus hReset hBound hcReset hpd hpReset hDensity

/-- Conditional orthogonality of the true complete signed-generator scores
is proved from actual response normalization, conditional density zero mass,
and the original window supports. -/
theorem highFrameMarkedScore_orthogonal {l : HighWindowLabels d k} (hjl : l ∉ highNeighborLabels j) :
    (∫ y, highFrameMarkedScore π activation a V η p pReset cReset c x j y *
      highFrameMarkedScore π activation a V η p pReset cReset c x l y
      ∂Measure.pi (fun i => ternaryIndexMeasure
        (highFrameField d k η (fun l => highFramePolynomial (c l)) (x i)) V
        ha (fun b => (hp i b).le))) = 0 := highMarkedLocalScores_orthogonal
    (fun j => highFrameField_coefficientRegression hk η c j x)
    (fun j i hi => by
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, highPeriodicTensor_supported_patch h⟩))
    hpd hp (fun j y => by
      let cReset := cReset j
      let g : Fin n → ℝ := fun i => (highLocalFieldWithout η c j (x i))
      let w : Fin n → ℝ := fun i => (highPeriodicTensor j (x i))
      let φ : Fin n → (HighFrameIndex d D) → ℝ := fun i => (highLocalFrameFeature j (x i))
      have hDensity := (hAct j).mul_bdd
        (Finset.measurable_fun_prod _ (fun i _ => hReset j i)).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun e => by
          simpa only [Real.norm_eq_abs] using
            finite_density_product_abs_bound hpPlus (hBound j e)))
      exact hDensity.mul_bdd (highMarkedResponseProduct_measurable a V η (hcReset j) g w y).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun e => by
          simpa only [Real.norm_eq_abs] using
            highMarkedResponseProduct_abs_le_one a V η ha (hpReset j e) y))) hDensity
    (by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact Set.disjoint_left.mp (highTorusPatch_disjoint_of_not_neighbor hjl)
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)

/-- The exact source overlap factor is established for the complete union
score, after the single variance correction and the genuine local field
decomposition. No covariance or score-energy bound is a premise. -/
theorem highFrameMarkedScore_energy_bound :
    (∫ y, (∑ j, highFrameMarkedScore π activation a V η p pReset cReset c x j y)^2
      ∂Measure.pi (fun i => ternaryIndexMeasure
        (highFrameField d k η (fun l => highFramePolynomial (c l)) (x i)) V
        ha (fun b => (hp i b).le))) ≤
      (3^d : ℕ) * ∑ j, ∫ y,
        (highFrameMarkedScore π activation a V η p pReset cReset c x j y)^2
        ∂Measure.pi (fun i => ternaryIndexMeasure
          (highFrameField d k η (fun l => highFramePolynomial (c l)) (x i)) V
          ha (fun b => (hp i b).le)) := by
  apply finite_overlap_variance_bound
  · intro j l
    exact ⟨highNeighborLabels_symmetric, highNeighborLabels_symmetric (l := j)⟩
  · intro j
    convert highNeighborLabels_card_le j using 1
    simp
  · intro j l hjl
    exact highFrameMarkedScore_orthogonal hk π activation hAct a V η pPlus ha hpPlus
      p pReset hReset hBound cReset hcReset c x hpd hp hpReset hDensity j hjl

end ActualField
end

section
/-! Genuine all-count Taylor bounds for arbitrary finite density-response
atom tensors and their true absolute positive reference law. Both ordinary
and fine three-point density selectors are instances of these tensors. -/

attribute [local instance] Classical.propDecidable

section
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

end

section Reference
variable {ι J Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [MeasurableSpace Z]

def responseTensorWeight (q : ℕ) (C : ℝ) (weights : J → ℝ)
    (A : Z → ι → ι → ℝ) (e : Z × (J × HighResponseMarkIndex ι q)) : ℝ :=
  weights e.2.1 * highResponseMarkWeight C q (A e.1) e.2.2

/-- Actual absolute-reference all-count raw response action is bounded by
its true variation mass and an η² Taylor factor. The variation is an
integral of the constructed signed atom weights. -/
theorem responseTensor_reference_all_count_bound {n : ℕ}
    {σ : Measure Z} [IsFiniteMeasure σ] {q : ℕ} (hn : 1 ≤ n)
    {C a V η ρ pPlus : ℝ} (hC : 0 < C) (ha : 0 < a) (hη : 0 ≤ η)
    (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ/2) (hpPlus : 0 ≤ pPlus)
    {weights : J → ℝ} {A : Z → ι → ι → ℝ}
    (hm : Measurable (responseTensorWeight q C weights A))
    (hi : Integrable (responseTensorWeight q C weights A) (σ.prod Measure.count))
    (hpos : 0 < signedMarkMass (σ.prod Measure.count) (responseTensorWeight q C weights A))
    {pReset : Z → J → Fin n → ℝ}
    (hmReset : ∀ e i, Measurable (fun ζ => pReset ζ e i))
    (hReset : ∀ ζ e i, |pReset ζ e i| ≤ pPlus)
    {g w : Fin n → ℝ} {φ : Fin n → ι → ℝ} {c : ι → ℝ}
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, (∑ γ, |v γ|) ≤ C⁻¹ → ∀ i, |∑ γ, φ i γ*v γ| ≤ 1)
    (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y)
    {y : Fin n → Fin 3} :
    |highMarkedResponseAction
      (absoluteMarkLaw (σ.prod Measure.count) (responseTensorWeight q C weights A))
      (absoluteActivation (σ.prod Measure.count) (responseTensorWeight q C weights A)) a V η
      (fun e => pReset e.1 e.2.1)
      (fun e => coefficientReset c (highResponseMarkAtom C e.2.2).2 (highResponseMarkAtom C e.2.2).1)
      g w φ y| ≤
      (pPlus^n * highSeparatedDerivativeBudget a ρ * (n : ℝ)^2 * η^2) *
        signedMarkMass (σ.prod Measure.count) (responseTensorWeight q C weights A) := by
  let ν : Measure (Z × (J × HighResponseMarkIndex ι q)) := σ.prod Measure.count
  let W := responseTensorWeight q C weights A
  let Φ := fun v => highResponseProduct a V η g w φ v y
  let O : Z × (J × HighResponseMarkIndex ι q) → ℝ := fun e => (∏ i, pReset e.1 e.2.1 i) *
    Φ (coefficientReset c (highResponseMarkAtom C e.2.2).2 (highResponseMarkAtom C e.2.2).1)
  let K := pPlus^n * highSeparatedDerivativeBudget a ρ * (n : ℝ)^2 * η^2
  have hCoef (γ) : Measurable (fun e : Z × (J × HighResponseMarkIndex ι q) =>
      coefficientReset c (highResponseMarkAtom C e.2.2).2 (highResponseMarkAtom C e.2.2).1 γ) :=
    (measurable_of_countable (fun e : J × HighResponseMarkIndex ι q =>
      coefficientReset c (highResponseMarkAtom C e.2).2 (highResponseMarkAtom C e.2).1 γ)).comp measurable_snd
  have hO : Measurable O := (Finset.measurable_fun_prod _ (fun i _ => measurable_from_prod_countable_left (fun e => hmReset e.1 i))).mul
    (highMarkedResponseProduct_measurable a V η hCoef g w y)
  have hΦ (r : HighResponseMarkIndex ι q) :
      |Φ (coefficientReset c (highResponseMarkAtom C r).2 (highResponseMarkAtom C r).1)| ≤ 1 := by
    apply highMarkedResponseProduct_abs_le_one a V η ha.ne'
    intro i b
    apply hp _
    have hprof := hφ _
      (@coefficientReset_mem_ball _ _ C c (highResponseMarkAtom C r).2
        (highResponseMarkAtom C r).1 (responseNode_mem_unit q r.2.2) hc
        (covarianceAtom_mem_ball C hC _ _ _ _)) i
    change |g i+η*w i*(∑ γ, φ i γ*coefficientReset c
      (highResponseMarkAtom C r).2 (highResponseMarkAtom C r).1 γ)| ≤ ρ
    have hh : |η*w i*(∑ γ, φ i γ*coefficientReset c
        (highResponseMarkAtom C r).2 (highResponseMarkAtom C r).1 γ)| ≤ η := by
      rw [abs_mul,abs_mul,abs_of_nonneg hη]
      nlinarith [mul_le_mul_of_nonneg_left
        (mul_le_mul (hw i) hprof (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)) hη]
    grind
  have hOb (e) : ‖O e‖ ≤ pPlus^n := by
    change |(∏ i, pReset e.1 e.2.1 i)*Φ _| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (finite_density_product_abs_bound hpPlus (hReset e.1 e.2.1))
      (hΦ e.2.2) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hWO := hi.mul_bdd hO.aestronglyMeasurable (Filter.Eventually.of_forall hOb)
  have hSlice (ζ) : |∫ e : J × HighResponseMarkIndex ι q, W (ζ,e)*O (ζ,e) ∂Measure.count| ≤
      K * ∫ e : J × HighResponseMarkIndex ι q, |W (ζ,e)| ∂Measure.count := by
    simp only [integral_count]
    let A' := A ζ
    let pReset' := pReset ζ
    have responseTensor_slice_all_count_bound :
        |∑ e : J × HighResponseMarkIndex ι q,
          weights e.1 * highResponseMarkWeight C q A' e.2 * (∏ i, pReset' e.1 i) *
            highResponseProduct a V η g w φ
              (coefficientReset c (highResponseMarkAtom C e.2).2
                (highResponseMarkAtom C e.2).1) y| ≤
          (pPlus^n * highSeparatedDerivativeBudget a ρ * (n : ℝ)^2 * η^2) *
            ∑ e : J × HighResponseMarkIndex ι q, |weights e.1 * highResponseMarkWeight C q A' e.2| := by
      have he : (∑ e : J × HighResponseMarkIndex ι q,
          weights e.1 * highResponseMarkWeight C q A' e.2 * (∏ i, pReset' e.1 i) *
            highResponseProduct a V η g w φ
              (coefficientReset c (highResponseMarkAtom C e.2).2
                (highResponseMarkAtom C e.2).1) y) =
          highDensityResponseAction q C weights (fun _ => A') c
            (fun e => ∏ i, pReset' e i) (fun v => highResponseProduct a V η g w φ v y) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro e _
        have hh (r : HighResponseMarkIndex ι q) :
            weights e * highResponseMarkWeight C q A' r * (∏ i, pReset' e i) *
              highResponseProduct a V η g w φ
                (coefficientReset c (highResponseMarkAtom C r).2 (highResponseMarkAtom C r).1) y =
            (weights e*(∏ i, pReset' e i)) * (highResponseMarkWeight C q A' r *
              highResponseProduct a V η g w φ
                (coefficientReset c (highResponseMarkAtom C r).2 (highResponseMarkAtom C r).1) y) := by ring
        simp only [hh, ← Finset.mul_sum]
        rw [highResponseMark_action q C A' c (fun v => highResponseProduct a V η g w φ v y)]
      rw [he]
      apply (high_density_response_product_abs_bound q hn hC ha hη hρ hηρ hpPlus
        weights (fun _ => A') hc hg hw hφ hp (hReset ζ) y).trans_eq
      rw [Fintype.sum_prod_type]
      simp only [abs_mul]
      simp_rw [← Finset.mul_sum]
      rw [highResponseMark_variation]
      unfold highResponsePacketCost highLocalDerivativeConstant highSeparatedDerivativeBudget
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
    simpa only [W,O,Φ,K,responseTensorWeight,mul_assoc] using
      responseTensor_slice_all_count_bound
  unfold highMarkedResponseAction
  have he : (fun e => absoluteActivation ν W e * (∏ i, pReset e.1 e.2.1 i) *
      highResponseProduct a V η g w φ
        (coefficientReset c (highResponseMarkAtom C e.2.2).2 (highResponseMarkAtom C e.2.2).1) y) =
      (fun e => absoluteActivation ν W e * O e) := by grind
  rw [he,absoluteMarkLaw_activation_integral hm hpos O,integral_prod _ hWO]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono hWO.integral_prod_left.abs (hi.abs.integral_prod_left.const_mul K) hSlice).trans_eq
  rw [integral_const_mul, ← integral_prod _ hi.abs]
  rfl

end Reference
end

end NearlyMinimax
