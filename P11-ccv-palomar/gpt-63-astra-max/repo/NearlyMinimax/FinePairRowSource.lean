module

public import NearlyMinimax.FinePairResponsePacket
public import NearlyMinimax.HighUnionSource

@[expose] public section

noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

/-! The three genuine source fine-pair rows, on their actual finite-atom
and time/hyperplane mark spaces. The single global balancing law is applied
later by `HighUnionRowData`; these are its uncentered absolute row laws. -/

inductive FinePairRowTag where
  | unit | coarse | fine
  deriving DecidableEq, Fintype

def FinePairRowMark (d D M q : ℕ) : FinePairRowTag → Type
  | .unit => Unit × HighPacketMarkIndex (HighFrameIndex d D) D 2 D q
  | .coarse => (ℝ × FinePairFieldMark d) × HighPacketMarkIndex (HighFrameIndex d D) D 2 D q
  | .fine => (ℝ × FinePairFieldMark d) × FinePairPacketIndex (HighFrameIndex d D) M q

instance finePairRowMark_measurable (d D M q : ℕ) (i : FinePairRowTag) :
    MeasurableSpace (FinePairRowMark d D M q i) := by
  cases i <;> dsimp [FinePairRowMark] <;> infer_instance

instance finePairRowMark_standardBorel (d D M q : ℕ) (i : FinePairRowTag) :
    StandardBorelSpace (FinePairRowMark d D M q i) := by
  letI : StandardBorelSpace (ℝ × FinePairFieldMark d) := by infer_instance
  letI : StandardBorelSpace (HighPacketMarkIndex (HighFrameIndex d D) D 2 D q) := by infer_instance
  letI : StandardBorelSpace (FinePairPacketIndex (HighFrameIndex d D) M q) := by infer_instance
  cases i <;> dsimp [FinePairRowMark, finePairRowMark_measurable] <;> infer_instance

def finePairRowLaw (d D M q : ℕ) (a b C T₀ N : ℝ) :
    (i : FinePairRowTag) → Measure (FinePairRowMark d D M q i)
  | .unit => highPacketAbsoluteLaw (Measure.dirac ()) a b D 2 D q C
      (fun _ => finePairUnitMatrix d D)
  | .coarse => highPacketAbsoluteLaw (finePairTimeFieldMeasure d 0 T₀) a b D 2 D q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))
  | .fine => finePairPacketAbsoluteLaw (finePairTimeFieldMeasure d T₀ N) a b M q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))

def finePairRowMass (d D M q : ℕ) (a b C T₀ N : ℝ) : FinePairRowTag → ℝ
  | .unit => highPacketMarkMass (Measure.dirac ()) a b D 2 D q C
      (fun _ => finePairUnitMatrix d D)
  | .coarse => highPacketMarkMass (finePairTimeFieldMeasure d 0 T₀) a b D 2 D q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))
  | .fine => finePairPacketMarkMass (finePairTimeFieldMeasure d T₀ N) a b M q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))

def finePairRowActivation (d D M q : ℕ) (a b C T₀ N : ℝ) :
    (i : FinePairRowTag) → FinePairRowMark d D M q i → ℝ
  | .unit => highPacketActivation (Measure.dirac ()) a b D 2 D q C
      (fun _ => finePairUnitMatrix d D)
  | .coarse => highPacketActivation (finePairTimeFieldMeasure d 0 T₀) a b D 2 D q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))
  | .fine => finePairPacketActivation (finePairTimeFieldMeasure d T₀ N) a b M q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))

def finePairRowIntercept (d D M q : ℕ) (a b : ℝ) :
    (i : FinePairRowTag) → FinePairRowMark d D M q i → ℝ
  | .unit => highPacketIntercept a b D 2 D q
  | .coarse => highPacketIntercept a b D 2 D q
  | .fine => finePairPacketIntercept a b M q

def finePairRowSlope (d k D M q : ℕ) (a b : ℝ) (j : HighWindowLabels d k) :
    (i : FinePairRowTag) → FinePairRowMark d D M q i → Covariate d → ℝ
  | .unit => fun e _ => highPacketSlope a b D D q (fun _ _ => 1) e
  | .coarse => fun e x => highPacketSlope a b D D q
      (fun ζ _ => finePairTimeFieldValue ζ (highLocalCoordinates j x)) e
  | .fine => fun e x => finePairPacketSlope a b M q
      (fun ζ => finePairTimeFieldValue ζ (highLocalCoordinates j x)) e

def finePairRowVector (d D M q : ℕ) (C : ℝ) :
    (i : FinePairRowTag) → FinePairRowMark d D M q i → HighFrameIndex d D → ℝ
  | .unit => fun e => (highResponseMarkAtom C e.2.2).2
  | .coarse => fun e => (highResponseMarkAtom C e.2.2).2
  | .fine => finePairPacketResponseVector M q C

def finePairRowTime (d D M q : ℕ) :
    (i : FinePairRowTag) → FinePairRowMark d D M q i → ℝ
  | .unit => fun e => (highResponseMarkAtom 0 e.2.2).1
  | .coarse => fun e => (highResponseMarkAtom 0 e.2.2).1
  | .fine => finePairPacketResponseTime M q

def finePairRowData (d k D M q : ℕ) (a b C T₀ N : ℝ) :
    HighUnionRowData d k D FinePairRowTag (FinePairRowMark d D M q) where
  rowLaw := finePairRowLaw d D M q a b C T₀ N
  rowMass := finePairRowMass d D M q a b C T₀ N
  rowActivation := finePairRowActivation d D M q a b C T₀ N
  rowIntercept := finePairRowIntercept d D M q a b
  rowSlope := finePairRowSlope d k D M q a b
  rowVector := finePairRowVector d D M q C
  rowTime := finePairRowTime d D M q

section
variable {d k D M q : ℕ} {a b : ℝ} (hab : a ≤ b) {C : ℝ} (hC : 0 < C) {T₀ N : ℝ}
  (i : FinePairRowTag) (e : FinePairRowMark d D M q i)

theorem finePairRowMass_nonneg :
    0 ≤ finePairRowMass d D M q a b C T₀ N i := by
  cases i <;> exact signedMarkMass_nonneg

theorem finePairRowActivation_bound :
    |finePairRowActivation d D M q a b C T₀ N i e| ≤ finePairRowMass d D M q a b C T₀ N i := by
  cases i <;> exact absoluteActivation_bound

include hab

theorem finePairRowIntercept_mem :
    finePairRowIntercept d D M q a b i e ∈ Icc a b := by
  cases i
  · exact (densityPacketAtom_mem a b hab D 2 D e.2.1).1
  · exact (densityPacketAtom_mem a b hab D 2 D e.2.1).1
  · exact finePairPacketIntercept_mem a b hab M q e

omit hab
include hC

theorem finePairRowVector_ball :
    (∑ γ, |finePairRowVector d D M q C i e γ|) ≤ C⁻¹ := by
  cases i <;> exact covarianceAtom_mem_ball C hC _ _ _ _

omit hC

theorem finePairRowTime_unit : finePairRowTime d D M q i e ∈ Icc (0 : ℝ) 1 := by
  cases i <;> exact responseNode_mem_unit q _

end

section
/-! Primitive Borel, interval and reference-centering facts for the actual
three-row fine-pair data. -/

section
variable {Z : Type*} [MeasurableSpace Z] {d k D M q : ℕ} (C a b : ℝ) (ha : 0 < a)
  (hab : a < b) (j : HighWindowLabels d k) (i : FinePairRowTag)

theorem finePairRowIntercept_measurable :
    Measurable (finePairRowIntercept d D M q a b i) := by
  cases i
  · exact highPacketIntercept_measurable a b D D q
  · exact highPacketIntercept_measurable a b D D q
  · apply measurable_from_prod_countable_left
    intro h
    change Measurable (fun _ : (ℝ × (FinePairFieldMark d)) => (finePairDensityAtom a b M h.1).1)
    fun_prop

theorem finePairRowVector_measurable
    (γ : HighFrameIndex d D) : Measurable (fun e => finePairRowVector d D M q C i e γ) := by
  cases i
  · exact (measurable_of_countable (fun h : HighPacketMarkIndex (HighFrameIndex d D) D 2 D q =>
      (highResponseMarkAtom C h.2).2 γ)).comp measurable_snd
  · exact (measurable_of_countable (fun h : HighPacketMarkIndex (HighFrameIndex d D) D 2 D q =>
      (highResponseMarkAtom C h.2).2 γ)).comp measurable_snd
  · exact (measurable_of_countable (fun h : FinePairPacketIndex (HighFrameIndex d D) M q =>
      (highResponseMarkAtom C h.2).2 γ)).comp measurable_snd

theorem finePairRowTime_measurable :
    Measurable (finePairRowTime d D M q i) := by
  cases i
  · exact (measurable_of_countable (fun h : HighPacketMarkIndex (HighFrameIndex d D) D 2 D q =>
      (highResponseMarkAtom 0 h.2).1)).comp measurable_snd
  · exact (measurable_of_countable (fun h : HighPacketMarkIndex (HighFrameIndex d D) D 2 D q =>
      (highResponseMarkAtom 0 h.2).1)).comp measurable_snd
  · exact (measurable_of_countable (fun h : FinePairPacketIndex (HighFrameIndex d D) M q =>
      (highResponseMarkAtom 0 h.2).1)).comp measurable_snd

theorem finePairRowSlope_joint_measurable :
    Measurable (fun ex : FinePairRowMark d D M q i × Covariate d =>
      finePairRowSlope d k D M q a b j i ex.1 ex.2) := by
  have hψ :=
    (show Measurable (fun ex : (ℝ × FinePairFieldMark d) × Covariate d =>
      finePairTimeFieldValue ex.1 ex.2) from (boundedHyperplaneFieldValue_measurable d).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).comp
      (measurable_fst.prodMk ((highLocalCoordinates_measurable j).comp measurable_snd))
  cases i
  · exact (highPacketSlope_measurable a b D D q
      (fun _ => measurable_const)).comp measurable_fst
  · let Z := ℝ × (FinePairFieldMark d)
    exact ((measurable_of_countable (fun h : HighPacketMarkIndex (HighFrameIndex d D) D 2 D q =>
      densityMargin a b (densityPacketAtom a b D 2 D h.1).1 / (2 * b))).comp
        (measurable_snd.comp measurable_fst)).mul (Finset.measurable_fun_sum _ (fun l _ => ((measurable_of_countable (fun h : HighPacketMarkIndex (HighFrameIndex d D) D 2 D q =>
        (densityPacketAtom a b D 2 D h.1).2 l)).comp (measurable_snd.comp measurable_fst)).mul
      (((fun _ => hψ) l).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
  · let ι := HighFrameIndex d D
    exact ((measurable_of_countable (fun h : FinePairPacketIndex ι M q =>
      densityMargin a b (finePairDensityAtom a b M h.1).1 / b *
        (finePairDensityAtom a b M h.1).2)).comp (measurable_snd.comp measurable_fst)).mul (hψ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

include ha hab

theorem finePairRow_reset_interval
    (e : FinePairRowMark d D M q i)
    (x : Covariate d) (v : ℝ) (hv : v ∈ Icc a b) :
    finePairRowSlope d k D M q a b j i e x * v + finePairRowIntercept d D M q a b i e ∈ Icc a b := by
  cases i
  · convert localDensityReset_mem_interval a b ha hab 2 (by norm_num) (densityPacketAtom_mem a b hab.le D 2 D e.2.1).1 (densityPacketAtom_mem a b hab.le D 2 D e.2.1).2
          (fun _ : Unit => v) (fun _ _ => 1) () hv (by simp) using 1 <;> dsimp [finePairRowSlope, finePairRowIntercept, highPacketSlope,
      highPacketIntercept, localDensityReset] <;> ring
  · have h := localDensityReset_mem_interval a b ha hab 2 (by norm_num) (densityPacketAtom_mem a b hab.le D 2 D e.2.1).1 (densityPacketAtom_mem a b hab.le D 2 D e.2.1).2
      (fun _ : Unit => v) (fun _ _ => finePairTimeFieldValue e.1 (@highLocalCoordinates d k j x))
      () hv (fun _ => (finePairTimeFieldValue_abs e.1 _).le)
    convert h using 1 <;> dsimp [finePairRowSlope, finePairRowIntercept, highPacketSlope,
      highPacketIntercept, localDensityReset] <;> ring
  · convert @finePairDensityReset_mem_interval _ a b ha hab _ _
          (finePairPacketIntercept_mem a b hab.le M q e) (@fineModulationNode_bound e.2.1.2)
          (fun _ : Unit => v) (fun _ => finePairTimeFieldValue e.1 (@highLocalCoordinates d k j x)) () hv
          (finePairTimeFieldValue_abs e.1 _).le using 1 <;> dsimp [finePairRowSlope, finePairRowIntercept, finePairPacketSlope,
      finePairPacketIntercept, finePairDensityReset, finePairDensityAtom] <;> ring

end

section Reference
variable {d : ℕ} [NeZero d] {k D M q : ℕ} {a b C T₀ N : ℝ}
    (hpos : ∀ i, 0 < finePairRowMass d D M q a b C T₀ N i)
include hpos

variable (ha : 0 < a) (hab : a < b) (j : HighWindowLabels d k) (x : Covariate d)
  (i : FinePairRowTag)

theorem finePairRowLaw_probability :
    IsProbabilityMeasure (finePairRowLaw d D M q a b C T₀ N i) := by
  cases i
  · exact highPacketAbsoluteLaw_probability
      (fun _ _ => measurable_const) (integrable_const _) (hpos .unit)
  · exact highPacketAbsoluteLaw_probability
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 T₀ _) (hpos .coarse)
  · exact absoluteMarkLaw_probability (finePairPacketWeight_integrable a b M q C (finePairTimeMatrix_measurable d _)
  (finePairTimeMatrix_cost_integrable d T₀ N _)) (hpos .fine)

theorem finePairRowActivation_measurable :
    Measurable (finePairRowActivation d D M q a b C T₀ N i) := by
  cases i
  · exact absoluteActivation_measurable (highPacketMarkWeight_measurable D q C
      (fun _ _ => measurable_const))
  · exact absoluteActivation_measurable (highPacketMarkWeight_measurable D q C
      (finePairTimeMatrix_measurable d _))
  · exact absoluteActivation_measurable (finePairPacketWeight_measurable
      (finePairTimeMatrix_measurable d _))

theorem finePairRowActivation_centered :
    (∫ e, finePairRowActivation d D M q a b C T₀ N i e ∂finePairRowLaw d D M q a b C T₀ N i) = 0 := by
  cases i
  · exact highPacketActivation_centered
      (fun _ _ => measurable_const) (integrable_const _) (hpos .unit)
  · exact highPacketActivation_centered
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 T₀ _) (hpos .coarse)
  · exact finePairPacketActivation_centered
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T₀ N _) (hpos .fine)

include ha hab

theorem finePairRowSlope_integrable :
    Integrable (fun e => finePairRowSlope d k D M q a b j i e x)
      (finePairRowLaw d D M q a b C T₀ N i) := by
  letI := finePairRowLaw_probability hpos i
  have hm : Measurable (fun e : FinePairRowMark d D M q i => finePairRowSlope d k D M q a b j i e x) :=
    (finePairRowSlope_joint_measurable a b j i).comp
    (measurable_id.prodMk (measurable_const (a := x)))
  apply (integrable_const ((b-a)/(4*b))).mono' hm.aestronglyMeasurable
  filter_upwards [] with e
  have finePairRowSlope_bound : |finePairRowSlope d k D M q a b j i e x| ≤ (b-a)/(4*b) := by
    cases i
    · exact highPacketSlope_bound a b ha hab D D q (by norm_num)
        (B := fun _ : Unit => fun _ : Fin 2 => (1 : ℝ)) (by simp)
    · exact highPacketSlope_bound a b ha hab D D q (by norm_num)
        (fun ζ _ => (finePairTimeFieldValue_abs ζ _).le)
    · exact finePairPacketSlope_bound a b ha hab
        (fun ζ => (finePairTimeFieldValue_abs ζ _).le)
  simpa only [Real.norm_eq_abs] using finePairRowSlope_bound

theorem finePairRowSlope_centered :
    (∫ e, finePairRowSlope d k D M q a b j i e x ∂finePairRowLaw d D M q a b C T₀ N i) = 0 := by
  have hm : Measurable (fun ζ : ℝ × FinePairFieldMark d =>
      finePairTimeFieldValue ζ (highLocalCoordinates j x)) :=
    (boundedHyperplaneFieldValue_section_measurable _).comp measurable_snd
  cases i
  · exact highPacketAbsoluteLaw_slope_integral_zero a b ha hab D 2 D q (by norm_num)
      C (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _) (hpos .unit) (fun _ => measurable_const) (by simp)
  · exact highPacketAbsoluteLaw_slope_integral_zero a b ha hab
      D 2 D q (by norm_num) C _ (finePairTimeMatrix_measurable d _)
      (finePairTimeMatrix_cost_integrable d 0 T₀ _) (hpos .coarse) (fun _ => hm)
      (fun ζ _ => (finePairTimeFieldValue_abs ζ _).le)
  · exact finePairPacketAbsoluteLaw_slope_integral_zero (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T₀ N _) (hpos .fine)
      ha hab hm
      (fun ζ => (finePairTimeFieldValue_abs ζ _).le)

end Reference
end

/-! Nondegeneracy and exact activity costs of the actual fine-pair rows. -/

theorem response_absolute_cost_ge_one {q : ℕ} (hq : 1 ≤ q) :
    (1 : ℝ) ≤ ∑ j : Fin (2*q+2), |responseWeight j| := by
  calc
    _ = |∑ j : Fin (2*q+2), responseWeight j * responseNode q j ^ 2| := by
      rw [response_second_moment hq]; norm_num
    _ ≤ _ :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have he : |responseNode q j ^ 2| = responseNode q j ^ 2 := abs_of_nonneg (sq_nonneg _)
      rw [abs_mul, he]
      apply mul_le_of_le_one_right (abs_nonneg _)
      have hj := responseNode_mem_unit q j
      nlinarith [hj.1, hj.2, sq_nonneg (responseNode q j)]

section
variable (a b : ℝ) (ha : 0 < a) (hab : a < b)
include ha hab

end

theorem finePairRowMass_unit (d : ℕ) (D M q : ℕ) (a b C T₀ N : ℝ) :
    finePairRowMass d D M q a b C T₀ N .unit =
      (∑ h : HighDensityMarkIndex D 2 D, |densityPacketWeight a b D 2 D h|) *
      (∑ h : Fin (2*q+2), |responseWeight h|) * (2*C^2) *
      (∑ i, ∑ j, |finePairUnitMatrix d D i j|) := by
  rw [finePairRowMass, highPacketMarkMass_eq_variation
      (A := fun _ => finePairUnitMatrix d D)
      (fun _ _ => measurable_const) (integrable_const _),
    highPacketSignedMeasure_totalVariation a b C
      (A := fun _ => finePairUnitMatrix d D)
      (fun _ _ => measurable_const) (integrable_const _)]
  simp only [separatedMatrixCost, integral_dirac]

section
variable (d F : ℕ) [NeZero d] {D : ℕ} (hD : 3 ≤ D) {M q : ℕ} (hq : 1 ≤ q) {a b : ℝ}
  (ha : 0 < a) (hab : a < b) {C : ℝ} (hC : 0 < C) {T₀ N : ℝ} (hT : 0 ≤ T₀)
include hT

theorem finePairRowMass_coarse :
    finePairRowMass d D M q a b C T₀ N .coarse =
      (∑ h : HighDensityMarkIndex D 2 D, |densityPacketWeight a b D 2 D h|) *
      (∑ h : Fin (2*q+2), |responseWeight h|) * (2*C^2) *
      ((∑ i, ∑ j, |finePairDistanceMatrix d D i j|) * (T₀^2/2)) := by
  rw [finePairRowMass, highPacketMarkMass_eq_variation
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 T₀ _),
    highPacketSignedMeasure_totalVariation _ _ _
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 T₀ _),
    finePairTimeMatrix_cost_integral le_rfl hT]
  simp

theorem finePairRowMass_fine
    (hTN : T₀ ≤ N) :
    finePairRowMass d D M q a b C T₀ N .fine =
      (∑ h : FinePairDensityIndex M, |finePairDensityWeight a b M h|) *
      (∑ h : Fin (2*q+2), |responseWeight h|) * (2*C^2) *
      ((∑ i, ∑ j, |finePairDistanceMatrix d D i j|) * ((N^2-T₀^2)/2)) := by
  rw [finePairRowMass, finePairPacketMarkMass,
      signedMarkMass_eq_variation (finePairPacketWeight_integrable a b M q C
    (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T₀ N _))]
  change ((finePairPacketSignedMeasure _ a b M q C _).variation univ).toReal = _
  rw [finePairPacketSignedMeasure_totalVariation a b M q C
    (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T₀ N _),
    finePairTimeMatrix_cost_integral hT hTN]

/-! Nondegeneracy of the genuine fine-pair response matrices. -/

omit hT

theorem spatial_matrix_l1_eq_zero_iff {d F : ℕ}
    {A : HighFrameIndex d F → HighFrameIndex d F → ℝ} :
    spatialMatrixL1 A = 0 ↔ ∀ β β', A β β' = 0 := by
  constructor
  · intro h β β'
    have hentry : |A β β'| ≤ spatialMatrixL1 A := by
      apply le_trans (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ β'))
      unfold spatialMatrixL1
      exact Finset.single_le_sum (f := fun β => ∑ γ, |A β γ|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (Finset.mem_univ β)
    grind
  · intro h
    simp [spatialMatrixL1, h]

theorem finePairUnitMatrix_l1_pos (d F : ℕ) :
    0 < spatialMatrixL1 (finePairUnitMatrix d F) := by
  apply lt_of_le_of_ne (spatial_matrix_l1_nonnegative) ?_
  intro he
  have hk := finePairUnitMatrix_kernel (d := d) (F := F)
    (n := 1) (fun _ => (0 : Covariate d)) (0 : Fin 1) 0
  simp only [spatialFrameCovariance, (spatial_matrix_l1_eq_zero_iff).mp he.symm, mul_zero, Finset.sum_const_zero] at hk
  norm_num at hk

/-! Actual source parameter guards make all three fine-pair reference
rows nondegenerate. No probability or positive-mass premise is supplied. -/

include hD hq ha hab hC

theorem finePairRowMass_positive
    (hT₀ : 0 < T₀) (hTN : T₀ < N)
    (i : FinePairRowTag) : 0 < finePairRowMass d D M q a b C T₀ N i := by
  have hr :=
    lt_of_lt_of_le zero_lt_one (response_absolute_cost_ge_one hq)
  have hc : 0 < 2*C^2 := mul_pos (by norm_num) (pow_pos hC _)
  have ho : 0 < ∑ h : HighDensityMarkIndex D 2 D, |densityPacketWeight a b D 2 D h| := by
    rw [densityPacketWeight_variation a b ha hab D 2 D (by norm_num)]
    have hp : densityPacketPrefactor a b 2 ≠ 0 := by
      change (2 : ℝ)^2 / (2 : ℝ) * (b / densityMargin a b 0)^2 ≠ 0
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ (div_ne_zero (ha.trans hab).ne' (densityMargin_zero_ne ha hab)))
    have hn : 0 < (derivativeOrder D : ℝ) := by
      exact_mod_cast by unfold derivativeOrder; omega
    positivity
  have hA₁ : 0 < spatialMatrixL1 (finePairDistanceMatrix d D) := by
    apply lt_of_le_of_ne (spatial_matrix_l1_nonnegative) ?_
    intro he
    let U : Fin 2 → Covariate d := fun i _ => if i = 0 then 0 else 1
    have hk := finePairDistanceMatrix_kernel hD U 0 1
    simp only [spatialFrameCovariance, (spatial_matrix_l1_eq_zero_iff).mp he.symm, mul_zero, Finset.sum_const_zero] at hk
    have heU : spatialSquaredDistance (U 0) (U 1) = (d : ℝ) := by simp [U, spatialSquaredDistance]
    rw [heU] at hk
    exact NeZero.ne d (Nat.cast_eq_zero.mp (neg_eq_zero.mp hk.symm))
  cases i
  · rw [finePairRowMass_unit]
    exact mul_pos (mul_pos (mul_pos ho hr) hc) (finePairUnitMatrix_l1_pos d D)
  · rw [finePairRowMass_coarse d hT₀.le]
    exact mul_pos (mul_pos (mul_pos ho hr) hc) (mul_pos hA₁ (by positivity))
  · rw [finePairRowMass_fine d hT₀.le hTN.le]
    have hp : 0 < (N^2-T₀^2)/2 := by nlinarith
    refine mul_pos (mul_pos (mul_pos ?_ hr) hc) (mul_pos hA₁ hp)
    rw [finePairDensityWeight_variation a b ha hab M]
    have hp : finePairDensityPrefactor a b ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (ha.trans hab).ne') (pow_ne_zero _ (densityMargin_zero_ne ha hab))
    positivity

end

section
/-! Concrete source guards for all three actual fine-pair rows. No row-law,
mean-zero, positive variation or reset legality premise is assumed. -/

attribute [local instance] Classical.propDecidable

variable {d : ℕ} (C : ModelConstants d)

def finePairSourceRows (k D M q : ℕ)
    (Cfr T₀ N : ℝ) :
    HighUnionRowData d k D FinePairRowTag (FinePairRowMark d D M q) :=
  finePairRowData d k D M q (C.densityLower+1/(M : ℝ))
    (C.densityUpper-1/(M : ℝ)) Cfr T₀ N

end

section
/-! Every bounded Borel density observable is killed by the genuine
uncentered response packet, under its actual absolute reference law. -/

theorem finite_response_density_zero {I J : Type*} [Fintype I] [Fintype J]
    {w : I → ℝ} {v : J → ℝ} (hv : ∑ j, v j = 0) (F : I → ℝ) :
    (∑ h : I × J, w h.1 * v h.2 * F h.1) = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  have he (j : J) : w i * v j * F i = (w i * F i) * v j := by ring
  simp only [he, ← Finset.mul_sum, hv, mul_zero]

section Generic
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

variable (σ : Measure Z) [IsFiniteMeasure σ] (a b : ℝ) (M m r D q : ℕ) (C : ℝ)
  (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ)
include hA hcost

theorem highPacketAbsoluteLaw_density_observable_zero
    (hpos : 0 < highPacketMarkMass σ a b m r D q C A)
    (F : Z × HighDensityMarkIndex m r D → ℝ) (hF : Measurable F)
    (L : ℝ) (hbound : ∀ e, ‖F e‖ ≤ L) :
    (∫ e, highPacketActivation σ a b m r D q C A e * F (e.1,e.2.1)
      ∂highPacketAbsoluteLaw σ a b m r D q C A) = 0 := by
  have hm : Measurable (fun e : Z × HighPacketMarkIndex ι m r D q => F (e.1,e.2.1)) :=
    hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  rw [highPacketActivation, highPacketAbsoluteLaw, absoluteMarkLaw_activation_integral
    (highPacketMarkWeight_measurable D q C hA) hpos,
    integral_prod _
      ((highPacketMarkWeight_integrable a b m r D q C hA hcost).mul_bdd hm.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun e => hbound (e.1,e.2.1))))]
  simp only [integral_count]
  have he (ζ : Z) : (∑ h : HighPacketMarkIndex ι m r D q,
      highPacketMarkWeight a b m r D q C A (ζ,h) * F (ζ,h.1)) = 0 := by
    dsimp only [highPacketMarkWeight]
    refine finite_response_density_zero ?_ (fun h => F (ζ,h))
    have hr := highResponseMark_action q C (A ζ) (fun _ => 0) (fun _ => 1)
    simpa only [mul_one, responseMatrixAction_zero_mass] using hr
  simp only [he, integral_zero]

theorem finePairPacketAbsoluteLaw_density_observable_zero
    (hpos : 0 < finePairPacketMarkMass σ a b M q C A)
    (F : Z × FinePairDensityIndex M → ℝ) (hF : Measurable F)
    (L : ℝ) (hbound : ∀ e, ‖F e‖ ≤ L) :
    (∫ e, finePairPacketActivation σ a b M q C A e * F (e.1,e.2.1)
      ∂finePairPacketAbsoluteLaw σ a b M q C A) = 0 := by
  have hm : Measurable (fun e : Z × FinePairPacketIndex ι M q => F (e.1,e.2.1)) :=
    hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  rw [finePairPacketActivation, finePairPacketAbsoluteLaw, absoluteMarkLaw_activation_integral
    (finePairPacketWeight_measurable hA) hpos,
    integral_prod _
      ((finePairPacketWeight_integrable a b M q C hA hcost).mul_bdd hm.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun e => hbound (e.1,e.2.1))))]
  simp only [integral_count]
  have he (ζ : Z) : (∑ h : FinePairPacketIndex ι M q,
      finePairPacketWeight a b M q C A (ζ,h) * F (ζ,h.1)) = 0 := by
    dsimp only [finePairPacketWeight]
    refine finite_response_density_zero ?_ (fun h => F (ζ,h))
    have hr := highResponseMark_action q C (A ζ) (fun _ => 0) (fun _ => 1)
    simpa only [mul_one, responseMatrixAction_zero_mass] using hr
  simp only [he, integral_zero]

end Generic
end

section
/-! Exact locality of the complete-row canonical source reset. -/

attribute [local instance] Classical.propDecidable

section
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)]
  {R : HighUnionRowData d k F I E}

theorem highUnionRawUpdate_density_of_not_mem {δ : ℝ}
    {j : HighWindowLabels d k} {e : HighUnionMark E} {θ : HighRawState d k F}
    {x : Covariate d} (hx : x ∉ highTorusPatch d k j) :
    (highUnionRawUpdate R δ j e θ).1 x = θ.1 x := by
  simp only [highUnionRawUpdate, rawPatchUpdate, affinePatchUpdate, ite_eq_right hx]

variable [NeZero k] [LinearOrder (HighWindowLabels d k)] {C : ModelConstants d}

variable {j : HighWindowLabels d k}
  {h : HistoryMarked (fun i j => j ∈ @highNeighborLabels d k i) (HighUnionMark E)}
  {e : HighUnionMark E}

theorem highUnionSourceState_append :
    highUnionSourceState C R (historyMarkedAppend
      (fun {_ _} h => highNeighborLabels_symmetric h) j (h,e)) =
    highUnionRawUpdate R (highCenterMix C) j e (highUnionSourceState C R h) :=
  highMarkedRawState_patch_append
    (intercept := fun _ e _ => highUnionIntercept R (highCenterMix C) e) (fun _ => highUnionResponseReset R)

/-- Appending a full source mark leaves every density value outside that
label's physical patch exactly unchanged. -/
theorem highUnionSourceDensity_append_of_not_mem
    {x : Covariate d} (hx : x ∉ highTorusPatch d k j) :
    highUnionSourceDensity C R (historyMarkedAppend
      (fun {_ _} h => highNeighborLabels_symmetric h) j (h,e)) x =
    highUnionSourceDensity C R h x := by
  change (highUnionSourceState C R _).1 x = _
  rw [highUnionSourceState_append]
  exact highUnionRawUpdate_density_of_not_mem hx

end
end

section
/-! Genuine complete fine-pair union mass-indicator annihilation. The
response coordinates are summed out of the actual signed packets; no
invariant-law or conditional score equality is assumed. -/

attribute [local instance] Classical.propDecidable

abbrev FinePairRowDensityMark (d D M : ℕ) : FinePairRowTag → Type
  | .unit => Unit × HighDensityMarkIndex D 2 D
  | .coarse => (ℝ × FinePairFieldMark d) × HighDensityMarkIndex D 2 D
  | .fine => (ℝ × FinePairFieldMark d) × FinePairDensityIndex M

instance (d D M : ℕ) (i : FinePairRowTag) : MeasurableSpace (FinePairRowDensityMark d D M i) := by
  cases i <;> dsimp only [FinePairRowDensityMark] <;> infer_instance

section
variable (d D M q : ℕ) (i : FinePairRowTag)
  (r : HighResponseMarkIndex (HighFrameIndex d D) q)

def finePairRowDensityProj :
    FinePairRowMark d D M q i → FinePairRowDensityMark d D M i := by
  cases i <;> exact fun e => (e.1,e.2.1)

def finePairRowWithResponse :
    FinePairRowDensityMark d D M i → FinePairRowMark d D M q i := by
  cases i <;> exact fun e => (e.1,(e.2,r))

end

/-- True complete-union action equals the sum of its actual uncentered
row actions, for any bounded measurable observable. -/
theorem highUnionSource_bounded_action {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] (C : ModelConstants d)
    {R : HighUnionRowData d k F I E} {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
    (hpos : ∀ i, 0 < R.rowMass i)
    (Fobs : HighUnionMark E → ℝ) (hF : Measurable Fobs)
    {L : ℝ} (hL : ∀ e, ‖Fobs e‖ ≤ L) :
    (∫ e, highUnionActivation R (highCenterMix C) e * Fobs e
      ∂highUnionLaw R (highCenterMix C)) =
      ∑ i, ∫ e, R.rowActivation i e * Fobs (Sum.inl ⟨i,e⟩) ∂(R.rowLaw i) := by
  letI := G.row_probability
  have hi (i : I) : Integrable (R.rowActivation i) (R.rowLaw i) :=
    (integrable_const (R.rowMass i)).mono' (G.activation_measurable i).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun e => by
        simpa only [Real.norm_eq_abs] using G.activation_bound i e))
  have hUFi := (highRowUnionActivation_integrable R.rowMass
      G.activation_measurable hi).mul_bdd (hF.comp measurable_inl).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun e => hL (Sum.inl e)))
  rw [highUnionActivation, highUnionLaw, highCenteredRowUnionActivation,
    highCenteredRowUnionLaw, balancedActivation_integral (highCenterMix_mem C).1
      (highCenterMix_mem C).2.le
      (highRowUnionActivation_measurable _ G.activation_measurable) Fobs hF hUFi]
  let F := fun e => Fobs (Sum.inl e)
  have he (j : I) : (fun e : E j => highRowUnionActivation R.rowMass R.rowActivation ⟨j,e⟩ * F ⟨j,e⟩) =
      (fun e => (R.rowActivation j e * F ⟨j,e⟩) / highRowSelectionProbability R.rowMass j) := by
    funext e
    unfold highRowUnionActivation
    ring
  rw [highRowReferenceUnion_integral R.rowMass (fun j => (hpos j).le)
    (F := fun e => highRowUnionActivation R.rowMass R.rowActivation e * F e)
    ((highRowUnionActivation_measurable R.rowMass G.activation_measurable).mul
      (hF.comp measurable_inl))
    (fun j => by rw [he]; exact ((fun i => (hi i).mul_bdd (hF.comp (measurable_inl.comp
      (rowSigmaMk_measurable i))).aestronglyMeasurable (Filter.Eventually.of_forall (fun e => hL
      (Sum.inl ⟨i,e⟩)))) j).div_const _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [he, integral_div]
  exact mul_div_cancel₀ _ (highRowSelectionProbability_pos R.rowMass hpos G.total_positive j).ne'
end

/-! Actual ordinary target-r rows from the positive separated cardinal
and cardinal-band measures, with their real finite density/response atoms. -/

def HigherBandCarrier (d r : ℕ) : Bool → Type
  | false => CardinalSeparatedMark d r
  | true => CardinalBandMark d r

instance higherBandCarrier_measurable (d r : ℕ) (fine : Bool) :
    MeasurableSpace (HigherBandCarrier d r fine) := by
  cases fine <;> dsimp [HigherBandCarrier] <;> infer_instance

instance higherBandCarrier_standardBorel (d r : ℕ) (fine : Bool) :
    StandardBorelSpace (HigherBandCarrier d r fine) := by
  cases fine
  · exact cardinal_separated_mark_standardBorel d r
  · exact cardinal_band_mark_standardBorel

def higherBandCarrierMeasure (d r : ℕ) (L T : ℝ) :
    (fine : Bool) → Measure (HigherBandCarrier d r fine)
  | false => cardinalSeparatedMeasure d r T
  | true => cardinalBandMeasure d r L T

def higherBandCarrierAmplitude (d r D : ℕ) (lam : ℝ) :
    (fine : Bool) → HigherBandCarrier d r fine → HighFrameIndex d D → HighFrameIndex d D → ℝ
  | false => cardinalSeparatedAmplitude lam
  | true => cardinalBandAmplitude lam

def higherBandCarrierFactor (d r : ℕ) (lam : ℝ) :
    (fine : Bool) → HigherBandCarrier d r fine → Fin r → Covariate d → ℝ
  | false => cardinalSeparatedFactor lam
  | true => cardinalBandFactor lam

section
variable (d r m D q : ℕ) (a b C lam L T : ℝ) (hT : 1 ≤ T) (fine : Bool)
include hT in
theorem higherBandCarrierMeasure_finite :
    IsFiniteMeasure (higherBandCarrierMeasure d r L T fine) := by
  cases fine
  · exact cardinal_separated_measure_finite d r hT
  · change IsFiniteMeasure (cardinalBandMeasure d r L T)
    letI := cardinal_separated_measure_finite d r hT
    letI := cardinal_separated_measure_finite d r (le_max_left 1 L)
    unfold cardinalBandMeasure
    infer_instance

theorem higherBandCarrierAmplitude_measurable
    (i j : HighFrameIndex d D) : Measurable (fun ζ => higherBandCarrierAmplitude d r D lam fine ζ i j) := by
  cases fine
  · exact cardinal_separated_amplitude_measurable lam i j
  · exact cardinal_band_amplitude_measurable lam i j

include hT in
theorem higherBandCarrierAmplitude_cost_integrable : Integrable (separatedMatrixCost (higherBandCarrierAmplitude d r D lam fine))
      (higherBandCarrierMeasure d r L T fine) := by
  cases fine
  · exact cardinal_separated_cost_integrable lam hT
  · have hm : Measurable (separatedMatrixCost (cardinalBandAmplitude (d := d) (n := r) (D := D) lam)) :=
      Finset.measurable_fun_sum _ (fun β _ => Finset.measurable_fun_sum _
        (fun β' _ => (cardinal_band_amplitude_measurable lam β β').abs))
    apply cardinal_band_integrable_of_copies hm
    · simpa only [cardinal_band_cost_eq] using cardinal_separated_cost_integrable (D := D) lam hT
    · simpa only [cardinal_band_cost_eq] using cardinal_separated_cost_integrable (D := D) lam (le_max_left 1 L)

theorem higherBandCarrierFactor_joint_measurable (l : Fin r) :
    Measurable (fun ζx : HigherBandCarrier d r fine × Covariate d =>
      higherBandCarrierFactor d r lam fine ζx.1 l ζx.2) := by
  cases fine
  · exact (measurable_uncurry_of_continuous_of_measurable
        (u := fun (x : Covariate d) (z : CardinalSeparatedMark d r) => cardinalSeparatedFactor lam z l x)
        (fun z => cardinal_separated_factor_continuous)
        (fun x => cardinal_separated_factor_measurable lam l)).comp measurable_swap
  · exact cardinal_band_factor_joint_measurable

theorem higherBandCarrierFactor_bound
    (ζ : HigherBandCarrier d r fine) (l : Fin r) {x : Covariate d} (hx : ∀ i, |x i| ≤ 2) :
    |higherBandCarrierFactor d r lam fine ζ l x| ≤ 1 := by
  cases fine
  · exact cardinal_separated_factor_abs_le_one lam hx
  · exact cardinal_separated_factor_abs_le_one lam hx

abbrev HigherBandRowMark :=
  HigherBandCarrier d r fine × HighPacketMarkIndex (HighFrameIndex d D) m r D q

def higherBandSignedRow :
    SignedMeasure (HigherBandRowMark d r m D q fine) :=
  highPacketSignedMeasure (higherBandCarrierMeasure d r L T fine) a b m r D q C
    (higherBandCarrierAmplitude d r D lam fine)

def higherBandRowMass : ℝ :=
  highPacketMarkMass (higherBandCarrierMeasure d r L T fine) a b m r D q C
    (higherBandCarrierAmplitude d r D lam fine)

def higherBandRowLaw :
    Measure (HigherBandRowMark d r m D q fine) :=
  highPacketAbsoluteLaw (higherBandCarrierMeasure d r L T fine) a b m r D q C
    (higherBandCarrierAmplitude d r D lam fine)

def higherBandRowActivation :
    HigherBandRowMark d r m D q fine → ℝ :=
  highPacketActivation (higherBandCarrierMeasure d r L T fine) a b m r D q C
    (higherBandCarrierAmplitude d r D lam fine)

end

def higherBandRowData (d k r m D q : ℕ) (a b C lam L T : ℝ) (fine : Bool) :
    HighUnionRowData d k D Unit (fun _ => HigherBandRowMark d r m D q fine) where
  rowLaw := fun _ => higherBandRowLaw d r m D q a b C lam L T fine
  rowMass := fun _ => higherBandRowMass d r m D q a b C lam L T fine
  rowActivation := fun _ => higherBandRowActivation d r m D q a b C lam L T fine
  rowIntercept := fun _ => highPacketIntercept a b m r D q
  rowSlope := fun j _ e x => highPacketSlope a b m D q
    (fun ζ l => higherBandCarrierFactor d r lam fine ζ l (highLocalCoordinates j x)) e
  rowVector := fun _ e => (highResponseMarkAtom C e.2.2).2
  rowTime := fun _ e => (highResponseMarkAtom 0 e.2.2).1

section
variable (d r m D q : ℕ) (a b C lam L : ℝ) {T : ℝ} (hT : 1 ≤ T) (fine : Bool)
include hT in
theorem higherBandRowMass_eq_variation : higherBandRowMass d r m D q a b C lam L T fine =
      ((higherBandSignedRow d r m D q a b C lam L T fine).variation univ).toReal := by
  letI := higherBandCarrierMeasure_finite d r L T hT fine
  exact highPacketMarkMass_eq_variation
    (higherBandCarrierAmplitude_measurable d r D lam fine)
    (higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine)

theorem higherBandRowMass_nonneg :
    0 ≤ higherBandRowMass d r m D q a b C lam L T fine := signedMarkMass_nonneg

theorem higherBandRowActivation_bound
    (e : HigherBandRowMark d r m D q fine) :
    |higherBandRowActivation d r m D q a b C lam L T fine e| ≤ higherBandRowMass d r m D q a b C lam L T fine :=
  absoluteActivation_bound

end

section
/-! Original source primitive legality for each actual higher-target
cardinal/cardinal-band row. The selected family supplies positive actual
variation; all law, centering, Borel, and reset facts are derived. -/

attribute [local instance] Classical.propDecidable

section
variable {d : ℕ} (C : ModelConstants d) (k r m D q : ℕ) (hr : 1 ≤ r) (M Cfr lam L T : ℝ)
  (fine : Bool)

def higherBandSourceRow :
    HighUnionRowData d k D Unit (fun _ => HigherBandRowMark d r m D q fine) :=
  higherBandRowData d k r m D q (C.densityLower+1/M) (C.densityUpper-1/M) Cfr lam L T fine

include hr

/-- Every actual selected positive-mass higher-band row satisfies the
source's primitive probability, reset, and mean-one balancing inputs. -/
theorem higherBandSourceRow_guards
    (hM : highCenterResolutionThreshold C ≤ M) (hCfr : 1 ≤ Cfr) (hT : 1 ≤ T)
    (hpos : 0 < higherBandRowMass d r m D q (C.densityLower+1/M)
      (C.densityUpper-1/M) Cfr lam L T fine) :
    HighUnionSourceGuards C M Cfr (higherBandSourceRow C k r m D q M Cfr lam L T fine) := by
  let a := C.densityLower+1/M
  let b := C.densityUpper-1/M
  let σ := higherBandCarrierMeasure d r L T fine
  let A := higherBandCarrierAmplitude d r D lam fine
  let B := fun (j : HighWindowLabels d k) ζ (x : Covariate d) l =>
    higherBandCarrierFactor d r lam fine ζ l (@highLocalCoordinates d k j x)
  letI := higherBandCarrierMeasure_finite d r L T hT fine
  have hA := higherBandCarrierAmplitude_measurable d r D lam fine
  have hc := higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine
  have hg := @highCenterResolution_guards _ C M hM
  have hM0 : 0 < M := by bound
  have ha : 0 < a := by dsimp [a]; linarith [C.densityLower_pos,one_div_pos.mpr hM0]
  have hab : a < b := by
    dsimp [a,b]
    linarith [hg.2,highCenterRadius_pos C,(highCenterRadius_le_margins C).1,
      (highCenterRadius_le_margins C).2]
  have hB (j) (l : Fin r) :=
    (higherBandCarrierFactor_joint_measurable d r lam fine l).comp
      (measurable_fst.prodMk ((@highLocalCoordinates_measurable d k j).comp measurable_snd))
  have hBb (j) (ζ : HigherBandCarrier d r fine) (x : Covariate d) (l : Fin r) :=
    @higherBandCarrierFactor_bound d r lam fine ζ l _ (fun i =>
      (@highLocalCoordinates_abs_le_one d k j x i).trans (by norm_num))
  have hBm (j) (x : Covariate d) (l : Fin r) : Measurable (fun ζ => B j ζ x l) :=
    (hB j l).comp (measurable_id.prodMk measurable_const)
  refine {
    resolution := hM
    frame := hCfr
    row_probability := fun _ => @highPacketAbsoluteLaw_probability _ _ _ _ _ _ _ σ _ a b m r D q Cfr A hA hc hpos
    mass_nonneg := fun _ => hpos.le
    total_positive := ?_
    activation_measurable := ?_
    activation_bound := fun _ => @higherBandRowActivation_bound d r m D q a b Cfr lam L T fine
    activation_centered := fun _ => @highPacketActivation_centered _ _ _ _ _ _ _ σ _ a b m r D q Cfr A hA hc hpos
    slope_measurable := ?_
    slope_integrable := ?_
    slope_centered := ?_
    intercept_measurable := fun _ => highPacketIntercept_measurable a b m (r := r) D q
    intercept_interval := ?_
    row_reset_interval := ?_
    vector_measurable := ?_
    time_measurable := ?_
    vector_ball := ?_
    time_interval := ?_ }
  · simpa [highRowTotalMass,higherBandSourceRow,higherBandRowData] using hpos
  · intro i
    exact @absoluteActivation_measurable _ _ _ _ (@highPacketMarkWeight_measurable _ _ _ _ _ _ _ a b m r D q Cfr A hA)
  · intro j i
    let Z := HigherBandCarrier d r fine
    exact ((measurable_of_countable (fun h : HighPacketMarkIndex (HighFrameIndex d D) m r D q =>
      densityMargin a b (densityPacketAtom a b m r D h.1).1 / ((r : ℝ)*b))).comp
        (measurable_snd.comp measurable_fst)).mul (Finset.measurable_fun_sum _ (fun l _ => ((measurable_of_countable (fun h : HighPacketMarkIndex (HighFrameIndex d D) m r D q =>
        (densityPacketAtom a b m r D h.1).2 l)).comp (measurable_snd.comp measurable_fst)).mul
      (((hB j) l).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
  · intro j x i
    exact highPacketSlope_integrable (σ := σ) a b ha hab m r D q hr Cfr A hA hc hpos
      (B := fun ζ l => B j ζ x l) (hBm j x) (fun ζ l => hBb j ζ x l)
  · intro j x i
    exact highPacketAbsoluteLaw_slope_integral_zero (σ := σ) a b ha hab m r D q hr Cfr A hA hc hpos (hBm j x) (fun ζ l => hBb j ζ x l)
  · intro i e
    exact (densityPacketAtom_mem a b hab.le m r D e.2.1).1
  · intro j i e x v hv
    have hh := localDensityReset_mem_interval a b ha hab r hr (densityPacketAtom_mem a b hab.le m r D e.2.1).1 (densityPacketAtom_mem a b hab.le m r D e.2.1).2
      (fun _ : Unit => v) (fun _ l => B j e.1 x l) () hv (fun l => hBb j e.1 x l)
    convert hh using 1 <;>
      dsimp [higherBandSourceRow,higherBandRowData,highPacketSlope,highPacketIntercept,localDensityReset] <;> ring
  · fun_prop
  · fun_prop
  · intro i e
    refine covarianceAtom_mem_ball Cfr ?_ _ _ _ _
    linarith
  · intro i e
    exact responseNode_mem_unit q _

end

end

section
/-! The true complete-union canonical mass has mean one and the exact
source grid concentration parameter under the infinite reference law. -/

attribute [local instance] Classical.propDecidable

section
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
  [NeZero k] [LinearOrder (HighWindowLabels d k)]
  {C : ModelConstants d} {R : HighUnionRowData d k F I E}
  {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
include G

theorem highUnionSourceMass_reference_mgf (hk : 2 ≤ k) (u : ℝ) :
    (∫ h, Real.exp (u * (highUnionSourceMass C R h-1))
      ∂historyMarkedReference (fun i j => j ∈ @highNeighborLabels d k i) (3^d)
        (highUnionLaw R (highCenterMix C))) ≤
      Real.exp (highHistoryMassParameter d k C.densityLower C.densityUpper * u^2) := by
  letI := highUnionSourceLaw_probability C R G
  have hm := highUnionSourceMass_measurable C R G
  have hBound : ∀ h, |highUnionSourceMass C R h| ≤ C.densityUpper := by
    intro h
    have hp := highUnionSourceMass_interval C R G h
    have hM0 : 0 < M := by
      have := (@highCenterResolution_guards _ C M G.resolution).1
      linarith
    rw [abs_of_nonneg (by linarith [hp.1, C.densityLower_pos, one_div_pos.mpr hM0])]
    linarith [hp.2, one_div_pos.mpr hM0]
  have hgap : 0 ≤ C.densityUpper-C.densityLower := by
    linarith [C.densityLower_lt_one, C.one_lt_densityUpper]
  let dependent := fun i j => j ∈ @highNeighborLabels d k i
  let Δ := 3^d
  let π := highUnionLaw R (highCenterMix C)
  let m := highUnionSourceMass C R
  let c := ((2 / (k : ℝ))^d * (C.densityUpper-C.densityLower))
  have h :
      (∫ h, Real.exp (u * (m h - 1)) ∂historyMarkedReference dependent Δ π) ≤
        Real.exp ((Fintype.card (HighWindowLabels d k) : ℝ) * u ^ 2 * c ^ 2 / 8) := by
    let F := fun h : HistoryMarked dependent (HighUnionMark E) => Real.exp (u * (m h - 1))
    have hFb : ∀ h, |F h| ≤ Real.exp (|u| * (C.densityUpper + 1)) := by
      intro h
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      apply le_trans (le_abs_self _)
      apply Eq.trans_le (abs_mul _ _)
      exact mul_le_mul_of_nonneg_left
        (by have hh := abs_sub (m h) 1; norm_num only [abs_one] at hh; linarith [hBound h]) (abs_nonneg _)
    apply historyMarkedReference_integral_le_of_fiber_bound (@highNeighborLabels_self_mem d k)
      (fun {_ _} h => highNeighborLabels_symmetric h) (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 3))
      (highNeighbor_dependency_card d k) F
        (Real.measurable_exp.comp (measurable_const.mul (hm.sub measurable_const))) hFb
    intro g
    have hh := label_block_centered_mgf_le π
      (fun marks => m ⟨g, marks⟩) (hm.comp (historyMarked_measurable_mk g)) (by positivity) (fun marks => hBound ⟨g, marks⟩)
        ((fun g j marks marks' hMarks => highUnionSourceMass_block_oscillation C R G hk g marks marks' j hMarks) g) u
    rw [(highUnionSourceMass_fiber_mean_one C R G) g] at hh
    order
  convert h using 1
  congr 1
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  unfold highHistoryMassParameter
  ring

end
end

section
/-! Genuine complete-union source prior probability, invariant mass law,
and the original mass-power-tilted exceptional probability bound. -/

attribute [local instance] Classical.propDecidable

section Generic
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (R : HighUnionRowData d k F I E)
    {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
    (hpos : ∀ i, 0 < R.rowMass i)
include G hpos

theorem highUnionSourceActivation_bound (e : HighUnionMark E) :
    |highUnionActivation R (highCenterMix C) e| ≤
      highRowTotalMass R.rowMass / highCenterMix C :=
  highCenteredRowUnionActivation_bound R.rowMass hpos G.total_positive
    G.activation_bound (highCenterMix_mem C).1

theorem highUnionSourceActivation_centered :
    (∫ e, highUnionActivation R (highCenterMix C) e ∂highUnionLaw R (highCenterMix C)) = 0 := by
  letI := G.row_probability
  exact highCenteredRowUnionActivation_centered R.rowLaw R.rowMass G.mass_nonneg R.rowActivation
    G.activation_measurable (fun i => Integrable.of_bound (G.activation_measurable i).aestronglyMeasurable
      (R.rowMass i)
        (Filter.Eventually.of_forall (fun e => by simpa only [Real.norm_eq_abs] using G.activation_bound i e)))
          G.activation_centered (highCenterMix C) (highCenterMix_mem C).1 (highCenterMix_mem C).2.le

variable (T : ℝ) (hT : 0 ≤ T)
  (hsmall : T * (highRowTotalMass R.rowMass / highCenterMix C) / historyReferenceRho (3^d) ≤
      1 / (2 + 8 * ((3^d : ℕ) : ℝ)^2))
  (hkill : ∀ j h S, MeasurableSet S →
      (∫ e, S.indicator (fun _ : ℝ => (1 : ℝ))
        (highUnionSourceMass C R (historyMarkedAppend
          (fun {_ _} h => highNeighborLabels_symmetric h) j (h,e))) *
        highUnionActivation R (highCenterMix C) e ∂highUnionLaw R (highCenterMix C)) = 0)
  (t : ℝ) (ht : t ∈ Icc 0 T)
include hT hsmall ht

/-- The actual complete tagged union, with its one corrective branch,
produces a genuine probability source path under the source positivity budget. -/
theorem highUnionSourcePrior_probability :
    IsProbabilityMeasure (historyMarkedPrior (fun i j => j ∈ @highNeighborLabels d k i) (3^d) t
      (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C))) := by
  letI := highUnionSourceLaw_probability C R G
  have hm := highUnionActivation_measurable R G.activation_measurable (highCenterMix C)
  have hB :=
    div_nonneg G.total_positive.le (highCenterMix_mem C).1.le
  exact historyMarkedPrior_probability (highNeighborLabels_self_mem)
    (fun {_ _} h => highNeighborLabels_symmetric h)
    (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 3)) (highNeighbor_dependency_card d k) ht.1 hB
      (Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall fun e => by
        simpa only [Real.norm_eq_abs] using highUnionSourceActivation_bound C R G hpos e)) (highUnionSourceActivation_centered C R G hpos)
    (highUnionSourceActivation_bound C R G hpos)
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hB)
        (historyReferenceRho_pos _).le).trans hsmall)

include hkill

/-- Structural response-summed packet annihilation implies the true
complete-union canonical mass pushforward is constant in time. -/
theorem highUnionSourceMass_prior_law_of_append_annihilation :
    Measure.map (highUnionSourceMass C R)
      (historyMarkedPrior (fun i j => j ∈ highNeighborLabels i) (3^d) t
        (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C))) =
    Measure.map (highUnionSourceMass C R)
      (historyMarkedReference (fun i j => j ∈ highNeighborLabels i) (3^d)
        (highUnionLaw R (highCenterMix C))) := by
  letI := highUnionSourceLaw_probability C R G
  letI : StandardBorelSpace (HighUnionMark E) := highUnionMark_standardBorel
  exact historyMarkedPrior_invariant_law (highNeighborLabels_self_mem)
    (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 3)) (highNeighbor_dependency_card d k) hT (div_nonneg G.total_positive.le (highCenterMix_mem C).1.le)
    (highUnionActivation_measurable R G.activation_measurable _)
    (highUnionSourceActivation_centered C R G hpos) (highUnionSourceActivation_bound C R G hpos)
    hsmall (highUnionSourceMass_measurable C R G) hkill ht

end Generic
end

section
/-! The actual complete-row mass-power tilt is a probability measure;
the source bounded-differences MGF gives its exceptional mass probability. -/

attribute [local instance] Classical.propDecidable

section Generic
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (R : HighUnionRowData d k F I E)
    {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
include G

theorem highUnionSourceMass_coarse_interval
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) (HighUnionMark E)) :
    highUnionSourceMass C R h ∈ Icc C.densityLower C.densityUpper := by
  have hg := highCenterResolution_guards C G.resolution
  have hM0 : 0 < M := by bound
  have hb := highUnionSourceMass_interval C R G h
  constructor
  · exact (le_add_of_nonneg_right (one_div_pos.mpr hM0).le).trans hb.1
  · exact hb.2.trans (sub_le_self _ (one_div_pos.mpr hM0).le)

/-- Actual complete-union reference fiber means and true torus block
oscillation yield the mass-tilted exceptional probability. -/
theorem highUnionSourceMass_reference_tilted_tail (hk : 2 ≤ k) (n : ℕ) (ε : ℝ)
    (hε : 8*highHistoryMassParameter d k C.densityLower C.densityUpper*(n:ℝ) ≤ ε) :
    (massPowerTilt
      (historyMarkedReference (fun i j => j ∈ highNeighborLabels i) (3^d)
        (highUnionLaw R (highCenterMix C))) (highUnionSourceMass C R) n).real
      {h | ε < |highUnionSourceMass C R h-1|} ≤
      2*Real.exp (-ε^2/(8*highHistoryMassParameter d k C.densityLower C.densityUpper)) := by
  letI := highUnionSourceLaw_probability C R G
  letI := historyMarkedReference_probability (highNeighborLabels_self_mem)
    (fun {_ _} h => highNeighborLabels_symmetric h)
    (one_le_pow₀ (by norm_num : (1:ℕ) ≤ 3)) (highNeighbor_dependency_card d k)
    (highUnionLaw R (highCenterMix C))
  refine massPowerTilt_abs_tail _ (highUnionSourceMass_measurable C R G) n C.densityLower_pos (highUnionSourceMass_coarse_interval C R G)
    ?_
    (by
      have hk : 0 < k := by omega
      have hab := C.densityLower_lt_one.trans C.one_lt_densityUpper
      unfold highHistoryMassParameter
      positivity)
    (highUnionSourceMass_reference_mgf G hk) hε
  letI := highUnionSourceLaw_probability C R G
  apply historyMarkedReference_mean_one
    (highNeighborLabels_self_mem) (fun {_ _} h => highNeighborLabels_symmetric h) (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 3)) (highNeighbor_dependency_card d k)
    (highUnionSourceMass_measurable C R G) C.densityUpper _
    (highUnionSourceMass_fiber_mean_one C R G)
  intro h
  have hp := highUnionSourceMass_interval C R G h
  have hM0 : 0 < M := by
    have := (highCenterResolution_guards C G.resolution).1
    linarith
  rw [abs_of_nonneg (by linarith [hp.1, C.densityLower_pos, one_div_pos.mpr hM0])]
  linarith [hp.2, one_div_pos.mpr hM0]

end Generic
end

end NearlyMinimax
