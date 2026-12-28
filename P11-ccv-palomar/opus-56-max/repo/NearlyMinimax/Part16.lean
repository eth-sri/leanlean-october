module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part07
public import NearlyMinimax.Part09
public import NearlyMinimax.Part10
public import NearlyMinimax.Part11
public import NearlyMinimax.Part12
public import NearlyMinimax.Part15

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
inductive FinePairRowTag where
  | unit | coarse | fine
  deriving DecidableEq, Fintype

def FinePairRowMark (d D M q : ℕ) : FinePairRowTag → Type
  | .unit => Unit × HighPacketMarkIndex (HighFrameIndex d D) D 2 D q
  | .coarse => (ℝ × FinePairFieldMark d) × HighPacketMarkIndex (HighFrameIndex d D) D 2 D q
  | .fine => (ℝ × FinePairFieldMark d) × FinePairPacketIndex (HighFrameIndex d D) M q

instance finePairRowMark_measurable (d D M q : ℕ) (i : FinePairRowTag) :
    MeasurableSpace (FinePairRowMark d D M q i) := by
  cases i <;> unfold FinePairRowMark <;> infer_instance

instance finePairRowMark_standardBorel (d D M q : ℕ) (i : FinePairRowTag) :
    StandardBorelSpace (FinePairRowMark d D M q i) := by
  letI : StandardBorelSpace (ℝ × FinePairFieldMark d) := by infer_instance
  cases i <;> unfold FinePairRowMark finePairRowMark_measurable <;> infer_instance

def finePairRowLaw (d D M q) (a b C T₀ N : ℝ) :
    (i : FinePairRowTag) → Measure (FinePairRowMark d D M q i)
  | .unit => highPacketAbsoluteLaw (Measure.dirac ()) a b D 2 D q C
      fun _ => finePairUnitMatrix d D
  | .coarse => highPacketAbsoluteLaw (finePairTimeFieldMeasure d 0 T₀) a b D 2 D q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))
  | .fine => finePairPacketAbsoluteLaw (finePairTimeFieldMeasure d T₀ N) a b M q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))

def finePairRowMass (d D M q : ℕ) (a b C T₀ N : ℝ) : FinePairRowTag → ℝ
  | .unit => highPacketMarkMass (Measure.dirac ()) a b D 2 D q C
      fun _ => finePairUnitMatrix d D
  | .coarse => highPacketMarkMass (finePairTimeFieldMeasure d 0 T₀) a b D 2 D q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))
  | .fine => finePairPacketMarkMass (finePairTimeFieldMeasure d T₀ N) a b M q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))

def finePairRowActivation (d D M q) (a b C T₀ N : ℝ) :
    (i : FinePairRowTag) → FinePairRowMark d D M q i → ℝ
  | .unit => highPacketActivation (Measure.dirac ()) a b D 2 D q C
      fun _ => finePairUnitMatrix d D
  | .coarse => highPacketActivation (finePairTimeFieldMeasure d 0 T₀) a b D 2 D q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))
  | .fine => finePairPacketActivation (finePairTimeFieldMeasure d T₀ N) a b M q C
      (finePairTimeMatrix d (finePairDistanceMatrix d D))

def finePairRowIntercept (d D M q) (a b : ℝ) :
    (i : FinePairRowTag) → FinePairRowMark d D M q i → ℝ
  | .unit => highPacketIntercept a b D 2 D q
  | .coarse => highPacketIntercept a b D 2 D q
  | .fine => finePairPacketIntercept a b M q

def finePairRowSlope (d k D M q) (a b : ℝ) (j : HighWindowLabels d k) :
    (i : FinePairRowTag) → FinePairRowMark d D M q i → Covariate d → ℝ
  | .unit => fun e _ => highPacketSlope a b D 2 D q (fun _ _ => 1) e
  | .coarse => fun e x => highPacketSlope a b D 2 D q
      (fun ζ _ => finePairTimeFieldValue ζ (highLocalCoordinates d k j x)) e
  | .fine => fun e x => finePairPacketSlope a b M q
      (fun ζ => finePairTimeFieldValue ζ (highLocalCoordinates d k j x)) e

def finePairRowVector (d D M q) (C : ℝ) :
    (i : FinePairRowTag) → FinePairRowMark d D M q i → HighFrameIndex d D → ℝ
  | .unit => fun e => (highResponseMarkAtom C q e.2.2).2
  | .coarse => fun e => (highResponseMarkAtom C q e.2.2).2
  | .fine => finePairPacketResponseVector M q C

def finePairRowTime (d D M q) :
    (i : FinePairRowTag) → FinePairRowMark d D M q i → ℝ
  | .unit => fun e => (highResponseMarkAtom 0 q e.2.2).1
  | .coarse => fun e => (highResponseMarkAtom 0 q e.2.2).1
  | .fine => finePairPacketResponseTime M q

def finePairRowData (d k D M q) (a b C T₀ N : ℝ) :
    HighUnionRowData d k D FinePairRowTag (FinePairRowMark d D M q) where
  rowLaw := finePairRowLaw d D M q a b C T₀ N
  rowMass := finePairRowMass d D M q a b C T₀ N
  rowActivation := finePairRowActivation d D M q a b C T₀ N
  rowIntercept := finePairRowIntercept d D M q a b
  rowSlope := finePairRowSlope d k D M q a b
  rowVector := finePairRowVector d D M q C
  rowTime := finePairRowTime d D M q

theorem finePairRowMass_nonneg (d D M q a b C T₀ N i) :
    0 ≤ finePairRowMass d D M q a b C T₀ N i := by
  cases i <;> exact signedMarkMass_nonneg _ _

theorem finePairTimeMatrix_cost_integral [Fintype ι]
    (d) [NeZero d] (lo hi) (hlo : 0 ≤ lo) (horder : lo ≤ hi) (A : ι → ι → ℝ) :
    ∫ e, separatedMatrixCost (finePairTimeMatrix d A) e ∂finePairTimeFieldMeasure d lo hi =
      (∑ i, ∑ j, |A i j|) * ((hi ^ 2 - lo ^ 2) / 2) := by
  simp_rw [finePairTimeMatrix_cost]
  rw [integral_mul_const, (by
    have he : (fun e => |e.1|) =ᵐ[finePairTimeFieldMeasure d lo hi]
        fun e => e.1 := by
      filter_upwards [finePairTimeFieldMeasure_ae_time d lo hi] with e he
      grind
    rw [integral_congr_ae he, (by simp [finePairTimeFieldMeasure_integral, finePairTimeFieldMeasure_fst_integrable] : ∫ e : ℝ × FinePairFieldMark d, e.1 ∂finePairTimeFieldMeasure d lo hi =
      ∫ T in Icc lo hi, T),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le horder, integral_id] : ∫ e : ℝ × FinePairFieldMark d, |e.1| ∂finePairTimeFieldMeasure d lo hi =
    (hi ^ 2 - lo ^ 2) / 2), mul_comm]

theorem response_absolute_cost_ge_one (q) (hq : 1 ≤ q) :
    1 ≤ ∑ j : Fin _, |responseWeight q j| := by
  calc
    _ = _ := by
      rw [(response_rule_moments q 2 (by omega))]; norm_num
    _ ≤ _ :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin _, |responseWeight q j| := by
      apply Finset.sum_le_sum
      intro j _
      have he : |responseNode q j ^ 2| = responseNode q j ^ 2 := by simp
      rw [abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      have hj := responseNode_mem_unit q j
      nlinarith [hj.1, hj.2]

theorem finePairRowMass_unit (d D M q a b C T₀ N) :
    finePairRowMass d D M q a b C T₀ N .unit =
      (∑ h : HighDensityMarkIndex D 2 D, |densityPacketWeight a b D 2 D h|) *
      (∑ h : Fin _, |responseWeight q h|) * (2*C^2) *
      ∑ i, ∑ j, |finePairUnitMatrix d D i j| := by
  rw [finePairRowMass, highPacketMarkMass_eq_variation _ a b D 2 D q C
      _
      (by fun_prop) (integrable_const _),
    highPacketSignedMeasure_totalVariation _ a b D 2 D q C
      _
      (by fun_prop) (integrable_const _)]
  simp [separatedMatrixCost]

theorem finePairRowMass_coarse (d) [NeZero d] (D M q a b C T₀ N)
    (hT : 0 ≤ T₀) :
    finePairRowMass d D M q a b C T₀ N .coarse =
      (∑ h : HighDensityMarkIndex D 2 D, |densityPacketWeight a b D 2 D h|) *
      (∑ h : Fin _, |responseWeight q h|) * (2*C^2) *
      ((∑ i, ∑ j, |finePairDistanceMatrix d D i j|) * (T₀^2/2)) := by
  rw [finePairRowMass, highPacketMarkMass_eq_variation _ _ _ _ _ _ _ _ _
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 T₀ _),
    highPacketSignedMeasure_totalVariation _ _ _ _ _ _ _ _ _
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 T₀ _),
    finePairTimeMatrix_cost_integral d 0 T₀ le_rfl hT]
  simp

theorem finePairRowMass_fine (d) [NeZero d] (D M q a b C T₀ N)
    (hT : 0 ≤ T₀) (hTN : T₀ ≤ N) :
    finePairRowMass d D M q a b C T₀ N .fine =
      (∑ h : FinePairDensityIndex M, |finePairDensityWeight a b M h|) *
      (∑ h : Fin _, |responseWeight q h|) * (2*C^2) *
      ((∑ i, ∑ j, |finePairDistanceMatrix d D i j|) * ((N^2-T₀^2)/2)) := by
  unfold finePairRowMass finePairPacketMarkMass
  rw [signedMarkMass_eq_variation _ _ (finePairPacketWeight_integrable _ a b M q C _
    (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T₀ N _))]
  change ((finePairPacketSignedMeasure _ a b M q C _).variation univ).toReal = _
  rw [finePairPacketSignedMeasure_totalVariation _ a b M q C _
    (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T₀ N _),
    finePairTimeMatrix_cost_integral d T₀ N hT hTN]

theorem spatial_matrix_l1_eq_zero_iff
    (A : HighFrameIndex d F → HighFrameIndex d F → ℝ) :
    spatialMatrixL1 A = 0 ↔ ∀ β β', A β β' = 0 := by
  constructor
  · intro h β β'
    have hentry : |A β β'| ≤ spatialMatrixL1 A := by
      calc
        _ ≤ ∑ γ, |A β γ| := Finset.single_le_sum (by simp) (Finset.mem_univ β')
        _ ≤ _ := by
          exact Finset.single_le_sum (f := fun β => ∑ γ, |A β γ|)
            fun _ _ => by positivity
            (Finset.mem_univ β)
    grind
  · intro h
    simp [spatialMatrixL1, h]

theorem finePairUnitMatrix_l1_pos (d F) :
    0 < spatialMatrixL1 (finePairUnitMatrix d F) := by
  apply lt_of_le_of_ne (spatial_matrix_l1_nonnegative _) ?_
  intro he
  have hk := finePairUnitMatrix_kernel (F := F)
     (fun _ => (0 : Covariate d)) (0 : Fin 1) 0
  simp only [spatialFrameCovariance, (spatial_matrix_l1_eq_zero_iff _).mp he.symm, mul_zero, Finset.sum_const_zero] at hk
  grind

abbrev SingletonRowMark (d D q) := Unit × HighPacketMarkIndex (HighFrameIndex d D) D 1 D q

def singletonRowMass (d D q a b C) :=
  highPacketMarkMass (Measure.dirac ()) a b D 1 D q C fun _ => finePairUnitMatrix d D

def singletonRowData (d k D q) (a b C : ℝ) :
    HighUnionRowData d k D Unit fun _ => SingletonRowMark d D q where
  rowLaw := fun _ => highPacketAbsoluteLaw (Measure.dirac ()) a b D 1 D q C fun _ => finePairUnitMatrix d D
  rowMass := fun _ => singletonRowMass d D q a b C
  rowActivation := fun _ => highPacketActivation (Measure.dirac ()) a b D 1 D q C fun _ => finePairUnitMatrix d D
  rowIntercept := fun _ => highPacketIntercept a b D 1 D q
  rowSlope := fun _ _ e _ => highPacketSlope a b D 1 D q (fun _ _ => 1) e
  rowVector := fun _ e => (highResponseMarkAtom C q e.2.2).2
  rowTime := fun _ e => (highResponseMarkAtom 0 q e.2.2).1

theorem singletonRowMass_positive (d D q) (hq : 1 ≤ q)
    (a b) (ha : 0 < a) (hab : a < b) (C) (hC : 0 < C) :
    0 < singletonRowMass d D q a b C := by
  rw [singletonRowMass, highPacketMarkMass_eq_variation _ a b D 1 D q C
      _ (by fun_prop) (integrable_const _),
    highPacketSignedMeasure_totalVariation _ a b D 1 D q C
      _ (by fun_prop) (integrable_const _)]
  simp
  rw [densityPacketWeight_variation a b ha hab D 1 D (by norm_num)]
  have hp : densityPacketPrefactor a b 1 ≠ 0 := by
    simpa [densityPacketPrefactor] using div_ne_zero (ha.trans hab).ne' (densityMargin_zero_ne a b ha hab)
  have hn : 0 < (derivativeOrder D : ℝ) := by
    have he : 0 < derivativeOrder D := by unfold derivativeOrder; omega
    positivity
  exact mul_pos (mul_pos (mul_pos
    (by positivity) (lt_of_lt_of_le zero_lt_one (response_absolute_cost_ge_one q hq)))
      (by positivity)) (finePairUnitMatrix_l1_pos d D)

theorem singletonRowMass_exponential_bound (d D q) (hD : 1 ≤ D)
    (a b) (ha : 0 < a) (hab : a < b) (C) :
    singletonRowMass d D q a b C ≤
      Real.exp (1+exteriorTau ((a+b)/(b-a))) * |b/densityMargin a b 0| * D *
      Real.exp (D*exteriorTau ((a+b)/(b-a))) *
      (∑ h : Fin _, |responseWeight q h|) * (2*C^2) := by
  rw [singletonRowMass, highPacketMarkMass_eq_variation _ a b D 1 D q C
    _ (by fun_prop) (integrable_const _)]
  have h := highPacketSignedMeasure_exponential_cost (Measure.dirac ()) a b ha hab D 1 D q
    (by norm_num) hD C (fun _ => finePairUnitMatrix d D) (by fun_prop) (integrable_const _)
  simp only [pow_one, integral_dirac] at h
  apply h.trans
  exact (mul_le_mul_of_nonneg_left (finePairUnitMatrix_l1_le d D) (by positivity)).trans_eq (mul_one _)

theorem highPacketSlope_joint_measurable_finePair [MeasurableSpace Z]
    (d D q a b) (B : Z → Covariate d → Fin 2 → ℝ)
    (hB : ∀ l, Measurable fun zx : Z × Covariate d => B zx.1 zx.2 l) :
    Measurable fun ex : (Z × HighPacketMarkIndex (HighFrameIndex d D) D 2 D q) × Covariate d =>
      highPacketSlope a b D 2 D q (fun ζ l => B ζ ex.2 l) ex.1 := ((measurable_of_countable fun h : HighPacketMarkIndex (HighFrameIndex d D) D 2 D q =>
      densityMargin a b (densityPacketAtom a b D 2 D h.1).1 / (2 * b)).comp
        (measurable_snd.comp measurable_fst)).mul (by fun_prop)

theorem finePairRowSlope_joint_measurable (d k D M q a b j i) :
    Measurable fun ex : FinePairRowMark d D M q i × Covariate d =>
      finePairRowSlope d k D M q a b j i ex.1 ex.2 := by
  have finePairTimeFieldValue_measurable : Measurable fun ex : (ℝ × FinePairFieldMark d) × Covariate d =>
    finePairTimeFieldValue ex.1 ex.2 := (boundedHyperplaneFieldValue_measurable d).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hψ :=
    (finePairTimeFieldValue_measurable).comp
      (measurable_fst.prodMk ((highLocalCoordinates_measurable d k j).comp measurable_snd))
  cases i
  · exact (highPacketSlope_measurable a b D 2 D q _
      (by fun_prop)).comp measurable_fst
  · exact highPacketSlope_joint_measurable_finePair d D q a b
      (fun ζ x _ => finePairTimeFieldValue ζ (highLocalCoordinates d k j x)) (by fun_prop)
  · exact finePairPacketSlope_joint_measurable a b M q
      (fun ζ x => finePairTimeFieldValue ζ (highLocalCoordinates d k j x)) hψ

section Reference
variable (d : ℕ) [NeZero d] (k D M q : ℕ) (a b C T₀ N : ℝ)
    (hpos : ∀ i, 0 < finePairRowMass d D M q a b C T₀ N i)
include hpos

theorem finePairRowLaw_probability (i) :
    IsProbabilityMeasure (finePairRowLaw d D M q a b C T₀ N i) := by
  cases i
  · exact highPacketAbsoluteLaw_probability _ a b D 2 D q C _
      (by fun_prop) (integrable_const _) (hpos .unit)
  · exact highPacketAbsoluteLaw_probability _ a b D 2 D q C _
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 T₀ _) (hpos .coarse)
  · exact absoluteMarkLaw_probability _ _ (finePairPacketWeight_integrable (finePairTimeFieldMeasure d T₀ N) a b M q C (finePairTimeMatrix d (finePairDistanceMatrix d D)) (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T₀ N _)) (hpos .fine)

end Reference

theorem finePairRowMass_positive (d) [NeZero d] (D) (hD : 3 ≤ D)
    (M q) (hq : 1 ≤ q) (a b) (ha : 0 < a) (hab : a < b)
    (C) (hC : 0 < C) (T₀ N) (hT₀ : 0 < T₀) (hTN : T₀ < N)
    (i) : 0 < finePairRowMass d D M q a b C T₀ N i := by
  have hr :=
    lt_of_lt_of_le zero_lt_one (response_absolute_cost_ge_one q hq)
  have hc : 0 < 2*C^2 := by positivity
  have ho : 0 < ∑ h : HighDensityMarkIndex D 2 D, |densityPacketWeight a b D 2 D h| := by
    rw [densityPacketWeight_variation a b ha hab D 2 D (by norm_num)]
    have hb : b ≠ 0 := by linarith
    have hθ := densityMargin_zero_ne a b ha hab
    have hp : densityPacketPrefactor a b 2 ≠ 0 := by
      change 2^2 / 2 * (b / densityMargin a b 0)^2 ≠ 0
      positivity
    have hn : 0 < (derivativeOrder D : ℝ) := by
      have he : 0 < derivativeOrder D := by unfold derivativeOrder; omega
      positivity
    positivity
  have hf : 0 < ∑ h : FinePairDensityIndex M, |finePairDensityWeight a b M h| := by
    rw [finePairDensityWeight_variation a b ha hab M]
    have hp : finePairDensityPrefactor a b ≠ 0 :=
      div_ne_zero (by nlinarith) (pow_ne_zero _ (densityMargin_zero_ne a b ha hab))
    positivity
  have hA₀ := finePairUnitMatrix_l1_pos d D
  have hA₁ : 0 < spatialMatrixL1 (finePairDistanceMatrix d D) := by
    apply lt_of_le_of_ne (spatial_matrix_l1_nonnegative _) ?_
    intro he
    let U : Fin 2 → Covariate d := fun i _ => if i = 0 then 0 else 1
    have hk := finePairDistanceMatrix_kernel hD U 0 1
    simp only [spatialFrameCovariance, (spatial_matrix_l1_eq_zero_iff _).mp he.symm, mul_zero, Finset.sum_const_zero] at hk
    have heU : spatialSquaredDistance (U 0) (U 1) = d := by simp [U, spatialSquaredDistance]
    rw [heU] at hk
    exact NeZero.ne d (Nat.cast_eq_zero.mp (neg_eq_zero.mp hk.symm))
  cases i
  · rw [finePairRowMass_unit]
    exact mul_pos (mul_pos (mul_pos ho hr) hc) hA₀
  · rw [finePairRowMass_coarse d D M q a b C T₀ N hT₀.le]
    exact mul_pos (mul_pos (mul_pos ho hr) hc) (mul_pos hA₁ (by positivity))
  · rw [finePairRowMass_fine d D M q a b C T₀ N hT₀.le hTN.le]
    have hp : 0 < (N^2-T₀^2)/2 := by nlinarith
    exact mul_pos (mul_pos (mul_pos hf hr) hc) (mul_pos hA₁ hp)

def highUnionRowRestrict {E } [∀ i, MeasurableSpace (E i)]
    (R : HighUnionRowData d k D I E) (i) : HighUnionRowData d k D Unit fun _ => E i where
  rowLaw := fun _ => R.rowLaw i
  rowMass := fun _ => R.rowMass i
  rowActivation := fun _ => R.rowActivation i
  rowIntercept := fun _ => R.rowIntercept i
  rowSlope := fun j _ => R.rowSlope j i
  rowVector := fun _ => R.rowVector i
  rowTime := fun _ => R.rowTime i

abbrev SourceRowIndex (d D M q a b C lam ℓ N μ) :=
  FinePairRowTag ⊕ Unit ⊕ HigherBandFamilyIndex d D M q a b C lam ℓ N μ

def SourceRowMark (d D M q a b C lam ℓ N μ) :
    SourceRowIndex d D M q a b C lam ℓ N μ → Type
  | .inl p => FinePairRowMark d D M q p
  | .inr (.inl _) => SingletonRowMark d D q
  | .inr (.inr i) => HigherBandFamilyMark d D M q a b C lam ℓ N μ i

instance sourceRowMark_measurable (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) : MeasurableSpace (SourceRowMark d D M q a b C lam ℓ N μ i) := by
  cases i with
  | inl p => exact finePairRowMark_measurable d D M q p
  | inr i => cases i <;> unfold SourceRowMark <;> infer_instance

instance sourceRowMark_standardBorel (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) : StandardBorelSpace (SourceRowMark d D M q a b C lam ℓ N μ i) := by
  cases i with
  | inl p => exact finePairRowMark_standardBorel d D M q p
  | inr i => cases i <;> unfold SourceRowMark sourceRowMark_measurable <;> infer_instance

def sourceRowComponent (d k D M q a b C lam ℓ N μ) :
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) →
      HighUnionRowData d k D Unit fun _ => SourceRowMark d D M q a b C lam ℓ N μ i
  | .inl p => highUnionRowRestrict (finePairRowData d k D M q a b C ℓ N) p
  | .inr (.inl _) => singletonRowData d k D q a b C
  | .inr (.inr i) => higherBandFamilyComponent d k D M q a b C lam ℓ N μ i

def sourceRowData (d k D M q a b C lam ℓ N μ) :
    HighUnionRowData d k D _
      (SourceRowMark d D M q a b C lam ℓ N μ) where
  rowLaw := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowLaw ()
  rowMass := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowMass ()
  rowActivation := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowActivation ()
  rowIntercept := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowIntercept ()
  rowSlope := fun j i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowSlope j ()
  rowVector := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowVector ()
  rowTime := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowTime ()

theorem historyFold_move_to_front (update : ι → X → X)
    (before after x)
    (hcomm : ∀ y ∈ before, ∀ state, update x (update y state) = update y (update x state))
    (initial) :
    (before ++ x :: after).foldl (fun state y => update y state) initial =
      (before ++ after).foldl (fun state y => update y state) (update x initial) := by
  have hfold : ∀ state, update x (before.foldl (fun s y => update y s) state) =
      before.foldl (fun s y => update y s) (update x state) := by
    induction before with
    | nil => simp
    | cons y ys ih =>
      grind
  grind

/-- Finite heap linear extensions preserve the actual marked update fold.
Only incomparable actions must commute. -/
theorem historyFold_linear_extension_invariant [PartialOrder ι]
    (dependent : ι → ι → Prop) (update : ι → X → X)
    (hcomp : ∀ x y, dependent x y → x ≤ y ∨ y ≤ x)
    (hcomm : ∀ x y, ¬ dependent x y → ∀ state,
      update y (update x state) = update x (update y state))
    {l l' : List ι} (hperm : l.Perm l')
    (hl : l.Pairwise fun x y => ¬ y ≤ x)
    (hl' : l'.Pairwise fun x y => ¬ y ≤ x) (initial) :
    l.foldl (fun state x => update x state) initial =
      l'.foldl (fun state x => update x state) initial := by
  induction l' generalizing l initial with
  | nil =>
    simp_all
  | cons x xs ih =>
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp (hperm.mem_iff.mpr List.mem_cons_self)
    have htailperm :=
      (List.perm_middle.symm.trans hperm).cons_inv
    rw [historyFold_move_to_front update before after x (by
      intro y hy state
      have hymem : y ∈ xs := by
        grind
      have hyx : ¬ y ≤ x := by simp_all
      grind) initial]
    grind

def historyWordMarkedState (update : J → E → X → X)
    (initial) (word : List J) (marks : Fin word.length → E) :=
  historyWordState (fun p : J × E => update p.1 p.2) initial
    (List.ofFn fun i => (word.get i, marks i))

section
variable {J : Type*} [Fintype J] [LinearOrder J]

def historyCanonicalWordMarks (dependent : J → J → Prop)
    (g) {E : Type*}
    (marks : Fin (historyShapeLength dependent g) → E) : Fin g.out.length → E :=
  fun i => marks (Fin.cast (historyShapeLength_out dependent g).symm i)

def historyAppendWordMarks (dependent)
    (j : J) (g)
     [MeasurableSpace E] (fresh : E)
    (marks : Fin (historyShapeLength dependent g) → E) : Fin (g.out ++ [j]).length → E :=
  fun i => historyFiniteMarkAppendEquiv _ (fresh, marks)
    (Fin.cast (by rw [historyShapeLength_out]; simp) i)

@[simp] theorem historyAppendWordMarks_old (dependent)
    (j : J) (g)
     [MeasurableSpace E] (fresh)
    (marks : Fin _ → E) (x) :
    historyAppendWordMarks dependent j g fresh marks
      (historyPrefixHeapEmbedding g.out dependent j x).position =
      historyCanonicalWordMarks dependent g marks x.position := by
  unfold historyAppendWordMarks historyCanonicalWordMarks
  have he : Fin.cast (by rw [historyShapeLength_out]; simp)
      (historyPrefixHeapEmbedding g.out dependent j x).position =
      (Fin.cast (historyShapeLength_out dependent g).symm x.position).castSucc := by
    rfl
  simp_all

@[simp] theorem historyAppendWordMarks_fresh (dependent)
    (j : J) (g)
     [MeasurableSpace E] (fresh)
    (marks : Fin _ → E) :
    historyAppendWordMarks dependent j g fresh marks (wordHeapAppendedPiece g.out dependent j).position = fresh := by
  unfold historyAppendWordMarks
  have he : Fin.cast (by rw [historyShapeLength_out]; simp)
      (wordHeapAppendedPiece g.out dependent j).position = Fin.last (historyShapeLength dependent g) := by
    exact Fin.ext (historyShapeLength_out dependent g).symm
  simp_all

end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

theorem historyMarkedRawState_patch_append {Z E R } [DecidableEq J] [MeasurableSpace E]
    (dependent hsymm)
    (patch : J → Set Z) (slope intercept : J → E → Z → ℝ)
    (response : J → E → R → R)
    (hdistinct : ∀ i j, ¬ dependent i j → i ≠ j)
    (hdisjoint : ∀ i j, ¬ dependent i j → Disjoint (patch i) (patch j))
    (initial j h fresh) :
    historyMarkedRawState dependent
      (fun j e => rawPatchUpdate j (patch j) (slope j e) (intercept j e) (response j e)) initial
      (historyMarkedAppend dependent hsymm j (h, fresh)) =
    rawPatchUpdate j (patch j) (slope j fresh) (intercept j fresh) (response j fresh)
      (historyMarkedRawState dependent
        (fun j e => rawPatchUpdate j (patch j) (slope j e) (intercept j e) (response j e)) initial h) := by
  have historyMarkedRawState_append (update) (hcomm : ∀ j k, ¬ dependent j k → ∀ e f state,
      update k f (update j e state) = update j e (update k f state)) : historyMarkedRawState dependent update initial
    (historyMarkedAppend dependent hsymm j (h, fresh)) =
    update j fresh (historyMarkedRawState dependent update initial h) := by
    change historyMarkedRawState dependent update initial
        ⟨historyShapeAppend dependent j h.1, historyCanonicalMarkAppendEquiv dependent hsymm j h.1 _⟩ = _
    have historyHeapMarkEquiv_state (e : WordHeapPiece (Quotient.out h.fst ++ [j]) dependent ≃o WordHeapPiece (Quotient.out (historyShapeAppend dependent j h.fst)) dependent) (he : ∀ x, wordHeapLabel (e x) = wordHeapLabel x) (marks : Fin (Quotient.out h.fst ++ [j]).length → E) : historyWordMarkedState update initial (Quotient.out (historyShapeAppend dependent j h.fst)) (historyHeapMarkEquiv e marks) =
      historyWordMarkedState update initial (Quotient.out h.fst ++ [j]) marks := by
      classical
      let l' := List.ofFn fun i => e.symm ⟨i⟩
      have hl'nd : l'.Nodup := List.nodup_ofFn.mpr fun _ _ h' =>
        by simp_all
      have hp := (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr fun _ _ h' => congrArg WordHeapPiece.position h') hl'nd).mpr (by
        intro x
        constructor
        · intro _
          exact List.mem_ofFn.mpr ⟨(e x).position, by
            rw [e.symm_apply_apply]⟩
        grind)
      have hl : (List.ofFn fun i => (⟨i⟩ : WordHeapPiece (Quotient.out h.fst ++ [j]) dependent)).Pairwise fun x y => ¬ y ≤ x := by
        apply List.pairwise_iff_getElem.mpr
        intro i j' hi hj hij hle
        have hh := wordHeap_reachable_position_le hle
        grind
      have hl' : l'.Pairwise fun x y => ¬ y ≤ x := by
        apply List.pairwise_iff_getElem.mpr
        intro i j' hi hj hij hle
        simp only [l', List.getElem_ofFn] at hle
        have hh := wordHeap_reachable_position_le (e.monotone hle)
        simp only [OrderIso.apply_symm_apply] at hh
        grind
      let action := fun (x : WordHeapPiece (Quotient.out h.fst ++ [j]) dependent) state =>
        update (wordHeapLabel x) (marks x.position) state
      have wordHeap_dependent_comparable {x y : WordHeapPiece (Quotient.out h.fst ++ [j]) dependent} (hdep : dependent (wordHeapLabel x) (wordHeapLabel y)) : x ≤ y ∨ y ≤ x := by
        rcases lt_trichotomy x.position y.position with hxy | heq | hyx
        · exact Or.inl (wordHeapStep_le (by tauto))
        · grind [WordHeapPiece.ext]
        · exact Or.inr (wordHeapStep_le (by tauto))
      have historyWordMarkedState_eq_heapFold (word marks) : historyWordMarkedState update initial word marks =
        (List.ofFn fun i => (⟨i⟩ : WordHeapPiece word dependent)).foldl
          (fun state x => update (wordHeapLabel x) (marks x.position) state) initial := by
        unfold historyWordMarkedState historyWordState
        have heq : List.ofFn (fun i => (word.get i, marks i)) =
            (List.ofFn fun i => (⟨i⟩ : WordHeapPiece word dependent)).map
              fun x => (wordHeapLabel x, marks x.position) := by
          rw [List.map_ofFn]
          rfl
        rw [heq, List.foldl_map]
      rw [historyWordMarkedState_eq_heapFold (Quotient.out h.fst ++ [j]) marks, historyFold_linear_extension_invariant
        _ action
        (fun _ _ => wordHeap_dependent_comparable)
        (by grind) hp hl hl' initial, historyWordMarkedState_eq_heapFold (Quotient.out (historyShapeAppend dependent j h.fst)) _]
      have hmap : l' = (List.ofFn fun i => ⟨i⟩).map e.symm := by
        rw [List.map_ofFn]
        rfl
      rw [hmap, List.foldl_map]
      congr 1
      funext state x
      have hlabel := he (e.symm x)
      have hmark := historyHeapMarkEquiv_position e marks (e.symm x)
      simp at hlabel hmark
      grind
    have historyMarkedRawState_eq_wordMarkedState (g marks) : historyMarkedRawState dependent update initial ⟨g, marks⟩ =
      historyWordMarkedState update initial g.out (historyCanonicalWordMarks dependent g marks) := by
      have hm : List.ofFn (fun i =>
          (historyShapeCanonicalLabels dependent g i, marks i)) =
          (List.ofFn fun i => i).map
            fun i => (historyShapeCanonicalLabels dependent g i, marks i) := by
        rw [List.map_ofFn]
        rfl
      have ht : List.ofFn (fun i =>
          (historyShapeCanonicalLabels dependent g i, marks i)) =
          List.ofFn fun i => (g.out.get i, historyCanonicalWordMarks dependent g marks i) := by
        apply List.ext_getElem (by simpa using historyShapeLength_out dependent g)
        simp [historyShapeCanonicalLabels, historyCanonicalWordMarks]
      have hh := congrArg (fun l =>
        l.foldl (fun state p => update p.1 p.2 state) initial) (hm.symm.trans ht)
      rwa [List.foldl_map] at hh
    have historyCanonicalAppend_word_marks (fresh) (marks : Fin _ → E) : historyCanonicalWordMarks dependent _
      (historyCanonicalMarkAppendEquiv dependent hsymm j h.fst (fresh, marks)) =
      historyHeapMarkEquiv (historyCanonicalAppendHeapIso dependent hsymm j h.fst)
        (historyAppendWordMarks dependent j h.fst fresh marks) := by
      let e := historyCanonicalAppendHeapIso dependent hsymm j h.fst
      let hlen : historyShapeLength dependent h.fst + 1 = (h.fst.out ++ [j]).length := by
        rw [historyShapeLength_out]; simp
      have hc x :
          historyCanonicalAppendCoordinates dependent hsymm j h.fst (Fin.cast hlen.symm x.position) =
          Fin.cast (historyShapeLength_out dependent _).symm (e x).position := by
        rfl
      have hm (x : WordHeapPiece _ dependent) :=
        MeasurableEquiv.piCongrLeft_apply_apply
          (historyCanonicalAppendCoordinates dependent hsymm j h.fst)
          (β := fun _ => E) (historyFiniteMarkAppendEquiv _ (fresh, marks)) (Fin.cast hlen.symm x.position)
      ext i
      let x := e.symm ⟨i⟩
      have hx : (e x).position = i := by simp [x]
      have hh := hm x
      rw [hc x, hx] at hh
      have ht := historyHeapMarkEquiv_position e (historyAppendWordMarks dependent j h.fst fresh marks) x
      rw [hx] at ht
      exact hh.trans ht.symm
    have historyAppendWordMarkedState (fresh marks) : historyWordMarkedState update initial _
      (historyAppendWordMarks dependent j h.fst fresh marks) =
      update j fresh (historyWordMarkedState update initial h.fst.out
        (historyCanonicalWordMarks dependent h.fst marks)) := by
      have ht : List.ofFn (fun i =>
          ((h.fst.out ++ [j]).get i, historyAppendWordMarks dependent j h.fst fresh marks i)) =
          List.ofFn (fun i =>
            (h.fst.out.get i, historyCanonicalWordMarks dependent h.fst marks i)) ++ [(j, fresh)] := by
        apply List.ext_getElem (by simp)
        intro i hi hi'
        by_cases hiold : i < h.fst.out.length
        · rw [List.getElem_append_left (by grind)]
          simp only [List.getElem_ofFn]
          have hg : (h.fst.out ++ [j]).get ⟨i, by grind⟩ = h.fst.out.get ⟨i, hiold⟩ := by
            grind
          exact hg ▸ congrArg _
            (historyAppendWordMarks_old dependent j h.fst fresh marks ⟨⟨i, hiold⟩⟩)
        · have hieq : i = h.fst.out.length := by
            grind
          subst i
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_ofFn]
          have hg : (h.fst.out ++ [j]).get ⟨h.fst.out.length, by simp⟩ = j := by
            simp
          rw [hg]
          exact congrArg _ (historyAppendWordMarks_fresh dependent j h.fst fresh marks)
      grind [historyWordMarkedState, historyWordState]
    rw [historyMarkedRawState_eq_wordMarkedState,
      historyCanonicalAppend_word_marks,
      historyHeapMarkEquiv_state
        _
        (historyCanonicalAppendHeapIso_label dependent hsymm j h.1),
      historyAppendWordMarkedState, historyMarkedRawState_eq_wordMarkedState]
  apply historyMarkedRawState_append
  intro i j h e f state
  exact rawPatchUpdate_commute _ _ _ _ _ _ _ _ (by grind) (by tauto) state

/-- The torus-neighbour dependency gives canonical append compatibility
for arbitrary full-mark density and coefficient resets. -/
theorem highMarkedRawState_patch_append (d k) [NeZero k]
    [LinearOrder (HighWindowLabels d k)]
     [MeasurableSpace E]
    (slope intercept : HighWindowLabels d k → E → Covariate d → ℝ)
    (response : HighWindowLabels d k → E → R → R)
    (initial j h fresh) :
    historyMarkedRawState _
      (fun j e => rawPatchUpdate j (highTorusPatch d k j) (slope j e) (intercept j e) (response j e)) initial
      (historyMarkedAppend _
        (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h, fresh)) =
    rawPatchUpdate j (highTorusPatch d k j) (slope j fresh) (intercept j fresh) (response j fresh)
      (historyMarkedRawState (fun i j => j ∈ highNeighborLabels d k i)
        (fun j e => rawPatchUpdate j (highTorusPatch d k j) (slope j e) (intercept j e) (response j e)) initial h) := historyMarkedRawState_patch_append
    _
    _
    _ slope intercept response (by
    intro i j h he
    subst j
    exact h (highNeighborLabels_self_mem d k i)) (highTorusPatch_disjoint_of_not_neighbor d k) initial j h fresh
end

section
attribute [local instance] Classical.propDecidable
section
open Function
section Finite
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] (R : HighUnionRowData d k F I E)

def highUnionHistoryState (δ n) (labels : Fin n → HighWindowLabels d k)
    (initial) (marks : Fin n → HighUnionMark E) :=
  (List.ofFn fun i => i).foldl
    (fun θ i => highUnionRawUpdate R δ (labels i) (marks i) θ) initial

theorem highUnionHistory_density_joint_measurable [∀ i, StandardBorelSpace (E i)]
    (hSlope : ∀ j i, Measurable fun ex : E i × Covariate d => R.rowSlope j i ex.1 ex.2)
    (hOffset : ∀ i, Measurable (R.rowIntercept i)) (δ n labels initial) (hi : Measurable initial.1) :
    Measurable fun mx : (Fin n → HighUnionMark E) × Covariate d =>
      (highUnionHistoryState R δ n labels initial mx.1).1 mx.2 := affinePatchFold_density_joint_measurable _
    (highTorusPatch_measurableSet d k) _
    (fun _ e _ => highUnionIntercept R δ e)
    (highUnionSlope_joint_measurable R hSlope)
    (fun _ => (highUnionIntercept_measurable R hOffset δ).comp measurable_fst)
    (fun _ => highUnionResponseReset R) n labels _
    (fun _ => initial) (hi.comp measurable_snd)

/-- Finite independent complete-union marks preserve pointwise density
mean one. Raw row slopes are centered by their actual absolute-law reflection
rules; the single global correction gives offset mean one. -/
theorem highUnionHistory_density_mean_one [∀ i, IsProbabilityMeasure (R.rowLaw i)]
    (hMass : ∀ i, 0 ≤ R.rowMass i) (hTotal : 0 < highRowTotalMass R.rowMass)
    (hSlope : ∀ j x i, Measurable fun e => R.rowSlope j i e x)
    (hiSlope : ∀ j x i, Integrable (fun e => R.rowSlope j i e x) (R.rowLaw i))
    (hcSlope : ∀ j x i, ∫ e, R.rowSlope j i e x ∂(R.rowLaw i) = 0)
    (hOffset : ∀ i, Measurable (R.rowIntercept i))
    (a b) (hOffsetBound : ∀ i e, R.rowIntercept i e ∈ Icc a b)
    (δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (n labels initial) (hinit : ∀ x, initial.1 x = 1) (x) :
    ∫ marks, (highUnionHistoryState R δ n labels initial marks).1 x
      ∂Measure.pi (fun _ => highUnionLaw R δ) = 1 := by
  letI := highUnionLaw_probability R hMass hTotal δ hδ0 hδ1.le
  let s := fun j e =>
    if x ∈ highTorusPatch d k j then highUnionSlope R j e x else 1
  let o := fun j e =>
    if x ∈ highTorusPatch d k j then highUnionIntercept R δ e else 0
  have balancedReferenceLaw_integrable (μ) (F : (Sigma E) ⊕ Unit → ℝ) (hF : Measurable F) (hFi : Integrable (fun e => F (Sum.inl e)) μ) : Integrable F (balancedReferenceLaw μ δ) := integrable_add_measure.mpr ⟨((integrable_map_measure hF.aestronglyMeasurable measurable_inl.aemeasurable).mpr hFi).smul_measure ENNReal.ofReal_ne_top,
      (integrable_dirac' hF.stronglyMeasurable (by finiteness)).smul_measure ENNReal.ofReal_ne_top⟩
  convert finiteAffineHistory_integral_one (highUnionLaw R δ) s o (by
    intro j
    by_cases hx : x ∈ highTorusPatch d k j
    · simp [s, if_pos hx]
      exact balancedReferenceLaw_integrable _ _
        ((balancedSlope_measurable _ (rowSigmaFunction_measurable (fun i e => R.rowSlope j i e x) (by fun_prop))))
        (highRowReferenceUnion_integrable R.rowLaw R.rowMass _
          (rowSigmaFunction_measurable _ (hSlope j x)) (hiSlope j x))
    measurability) (by
    intro j
    by_cases hx : x ∈ highTorusPatch d k j
    · simp [o, if_pos hx]
      exact balancedReferenceLaw_integrable _ _ (highUnionIntercept_measurable R hOffset δ)
        (highRowReferenceUnion_integrable R.rowLaw R.rowMass _
          (rowSigmaFunction_measurable _ hOffset)
          fun i => boundedIntercept_integrable _ _
            (hOffset i) a b (hOffsetBound i))
    measurability) (by
    intro j
    by_cases hx : x ∈ highTorusPatch d k j
    · simp [s, o, if_pos hx]
      change ∫ e, highCenteredRowUnionSlope _ e
        ∂highCenteredRowUnionLaw R.rowLaw R.rowMass δ +
        ∫ e, highCenteredRowUnionIntercept R.rowLaw R.rowMass R.rowIntercept δ e
          ∂highCenteredRowUnionLaw R.rowLaw R.rowMass δ = 1
      rw [highCenteredRowUnionSlope_integral_zero R.rowLaw R.rowMass hMass hTotal
          _ (by fun_prop) (by fun_prop) (by simp_all) δ hδ0 hδ1.le,
        highCenteredRowUnionIntercept_integral_one R.rowLaw R.rowMass hMass hTotal
          R.rowIntercept hOffset a b hOffsetBound δ hδ0 hδ1]
      norm_num
    · simp only [s, o, if_neg hx]
      norm_num) n labels using 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro marks
  exact (affinePatchFold_density_eq _ _
    (fun _ e _ => highUnionIntercept R δ e) (fun _ => highUnionResponseReset R)
    labels marks _ initial x).trans (by rw [hinit x]; rfl)

theorem highUnionHistory_coefficient_ball (δ Cfr) (hCfr : 0 < Cfr)
    (hVector : ∀ i e, ∑ γ, |R.rowVector i e γ| ≤ Cfr⁻¹)
    (hTime : ∀ i e, R.rowTime i e ∈ Icc 0 1)
    (n labels initial)
    (hi : ∀ j, ∑ γ, |initial.2 j γ| ≤ Cfr⁻¹) (marks) :
    ∀ j, ∑ γ, |(highUnionHistoryState R δ n labels initial marks).2 j γ| ≤ Cfr⁻¹ := by
  have hf : ∀ indices : List (Fin n), ∀ initial : HighRawState d k F,
      (∀ j, (∑ γ, |initial.2 j γ|) ≤ Cfr⁻¹) → ∀ j,
      (∑ γ, |(indices.foldl (fun θ i => highUnionRawUpdate R δ (labels i) (marks i) θ)
        initial).2 j γ|) ≤ Cfr⁻¹ := by
    intro indices
    induction indices with
    | nil => simp
    | cons i indices ih =>
      intro initial hi
      apply ih
      intro j
      by_cases hj : j = labels i
      · subst j
        change ∑ γ, |Function.update initial.2 _
          _ _ γ| ≤ _
        simpa using highUnionResponseReset_ball R Cfr hCfr hVector hTime _ _ (hi _)
      · simpa [highUnionRawUpdate, rawPatchUpdate, responseCoordinateUpdate,
          Function.update_of_ne hj] using hi j
  exact hf _ initial hi

end Finite

section Canonical
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] [NeZero k] [LinearOrder (HighWindowLabels d k)]
  (R : HighUnionRowData d k F I E)
  (dependent : HighWindowLabels d k → HighWindowLabels d k → Prop)

def highUnionMarkedState (δ initial h) :=
  historyMarkedRawState dependent (highUnionRawUpdate R δ) initial h

def highUnionMarkedDensity (δ initial h x) :=
  (highUnionMarkedState R dependent δ initial h).1 x

def highUnionMarkedMass (δ initial h) :=
  ∫ x, highUnionMarkedDensity R dependent δ initial h x ∂cubeVolume d

theorem highUnionMarkedDensity_joint_measurable [∀ i, StandardBorelSpace (E i)]
    (hSlope : ∀ j i, Measurable fun ex : E i × Covariate d => R.rowSlope j i ex.1 ex.2)
    (hOffset : ∀ i, Measurable (R.rowIntercept i)) (δ initial) (hi : Measurable initial.1) :
    Measurable fun hx : HistoryMarked dependent (HighUnionMark E) × Covariate d =>
      highUnionMarkedDensity R dependent δ initial hx.1 hx.2 := by
  letI : StandardBorelSpace (HighUnionMark E) := highUnionMark_standardBorel
  let X := fun g =>
    Fin (historyShapeLength dependent g) → HighUnionMark E
  let G : Sigma (fun g => X g × Covariate d) → ℝ := fun hx =>
    highUnionMarkedDensity R dependent δ initial ⟨hx.1,hx.2.1⟩ hx.2.2
  have hG : Measurable G := by
    apply (historySigma_measurable_iff G).mpr
    intro g
    exact highUnionHistory_density_joint_measurable R hSlope hOffset δ
      _ (historyShapeCanonicalLabels dependent g) initial hi
  exact hG.comp (historySigmaProdMeasurableEquiv X _).measurable

theorem highUnionMarkedState_append [NeZero k] (δ initial j)
    (h : HistoryMarked _ (HighUnionMark E))
    (fresh) :
    highUnionMarkedState R _ δ initial
      (historyMarkedAppend _
        (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,fresh)) =
      highUnionRawUpdate R δ j fresh
        (highUnionMarkedState R (fun i j => j ∈ highNeighborLabels d k i) δ initial h) :=
  highMarkedRawState_patch_append d k _
    _ _ initial j h fresh

end Canonical
end

section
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

def highUnionVacuum : HighRawState d k F := (fun _ => 1, 0)

def highUnionSourceState
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels d k i) (HighUnionMark E)) :=
  highUnionMarkedState R _ (highCenterMix C)
    highUnionVacuum h

def highUnionSourceDensity
    (h x) := (highUnionSourceState C R h).1 x

def highUnionSourceMass
    (h) :=
  ∫ x, highUnionSourceDensity C R h x ∂cubeVolume d

variable {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
include G

theorem highUnionSourceLaw_probability : IsProbabilityMeasure (highUnionLaw R (highCenterMix C)) := by
  letI := G.row_probability
  exact highUnionLaw_probability R G.mass_nonneg G.total_positive _
    (highCenterMix_mem C).1.le (highCenterMix_mem C).2.le

theorem highUnionSource_reset_interval (j e x v) (hv : v ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M)) :
    highUnionSlope R j e x * v + highUnionIntercept R (highCenterMix C) e ∈
      Icc (C.densityLower+1/M) (C.densityUpper-1/M) := by
  letI := G.row_probability
  exact highCenteredRowUnion_reset_source_legal C R.rowLaw R.rowMass
    G.mass_nonneg G.total_positive _ R.rowIntercept
    G.intercept_measurable M G.resolution G.intercept_interval
    (fun i e v hv => G.row_reset_interval j i e x v hv) e v hv

theorem highUnionSource_vacuum_interval :
    1 ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M) := by
  have hm := highCenterResolution_guards C M G.resolution
  have hr := highCenterRadius_le_margins C
  constructor <;> linarith [highCenterRadius_pos C]

theorem highUnionSourceDensity_interval
    (h x) :
    highUnionSourceDensity C R h x ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M) :=
  affineRawHistory_density_interval _ _
      _ (fun _ => highUnionResponseReset R)
      (historyShapeCanonicalLabels (fun i j => j ∈ highNeighborLabels d k i) h.fst) _ h.2 (C.densityLower + 1 / M) (C.densityUpper - 1 / M) (highUnionSource_reset_interval C R G) highUnionVacuum (fun _ => highUnionSource_vacuum_interval C R G) x

theorem highUnionSourceState_coefficient_ball
    (h) :
    ∀ j, ∑ γ, |(highUnionSourceState C R h).2 j γ| ≤ Cfr⁻¹ := highUnionHistory_coefficient_ball R _ Cfr
    (by linarith [G.frame]) G.vector_ball G.time_interval _
    _ highUnionVacuum
    (fun _ => by simpa [highUnionVacuum] using
      inv_nonneg.mpr (by linarith [G.frame] : 0 ≤ Cfr)) h.2

theorem highUnionSourceDensity_joint_measurable [∀ i, StandardBorelSpace (E i)] :
    Measurable fun hx : HistoryMarked _
      (HighUnionMark E) × Covariate d => highUnionSourceDensity C R hx.1 hx.2 :=
  highUnionMarkedDensity_joint_measurable R _
    G.slope_measurable G.intercept_measurable _ highUnionVacuum measurable_const

theorem highUnionSourceMass_measurable [∀ i, StandardBorelSpace (E i)] :
    Measurable (highUnionSourceMass C R) :=
  by
  letI := cubeVolume_isProbability d
  exact (highUnionMarkedDensity_joint_measurable R (fun i j => j ∈ highNeighborLabels d k i) G.slope_measurable G.intercept_measurable (highCenterMix C) highUnionVacuum measurable_const).stronglyMeasurable.integral_prod_right'.measurable

theorem highUnionSourceMass_interval [∀ i, StandardBorelSpace (E i)]
    (h) :
    highUnionSourceMass C R h ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M) := by
  letI := cubeVolume_isProbability d
  exact boundedIntercept_mean_mem _ _
    ((highUnionSourceDensity_joint_measurable C R G).comp (measurable_const.prodMk measurable_id))
    _ _ (highUnionSourceDensity_interval C R G h)

theorem highUnionSourceMass_fiber_mean_one [∀ i, StandardBorelSpace (E i)]
    (g : HistoryShape fun i j => j ∉ highNeighborLabels d k i) :
    ∫ marks, highUnionSourceMass C R ⟨g,marks⟩
      ∂Measure.pi (fun _ : Fin (historyShapeLength _ g) => highUnionLaw R (highCenterMix C)) = 1 := by
  letI := highUnionSourceLaw_probability C R G
  letI := cubeVolume_isProbability d
  let f := fun mx : (Fin (historyShapeLength _ g) → HighUnionMark E) × Covariate d =>
    highUnionSourceDensity C R ⟨g,mx.1⟩ mx.2
  have hm : Measurable f := highUnionHistory_density_joint_measurable R G.slope_measurable
    G.intercept_measurable _ _
    (historyShapeCanonicalLabels _ g) highUnionVacuum measurable_const
  have hM0 : 0 < M := by
    have := (highCenterResolution_guards C M G.resolution).1
    linarith
  change ∫ marks, ∫ x, f (marks,x) ∂cubeVolume d
    ∂Measure.pi (fun _ => highUnionLaw R _) = 1
  rw [integral_integral_swap (by
    apply (integrable_const C.densityUpper).mono' hm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro mx
    have hb := highUnionSourceDensity_interval C R G ⟨g,mx.1⟩ mx.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      linarith [hb.1, C.densityLower_pos, one_div_pos.mpr hM0])]
    exact hb.2.trans (by linarith [one_div_pos.mpr hM0]))]
  have highUnionSourceDensity_fiber_mean_one (x) : ∫ marks, highUnionSourceDensity C R ⟨g,marks⟩ x
    ∂Measure.pi (fun _ : Fin (historyShapeLength _ g) => highUnionLaw R (highCenterMix C)) = 1 := by
    letI := G.row_probability
    exact highUnionHistory_density_mean_one R G.mass_nonneg G.total_positive
      (fun j x i => (G.slope_measurable j i).comp (measurable_id.prodMk measurable_const))
      G.slope_integrable G.slope_centered G.intercept_measurable _ _ G.intercept_interval
      _ (highCenterMix_mem C).1.le (highCenterMix_mem C).2
      _ (historyShapeCanonicalLabels _ g) highUnionVacuum (fun _ => rfl) x
  have he x :
      ∫ marks, f (marks,x) ∂Measure.pi (fun _ =>
        highUnionLaw R _) = 1 := highUnionSourceDensity_fiber_mean_one x
  simp_all

theorem highUnionSourceMass_block_oscillation [∀ i, StandardBorelSpace (E i)] (hk : 2 ≤ k)
    (g : HistoryShape fun i j => j ∉ highNeighborLabels d k i)
    (marks marks' : Fin _ → HighUnionMark E) (j)
    (hMarks : ∀ i, historyShapeCanonicalLabels _ g i ≠ j → marks i = marks' i) :
    |highUnionSourceMass C R ⟨g,marks⟩ - highUnionSourceMass C R ⟨g,marks'⟩| ≤
      (2 / k)^d * (C.densityUpper-C.densityLower) := by
  apply (highAffineMarkedMass_block_oscillation d k hk
    _ _
    _
    (fun j e => (highUnionSlope_joint_measurable R G.slope_measurable j).comp
      (measurable_const.prodMk measurable_id)) (by fun_prop)
    (fun _ => highUnionResponseReset R) _ _
    (by linarith [(highUnionSource_vacuum_interval C R G).1,
      (highUnionSource_vacuum_interval C R G).2])
    (highUnionSource_reset_interval C R G) highUnionVacuum measurable_const
    (fun _ => highUnionSource_vacuum_interval C R G) g marks marks' j hMarks).trans
  have hM0 : 0 < M := by
    have := (highCenterResolution_guards C M G.resolution).1
    linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [one_div_pos.mpr hM0]

end
end

def finePairSourceRows (C : ModelConstants d) (k D M q Cfr T₀ N) :=
  finePairRowData d k D M q (C.densityLower+1/M)
    (C.densityUpper-1/M) Cfr T₀ N

end

theorem finite_response_density_zero [Fintype I] [Fintype J]
    (w : I → ℝ) (v : J → ℝ) (hv : ∑ j, v j = 0) (F : I → ℝ) :
    ∑ h : I × J, w h.1 * v h.2 * F h.1 = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  have he j : w i * v j * F i = w i * F i * v j := by ring
  simp [he, ← Finset.mul_sum, hv]

section Generic
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem highPacketAbsoluteLaw_density_observable_zero (σ) [IsFiniteMeasure σ]
    (a b m r D q C) (A : Z → ι → ι → ℝ)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ)
    (hpos : 0 < highPacketMarkMass σ a b m r D q C A)
    (F) (hF : Measurable F)
    (L) (hbound : ∀ e, ‖F e‖ ≤ L) :
    ∫ e, highPacketActivation σ a b m r D q C A e * F (e.1,e.2.1)
      ∂highPacketAbsoluteLaw σ a b m r D q C A = 0 := by
  have hm : Measurable fun e : Z × HighPacketMarkIndex ι m r D q => F (e.1,e.2.1) :=
    by fun_prop
  have hi := (highPacketMarkWeight_integrable σ a b m r D q C A hA hcost).mul_bdd hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun e => hbound _)
  rw [highPacketActivation, highPacketAbsoluteLaw, absoluteMarkLaw_activation_integral _ _
    (highPacketMarkWeight_measurable a b m r D q C A hA) hpos,
    integral_prod _ hi]
  simp only [integral_count]
  have he (ζ : Z) : (∑ h : HighPacketMarkIndex ι m r D q,
      highPacketMarkWeight a b m r D q C A (ζ,h) * F (ζ,h.1)) = 0 := by
    unfold highPacketMarkWeight
    have hz := by
      simpa only [mul_one, responseMatrixAction_zero_mass] using highResponseMark_action q C (A ζ) (fun _ => 0) fun _ => 1
    exact finite_response_density_zero _
      _ hz fun h => F _
  simp_all

end Generic

section
attribute [local instance] Classical.propDecidable

def higherBandSourceRow (C : ModelConstants d) (k r m D q M Cfr lam L T fine) :=
  higherBandRowData d k r m D q (C.densityLower+1/M) (C.densityUpper-1/M) Cfr lam L T fine

/-- Every actual selected positive-mass higher-band row satisfies the
source's primitive probability, reset, and mean-one balancing inputs. -/
theorem higherBandSourceRow_guards (C : ModelConstants d)
    (k r m D q) (hr : 1 ≤ r) (M Cfr lam L T fine)
    (hM : highCenterResolutionThreshold C ≤ M) (hCfr : 1 ≤ Cfr) (hT : 1 ≤ T)
    (hpos : 0 < higherBandRowMass d r m D q (C.densityLower+1/M)
      (C.densityUpper-1/M) Cfr lam L T fine) :
    HighUnionSourceGuards C M Cfr (higherBandSourceRow C k r m D q M Cfr lam L T fine) := by
  let a := C.densityLower+1/M
  let b := C.densityUpper-1/M
  let σ := higherBandCarrierMeasure d r L T fine
  let A := higherBandCarrierAmplitude d r D lam fine
  let B := fun j ζ x l =>
    higherBandCarrierFactor d r lam fine ζ l (highLocalCoordinates d k j x)
  letI := higherBandCarrierMeasure_finite d r L T hT fine
  have hA := higherBandCarrierAmplitude_measurable d r D lam fine
  have hc := higherBandCarrierAmplitude_cost_integrable d r D lam L T hT fine
  have hg := highCenterResolution_guards C M hM
  have hM0 : 0 < M := by linarith
  have ha : 0 < a := by linarith [C.densityLower_pos,one_div_pos.mpr hM0]
  have hab : a < b := by
    linarith [highCenterRadius_pos C, (highCenterRadius_le_margins C).1, (highCenterRadius_le_margins C).2]
  have hCf : 0 < Cfr := by linarith
  have hB (j) l :=
    (higherBandCarrierFactor_joint_measurable d r lam fine l).comp
      (measurable_fst.prodMk ((highLocalCoordinates_measurable d k j).comp measurable_snd))
  have hBb (j) ζ x l :=
    higherBandCarrierFactor_bound d r lam fine ζ l _ fun i =>
      (highLocalCoordinates_abs_le_one d k j x i).trans (by norm_num)
  have hBm (j) x l : Measurable fun ζ => B j ζ x l :=
    (hB j l).comp (measurable_id.prodMk measurable_const)
  have higherBandRowActivation_bound (e) : |higherBandRowActivation d r m D q a b Cfr lam L T fine e| ≤ higherBandRowMass d r m D q a b Cfr lam L T fine := absoluteActivation_bound _ _ _
  refine {
    resolution := hM
    frame := hCfr
    row_probability := fun _ => highPacketAbsoluteLaw_probability σ a b m r D q Cfr A hA hc hpos
    mass_nonneg := fun _ => hpos.le
    total_positive := ?_
    activation_measurable := ?_
    activation_bound := fun _ => higherBandRowActivation_bound
    activation_centered := fun _ => highPacketActivation_centered σ a b m r D q Cfr A hA hc hpos
    slope_measurable := ?_
    slope_integrable := ?_
    slope_centered := ?_
    intercept_measurable := fun _ => highPacketIntercept_measurable a b m r D q
    intercept_interval := ?_
    row_reset_interval := ?_
    vector_measurable := ?_
    time_measurable := ?_
    vector_ball := ?_
    time_interval := ?_ }
  · simpa [highRowTotalMass,higherBandSourceRow,higherBandRowData] using hpos
  · intro i
    exact absoluteActivation_measurable _ _ (highPacketMarkWeight_measurable a b m r D q Cfr A hA)
  · intro j i
    have highPacketSlope_joint_measurable_general : Measurable fun ex : ((HigherBandCarrier d r fine) × HighPacketMarkIndex (HighFrameIndex d D) m r D q) × Covariate d =>
      highPacketSlope a b m r D q (fun ζ l => (B j) ζ ex.2 l) ex.1 := ((measurable_of_countable fun h : HighPacketMarkIndex (HighFrameIndex d D) m r D q =>
          densityMargin a b (densityPacketAtom a b m r D h.1).1 / (r*b)).comp
          (measurable_snd.comp measurable_fst)).mul (by fun_prop)
    exact highPacketSlope_joint_measurable_general
  · intro j x i
    exact highPacketSlope_integrable σ a b ha hab m r D q hr Cfr A hA hc hpos
      (fun ζ l => B j ζ x l) (by fun_prop) (by grind)
  · intro j x i
    exact highPacketAbsoluteLaw_slope_integral_zero σ a b ha hab m r D q hr Cfr A hA hc hpos
      (fun ζ l => B j ζ x l) (by fun_prop) (by grind)
  · intro i e
    exact (densityPacketAtom_mem a b hab.le m r D e.2.1).1
  · intro j i e x v hv
    have hh := localDensityReset_mem_interval a b ha hab r hr
      _ (densityPacketAtom_mem a b hab.le m r D e.2.1).1
      _ (densityPacketAtom_mem a b hab.le m r D e.2.1).2
      (fun _ => v) (fun _ l => B j e.1 x l) () hv (by grind)
    grind [higherBandSourceRow, higherBandRowData, highPacketSlope, highPacketIntercept, localDensityReset]
  · fun_prop
  · fun_prop
  · intro i e
    exact covarianceAtom_mem_ball Cfr hCf _ _ _ _
  · intro i e
    exact responseNode_mem_unit q _

theorem high_source_interval_numeric (C : ModelConstants d) (M)
    (hM : highCenterResolutionThreshold C ≤ M) :
    0 < C.densityLower+1/M ∧ C.densityLower+1/M < C.densityUpper-1/M := by
  have hg := highCenterResolution_guards C M hM
  have hM0 : 0 < M := by linarith
  constructor
  · linarith [C.densityLower_pos,one_div_pos.mpr hM0]
  · linarith [highCenterRadius_pos C, (highCenterRadius_le_margins C).1, (highCenterRadius_le_margins C).2]

def completeSourceRows (C : ModelConstants d) (k D M q Cfr lam ℓ N μ) :=
  sourceRowData d k D M q (C.densityLower+1/M)
    (C.densityUpper-1/M) Cfr lam ℓ N μ

/-- Restricting primitive guards to one genuine positive row preserves
all of them. The one-row total is its actual variation mass. -/
theorem HighUnionSourceGuards.restrict {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] {C : ModelConstants d} {M Cfr : ℝ}
    {R : HighUnionRowData d k F I E} (G : HighUnionSourceGuards C M Cfr R)
    (i : I) (hpos : 0 < R.rowMass i) :
    HighUnionSourceGuards C M Cfr (highUnionRowRestrict R i) where
  resolution := G.resolution
  frame := G.frame
  row_probability := fun _ => G.row_probability i
  mass_nonneg := fun _ => G.mass_nonneg i
  total_positive := by simpa [highRowTotalMass,highUnionRowRestrict] using hpos
  activation_measurable := fun _ => G.activation_measurable i
  activation_bound := fun _ => G.activation_bound i
  activation_centered := fun _ => G.activation_centered i
  slope_measurable := fun j _ => G.slope_measurable j i
  slope_integrable := fun j x _ => G.slope_integrable j x i
  slope_centered := fun j x _ => G.slope_centered j x i
  intercept_measurable := fun _ => G.intercept_measurable i
  intercept_interval := fun _ => G.intercept_interval i
  row_reset_interval := fun j _ => G.row_reset_interval j i
  vector_measurable := fun _ => G.vector_measurable i
  time_measurable := fun _ => G.time_measurable i
  vector_ball := fun _ => G.vector_ball i
  time_interval := fun _ => G.time_interval i

/-- The complete actual source family satisfies every primitive source
condition from numerical guards alone. In particular the final prior is
not restricted to the pair rows or a single higher-target packet. -/
theorem completeSourceRows_guards (C : ModelConstants d) [NeZero d]
    (k D M q : ℕ) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ M)
    (Cfr lam ℓ N μ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N) :
    HighUnionSourceGuards C M Cfr (completeSourceRows C k D M q Cfr lam ℓ N μ) := by
  let a := C.densityLower+1/M
  let b := C.densityUpper-1/M
  have ha := high_source_interval_numeric C _ hM
  have hCf : 0 < Cfr := by linarith
  have hcomp i :
      HighUnionSourceGuards C M Cfr (sourceRowComponent d k D M q a b Cfr lam ℓ N μ i) := by
    cases i with
    | inl p =>
      exact ((by
        let a := C.densityLower+1/M
        let b := C.densityUpper-1/M
        have hg := highCenterResolution_guards C _ hM
        have hM0 : (0 : ℝ) < M := by linarith
        have hr := highCenterRadius_pos C
        have hmargin := highCenterRadius_le_margins C
        have ha : 0 < a := by linarith [C.densityLower_pos, one_div_pos.mpr hM0]
        have hab : a < b := by linarith
        have hCf : 0 < Cfr := by linarith
        have hpos := finePairRowMass_positive d D hD M q hq a b ha hab Cfr hCf ℓ N hℓ hℓN
        have finePairRowActivation_bound (i e) : |finePairRowActivation d D M q a b Cfr ℓ N i e| ≤ finePairRowMass d D M q a b Cfr ℓ N i := by cases i <;> exact absoluteActivation_bound _ _ _
        have finePairRowIntercept_mem (i e) : finePairRowIntercept d D M q a b i e ∈ Icc a b := by
          cases i
          · exact (densityPacketAtom_mem a b hab.le D 2 D e.2.1).1
          · exact (densityPacketAtom_mem a b hab.le D 2 D e.2.1).1
          · exact finePairPacketIntercept_mem a b hab.le M q e
        have finePairRowVector_ball (i e) : ∑ γ, |finePairRowVector d D M q Cfr i e γ| ≤ Cfr⁻¹ := by cases i <;> exact covarianceAtom_mem_ball Cfr hCf _ _ _ _
        have finePairRowTime_unit (i e) : finePairRowTime d D M q i e ∈ Icc 0 1 := by cases i <;> exact responseNode_mem_unit q _
        have finePairRowIntercept_measurable (i) : Measurable (finePairRowIntercept d D M q a b i) := by
          cases i
          · exact highPacketIntercept_measurable a b D 2 D q
          · exact highPacketIntercept_measurable a b D 2 D q
          · apply measurable_from_prod_countable_left
            intro h
            change Measurable fun _ => (finePairDensityAtom a b M h.1).1
            fun_prop
        have finePairRowVector_measurable (i γ) : Measurable fun e => finePairRowVector d D M q Cfr i e γ := by
          cases i
          · exact (measurable_of_countable fun h : HighPacketMarkIndex _ D 2 D q =>
              (highResponseMarkAtom Cfr q h.2).2 γ).comp measurable_snd
          · exact (measurable_of_countable fun h : HighPacketMarkIndex _ D 2 D q =>
              (highResponseMarkAtom Cfr q h.2).2 γ).comp measurable_snd
          · exact (measurable_of_countable fun h : FinePairPacketIndex _ M q =>
              (highResponseMarkAtom Cfr q h.2).2 γ).comp measurable_snd
        have finePairRowTime_measurable (i) : Measurable (finePairRowTime d D M q i) := by
          cases i
          · exact (measurable_of_countable fun h : HighPacketMarkIndex _ D 2 D q =>
              (highResponseMarkAtom 0 q h.2).1).comp measurable_snd
          · exact (measurable_of_countable fun h : HighPacketMarkIndex _ D 2 D q =>
              (highResponseMarkAtom 0 q h.2).1).comp measurable_snd
          · exact (measurable_of_countable fun h : FinePairPacketIndex _ M q =>
              (highResponseMarkAtom 0 q h.2).1).comp measurable_snd
        have finePairRow_reset_interval (j i e x v) (hv : v ∈ Icc a b) : finePairRowSlope d k D M q a b j i e x * v + finePairRowIntercept d D M q a b i e ∈ Icc a b := by
          cases i
          · convert localDensityReset_mem_interval a b ha hab 2 (by norm_num)
              _ (densityPacketAtom_mem a b hab.le D 2 D e.2.1).1
              _ (densityPacketAtom_mem a b hab.le D 2 D e.2.1).2
              (fun _ => v) (fun _ _ => 1) () hv (by simp) using 1 <;> unfold finePairRowSlope finePairRowIntercept highPacketSlope highPacketIntercept localDensityReset <;> ring
          · convert localDensityReset_mem_interval a b ha hab 2 (by norm_num)
              _ (densityPacketAtom_mem a b hab.le D 2 D e.2.1).1
              _ (densityPacketAtom_mem a b hab.le D 2 D e.2.1).2
              (fun _ => v) (fun _ _ => finePairTimeFieldValue e.1 (highLocalCoordinates d k j x))
              () hv fun _ => (finePairTimeFieldValue_abs e.1 _).le using 1 <;> unfold finePairRowSlope finePairRowIntercept highPacketSlope highPacketIntercept localDensityReset <;> ring
          · convert finePairDensityReset_mem_interval a b ha hab _ _
              (finePairPacketIntercept_mem a b hab.le M q e) (fineModulationNode_bound e.2.1.2)
              (fun _ => v) (fun _ => finePairTimeFieldValue e.1 (highLocalCoordinates d k j x)) () hv
              (finePairTimeFieldValue_abs e.1 _).le using 1 <;> unfold finePairRowSlope finePairRowIntercept finePairPacketSlope finePairPacketIntercept finePairDensityReset finePairDensityAtom <;> ring
        have finePairRowActivation_measurable (i) : Measurable (finePairRowActivation d D M q a b Cfr ℓ N i) := by
          cases i
          · exact absoluteActivation_measurable _ _ (highPacketMarkWeight_measurable a b D 2 D q Cfr _
              (by fun_prop))
          · exact absoluteActivation_measurable _ _ (highPacketMarkWeight_measurable a b D 2 D q Cfr _
              (finePairTimeMatrix_measurable d _))
          · exact absoluteActivation_measurable _ _ (finePairPacketWeight_measurable a b M q Cfr _
              (finePairTimeMatrix_measurable d _))
        have finePairRowActivation_centered (i) : ∫ e, finePairRowActivation d D M q a b Cfr ℓ N i e ∂finePairRowLaw d D M q a b Cfr ℓ N i = 0 := by
          cases i
          · exact highPacketActivation_centered _ a b D 2 D q Cfr _
              (by fun_prop) (integrable_const _) (hpos .unit)
          · exact highPacketActivation_centered _ a b D 2 D q Cfr _
              (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 ℓ _) (hpos .coarse)
          · exact finePairPacketActivation_centered _ a b M q Cfr _
              (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d ℓ N _) (hpos .fine)
        have finePairRowSlope_integrable (j x i) : Integrable (fun e => finePairRowSlope d k D M q a b j i e x)
          (finePairRowLaw d D M q a b Cfr ℓ N i) := by
          letI := finePairRowLaw_probability d D M q a b Cfr ℓ N hpos i
          apply (integrable_const _).mono' ((finePairRowSlope_joint_measurable d k D M q a b j i).comp
            (measurable_id.prodMk (by fun_prop))).aestronglyMeasurable
          filter_upwards [] with e
          cases i
          · exact highPacketSlope_bound a b ha hab D 2 D q (by norm_num)
              (fun _ => fun _ => 1) (by simp) e
          · exact highPacketSlope_bound a b ha hab D 2 D q (by norm_num) _
              (fun ζ _ => (finePairTimeFieldValue_abs ζ _).le) e
          · exact finePairPacketSlope_bound a b ha hab M q _
              (fun ζ => (finePairTimeFieldValue_abs ζ _).le) e
        have finePairRowSlope_centered (j x i) : ∫ e, finePairRowSlope d k D M q a b j i e x ∂finePairRowLaw d D M q a b Cfr ℓ N i = 0 := by
          have hm : Measurable fun ζ =>
              finePairTimeFieldValue ζ (highLocalCoordinates d k j x) :=
            (boundedHyperplaneFieldValue_section_measurable d _).comp measurable_snd
          cases i
          · exact highPacketAbsoluteLaw_slope_integral_zero _ a b ha hab D 2 D q (by norm_num)
              Cfr _ (by fun_prop) (integrable_const _) (hpos .unit)
              (fun _ => fun _ => 1) (by fun_prop) (by simp)
          · exact highPacketAbsoluteLaw_slope_integral_zero _ a b ha hab
              D 2 D q (by norm_num) Cfr _ (finePairTimeMatrix_measurable d _)
              (finePairTimeMatrix_cost_integrable d 0 ℓ _) (hpos .coarse)
              _ (by fun_prop)
              fun ζ _ => (finePairTimeFieldValue_abs ζ _).le
          · exact finePairPacketAbsoluteLaw_slope_integral_zero _ a b M q
              Cfr _ (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d ℓ N _) (hpos .fine)
              ha hab _ hm
              fun ζ => (finePairTimeFieldValue_abs ζ _).le
        exact {
          resolution := hM
          frame := hCfr
          row_probability := finePairRowLaw_probability d D M q a b Cfr ℓ N hpos
          mass_nonneg := finePairRowMass_nonneg d D M q a b Cfr ℓ N
          total_positive := Finset.sum_pos' (fun i _ => (hpos i).le) ⟨.unit, Finset.mem_univ _, hpos .unit⟩
          activation_measurable := finePairRowActivation_measurable
          activation_bound := finePairRowActivation_bound
          activation_centered := finePairRowActivation_centered
          slope_measurable := finePairRowSlope_joint_measurable d k D M q a b
          slope_integrable := finePairRowSlope_integrable
          slope_centered := finePairRowSlope_centered
          intercept_measurable := finePairRowIntercept_measurable
          intercept_interval := finePairRowIntercept_mem
          row_reset_interval := finePairRow_reset_interval
          vector_measurable := finePairRowVector_measurable
          time_measurable := finePairRowTime_measurable
          vector_ball := finePairRowVector_ball
          time_interval := finePairRowTime_unit } : HighUnionSourceGuards C M Cfr (finePairSourceRows C k D M q Cfr ℓ N))).restrict p
        (finePairRowMass_positive d D hD M q hq a b ha.1 ha.2 Cfr hCf ℓ N hℓ hℓN p)
    | inr i =>
      cases i with
      | inl _ => have singletonRowSource_guards : HighUnionSourceGuards C M Cfr
                   (singletonRowData d k D q (C.densityLower+1/M) (C.densityUpper-1/M) Cfr) := by
                   let a := C.densityLower+1/M
                   let b := C.densityUpper-1/M
                   have ha := high_source_interval_numeric C _ hM
                   have hCf : 0 < Cfr := by linarith
                   have hpos := singletonRowMass_positive d D q hq a b ha.1 ha.2 Cfr hCf
                   let A := fun _ : Unit => finePairUnitMatrix d D
                   have hA : ∀ i j, Measurable fun ζ => A ζ i j := fun _ _ => measurable_const
                   have hc : Integrable (separatedMatrixCost A) (Measure.dirac ()) := by
                     fun_prop
                   have highPacketActivation_bound (e : Unit × HighPacketMarkIndex (HighFrameIndex d D) D 1 D q) : |highPacketActivation (Measure.dirac ()) a b D 1 D q Cfr A e| ≤ highPacketMarkMass (Measure.dirac ()) a b D 1 D q Cfr A := absoluteActivation_bound _ _ _
                   refine {
                     resolution := hM
                     frame := hCfr
                     row_probability := fun _ => (highPacketAbsoluteLaw_probability _ a b D 1 D q Cfr _
                         (by fun_prop) (integrable_const _) (singletonRowMass_positive d D q hq a b ha.1 ha.2 Cfr hCf))
                     mass_nonneg := fun _ => hpos.le
                     total_positive := ?_
                     activation_measurable := by fun_prop
                     activation_bound := fun _ => highPacketActivation_bound
                     activation_centered := fun _ => highPacketActivation_centered _ a b D 1 D q Cfr A hA hc hpos
                     slope_measurable := ?_
                     slope_integrable := ?_
                     slope_centered := ?_
                     intercept_measurable := by fun_prop
                     intercept_interval := fun _ e => (densityPacketAtom_mem a b ha.2.le D 1 D e.2.1).1
                     row_reset_interval := ?_
                     vector_measurable := ?_
                     time_measurable := ?_
                     vector_ball := fun _ _ => covarianceAtom_mem_ball Cfr hCf _ _ _ _
                     time_interval := fun _ _ => responseNode_mem_unit q _ }
                   · simpa [highRowTotalMass,singletonRowData,a,b] using hpos
                   · fun_prop
                   · intro j x i
                     exact highPacketSlope_integrable _ a b ha.1 ha.2 D 1 D q (by norm_num) Cfr A hA hc hpos
                       (fun _ => fun _ => 1) (by fun_prop) (by simp)
                   · intro j x i
                     exact highPacketAbsoluteLaw_slope_integral_zero _ a b ha.1 ha.2 D 1 D q (by norm_num)
                       Cfr A hA hc hpos (fun _ => fun _ => 1) (by fun_prop) (by simp)
                   · intro j i e x v hv
                     have hh := localDensityReset_mem_interval a b ha.1 ha.2 1 (by norm_num)
                       _ (densityPacketAtom_mem a b ha.2.le D 1 D e.2.1).1
                       _ (densityPacketAtom_mem a b ha.2.le D 1 D e.2.1).2
                       (fun _ => v) (fun _ _ => 1) () hv (by simp)
                     grind [singletonRowData, highPacketSlope, highPacketIntercept, localDensityReset]
                   all_goals fun_prop
                 exact singletonRowSource_guards
      | inr i =>
        exact higherBandSourceRow_guards C k _
          _ D q
          (by have hh := (higherBandFamily_target_bounds d D M q a b Cfr lam ℓ N μ i).1; omega)
          _ Cfr lam ℓ _ i.val.2 hM hCfr
          i.property.1 i.property.2.2.2
  exact {
    resolution := hM
    frame := hCfr
    row_probability := fun i => (hcomp i).row_probability _
    mass_nonneg := fun i => (hcomp i).mass_nonneg _
    total_positive := (by
      apply (singletonRowMass_positive d D q hq a b ha.1 ha.2 Cfr hCf).trans_le
      exact Finset.single_le_sum (fun i _ => (by
        cases i with
        | inl p => exact finePairRowMass_nonneg d D M q a b Cfr ℓ N p
        | inr i =>
          cases i with
          | inl _ => exact signedMarkMass_nonneg _ _
          | inr i => exact (higherBandFamily_mass_positive d k D M q a b Cfr lam ℓ N μ i).le : 0 ≤ (sourceRowData d k D M q a b Cfr lam ℓ N μ).rowMass i))
        (Finset.mem_univ (Sum.inr (Sum.inl ()))))
    activation_measurable := fun i => (hcomp i).activation_measurable _
    activation_bound := fun i => (hcomp i).activation_bound _
    activation_centered := fun i => (hcomp i).activation_centered _
    slope_measurable := fun j i => (hcomp i).slope_measurable j _
    slope_integrable := fun j x i => (hcomp i).slope_integrable j x _
    slope_centered := fun j x i => (hcomp i).slope_centered j x _
    intercept_measurable := fun i => (hcomp i).intercept_measurable _
    intercept_interval := fun i => (hcomp i).intercept_interval _
    row_reset_interval := fun j i => (hcomp i).row_reset_interval j _
    vector_measurable := fun i => (hcomp i).vector_measurable _
    time_measurable := fun i => (hcomp i).time_measurable _
    vector_ball := fun i => (hcomp i).vector_ball _
    time_interval := fun i => (hcomp i).time_interval _ }

section
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)]
  (R : HighUnionRowData d k F I E)

variable [NeZero k] [LinearOrder (HighWindowLabels d k)] (C : ModelConstants d)

theorem highUnionSourceState_append (j)
    (h : HistoryMarked _ (HighUnionMark E))
    (e) :
    highUnionSourceState C R (historyMarkedAppend
      _
      (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,e)) =
    highUnionRawUpdate R (highCenterMix C) j e (highUnionSourceState C R h) :=
  highUnionMarkedState_append R _ highUnionVacuum j h e

/-- Appending a full source mark leaves every density value outside that
label's physical patch exactly unchanged. -/
theorem highUnionSourceDensity_append_of_not_mem (j)
    (h : HistoryMarked _ (HighUnionMark E))
    (e x) (hx : x ∉ highTorusPatch d k j) :
    highUnionSourceDensity C R (historyMarkedAppend
      _
      (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,e)) x =
    highUnionSourceDensity C R h x := by
  change (highUnionSourceState C R _).1 x = _
  exact highUnionSourceState_append R C j h e ▸ (by simp [highUnionRawUpdate, rawPatchUpdate, affinePatchUpdate, ite_eq_right hx] : (highUnionRawUpdate R (highCenterMix C) j e (highUnionSourceState C R h)).1 x = (highUnionSourceState C R h).1 x)

end

abbrev FinePairRowDensityMark (d D M : ℕ) : FinePairRowTag → Type
  | .unit => Unit × HighDensityMarkIndex D 2 D
  | .coarse => (ℝ × FinePairFieldMark d) × HighDensityMarkIndex D 2 D
  | .fine => (ℝ × FinePairFieldMark d) × FinePairDensityIndex M

instance (d D M : ℕ) (i : FinePairRowTag) : MeasurableSpace (FinePairRowDensityMark d D M i) := by
  cases i <;> unfold FinePairRowDensityMark <;> infer_instance

def finePairRowDensityProj (d D M q i) :
    FinePairRowMark d D M q i → FinePairRowDensityMark d D M i := by
  cases i <;> exact fun e => (e.1,e.2.1)

def finePairRowWithResponse (d D M q i)
    (r : HighResponseMarkIndex (HighFrameIndex d D) q) :
    FinePairRowDensityMark d D M i → FinePairRowMark d D M q i := by
  cases i <;> exact fun e => (e.1,(e.2,r))

theorem finePairRow_density_observable_zero (d) [NeZero d] (D M q a b C T₀ N) (hpos : ∀ i, 0 < finePairRowMass d D M q a b C T₀ N i)
    (i F) (hF : Measurable F)
    (L) (hL : ∀ e, ‖F e‖ ≤ L) :
    ∫ e, finePairRowActivation d D M q a b C T₀ N i e *
      F (finePairRowDensityProj d D M q i e) ∂finePairRowLaw d D M q a b C T₀ N i = 0 := by
  cases i
  · exact highPacketAbsoluteLaw_density_observable_zero _ a b D 2 D q C
      _ (by fun_prop) (integrable_const _)
      (hpos .unit) F hF L hL
  · exact highPacketAbsoluteLaw_density_observable_zero _
      a b D 2 D q C _ (finePairTimeMatrix_measurable d _)
      (finePairTimeMatrix_cost_integrable d 0 T₀ _) (hpos .coarse) F hF L hL
  · have finePairPacketAbsoluteLaw_density_observable_zero (σ) [IsFiniteMeasure σ] (A : (ℝ × FinePairFieldMark d) → (HighFrameIndex d D) → (HighFrameIndex d D) → ℝ) (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ) (hpos : 0 < finePairPacketMarkMass σ a b M q C A) : ∫ e, finePairPacketActivation σ a b M q C A e * F (e.1,e.2.1)
      ∂finePairPacketAbsoluteLaw σ a b M q C A = 0 := by
      have hm : Measurable fun e : (ℝ × FinePairFieldMark d) × FinePairPacketIndex (HighFrameIndex d D) M q => F (e.1,e.2.1) :=
        by fun_prop
      have hi := (finePairPacketWeight_integrable σ a b M q C A hA hcost).mul_bdd hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun e => hL _)
      rw [finePairPacketActivation, finePairPacketAbsoluteLaw, absoluteMarkLaw_activation_integral _ _
        (finePairPacketWeight_measurable a b M q C A hA) hpos,
        integral_prod _ hi]
      simp only [integral_count]
      have he (ζ : (ℝ × FinePairFieldMark d)) : (∑ h : FinePairPacketIndex (HighFrameIndex d D) M q,
          finePairPacketWeight a b M q C A (ζ,h) * F (ζ,h.1)) = 0 := by
        unfold finePairPacketWeight
        have hz := by
          simpa only [mul_one, responseMatrixAction_zero_mass] using highResponseMark_action q C (A ζ) (fun _ => 0) fun _ => 1
        exact finite_response_density_zero _
          _ hz fun h => F _
      simp_all
    exact finePairPacketAbsoluteLaw_density_observable_zero _
           _ (finePairTimeMatrix_measurable d _)
      (finePairTimeMatrix_cost_integrable d T₀ N _) (hpos .fine)

/-- True complete-union action equals the sum of its actual uncentered
row actions, for any bounded measurable observable. -/
theorem highUnionSource_bounded_action [Fintype I]
    [∀ i, MeasurableSpace (E i)] (C)
    (R : HighUnionRowData d k F I E) (G : HighUnionSourceGuards C M Cfr R)
    (hpos : ∀ i, 0 < R.rowMass i)
    (Fobs) (hF : Measurable Fobs)
    (L) (hL : ∀ e, ‖Fobs e‖ ≤ L) :
    ∫ e, highUnionActivation R (highCenterMix C) e * Fobs e
      ∂highUnionLaw R (highCenterMix C) =
      ∑ i, ∫ e, R.rowActivation i e * Fobs (Sum.inl ⟨i,e⟩) ∂(R.rowLaw i) := by
  letI := G.row_probability
  have hi i : Integrable _ (R.rowLaw i) :=
    (integrable_const _).mono' (G.activation_measurable i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun e => G.activation_bound i e)
  have hUi := highRowUnionActivation_integrable R.rowLaw R.rowMass R.rowActivation
    G.activation_measurable hi
  rw [highUnionActivation, highUnionLaw, highCenteredRowUnionActivation,
    highCenteredRowUnionLaw, balancedActivation_integral _ _ (highCenterMix_mem C).1
      (highCenterMix_mem C).2.le _
      (highRowUnionActivation_measurable _ _ G.activation_measurable) Fobs hF (hUi.mul_bdd (hF.comp measurable_inl).aestronglyMeasurable
    (Filter.Eventually.of_forall fun e => hL _))]
  exact highRowUnionActivation_action R.rowLaw R.rowMass hpos G.total_positive
    R.rowActivation G.activation_measurable _
    (hF.comp measurable_inl) fun i => (hi i).mul_bdd
      (hF.comp (measurable_inl.comp (rowSigmaMk_measurable i))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun e => hL _)

section
variable {d k D M q : ℕ} [NeZero k] [NeZero d] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (Cfr T₀ N : ℝ)

end

end
end NearlyMinimax
