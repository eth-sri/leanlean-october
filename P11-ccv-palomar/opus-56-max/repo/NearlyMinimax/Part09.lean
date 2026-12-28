module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part04
public import NearlyMinimax.Part05
public import NearlyMinimax.Part06
public import NearlyMinimax.Part07
public import NearlyMinimax.Part08

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
attribute [local instance] Classical.propDecidable
section
/-- Ordered four distinct observation indices, giving two disjoint pairs. -/
abbrev CellMomentQuadruple (j) := {q : Fin 4 → Fin j // Function.Injective q}

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

def partitionFiberEvenIndicator (ρ : H → X → Fin 2) (n j)
    (U : Fin j → X) (h : Fin n → H) : ℝ :=
  if ∀ p,
    Even (Finset.univ.filter fun l => partitionFieldPattern ρ h (U l) = p).card
    then 1 else 0

def poissonCellEvenIndicator (ρ j) (U : Fin j → X)
    (z : partitionFieldMark H) := partitionFiberEvenIndicator ρ z.1 j U z.2.1

theorem poissonCellEvenIndicator_measurable (ρ : H → X → Fin 2)
    (hρ : Measurable (Function.uncurry ρ)) (j U) :
    Measurable (poissonCellEvenIndicator ρ j U) :=
  measurable_sigma_of_fibers _ fun n =>
    ((by
      let F : (Fin j → Fin n → Fin 2) → ℝ := fun p =>
        if ∀ c : Fin n → Fin 2, Even (Finset.univ.filter fun l => p l = c).card
          then 1 else 0
      have hF : Measurable F := measurable_of_finite _
      exact hF.comp (by
        apply Measurable.of_eval
        intro l
        exact (partitionFieldPattern_measurable ρ hρ n).comp
          (measurable_id.prodMk measurable_const)) : Measurable (partitionFiberEvenIndicator ρ n j U))).comp measurable_fst

/-- The source two-pair exponential higher-moment envelope for the actual
constructed Poisson cell field, for all orders at least four. -/
theorem poissonCellField_product_moment_abs_le_two_pairs
    (μ) [IsProbabilityMeasure μ] (r)
    (ρ : H → X → Fin 2) (hρ : Measurable (Function.uncurry ρ))
    (j) (hj : 4 ≤ j) (U : Fin j → X) :
    |∫ z, ∏ l, poissonCellFieldValue ρ z (U l) ∂poissonCellFieldLaw μ r| ≤
      ∑ q : CellMomentQuadruple j, Real.exp (-r / 2 *
        (1 - partitionSameProbability μ ρ (U (q.val 0)) (U (q.val 1)) +
          (1 - partitionSameProbability μ ρ (U (q.val 2)) (U (q.val 3))))) := by
  rw [abs_of_nonneg ((by
    rw [poissonCellField_integral_series μ r _
      (Finset.measurable_prod _ fun l _ => poissonCellFieldValue_measurable_fixed ρ hρ _)
      fun z => by simp [Finset.abs_prod, poissonCellFieldValue_abs]]
    apply tsum_nonneg
    intro n
    simp [poissonCellFieldValue, partitionFieldFiber_product_moment μ ρ hρ]
    positivity))]
  apply ((by
    rw [(by
      rw [poissonCellField_integral_series μ r _
        (Finset.measurable_prod _ fun l _ => poissonCellFieldValue_measurable_fixed ρ hρ _)
        fun z => by simp [Finset.abs_prod, poissonCellFieldValue_abs],
        poissonCellField_integral_series μ r _ (poissonCellEvenIndicator_measurable ρ hρ j U)
          (by grind [poissonCellEvenIndicator, partitionFiberEvenIndicator])]
      congr with n
      congr 1
      change ∫ z, ∏ l, partitionFieldFiberValue ρ z _ ∂partitionFieldFiberLaw μ n = _
      rw [partitionFieldFiber_product_moment μ ρ hρ n j U]
      change ∫ h, partitionFiberEvenIndicator ρ n j U h ∂Measure.pi _ =
        ∫ z, partitionFiberEvenIndicator ρ n j U z.1
          ∂(Measure.pi _).prod _
      rw [integral_fun_fst]
      simp : ∫ z, ∏ l, poissonCellFieldValue ρ z (U l) ∂poissonCellFieldLaw μ r =
      ∫ z, poissonCellEvenIndicator ρ j U z ∂poissonCellFieldLaw μ r)]
    have hq (q : CellMomentQuadruple j) : Integrable (poissonCellBothIndicator ρ
        (U (q.val 0)) (U (q.val 1)) (U (q.val 2)) (U (q.val 3))) (poissonCellFieldLaw μ r) :=
      Integrable.of_bound (poissonCellBothIndicator_measurable ρ hρ _ _ _ _).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => by
          unfold poissonCellBothIndicator partitionFiberBothIndicator
          split_ifs <;> norm_num)
    calc
      _ ≤ ∫ z, ∑ q : CellMomentQuadruple j, poissonCellBothIndicator ρ
          _ _ _ _ z ∂poissonCellFieldLaw μ r :=
        integral_mono (Integrable.of_bound (poissonCellEvenIndicator_measurable ρ hρ j U).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => by
          unfold poissonCellEvenIndicator partitionFiberEvenIndicator
          split_ifs <;> norm_num)) (by fun_prop)
          fun z => (by
            unfold partitionFiberEvenIndicator
            split_ifs with heven
            · obtain ⟨a, _, b, _, c, _, e, _, hba, hca, hcb, hea, heb, hec, hab, hce⟩ :=
                even_cells_two_disjoint_pairs _
                  _ (by simp_all) heven
              let q : CellMomentQuadruple j := ⟨![a,b,c,e], by
                intro i l hil
                fin_cases i <;> fin_cases l <;> simp_all⟩
              have hq : partitionFiberBothIndicator ρ z.1
                  (U (q.val 0)) (U (q.val 1)) (U (q.val 2)) (U (q.val 3)) z.2.1 = 1 := by
                simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.cons_val_three, partitionFiberBothIndicator]
                simp_all
              rw [← hq]
              exact Finset.single_le_sum (f := fun q =>
                partitionFiberBothIndicator ρ z.1 (U (q.val 0)) (U (q.val 1))
                  (U (q.val 2)) (U (q.val 3)) z.2.1) (by grind [partitionFiberBothIndicator]) (Finset.mem_univ q)
            simp [partitionFiberBothIndicator] : partitionFiberEvenIndicator ρ z.1 j U z.2.1 ≤
            ∑ q : CellMomentQuadruple j, partitionFiberBothIndicator ρ z.1
              (U (q.val 0)) (U (q.val 1)) (U (q.val 2)) (U (q.val 3)) z.2.1)
      _ = _ := by
        rw [integral_finsetSum Finset.univ (by fun_prop)]
        congr! with q
        exact poissonCellBothIndicator_integral μ r ρ hρ _ _ _ _ : ∫ z, ∏ l, poissonCellFieldValue ρ z (U l) ∂poissonCellFieldLaw μ r ≤
    ∑ q : CellMomentQuadruple j, Real.exp (-r *
      (1 - partitionBothProbability μ ρ (U (q.val 0)) (U (q.val 1))
        (U (q.val 2)) (U (q.val 3)))))).trans
  apply Finset.sum_le_sum
  intro q _
  apply Real.exp_le_exp.mpr
  have partition_union_separation_ge_half (a b c e) : (1 - partitionSameProbability μ ρ a b +
    (1 - partitionSameProbability μ ρ c e)) / 2 ≤
      1 - partitionBothProbability μ ρ a b c e := by
    have hp : Integrable (fun h => pairSameIndicator ρ a b h * pairSameIndicator ρ c e h) μ :=
      Integrable.of_bound
        ((pairSameIndicator_measurable ρ hρ a b).mul
          (pairSameIndicator_measurable ρ hρ c e)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun h => by
          unfold pairSameIndicator
          split_ifs <;> norm_num)
    have pairSameIndicator_integrable (x y : X) : Integrable (pairSameIndicator ρ x y) μ := Integrable.of_bound (pairSameIndicator_measurable ρ hρ x y).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun h => by
          unfold pairSameIndicator
          split_ifs <;> norm_num)
    have h := integral_mono hp (((pairSameIndicator_integrable a b).add
      (pairSameIndicator_integrable c e)).div_const 2) fun h => show
        pairSameIndicator ρ a b h * pairSameIndicator ρ c e h ≤
          (pairSameIndicator ρ a b h + pairSameIndicator ρ c e h) / 2 by
        unfold pairSameIndicator
        split_ifs <;> norm_num
    rw [integral_div] at h
    change ∫ h, pairSameIndicator ρ a b h * pairSameIndicator ρ c e h ∂μ ≤
      (∫ h, pairSameIndicator ρ a b h + pairSameIndicator ρ c e h ∂μ) / 2 at h
    rw [integral_add (pairSameIndicator_integrable a b)
      (pairSameIndicator_integrable c e)] at h
    change partitionBothProbability μ ρ a b c e ≤
      (partitionSameProbability μ ρ a b + partitionSameProbability μ ρ c e) / 2 at h
    linarith
  have h := partition_union_separation_ge_half
    (U (q.val 0)) (U (q.val 1)) (U (q.val 2)) (U (q.val 3))
  nlinarith
end

end

theorem hyperplaneNormalizingConstant_actual (d) :
    hyperplaneNormalizingConstant d = 2 * d * gaussianAbsoluteMean :=
  hyperplaneNormalizingConstant_eq d

theorem hyperplaneNormalizingConstant_pos (d) [NeZero d] :
    0 < hyperplaneNormalizingConstant d := by
  rw [hyperplaneNormalizingConstant_actual]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos d))) gaussianAbsoluteMean_pos

def gaussianHyperplaneLaw (d) :=
  (ENNReal.ofReal (hyperplaneNormalizingConstant d))⁻¹ • gaussianHyperplaneIntensity d

instance gaussianHyperplaneLaw_probability (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (gaussianHyperplaneLaw d) := by
  constructor
  rw [gaussianHyperplaneLaw, Measure.smul_apply, gaussianHyperplaneIntensity_univ_ofReal]
  exact ENNReal.inv_mul_cancel (by simp [hyperplaneNormalizingConstant_pos d])
    ENNReal.ofReal_ne_top

theorem gaussianHyperplaneLaw_separation_real (d) [NeZero d] (u v)
    (hu : u ∈ hyperplaneCube d) (hv : v ∈ hyperplaneCube d) :
    (gaussianHyperplaneLaw d).real (hyperplaneSeparationSet u v) =
      euclideanNorm (fun r => u r - v r) / (2 * d) := by
  rw [gaussianHyperplaneLaw, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hyperplaneNormalizingConstant_pos d).le, measureReal_def, gaussianHyperplaneIntensity_separation_ofReal u v hu hv]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have gaussianPhase_sub (Z : Covariate d) : gaussianPhase u Z - gaussianPhase v Z = gaussianPhase (fun r => u r - v r) Z := by simp [gaussianPhase, sub_mul]
  simp_rw [gaussianPhase_sub]
  rw [gaussianPhase_abs_integral, hyperplaneNormalizingConstant_actual]
  have hg := gaussianAbsoluteMean_pos.ne'
  field_simp

theorem gaussianHyperplaneLaw_same_complement (d) [NeZero d] (u v) :
    1 - partitionSameProbability (gaussianHyperplaneLaw d) hyperplaneHalfspace u v =
      (gaussianHyperplaneLaw d).real (hyperplaneSeparationSet u v) := by
  let s := {h | hyperplaneHalfspace h u = hyperplaneHalfspace h v}
  have hs : MeasurableSet s := (hyperplaneSeparationSet_measurable u v).of_compl
  have he : partitionSameProbability (gaussianHyperplaneLaw d) hyperplaneHalfspace u v =
      (gaussianHyperplaneLaw d).real s := by
    simpa [partitionSameProbability, s, Set.indicator] using
      integral_indicator_one hs
  rw [he]
  change 1 - (gaussianHyperplaneLaw d).real s = (gaussianHyperplaneLaw d).real sᶜ
  rw [measureReal_compl hs]
  simp

def boundedHyperplaneFieldLaw (d) (T : ℝ) : Measure (partitionFieldMark (Covariate d × ℝ)) :=
  poissonCellFieldLaw (gaussianHyperplaneLaw d) (Real.toNNReal (2 * d * T))

def boundedHyperplaneFieldValue (z)
    (u : Covariate d) := poissonCellFieldValue hyperplaneHalfspace z u

instance boundedHyperplaneFieldLaw_probability (d : ℕ) [NeZero d] (T : ℝ) :
    IsProbabilityMeasure (boundedHyperplaneFieldLaw d T) := by
  unfold boundedHyperplaneFieldLaw
  infer_instance

theorem boundedHyperplaneFieldValue_measurable (d) :
    Measurable fun z : partitionFieldMark _ × Covariate d =>
      boundedHyperplaneFieldValue z.1 z.2 :=
  by
  letI := (upgradeStandardBorel (Covariate d × ℝ)).toTopologicalSpace
  letI := (upgradeStandardBorel (Covariate d)).toTopologicalSpace
  letI : BorelSpace (partitionFieldMark (Covariate d × ℝ)) := sigma_borelSpace_actual
  letI : BorelSpace (Σ n : ℕ, partitionFieldFiber (Covariate d × ℝ) n × (Covariate d)) := sigma_borelSpace_actual
  have hf : Measurable fun z : Σ n : ℕ, partitionFieldFiber (Covariate d × ℝ) n × (Covariate d) =>
      partitionFieldFiberValue hyperplaneHalfspace z.2.1 z.2.2 :=
    measurable_sigma_of_fibers _ (partitionFieldFiberValue_measurable hyperplaneHalfspace hyperplaneHalfspace_measurable)
  exact hf.comp Homeomorph.sigmaProdDistrib.measurable

theorem boundedHyperplaneFieldValue_abs
    (z) (u : Covariate d) :
    |boundedHyperplaneFieldValue z u| = 1 := poissonCellFieldValue_abs _ _ _

theorem boundedHyperplaneField_covariance (d) [NeZero d] (T) (hT : 0 ≤ T)
    (u v) (hu : u ∈ hyperplaneCube d) (hv : v ∈ hyperplaneCube d) :
    ∫ z, boundedHyperplaneFieldValue z u * boundedHyperplaneFieldValue z v
      ∂boundedHyperplaneFieldLaw d T =
      Real.exp (-T * euclideanNorm fun r => u r - v r) := by
  unfold boundedHyperplaneFieldLaw boundedHyperplaneFieldValue
  rw [poissonCellField_covariance _ _ _ hyperplaneHalfspace_measurable,
    gaussianHyperplaneLaw_same_complement, gaussianHyperplaneLaw_separation_real d u v hu hv, Real.coe_toNNReal _ (by positivity)]
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp

theorem boundedHyperplaneField_higher_moment_envelope (d) [NeZero d]
    (T) (hT : 0 ≤ T) (j) (hj : 4 ≤ j) (U : Fin j → Covariate d)
    (hU : ∀ l, U l ∈ hyperplaneCube d) :
    |∫ z, ∏ l, boundedHyperplaneFieldValue z (U l) ∂boundedHyperplaneFieldLaw d T| ≤
      ∑ q : CellMomentQuadruple j, Real.exp (-T / 2 *
        (euclideanNorm (fun r => U (q.val 0) r - U (q.val 1) r) +
          euclideanNorm fun r => U (q.val 2) r - U (q.val 3) r)) := by
  apply (poissonCellField_product_moment_abs_le_two_pairs (gaussianHyperplaneLaw d)
    (Real.toNNReal (2 * d * T)) hyperplaneHalfspace hyperplaneHalfspace_measurable j hj U).trans_eq
  congr with q
  rw [gaussianHyperplaneLaw_same_complement, gaussianHyperplaneLaw_same_complement,
    gaussianHyperplaneLaw_separation_real d _ _ (hU _) (hU _),
    gaussianHyperplaneLaw_separation_real d _ _ (hU _) (hU _),
    Real.coe_toNNReal _ (by positivity)]
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp

abbrev FinePairFieldMark (d) := partitionFieldMark (Covariate d × ℝ)

theorem boundedHyperplaneFieldValue_section_measurable (d u) :
    Measurable fun z : FinePairFieldMark d => boundedHyperplaneFieldValue z u :=
  (boundedHyperplaneFieldValue_measurable d).comp (measurable_id.prodMk measurable_const)

def finePairFieldKernel (d) : Kernel ℝ (FinePairFieldMark d) where
  toFun := boundedHyperplaneFieldLaw d
  measurable' := (((by
      apply Measure.measurable_of_measurable_coe
      intro s hs
      simp [poissonCellFieldLaw, Measure.sum_apply _ hs]
      fun_prop : Measurable (poissonCellFieldLaw (gaussianHyperplaneLaw d)))).comp
      (by fun_prop))

instance finePairFieldKernel_markov (d : ℕ) [NeZero d] : IsMarkovKernel (finePairFieldKernel d) :=
  ⟨fun T => boundedHyperplaneFieldLaw_probability d T⟩

def finePairTimeFieldMeasure (d) (lo hi : ℝ) : Measure (ℝ × FinePairFieldMark d) :=
  (volume.restrict (Icc lo hi)).compProd (finePairFieldKernel d)

instance finePairTimeFieldMeasure_finite (d : ℕ) [NeZero d] (lo hi : ℝ) :
    IsFiniteMeasure (finePairTimeFieldMeasure d lo hi) := by
  unfold finePairTimeFieldMeasure
  infer_instance

theorem finePairTimeFieldMeasure_integral (d) [NeZero d] (lo hi)
    (f : ℝ × FinePairFieldMark d → ℝ) (hf : Integrable f (finePairTimeFieldMeasure d lo hi)) :
    ∫ e, f e ∂finePairTimeFieldMeasure d lo hi =
      ∫ T in Icc lo hi, ∫ z, f (T,z) ∂boundedHyperplaneFieldLaw d T :=
  Measure.integral_compProd hf

def finePairTimeFieldValue (e : ℝ × FinePairFieldMark d) (u) :=
  boundedHyperplaneFieldValue e.2 u

theorem finePairTimeFieldValue_abs (e) (u : Covariate d) :
    |finePairTimeFieldValue e u| = 1 := boundedHyperplaneFieldValue_abs _ _

theorem finePairTimeFieldMeasure_ae_time (d) [NeZero d] (lo hi) :
    ∀ᵐ e ∂finePairTimeFieldMeasure d lo hi, e.1 ∈ Icc lo hi :=
  Measure.ae_compProd_of_ae_fst _ measurableSet_Icc
    (ae_restrict_mem measurableSet_Icc)

theorem finePairTimeFieldMeasure_fst_integrable (d) [NeZero d] (lo hi) :
    Integrable (fun e => e.1) (finePairTimeFieldMeasure d lo hi) := by
  apply (integrable_const (max |lo| |hi|)).mono' measurable_fst.aestronglyMeasurable
  filter_upwards [finePairTimeFieldMeasure_ae_time d lo hi] with e he
  rw [Real.norm_eq_abs]
  grind

section Matrix
variable {ι : Type*} [Fintype ι]

def finePairTimeMatrix (d) (A : ι → ι → ℝ) (e : ℝ × FinePairFieldMark d) : ι → ι → ℝ :=
  fun i j => e.1 * A i j

theorem finePairTimeMatrix_measurable (d A) (i j : ι) :
    Measurable fun e => finePairTimeMatrix d A e i j := measurable_fst.mul_const _

theorem finePairTimeMatrix_cost (d) (A : ι → ι → ℝ) (e) :
    separatedMatrixCost (finePairTimeMatrix d A) e =
      |e.1| * ∑ i, ∑ j, |A i j| := by
  simp [separatedMatrixCost, finePairTimeMatrix, Finset.mul_sum]

theorem finePairTimeMatrix_cost_integrable (d) [NeZero d] (lo hi) (A : ι → ι → ℝ) :
    Integrable (separatedMatrixCost (finePairTimeMatrix d A)) (finePairTimeFieldMeasure d lo hi) := by
  change Integrable (fun e => separatedMatrixCost _ e) _
  simpa [finePairTimeMatrix_cost] using (finePairTimeFieldMeasure_fst_integrable d lo hi).abs.mul_const _

end Matrix

theorem finePairTimeFieldValue_weighted_covariance (d) [NeZero d] (lo hi)
    (hlo : 0 ≤ lo) (u v) (hu : u ∈ hyperplaneCube d) (hv : v ∈ hyperplaneCube d) :
    ∫ e, e.1 * (finePairTimeFieldValue e u * finePairTimeFieldValue e v)
      ∂finePairTimeFieldMeasure d lo hi =
      ∫ T in Icc lo hi, T * Real.exp (-T * euclideanNorm fun r => u r - v r) := by
  rw [finePairTimeFieldMeasure_integral d lo hi _
    ((by
      have hm u : Measurable fun e =>
          finePairTimeFieldValue e u :=
        (boundedHyperplaneFieldValue_section_measurable d u).comp measurable_snd
      exact (finePairTimeFieldMeasure_fst_integrable d lo hi).mul_bdd (c := 1)
        (by fun_prop)
        (Filter.Eventually.of_forall fun e => by
          simp [finePairTimeFieldValue_abs])))]
  simp only [finePairTimeFieldValue, integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
  rw [boundedHyperplaneField_covariance d T (hlo.trans hT.1) u v hu hv]

section
open Polynomial
section Packet
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E]

/-- Density marks are kept separate from the response covariance marks. -/
def highDensityResponseAction (q C) (weights : E → ℝ)
    (A : E → ι → ι → ℝ) (c) (b : E → ℝ)
    (Φ) :=
  ∑ e, weights e * b e * responseMatrixAction q C (A e) c Φ

omit [DecidableEq ι] in
theorem high_response_product_normalized {n : ℕ} (a V η : ℝ) (ha : a ≠ 0)
    (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ) :
    ∑ y : Fin n → Fin 3, highResponseProduct a V η g w φ c y = 1 := by
  unfold highResponseProduct
  rw [← Fintype.prod_sum]
  simp [ternary_normalized a _ V ha]

omit [DecidableEq ι] in
theorem high_response_variance_term_sum_zero {n : ℕ} (a V η : ℝ)
    (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ) (i : Fin n) :
    ∑ y : Fin n → Fin 3, highResponseVarianceTerm a V η g w φ c y i = 0 := by
  simpa [highResponseVarianceTerm, patchVarianceTerm] using
    patch_variance_term_sum_zero n a V 0 _ (fun _ => 0) 0 i

/-- The explicit finite covariance-mark variation entering the response
packet; it is determined by the actual matrices and density weights. -/
def highResponsePacketCost (C) (weights : E → ℝ) (A : E → ι → ι → ℝ) :=
  ∑ e, |weights e| * (2 * C ^ 2 * ∑ k, ∑ l, |A e k l|)

def highLocalDerivativeConstant (q a ρ) :=
  (∑ j : Fin _, |responseWeight q j|) *
    (4 * (((2 * ρ + a) / a ^ 2) ^ 2 + 2 / a ^ 2))

theorem finite_density_product_abs_bound (p : Fin n → ℝ) (pPlus)
    (_hpPlus : 0 ≤ pPlus) (hp : ∀ i, |p i| ≤ pPlus) :
    |∏ i, p i| ≤ pPlus ^ n := by
  rw [Finset.abs_prod]
  simpa using
    Finset.prod_le_prod₀ (by simp)
      fun i (_ : i ∈ Finset.univ) => hp i

omit [DecidableEq ι] in
theorem high_response_variance_term_abs_bound {n : ℕ} (a V η : ℝ) (ha : 0 < a)
    (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ)
    (hp : ∀ i u, 0 ≤ ternaryMass a (coefficientRegression η g w φ c i) V u)
    (y : Fin n → Fin 3) (i : Fin n) :
    |highResponseVarianceTerm a V η g w φ c y i| ≤ 1 / a ^ 2 := by
  unfold highResponseVarianceTerm
  rw [abs_mul]
  exact (mul_le_mul (ternary_variance_derivative_abs_bound a ha _) (by
    rw [Finset.abs_prod]
    apply (Finset.prod_le_prod₀ (by simp)
      fun l _ => show |ternaryMass a _ V _| ≤ 1 from by
        rw [abs_of_nonneg (by grind)]
        exact ternary_mass_le_one a _ V ha.ne' (hp l) _).trans_eq
    simp)
    (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

end Packet
end

section
attribute [local instance] Classical.propDecidable
section FinitePacket
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E]

theorem high_response_variance_ratio (a V η g w φ) (c : ι → ℝ)
    (y) (i : Fin n)
    (hp : ∀ k, 0 < ternaryMass a (coefficientRegression η g w φ c k) V (y k)) :
    highResponseVarianceTerm a V η g w φ c y i / highResponseProduct a V η g w φ c y =
      ternaryVarianceDerivative a (y i) /
        ternaryMass a (coefficientRegression η g w φ c i) V (y i) := by
  unfold highResponseVarianceTerm highResponseProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : ∏ k ∈ Finset.univ.erase i,
      ternaryMass a (coefficientRegression η g w φ c k) V (y k) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (by grind))
  grind

end FinitePacket

/-- Product-law orthogonality from local response dependence and actual
conditional centering. This helper is used below only with properties proved
from the explicit signed density-response packet. -/
theorem local_response_scores_orthogonal
    (μ) [∀ i, IsProbabilityMeasure (μ i)]
    (r s : (Fin n → Fin 3) → ℝ) (S T : Finset _) (hST : Disjoint S T)
    (hr : ∀ y y', (∀ i ∈ S, y i = y' i) → r y = r y')
    (hs : ∀ y y', (∀ i ∈ T, y i = y' i) → s y = s y')
    (hc : ∫ y, r y ∂Measure.pi μ = 0) :
    ∫ y, r y * s y ∂Measure.pi μ = 0 := by
  let R y := r (extendPatchResponses n S y)
  let Q y := s (extendPatchResponses n T y)
  have hR y : r y = R fun i => y i := by
    grind [extendPatchResponses]
  have hQ y : s y = Q fun i => y i := by
    grind [extendPatchResponses]
  simp_rw [hR, hQ]
  exact finite_product_local_scores_orthogonal n μ S T hST R Q (by
    grind)

section IntegratedPacket
variable {ι E Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [MeasurableSpace Z]

end IntegratedPacket

section Family
variable {J ι E Z : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]
  [Fintype E] [MeasurableSpace Z]

end Family

/-- The actual observation indices in a torus patch. -/
def highPatchSampleIndices (d k n j)
    (x : Fin n → Covariate d) :=
  Finset.univ.filter fun i => x i ∈ highTorusPatch d k j

theorem highPeriodicTensor_sample_zero_outside_patch (d k n j x i)
    (hi : i ∉ highPatchSampleIndices d k n j x) :
    highPeriodicTensor d k j (x i) = 0 := by
  by_contra h
  have hx := highPeriodicTensor_supported_patch d k j h
  exact hi (Finset.mem_filter.mpr (by grind))

section
variable {ι E Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [MeasurableSpace Z]

end

section
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Z]

end

section
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Z]

def highSeparatedDerivativeBudget (a ρ : ℝ) :=
  4 * (((2 * ρ + a) / a ^ 2) ^ 2 + 2 / a ^ 2)

theorem high_response_variance_correction_abs_bound (hn : 1 ≤ n)
    (a V η pPlus) (ha : 0 < a) (hpPlus : 0 ≤ pPlus)
    (p g w : Fin n → ℝ) (φ) (c : ι → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (hIncoming : ∀ i, |p i| ≤ pPlus)
    (hp : ∀ i u, 0 ≤ ternaryMass a (coefficientRegression η g w φ c i) V u)
    (y) :
    |η ^ 2 * (∏ i, p i) * ∑ i, w i ^ 2 * highResponseVarianceTerm a V η g w φ c y i| ≤
      pPlus ^ n * (1 / a ^ 2) * n ^ 2 * η ^ 2 := by
  have hvar : |∑ i, w i ^ 2 * highResponseVarianceTerm a V η g w φ c y i| ≤
      n / a ^ 2 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : Fin n, 1 / a ^ 2 := by
        gcongr with i
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul (by
          simp_all)
          (high_response_variance_term_abs_bound a V η ha g w φ c hp y i)
          (abs_nonneg _) (by simp)).trans_eq (one_mul _)
      _ = _ := by simp [div_eq_mul_inv]
  have hn1 : (1 : ℝ) ≤ n := by simp_all
  have hnsq : n ≤ (n : ℝ) ^ 2 := by nlinarith
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg η)]
  calc
    _ ≤ _ :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (finite_density_product_abs_bound p pPlus hpPlus hIncoming) (sq_nonneg η))
        hvar (abs_nonneg _) (by positivity)
    _ ≤ η ^ 2 * pPlus ^ n * (n ^ 2 / a ^ 2) :=
      by gcongr
    _ = _ := by ring

def highSeparatedScoreExponentialConstant (a ρ pPlus pMinus cMass) :=
  4 * max 1 (pPlus / (pMinus * cMass)) *
    max 1 (highSeparatedDerivativeBudget a ρ + 1 / a ^ 2)

theorem highSeparated_score_budget_absorb (n : ℕ) (hn : 1 ≤ n)
    (a ρ pPlus pMinus cMass η B) (hpPlus : 0 ≤ pPlus)
    (hpMinus : 0 < pMinus) (hcMass : 0 < cMass) (hB : 0 ≤ B) :
    (pPlus / (pMinus * cMass)) ^ n *
      (highSeparatedDerivativeBudget a ρ * B + 1 / a ^ 2) * n ^ 2 * η ^ 2 ≤
      highSeparatedScoreExponentialConstant a ρ pPlus pMinus cMass ^ n *
        η ^ 2 * (B + 1) := by
  let R := max 1 (pPlus / (pMinus * cMass))
  let K := max 1 (highSeparatedDerivativeBudget a ρ + 1 / a ^ 2)
  have hder : 0 ≤ highSeparatedDerivativeBudget a ρ := by
    unfold highSeparatedDerivativeBudget
    positivity
  have hK : highSeparatedDerivativeBudget a ρ * B + 1 / a ^ 2 ≤ K * (B + 1) := by
    have hk : highSeparatedDerivativeBudget a ρ + 1 / a ^ 2 ≤ K := le_max_right _ _
    have hz : 0 ≤ 1 / a ^ 2 := by positivity
    nlinarith
  have hnReal : 2 * (n : ℝ) ^ 2 + 1 ≤ 2 ^ (2 * n) := by exact_mod_cast Nat.two_mul_sq_add_one_le_two_pow_two_mul n
  have hnsq : n ^ 2 ≤ (4 : ℝ) ^ n := by
    have he : 2 ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    nlinarith
  have hRpow : (pPlus / (pMinus * cMass)) ^ n ≤ R ^ n :=
    pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
  have hKpow : K ≤ K ^ n := le_self_pow₀ (le_max_left _ _) (by omega)
  calc
    _ ≤ R ^ n * (K * (B + 1)) * 4 ^ n * η ^ 2 := by
      gcongr
    _ ≤ R ^ n * (K ^ n * (B + 1)) * 4 ^ n * η ^ 2 := by
      gcongr
    _ = _ := by
      unfold highSeparatedScoreExponentialConstant R K
      ring
end

end

section
open MvPolynomial
abbrev SpatialScaleIndex (i : Fin n) := {j // j ≠ i}
abbrev SpatialScaleVector (i : Fin n) := SpatialScaleIndex i → ℝ

def spatialScaleExtend (i) (t : SpatialScaleVector i) (j : Fin n) :=
  if h : j ≠ i then t ⟨j, h⟩ else 0

def spatialScaleLogSum (i : Fin n) (t : SpatialScaleVector i) :=
  ∑ j, Real.log (1 + max 0 (t j))

/-- Equal to S≤2logT in the nonnegative scale orthant. The max only
makes the defining function globally continuous. -/
def spatialScaleDomain (i : Fin n) (T) :=
  Ici 0 ∩ {t | spatialScaleLogSum i t ≤ 2 * Real.log T}

theorem spatial_scale_domain_isClosed (i : Fin n) (T) :
    IsClosed (spatialScaleDomain i T) :=
  isClosed_Ici.inter (isClosed_le ((by
    apply continuous_finsetSum
    intro j _
    exact (continuous_const.add (continuous_const.max (continuous_apply j))).log (by grind))) continuous_const)

theorem spatial_scale_domain_subset_box (i : Fin n) (T) (hT : 1 ≤ T) :
    spatialScaleDomain i T ⊆ Icc 0 fun _ => T ^ 2 - 1 := by
  intro t ht
  refine ⟨ht.1, fun j => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlog0 j : 0 ≤ Real.log (1 + max 0 (t j)) :=
    Real.log_nonneg (by simp)
  have hlogj := (Finset.single_le_sum (fun j _ => hlog0 j) (Finset.mem_univ j)).trans ht.2
  have htj : 0 ≤ t j := ht.1 j
  rw [max_eq_right htj] at hlogj
  have he := Real.exp_le_exp.mpr hlogj
  rw [Real.exp_log (by positivity)] at he
  have hpow := by
    simpa [Real.exp_log hT0] using Real.exp_nat_mul (Real.log T) 2
  linarith

theorem spatial_scale_domain_isCompact (i : Fin n) (T) (hT : 1 ≤ T) :
    IsCompact (spatialScaleDomain i T) :=
  isCompact_Icc.of_isClosed_subset (spatial_scale_domain_isClosed i T)
    (spatial_scale_domain_subset_box i T hT)

def spatialScaleMeasure (i : Fin n) (T : ℝ) : Measure (SpatialScaleVector i) :=
  volume.restrict (spatialScaleDomain i T)

theorem spatial_scale_measure_finite (i : Fin n) (T) (hT : 1 ≤ T) :
    IsFiniteMeasure (spatialScaleMeasure i T) := isFiniteMeasure_restrict.mpr (spatial_scale_domain_isCompact i T hT).measure_ne_top

def spatialCenteredCardinalMatrix (i lam)
    (U : Fin n → Covariate d) (t) (β β' : HighFrameIndex d D) :=
  spatialCardinalScale lam (spatialScaleExtend i t) U i *
    highFrameCoefficients (spatialCardinalPolynomial U i) β *
    highFrameCoefficients (spatialCardinalPolynomial U i) β'

theorem spatial_centered_cardinal_scale_continuous
    (i lam) (U : Fin n → Covariate d) :
    Continuous fun t => spatialCardinalScale lam (spatialScaleExtend i t) U i := by
  apply continuous_finsetProd
  intro j _
  have hj := (continuous_apply j).comp ((by
    apply continuous_pi
    intro j
    by_cases hji : j ≠ i
    · simpa [spatialScaleExtend, dite_eq_left hji] using by fun_prop
    · simp [spatialScaleExtend, dite_eq_right hji]; fun_prop : Continuous (spatialScaleExtend i)))
  fun_prop

theorem spatial_centered_cardinal_matrix_integrable
    (i lam T) (hT : 1 ≤ T) (U : Fin n → Covariate d)
    (β β' : HighFrameIndex d D) :
    Integrable (fun t => spatialCenteredCardinalMatrix i lam U t β β') (spatialScaleMeasure i T) := ContinuousOn.integrableOn_compact (spatial_scale_domain_isCompact i T hT) (((spatial_centered_cardinal_scale_continuous i lam U).mul continuous_const).mul
    continuous_const).continuousOn

/-- The exact E_(k,T) from the paper, as a genuine coefficientwise
Lebesgue integral of its explicit cardinal products. -/
def integratedCardinalMatrix (lam T) (U : Fin n → Covariate d)
    (β β' : HighFrameIndex d D) :=
  ∑ i, ∫ t, spatialCenteredCardinalMatrix i lam U t β β' ∂spatialScaleMeasure i T

def integratedCardinalWeight (lam T) (U : Fin n → Covariate d) (i) :=
  ∫ t, spatialCardinalWeight lam (spatialScaleExtend i t) U i ∂spatialScaleMeasure i T

theorem spatial_frame_covariance_integral [Fintype κ] [DecidableEq κ]
    [MeasurableSpace α] (μ : Measure α) (A : α → κ → κ → ℝ)
    (hA : ∀ β β', Integrable (fun t => A t β β') μ)
    (φ) (i l : Fin n) :
    spatialFrameCovariance (fun β β' => ∫ t, A t β β' ∂μ) φ i l =
      ∫ t, spatialFrameCovariance (A t) φ i l ∂μ := by
  unfold spatialFrameCovariance
  rw [integral_finsetSum _ (by fun_prop)]
  congr! with β
  rw [integral_finsetSum _ (by fun_prop)]
  congr! with β'
  rw [integral_const_mul]

theorem spatial_centered_cardinal_matrix_diagonal (hn : n ≤ D)
    (j lam) (U : Fin n → Covariate d) (t i l) :
    spatialFrameCovariance (spatialCenteredCardinalMatrix (D := D) j lam U t)
      (fun r => highFrameFeature (U r)) i l =
      if j = i ∧ i = l then spatialCardinalWeight lam (spatialScaleExtend j t) U j else 0 := by
  unfold spatialCenteredCardinalMatrix
  rw [spatial_frame_covariance_rank_one]
  have hdegree := ((by
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase j, 1 :=
        Finset.sum_le_sum (by simp [spatial_cardinal_affine_degree])
      _ = _ := by simp : (spatialCardinalPolynomial U j).totalDegree ≤ n - 1)).trans (Nat.sub_le_sub_right hn 1)
  rw [← high_frame_polynomial_evaluation _ hdegree, ← high_frame_polynomial_evaluation _ hdegree]
  by_cases hji : j = i
  · subst j
    by_cases hil : i = l
    · subst l
      rw [ite_eq_left (by simp), ← spatial_cardinal_weight_product]
      ring
    · rw [ite_eq_right (by tauto), spatial_cardinal_polynomial_eval_neighbor U i l (Ne.symm hil), mul_zero]
  · rw [ite_eq_right (by tauto), spatial_cardinal_polynomial_eval_neighbor U j i (Ne.symm hji),
      mul_zero, zero_mul]

/-- The integrated covariance matrix is genuinely symmetric. -/
theorem integrated_cardinal_matrix_symmetric
    (lam T) (U : Fin n → Covariate d) (β β' : HighFrameIndex d D) :
    integratedCardinalMatrix lam T U β β' = integratedCardinalMatrix lam T U β' β := by
  apply Finset.sum_congr rfl
  grind [spatialCenteredCardinalMatrix]

/-- Exact evaluated diagonal of the actual scale integral E_(k,T). -/
theorem integrated_cardinal_matrix_diagonal (hn : n ≤ D)
    (lam T) (hT : 1 ≤ T) (U : Fin n → Covariate d) (i l) :
    spatialFrameCovariance (integratedCardinalMatrix (D := D) lam T U)
      (fun j => highFrameFeature (U j)) i l =
      if i = l then integratedCardinalWeight lam T U i else 0 := by
  unfold integratedCardinalMatrix
  rw [spatial_frame_covariance_sum]
  simp_rw [spatial_frame_covariance_integral _ _
    fun β β' => spatial_centered_cardinal_matrix_integrable _ lam T hT U β β']
  simp_rw [spatial_centered_cardinal_matrix_diagonal hn]
  rw [Finset.sum_eq_single i]
  · by_cases hil : i = l
    · grind [integratedCardinalWeight]
    simp_all
  all_goals simp_all

theorem integrated_cardinal_response_heat (hn : n ≤ D) (q C a V η lam T) (hC : C ≠ 0) (hT : 1 ≤ T) (U g w) (c : HighFrameIndex d D → ℝ) (y : Fin n → Fin 3) :
    responseMatrixAction q C (integratedCardinalMatrix lam T U) c
      (fun c => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) c y) =
      η ^ 2 * ∑ i, w i ^ 2 * integratedCardinalWeight lam T U i *
        highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i +
      highResponseDefect q C a V η (integratedCardinalMatrix lam T U) g w
        (fun i => highFrameFeature (U i)) c y := by
  apply high_response_matrix_heat_with_defect q C a V η _ hC
  all_goals grind [integrated_cardinal_matrix_symmetric, integrated_cardinal_matrix_diagonal]
end

section
open MvPolynomial
def unaryScaleDensity (alpha t) := t * alpha ^ 2 * Real.exp (-(alpha * t))

theorem unary_scale_density_integrable (alpha) (ha : 0 ≤ alpha) :
    IntegrableOn (unaryScaleDensity alpha) (Ici 0) := by
  rcases eq_or_lt_of_le ha with hzero | hpos
  · subst alpha
    change Integrable (fun t => t * 0 ^ 2 * Real.exp _) _
    simp
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    change Integrable (fun t => t * alpha ^ 2 * Real.exp _) _
    convert (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1)
      (by norm_num) (by norm_num) hpos).const_mul (alpha ^ 2) using 1
    funext t
    simp
    ring

theorem unary_scale_density_integral (alpha) (ha : 0 ≤ alpha) :
    ∫ t in Ici 0, unaryScaleDensity alpha t = if alpha = 0 then 0 else 1 := by
  by_cases hzero : alpha = 0
  · simp [unaryScaleDensity, hzero]
  · have hGamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2)
      (by norm_num) (by positivity)
    have he : unaryScaleDensity alpha = fun t => alpha ^ 2 * (t * Real.exp (-(alpha * t))) := by
      funext t
      unfold unaryScaleDensity
      ring
    rw [he, integral_Ici_eq_integral_Ioi, integral_const_mul, ite_eq_right hzero]
    norm_num only [Real.rpow_one] at hGamma
    simp_all

theorem spatial_cardinal_weight_scale_product (i lam)
    (U : Fin n → Covariate d) (t) :
    spatialCardinalWeight lam (spatialScaleExtend i t) U i =
      ∏ j : SpatialScaleIndex i, spatialUnaryWeight lam (t j) (U i) (U j.val) := by
  unfold spatialCardinalWeight
  rw [Finset.prod_subtype (p := fun j => j ≠ i) _
    (by simp) _]
  apply Finset.prod_congr rfl
  grind [spatialScaleExtend]

theorem spatial_scale_orthant_measure (i : Fin n) :
    (volume : Measure (SpatialScaleVector i)).restrict (Ici 0) =
      Measure.pi fun _j => volume.restrict (Ici 0) := by
  have hset : Ici (0 : SpatialScaleVector i) = Set.univ.pi fun _ => Ici 0 := by
    ext t
    tauto
  exact hset ▸ Measure.restrict_pi_pi (μ := fun _j => volume) _

theorem spatial_cardinal_weight_orthant_integrable (i lam) (hlam : 0 ≤ lam) (U : Fin n → Covariate d) :
    Integrable (fun t => spatialCardinalWeight lam (spatialScaleExtend i t) U i)
      (volume.restrict (Ici 0)) := by
  simp_rw [spatial_cardinal_weight_scale_product]
  rw [spatial_scale_orthant_measure]
  exact Integrable.fintype_prod
    (f := fun (j : SpatialScaleIndex i) t => spatialUnaryWeight lam t _ _)
    fun j => (by
      have hdist : 0 ≤ spatialSquaredDistance (U i) (U ↑j) := Finset.sum_nonneg fun r _ => sq_nonneg _
      have he : (fun t => spatialUnaryWeight lam t (U i) (U ↑j)) = unaryScaleDensity (lam * spatialSquaredDistance (U i) (U ↑j)) := by
        funext t
        unfold spatialUnaryWeight unaryScaleDensity
        ring
      exact he ▸ unary_scale_density_integrable _ (by positivity))

theorem spatial_cardinal_weight_orthant_nonnegative (i lam) (U : Fin n → Covariate d) :
    0 ≤ᵐ[volume.restrict (Ici 0)]
      fun t => spatialCardinalWeight lam (spatialScaleExtend i t) U i := by
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [spatial_cardinal_weight_scale_product]
  apply Finset.prod_nonneg
  intro j _
  have htj : 0 ≤ t j := ht j
  unfold spatialUnaryWeight
  positivity

theorem spatial_cardinal_weight_orthant_integral_le_one (i lam) (hlam : 0 ≤ lam) (U : Fin n → Covariate d) :
    ∫ t, spatialCardinalWeight lam (spatialScaleExtend i t) U i
      ∂volume.restrict (Ici 0) ≤ 1 := by
  simp_rw [spatial_cardinal_weight_scale_product]
  rw [spatial_scale_orthant_measure, integral_fintype_prod_eq_prod
    fun (j : SpatialScaleIndex i) t => spatialUnaryWeight lam t _ _]
  have spatial_unary_scale_integral_le_one (y : Covariate d) : ∫ t in Ici 0, spatialUnaryWeight lam t (U i) y ≤ 1 := by
    have hdist : 0 ≤ spatialSquaredDistance (U i) y := Finset.sum_nonneg fun r _ => sq_nonneg _
    have he : (fun t => spatialUnaryWeight lam t (U i) y) = unaryScaleDensity (lam * spatialSquaredDistance (U i) y) := by
      funext t
      unfold spatialUnaryWeight unaryScaleDensity
      ring
    rw [he, unary_scale_density_integral _ (mul_nonneg hlam hdist)]
    grind
  apply (Finset.prod_le_prod₀ _ fun j _ => spatial_unary_scale_integral_le_one _).trans_eq
  · simp
  · intro j _
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := ht
    unfold spatialUnaryWeight
    positivity

/-- The genuine integrated weights belong to [0,1], by the exact
unary Gamma normalization and finite-product Fubini. -/
theorem integrated_cardinal_weight_mem_unit (i lam T) (hlam : 0 ≤ lam) (U : Fin n → Covariate d) :
    integratedCardinalWeight lam T U i ∈ Icc 0 1 := by
  have hnn := spatial_cardinal_weight_orthant_nonnegative i lam U
  have hμ : spatialScaleMeasure i T ≤ volume.restrict (Ici 0) := Measure.restrict_mono_set _ fun _ ht => ht.1
  use integral_nonneg_of_ae (hnn.filter_mono (ae_mono hμ))
  exact (integral_mono_measure hμ hnn (spatial_cardinal_weight_orthant_integrable i lam hlam U)).trans
    (spatial_cardinal_weight_orthant_integral_le_one i lam hlam U)

theorem spatial_unary_scale_integral_eq_one (lam) (hlam : 0 < lam)
    (x y : Covariate d) (hxy : x ≠ y) :
    ∫ t in Ici 0, spatialUnaryWeight lam t x y = 1 := by
  have ha : 0 < lam * spatialSquaredDistance x y := mul_pos hlam ((by
    have he : ∃ r, x r ≠ y r := by
      grind
    obtain ⟨r, hr⟩ := he
    apply Finset.sum_pos' fun _ _ => sq_nonneg _
    exact ⟨r, Finset.mem_univ r, by positivity⟩))
  have he : (fun t => spatialUnaryWeight lam t x y) = unaryScaleDensity (lam * spatialSquaredDistance x y) := by
    funext t
    unfold spatialUnaryWeight unaryScaleDensity
    ring
  grind [unary_scale_density_integral]

theorem integrated_cardinal_matrix_one_eq_zero (hn : 2 ≤ n)
    (lam) (U : Fin n → Covariate d) : integratedCardinalMatrix (D := D) lam 1 U = 0 := by
  funext β β'
  unfold integratedCardinalMatrix
  have spatial_scale_measure_one_eq_zero (i : Fin n) : spatialScaleMeasure i 1 = 0 := by
    have hni := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j, hji⟩ := exists_ne i
    letI : Nonempty (SpatialScaleIndex i) := ⟨⟨j, hji⟩⟩
    simp [spatialScaleMeasure, (by
      ext t
      constructor
      · intro ht
        funext j
        have hsub := spatial_scale_domain_subset_box i 1 (by norm_num) ht
        have hhigh := hsub.2 j
        norm_num at hhigh
        exact le_antisymm hhigh (hsub.1 j)
      · rintro rfl
        constructor
        all_goals simp [spatialScaleLogSum] : spatialScaleDomain i 1 = {0})]
  simp_rw [spatial_scale_measure_one_eq_zero, integral_zero_measure]
  simp

/-- The true interpolation defect is exactly the complementary scale
integral off the collision set. This supplies the object to which the
Gamma-tail spatial estimates apply. -/
theorem integrated_cardinal_weight_defect_eq_complement (i lam T) (hlam : 0 < lam) (U : Fin n → Covariate d)
    (hU : ∀ j, j ≠ i → U i ≠ U j) :
    1 - integratedCardinalWeight lam T U i =
      ∫ t, spatialCardinalWeight lam (spatialScaleExtend i t) U i
        ∂volume.restrict (Ici 0 \ spatialScaleDomain i T) := by
  have hdom := (spatial_scale_domain_isClosed i T).measurableSet
  have h := integral_add_compl hdom (spatial_cardinal_weight_orthant_integrable i lam hlam.le U)
  have hleft : (volume.restrict _).restrict _ =
      spatialScaleMeasure i T :=
    Measure.restrict_restrict_of_subset fun _ ht => ht.1
  have hright : (volume.restrict (Ici (0 : SpatialScaleVector i))).restrict (spatialScaleDomain i T)ᶜ =
      volume.restrict ((Ici (0 : SpatialScaleVector i)) \ spatialScaleDomain i T) := by
    rw [Measure.restrict_restrict hdom.compl]
    congr 1
    grind
  rw [hleft, hright, (by
    simp_rw [spatial_cardinal_weight_scale_product]
    rw [spatial_scale_orthant_measure, integral_fintype_prod_eq_prod
      fun (j : SpatialScaleIndex i) t => spatialUnaryWeight lam t _ _]
    apply Finset.prod_eq_one
    intro j _
    exact spatial_unary_scale_integral_eq_one lam hlam _ _ (by grind) : ∫ t, spatialCardinalWeight lam (spatialScaleExtend i t) U i
    ∂volume.restrict (Ici 0) = 1)] at h
  grind [integratedCardinalWeight]
end

section
open MvPolynomial
theorem radial_gaussian_factorization (b) (x y : Covariate d) :
    Real.exp (-b * spatialSquaredDistance x y) =
      ∏ r, Real.exp (-b * (y r - x r) ^ 2) := by
  unfold spatialSquaredDistance
  rw [Finset.mul_sum, Real.exp_sum]

theorem radial_gaussian_integrable (b) (hb : 0 < b) (x : Covariate d) :
    Integrable (fun y => Real.exp (-b * spatialSquaredDistance x y)) volume := by
  simp_rw [radial_gaussian_factorization]
  exact Integrable.fintype_prod
    (f := fun r y => Real.exp (-b * (y - x r) ^ 2))
    fun r => (integrable_exp_neg_mul_sq hb).comp_sub_right _

/-- Exact finite-dimensional Gaussian normalization, including arbitrary
spatial center. -/
theorem radial_gaussian_integral (b) (x : Covariate d) :
    ∫ y, Real.exp (-b * spatialSquaredDistance x y) = Real.sqrt (Real.pi / b) ^ d := by
  simp_rw [radial_gaussian_factorization]
  rw [integral_fintype_prod_volume_eq_prod
    fun r y => Real.exp (-b * (y - x r) ^ 2)]
  simp_rw [integral_sub_right_eq_self fun y => Real.exp (-b * y ^ 2), integral_gaussian]
  simp

def spatialPatchBox (d) : Set (Covariate d) := Icc (fun _ => -1) fun _ => 1

def spatialInterpolationLambda (d : ℕ) := 1 / (8 * (d : ℝ))

theorem spatial_patch_alpha_bounds (hd : 0 < d) (x y)
    (hx : x ∈ spatialPatchBox d) (hy : y ∈ spatialPatchBox d) :
    0 ≤ spatialInterpolationLambda d * spatialSquaredDistance x y ∧
      spatialInterpolationLambda d * spatialSquaredDistance x y ≤ 1 / 2 := by
  have hdist : 0 ≤ spatialSquaredDistance x y := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hdistUpper : spatialSquaredDistance x y ≤ 4 * d := by
    unfold spatialSquaredDistance
    calc
      _ ≤ ∑ _r : Fin d, (4 : ℝ) := by
        gcongr with r
        have hxr := abs_le.mpr ⟨hx.1 r, hx.2 r⟩
        have hyr := abs_le.mpr ⟨hy.1 r, hy.2 r⟩
        have hsub : |y r - x r| ≤ 2 := by grind
        simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) hsub 2
      _ = _ := by simp [mul_comm]
  constructor
  · unfold spatialInterpolationLambda
    positivity
  · unfold spatialInterpolationLambda
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith

theorem radial_gaussian_scale_normalization (d : ℕ) (lam t)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    Real.sqrt (Real.pi / (lam * (1 + t) / 2)) ^ d =
      Real.sqrt (2 * Real.pi / lam) ^ d * (1 + t) ^ (-(d : ℝ) / 2) := by
  have hs : 0 < 1 + t := by linarith
  have harg : Real.pi / (lam * (1 + t) / 2) = 2 * Real.pi / lam / (1 + t) := by
    field_simp
  rw [harg, Real.sqrt_div (by positivity), div_pow]
  have hden : Real.sqrt (1 + t) ^ d = (1 + t) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d,
      ← Real.rpow_mul hs.le]
    ring
  rw [hden, show -d / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hs.le, div_eq_mul_inv]

def spatialUnaryIntegralConstant (d) :=
  8 * Real.exp (1 / 2) * Real.sqrt (2 * Real.pi / spatialInterpolationLambda d) ^ d

/-- Exact power-form unary spatial decay in Appendix A, proved from
actual Gaussian normalization and exponential-series domination. -/
theorem spatial_unary_patch_integral_decay (hd : 0 < d)
    (t) (ht : 0 ≤ t) (x) (hx : x ∈ spatialPatchBox d) :
    ∫ y in spatialPatchBox d, spatialUnaryWeight (spatialInterpolationLambda d) t x y ≤
      spatialUnaryIntegralConstant d * (1 + t) ^ (-(d : ℝ) / 2 - 1) := by
  apply ((by
    let lam := spatialInterpolationLambda d
    let b := lam * (1 + t) / 2
    let A := 8 * Real.exp (1 / 2) / (1 + t)
    have hlam : 0 < lam := by unfold lam spatialInterpolationLambda; positivity
    have hInt := (radial_gaussian_integrable b (by positivity) x).const_mul A
    have hbound y (hy : y ∈ spatialPatchBox d) :
        spatialUnaryWeight lam t x y ≤ A * Real.exp (-b * spatialSquaredDistance x y) := by
      have ha := spatial_patch_alpha_bounds hd x y hx hy
      have unary_scale_density_gaussian_domination (alpha) (ha : 0 ≤ alpha) (haHalf : alpha ≤ 1 / 2) : unaryScaleDensity alpha t ≤
        8 * Real.exp (1 / 2) / (1 + t) * Real.exp (-((1 + t) * alpha / 2)) := by
        have hs : 0 < 1 + t := by linarith
        let z := (1 + t) * alpha / 2
        have hz : 0 ≤ z := by positivity
        have he : Real.exp (-(alpha * t)) = Real.exp alpha * Real.exp (-(1 + t) * alpha) := by
          rw [← Real.exp_add]
          ring
        have hscaled := mul_le_mul_of_nonneg_left ((by
          have hmul := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp z hz 2) (Real.exp_nonneg (-2 * z))
          rw [← Real.exp_add, show z + -2 * z = -z by ring] at hmul
          linarith : z ^ 2 * Real.exp (-2 * z) ≤ 2 * Real.exp (-z))) (by positivity : 0 ≤ 4 / (1 + t) ^ 2)
        have hmain : alpha ^ 2 * Real.exp (-((1 + t) * alpha)) ≤
            8 / (1 + t) ^ 2 * Real.exp (-z) := by
          have hleft : 4 / (1 + t) ^ 2 * (z ^ 2 * Real.exp (-((1 + t) * alpha))) =
              alpha ^ 2 * Real.exp (-((1 + t) * alpha)) := by
            field_simp
            ring
          grind
        unfold unaryScaleDensity
        rw [he]
        calc
          _ = t * Real.exp alpha * (alpha ^ 2 * Real.exp (-((1 + t) * alpha))) := by ring
          _ ≤ t * Real.exp (1 / 2) * (8 / (1 + t) ^ 2 * Real.exp _) :=
            by gcongr
          _ ≤ _ := by
            have hratio : t / (1 + t) ^ 2 ≤ 1 / (1 + t) := by
              apply (div_le_div_iff₀ (sq_pos_of_pos hs) hs).mpr
              nlinarith
            have h := mul_le_mul_of_nonneg_right hratio
              (by positivity : 0 ≤ 8 * Real.exp (1 / 2) * Real.exp (-z))
            grind
          _ = _ := rfl
      have h := unary_scale_density_gaussian_domination (lam * spatialSquaredDistance x y) ha.1 ha.2
      grind [spatialUnaryWeight, unaryScaleDensity]
    calc
      _ ≤ _ :=
        setIntegral_mono_on ((by
          apply ContinuousOn.integrableOn_compact isCompact_Icc
          unfold spatialUnaryWeight spatialSquaredDistance
          fun_prop)) hInt.integrableOn
          measurableSet_Icc hbound
      _ ≤ _ :=
        integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun y => by positivity) hInt
      _ = _ := by rw [integral_const_mul, radial_gaussian_integral] : ∫ y in spatialPatchBox d, spatialUnaryWeight (spatialInterpolationLambda d) t x y ≤
    8 * Real.exp (1 / 2) / (1 + t) *
      Real.sqrt (Real.pi / (spatialInterpolationLambda d * (1 + t) / 2)) ^ d)).trans_eq
  rw [radial_gaussian_scale_normalization d _ _ (by unfold spatialInterpolationLambda; positivity) ht]
  unfold spatialUnaryIntegralConstant
  rw [Real.rpow_sub (by linarith), Real.rpow_one]
  ring

end

/-- The actual Gamma moment, with respect to Lebesgue measure on the positive
half-line. -/
theorem gamma_monomial_integrable (hb : 0 < b) (r) :
    IntegrableOn (fun v => v ^ r * Real.exp (-(b * v))) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := r) (p := 1)
     (by linarith) (by norm_num) hb
  measurability

theorem gamma_monomial_integral (hb : 0 < b) (r) :
    ∫ v : ℝ in Ici 0, v ^ r * Real.exp (-(b * v)) =
      r.factorial / b ^ (r + 1) := by
  rw [integral_Ici_eq_integral_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := r + 1)
     (by positivity) hb
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [h]
  have he : r + 1 = ((r + 1 : ℕ) : ℝ) := by norm_num
  rw [he, Real.rpow_natCast]
  ring

/-- Exact exponential tail of an integer-shape Gamma density. The right-hand
side is a finite polynomial, derived by translation and the binomial theorem. -/
theorem gamma_polynomial_tail_integral (hb : 0 < b) (A m) :
    ∫ u : ℝ in Ici A, u ^ m * Real.exp (-(b * u)) / m.factorial =
      Real.exp (-(b * A)) *
        ∑ l ∈ Finset.range (m + 1), A ^ l / (l.factorial * b ^ (m + 1 - l)) := by
  have integral_Ici_translate (f : ℝ → ℝ) : ∫ v : ℝ in Ici 0, f (A + v) = ∫ u : ℝ in Ici A, f u := by
    have hp := (measurePreserving_add_left volume A).restrict_preimage
      (s := Ici A) measurableSet_Ici
    simpa using hp.integral_comp (MeasurableEquiv.addLeft A).measurableEmbedding f
  rw [← integral_Ici_translate]
  have he : (fun v => (A + v) ^ m * Real.exp (-(b * (A + v))) / m.factorial) =
      fun v => Real.exp (-(b * A)) / m.factorial *
        ∑ l ∈ Finset.range (m + 1),
          A ^ l * m.choose l * (v ^ (m - l) * Real.exp (-(b * v))) := by
    funext v
    rw [show -(b * (A + v)) = -(b * A) + -(b * v) by ring, Real.exp_add,
      add_pow, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    grind
  rw [he, integral_const_mul, integral_finsetSum _ fun l _ =>
    (gamma_monomial_integrable hb _).const_mul _]
  simp_rw [integral_const_mul, gamma_monomial_integral hb]
  rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  have hlm : l ≤ m := by grind
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hfr : ((m - l).factorial : ℝ) ≠ 0 := by positivity
  have hchoose := Nat.cast_choose ℝ hlm
  grind

/-- The original tail integrand is genuinely integrable, including at an
arbitrary translated boundary. -/
theorem gamma_polynomial_tail_integrable (hb : 0 < b) (A m) :
    IntegrableOn (fun u => u ^ m * Real.exp (-(b * u)) / m.factorial)
      (Ici A) := by
  have hp := (measurePreserving_add_left volume A).restrict_preimage
    (s := Ici A) measurableSet_Ici
  have hs : (fun v => A + v) ⁻¹' Ici A = Ici 0 := by
    simp
  rw [hs] at hp
  apply (hp.integrable_comp_emb (MeasurableEquiv.addLeft A).measurableEmbedding).mp
  convert ((by
    have he : (fun v => (A + v) ^ m * Real.exp (-(b * v))) =
        fun v => ∑ l ∈ Finset.range (m + 1),
          A ^ l * m.choose l * (v ^ (m - l) * Real.exp (-(b * v))) := by
      funext v
      rw [add_pow, Finset.sum_mul]
      grind
    exact he ▸ integrable_finsetSum _ fun l _ => (gamma_monomial_integrable hb _).const_mul _ : IntegrableOn (fun v => (A + v) ^ m * Real.exp (-(b * v))) (Ici 0))).const_mul
    (Real.exp (-b * A) / m.factorial) using 1
  funext v
  simp
  rw [show -(b * (A + v)) = -b * A + -b * v by ring, Real.exp_add]
  ring

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def exponentialOrthantMeasure (ι) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => volume.restrict (Ici 0)

instance exponentialOrthantMeasure_sigmaFinite : SigmaFinite (exponentialOrthantMeasure ι) := by
  unfold exponentialOrthantMeasure
  infer_instance

def orthantExponential (b) (s : ι → ℝ) := Real.exp (-(b * ∑ j, s j))

def orthantHeadTail (b A) (s : ι → ℝ) :=
  Real.exp (-(b * max A (∑ j, s j))) / b

def orthantCoordinateTail (b A j) (s : ι → ℝ) :=
  ∏ l, if l = j then (Ioi A).indicator (fun v => Real.exp (-(b * v))) (s l)
    else Real.exp (-(b * s l))

theorem exponential_orthant_measure_eq_restrict :
    exponentialOrthantMeasure ι = volume.restrict (Ici 0) := by
  have hs : Ici 0 = Set.univ.pi fun _ : ι => Ici (0 : ℝ) := by
    ext s
    tauto
  rw [hs]
  exact (Measure.restrict_pi_pi (μ := fun _ => volume) _).symm

theorem orthant_exponential_product (b) (s : ι → ℝ) :
    orthantExponential b s = ∏ j, Real.exp (-(b * s j)) := by
  unfold orthantExponential
  rw [← Real.exp_sum]
  rw [Finset.mul_sum, Finset.sum_neg_distrib]

theorem scalar_exponential_integrable (hb : 0 < b) :
    IntegrableOn (fun v => Real.exp (-(b * v))) (Ici 0) := by
  simpa using gamma_monomial_integrable hb 0

theorem scalar_exponential_tail_integral (hb : 0 < b) (A) :
    ∫ v : ℝ in Ici A, Real.exp (-(b * v)) = Real.exp (-(b * A)) / b := by
  simpa [div_eq_mul_inv] using gamma_polynomial_tail_integral hb A 0

theorem orthant_exponential_integrable (hb : 0 < b) :
    Integrable (orthantExponential b) (exponentialOrthantMeasure ι) := by
  change Integrable (fun s => orthantExponential b s) _
  simp_rw [orthant_exponential_product]
  exact Integrable.fintype_prod
    (f := fun _ v => Real.exp (-(b * v)))
    fun _ => scalar_exponential_integrable hb

theorem orthant_coordinate_tail_integrable (hb : 0 < b) (j) :
    Integrable (orthantCoordinateTail b A j) (exponentialOrthantMeasure ι) := Integrable.fintype_prod
    (f := fun l v => if l = j then
      (Ioi A).indicator _ v else Real.exp (-(b * v)))
     fun l => by
      split_ifs
      · exact (scalar_exponential_integrable hb).indicator measurableSet_Ioi
      · exact scalar_exponential_integrable hb

theorem orthant_coordinate_tail_integral (hb : 0 < b) (hA : 0 ≤ A) (j) :
    ∫ s : ι → ℝ, orthantCoordinateTail b A j s ∂exponentialOrthantMeasure ι =
      Real.exp (-(b * A)) / b ^ Fintype.card ι := by
  unfold orthantCoordinateTail exponentialOrthantMeasure
  rw [integral_fintype_prod_eq_prod fun l v => if l = j then
    (Ioi A).indicator _ v else Real.exp (-(b * v))]
  have he : (fun l => ∫ v : ℝ in Ici 0,
      if l = j then (Ioi A).indicator (fun v => Real.exp (-(b * v))) v
      else Real.exp (-(b * v))) =
      fun l => if l = j then Real.exp (-(b * A)) / b else 1 / b := by
    funext l
    split_ifs
    · rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have hs : Ioi A ∩ Ici 0 = Ioi A := by
        grind
      rw [hs, ← integral_Ici_eq_integral_Ioi, scalar_exponential_tail_integral hb]
    · simpa using scalar_exponential_tail_integral hb 0
  rw [he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [ite_true]
  have hp : (∏ l ∈ Finset.univ.erase j,
      if l = j then Real.exp (-(b * A)) / b else 1 / b) =
      (1 / b) ^ (Fintype.card ι - 1) := by
    calc
      _ = ∏ _l ∈ Finset.univ.erase j, 1 / b := by
        apply Finset.prod_congr rfl
        grind
      _ = _ := by simp
  rw [hp]
  have hc := Fintype.card_pos_iff.mpr ⟨j⟩
  have hn : Fintype.card ι = Fintype.card ι - 1 + 1 := by omega
  have hpow : b ^ Fintype.card ι = b ^ (Fintype.card ι - 1) * b := by
    grind
  rw [hpow, div_pow, one_pow]
  field_simp

theorem orthant_head_tail_le_exponential (hb : 0 < b) (A) (s : ι → ℝ) :
    orthantHeadTail b A s ≤ orthantExponential b s / b := by
  unfold orthantHeadTail orthantExponential
  apply div_le_div_of_nonneg_right _ hb.le
  simp_all

/-- The cube part of the orthant has its actual product Lebesgue volume. -/
theorem orthant_cube_indicator_integrable (A C : ℝ) :
    Integrable ((Icc 0 fun _ => A).indicator fun _ => C)
      (exponentialOrthantMeasure ι) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  rw [IntegrableOn, exponential_orthant_measure_eq_restrict]
  exact integrableOn_const isCompact_Icc.measure_lt_top.ne

theorem orthant_cube_indicator_integral (hA : 0 ≤ A) (C) :
    ∫ s : ι → ℝ, (Icc 0 fun _ => A).indicator (fun _ => C) s
      ∂exponentialOrthantMeasure ι = A ^ Fintype.card ι * C := by
  rw [integral_indicator measurableSet_Icc, exponential_orthant_measure_eq_restrict,
    Measure.restrict_restrict_of_subset fun _ hs => hs.1, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  have hvol := Real.volume_Icc_pi_toReal (a := (0 : ι → ℝ))
    fun _ => hA
  simp_all

/-- Actual product-measure tail bound. One coordinate is integrated exactly;
inside the remaining cube the conditional integral is constant-bounded, and
outside it a finite union of scalar exponential tails suffices. -/
theorem orthant_head_tail_integral_le (hb : 0 < b) (hA : 0 ≤ A) :
    ∫ s : ι → ℝ, orthantHeadTail b A s ∂exponentialOrthantMeasure ι ≤
      Real.exp (-(b * A)) *
        (A ^ Fintype.card ι / b + Fintype.card ι / b ^ (Fintype.card ι + 1)) := by
  let cube := Icc (0 : ι → ℝ) fun _ => A
  let G := fun s => cube.indicator (fun _ => Real.exp (-(b * A)) / b) s +
    1 / b * ∑ j, orthantCoordinateTail b A j s
  have hG : Integrable G _ :=
    (orthant_cube_indicator_integrable A _).add
      ((integrable_finsetSum _ fun j _ => orthant_coordinate_tail_integrable hb j).const_mul _)
  have hae : ∀ᵐ s ∂exponentialOrthantMeasure ι, s ∈ Ici 0 := by
    rw [exponential_orthant_measure_eq_restrict]
    exact ae_restrict_mem measurableSet_Ici
  have h := integral_mono_ae ((((orthant_exponential_integrable hb).div_const b).mono' ((Real.continuous_exp.comp (by fun_prop)).div_const b).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold orthantHeadTail; positivity)]
      exact orthant_head_tail_le_exponential hb A s) : Integrable (orthantHeadTail b A) (exponentialOrthantMeasure ι))) hG (by
    filter_upwards [hae] with s hs
    have orthant_coordinate_tail_nonnegative (j) : 0 ≤ orthantCoordinateTail b A j s := by
      apply Finset.prod_nonneg
      intro l _
      split_ifs
      · exact Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
      positivity
    have hsum : 0 ≤ ∑ j, orthantCoordinateTail b A j s :=
      Finset.sum_nonneg fun j _ => orthant_coordinate_tail_nonnegative j
    by_cases hcube : s ∈ cube
    · simp only [G, Set.indicator_of_mem hcube]
      have h : orthantHeadTail b A s ≤ Real.exp (-(b * A)) / b := by
        apply div_le_div_of_nonneg_right _ hb.le
        simp_all
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / b) hsum]
    · have hex : ∃ j, A < s j := by
        by_contra h
        apply hcube
        refine ⟨hs, ?_⟩
        intro j
        grind
      obtain ⟨j, hj⟩ := hex
      have hterm : orthantCoordinateTail b A j s ≤ ∑ l, orthantCoordinateTail b A l s :=
        Finset.single_le_sum (fun l _ => orthant_coordinate_tail_nonnegative l)
          (Finset.mem_univ j)
      rw [(by
        rw [orthant_exponential_product]
        apply Finset.prod_congr rfl
        simp_all : orthantCoordinateTail b A j s = orthantExponential b s)] at hterm
      simp only [G, Set.indicator_of_notMem hcube, zero_add]
      have h := orthant_head_tail_le_exponential hb A s
      have hm := mul_le_mul_of_nonneg_left hterm (by positivity : 0 ≤ 1 / b)
      grind)
  rw [integral_add (orthant_cube_indicator_integrable A _)
    ((integrable_finsetSum _ fun j _ => orthant_coordinate_tail_integrable hb j).const_mul _),
    orthant_cube_indicator_integral hA, integral_const_mul,
    integral_finsetSum _ fun j _ => orthant_coordinate_tail_integrable hb j] at h
  simp_rw [orthant_coordinate_tail_integral hb hA] at h
  simp at h
  convert h using 1 <;> rw [pow_succ] <;> ring

/-- The actual tail integrand on a distinguished coordinate and a finite
vector of further coordinates. -/
def orthantSumTail (b A) (z : ℝ × (ι → ℝ)) :=
  if A ≤ z.1 + ∑ j, z.2 j then Real.exp (-(b * (z.1 + ∑ j, z.2 j))) else 0

theorem orthant_sum_tail_integrable (hb : 0 < b) (A) :
    Integrable (orthantSumTail b A)
      ((volume.restrict (Ici 0)).prod (exponentialOrthantMeasure ι)) := by
  have hbase := (scalar_exponential_integrable hb).mul_prod (orthant_exponential_integrable (ι := ι) hb)
  have he : (fun z : ℝ × (ι → ℝ) => Real.exp (-(b * z.1)) * orthantExponential b z.2) =
      fun z => Real.exp (-(b * (z.1 + ∑ j, z.2 j))) := by
    funext z
    unfold orthantExponential
    rw [← Real.exp_add]
    ring
  rw [he] at hbase
  have hmeas : MeasurableSet {z : ℝ × (ι → ℝ) | A ≤ z.1 + ∑ j, z.2 j} :=
    by measurability
  convert hbase.indicator hmeas using 1
  rfl

theorem orthant_sum_tail_integral_eq (hb : 0 < b) (A) :
    ∫ z : ℝ × (ι → ℝ), orthantSumTail b A z
      ∂(volume.restrict (Ici 0)).prod (exponentialOrthantMeasure ι) =
      ∫ s : ι → ℝ, orthantHeadTail b A s ∂exponentialOrthantMeasure ι := by
  rw [integral_prod_symm _ (orthant_sum_tail_integrable hb A)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    have he : (fun v => orthantSumTail b A (v, s)) =
        fun v => (Ici (A - ∑ j, s j)).indicator
          (fun v => Real.exp (-(b * (v + ∑ j, s j)))) v := by
      simp [orthantSumTail, Set.indicator]
    dsimp
    have orthant_head_tail_scalar_integral (S) : ∫ v : ℝ in Ici 0,
      (Ici (A - S)).indicator (fun v => Real.exp (-(b * (v + S)))) v =
      Real.exp (-(b * max A S)) / b := by
      rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        Set.Ici_inter_Ici]
      have he : (fun v => Real.exp (-(b * (v + S)))) =
          fun v => Real.exp (-(b * S)) * Real.exp (-(b * v)) := by
        funext v
        rw [← Real.exp_add]
        ring
      rw [he, integral_const_mul, scalar_exponential_tail_integral hb, div_eq_mul_inv, ← mul_assoc, ← Real.exp_add]
      grind
    rw [he, orthant_head_tail_scalar_integral]
    rfl

theorem orthant_sum_tail_integral_le (hb : 0 < b) (hA : 0 ≤ A) :
    ∫ z : ℝ × (ι → ℝ), orthantSumTail b A z
      ∂(volume.restrict (Ici 0)).prod (exponentialOrthantMeasure ι) ≤
      Real.exp (-(b * A)) *
        (A ^ Fintype.card ι / b + Fintype.card ι / b ^ (Fintype.card ι + 1)) := by
  grind [orthant_sum_tail_integral_eq, orthant_head_tail_integral_le]

private theorem nat_add_two_le_four_pow (m : ℕ) : m + 2 ≤ (4 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith

/-- Uniform scale-simplex tail bound with the correct polynomial degree:
there is one fewer polynomial power than there are coordinates. -/
theorem orthant_sum_tail_integral_uniform (hb : 1 / 2 ≤ b)
    (hA : 0 ≤ A) :
    ∫ z : ℝ × (ι → ℝ), orthantSumTail b A z
      ∂(volume.restrict (Ici 0)).prod (exponentialOrthantMeasure ι) ≤
      8 ^ (Fintype.card ι + 1) * Real.exp (-(b * A)) * (1 + A) ^ Fintype.card ι := by
  have hinv : 1 / b ≤ 2 := by
    simpa using one_div_le_one_div_of_le (by simp) hb
  have hpow : (1 / b) ^ (Fintype.card ι + 1) ≤ 2 ^ (Fintype.card ι + 1) :=
    by gcongr
  have htwo : (2 : ℝ) ≤ 2 ^ (Fintype.card ι + 1) := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ Fintype.card ι + 1)
    linarith
  have hAone : 1 ≤ (1 + A) ^ Fintype.card ι := one_le_pow₀ (by linarith)
  have hApow : A ^ Fintype.card ι ≤ (1 + A) ^ Fintype.card ι :=
    pow_le_pow_left₀ hA (by linarith) _
  have hfirst : A ^ Fintype.card ι / b ≤
      2 ^ (Fintype.card ι + 1) * (1 + A) ^ Fintype.card ι := by
    have h := mul_le_mul hApow (hinv.trans htwo) (by positivity)
      (by positivity)
    grind
  have hsecond : Fintype.card ι / b ^ (Fintype.card ι + 1) ≤
      Fintype.card ι * 2 ^ (Fintype.card ι + 1) * (1 + A) ^ Fintype.card ι := by
    have h := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (Fintype.card ι))
    have hh := mul_le_mul_of_nonneg_left hAone
      (by positivity : 0 ≤ (Fintype.card ι : ℝ) * 2 ^ (Fintype.card ι + 1))
    rw [div_pow, one_pow] at h
    grind
  have hconst : (Fintype.card ι + 1) * 2 ^ (Fintype.card ι + 1) ≤
      (8 : ℝ) ^ (Fintype.card ι + 1) := by
    have h := mul_le_mul_of_nonneg_right (nat_add_two_le_four_pow (Fintype.card ι))
      (by positivity : 0 ≤ (2 : ℝ) ^ (Fintype.card ι + 1))
    rw [← mul_pow] at h
    norm_num at h
    nlinarith
  have hsum : A ^ Fintype.card ι / b + Fintype.card ι / b ^ (Fintype.card ι + 1) ≤
      8 ^ (Fintype.card ι + 1) * (1 + A) ^ Fintype.card ι := by
    nlinarith
  have h := mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg (-(b * A)))
  grind [orthant_sum_tail_integral_le]

/-- The simplex tail written directly in the original finite vector space. -/
def finiteOrthantTail (b A) (s : Fin q → ℝ) :=
  if A ≤ ∑ j, s j then Real.exp (-(b * ∑ j, s j)) else 0

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def exponentialScaleMap (s : ι → ℝ) : ι → ℝ := fun j => Real.exp (s j) - 1

def exponentialScaleDerivative (s : ι → ℝ) : (ι → ℝ) →L[ℝ] ι → ℝ :=
  ContinuousLinearMap.pi fun j => Real.exp (s j) • ContinuousLinearMap.proj j

theorem exponential_scale_hasFDerivAt (s : ι → ℝ) :
    HasFDerivAt exponentialScaleMap (exponentialScaleDerivative s) s := by
  apply hasFDerivAt_pi.mpr
  intro j
  exact ((Real.hasDerivAt_exp _).comp_hasFDerivAt s (hasFDerivAt_apply j s)).sub_const 1

theorem exponential_scale_derivative_det (s : ι → ℝ) :
    (exponentialScaleDerivative s).det = ∏ j, Real.exp (s j) := by
  have he : (exponentialScaleDerivative s).toLinearMap =
      LinearMap.pi fun j => (Real.exp (s j) • LinearMap.id).comp (LinearMap.proj j) := by
    rfl
  change (exponentialScaleDerivative s).toLinearMap.det = _
  rw [he, LinearMap.det_pi]
  simp

theorem exponential_scale_injective : Function.Injective (exponentialScaleMap : (ι → ℝ) → ι → ℝ) := by
  intro s t h
  funext j
  apply Real.exp_injective
  have hj := congrFun h j
  change Real.exp _ - 1 = Real.exp _ - 1 at hj
  linarith

theorem exponential_scale_image_orthant :
    exponentialScaleMap '' Ici 0 = Ici (0 : ι → ℝ) := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    intro j
    have hsj : 0 ≤ s j := hs j
    change 0 ≤ Real.exp _ - 1
    simp_all
  · intro ht
    refine ⟨fun j => Real.log (1 + t j), ?_, ?_⟩
    · intro j
      have htj : 0 ≤ t j := ht j
      exact Real.log_nonneg (by linarith)
    · funext j
      have htj : 0 ≤ t j := ht j
      change Real.exp _ - 1 = t j
      rw [Real.exp_log (by linarith)]
      ring

/-- Change of variables for every actual Bochner integrand, over the entire
positive orthant. -/
theorem integral_exponential_scale_change (f : (ι → ℝ) → ℝ) :
    ∫ t : ι → ℝ in Ici 0, f t =
      ∫ s : ι → ℝ in Ici 0, (∏ j, Real.exp (s j)) * f (exponentialScaleMap s) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (s := Ici 0) measurableSet_Ici
    (fun s _ => (exponential_scale_hasFDerivAt s).hasFDerivWithinAt)
    exponential_scale_injective.injOn f
  rw [exponential_scale_image_orthant] at h
  have hdet : ∀ s : ι → ℝ, |(exponentialScaleDerivative s).det| = ∏ j, Real.exp (s j) := by
    intro s
    rw [exponential_scale_derivative_det, abs_of_nonneg (by positivity)]
  simp_all

theorem integrableOn_exponential_scale_change_iff (f) :
    IntegrableOn f (Ici 0) ↔
      IntegrableOn (fun s : ι → ℝ => (∏ j, Real.exp (s j)) * f (exponentialScaleMap s)) (Ici 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (s := Ici 0) measurableSet_Ici
    (fun s _ => (exponential_scale_hasFDerivAt s).hasFDerivWithinAt)
    exponential_scale_injective.injOn f
  rw [exponential_scale_image_orthant] at h
  have hdet : ∀ s : ι → ℝ, |(exponentialScaleDerivative s).det| = ∏ j, Real.exp (s j) := by
    intro s
    rw [exponential_scale_derivative_det, abs_of_nonneg (by positivity)]
  simp_all

/-- The closed logarithmic scale tail with its actual power-law integrand. -/
def logScaleTail (b A : ℝ) (t : ι → ℝ) :=
  if A ≤ ∑ j, Real.log (1 + t j) then ∏ j, (1 + t j) ^ (-b - 1) else 0

theorem log_scale_tail_change_pointwise (b A) (s : ι → ℝ) :
    (∏ j, Real.exp (s j)) * logScaleTail b A (exponentialScaleMap s) =
      if A ≤ ∑ j, s j then Real.exp (-(b * ∑ j, s j)) else 0 := by
  have he : ∀ j : ι, 1 + exponentialScaleMap s j = Real.exp (s j) := by
    intro j
    unfold exponentialScaleMap
    ring
  unfold logScaleTail
  simp_rw [he, Real.log_exp]
  split_ifs
  · rw [← Finset.prod_mul_distrib]
    have hp : ∀ j : ι, Real.exp (s j) * Real.exp (s j) ^ (-b - 1) =
        Real.exp (-(b * s j)) := by
      intro j
      rw [← Real.exp_mul, ← Real.exp_add]
      ring
    simp_rw [hp]
    rw [← Real.exp_sum]
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  simp

theorem finite_log_scale_tail_integral (b A) :
    ∫ t : Fin q → ℝ in Ici 0, logScaleTail b A t =
      ∫ s : Fin q → ℝ, finiteOrthantTail b A s ∂exponentialOrthantMeasure _ := by
  rw [integral_exponential_scale_change, exponential_orthant_measure_eq_restrict]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => log_scale_tail_change_pointwise b A s

end

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem log_scale_tail_reindex (e b A) (s : κ → ℝ) :
    logScaleTail b A (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e s) = logScaleTail b A s := by
  have hs := e.sum_comp fun j => Real.log (1 + MeasurableEquiv.piCongrLeft (fun _ => ℝ) e s j)
  have hp := e.prod_comp fun j => (1 + MeasurableEquiv.piCongrLeft (fun _ => ℝ) e s j) ^ (-b - 1)
  simp [MeasurableEquiv.piCongrLeft_apply_apply] at hs hp
  grind [logScaleTail]

theorem log_scale_tail_integrable_of_card (hcard : Fintype.card ι = m + 1)
     (hb : 0 < b) (A) :
    IntegrableOn (logScaleTail b A : (ι → ℝ) → ℝ) (Ici 0) := by
  let e := (Fintype.equivFinOfCardEq hcard).symm
  rw [IntegrableOn, ← exponential_orthant_measure_eq_restrict]
  apply ((measurePreserving_piCongrLeft (fun _ => volume.restrict (Ici (0 : ℝ))) e).integrable_comp_emb (MeasurableEquiv.piCongrLeft _ e).measurableEmbedding).mp
  have he : logScaleTail b A ∘ MeasurableEquiv.piCongrLeft (fun _ => ℝ) e =
      logScaleTail b A := by
    funext s
    exact log_scale_tail_reindex e b A s
  rw [he]
  have h : IntegrableOn (logScaleTail b A : (Fin (m + 1) → ℝ) → ℝ) (Ici 0) := by
    apply (integrableOn_exponential_scale_change_iff _).mpr
    have h : Integrable (finiteOrthantTail b A)
      (exponentialOrthantMeasure (Fin (m + 1))) := by
      apply (((measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => volume.restrict (Ici (0 : ℝ))) 0).symm).integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding).mp
      convert orthant_sum_tail_integrable (ι := Fin m) hb A using 1
      · funext z
        simp [finiteOrthantTail, orthantSumTail]
      rfl
    rw [exponential_orthant_measure_eq_restrict] at h
    have he : (fun s : Fin (m + 1) → ℝ => (∏ j, Real.exp (s j)) *
        logScaleTail b A (exponentialScaleMap s)) = finiteOrthantTail b A := by
      funext s
      exact log_scale_tail_change_pointwise b A s
    measurability
  rwa [IntegrableOn, ← exponential_orthant_measure_eq_restrict] at h

def strictLogScaleTail (b A t) :=
  {t : ι → ℝ | A < ∑ j, Real.log (1 + t j)}.indicator (logScaleTail b A) t

theorem strict_log_scale_tail_integrable_of_card (hcard : Fintype.card ι = m + 1)
     (hb : 0 < b) (A) :
    IntegrableOn (strictLogScaleTail b A : (ι → ℝ) → ℝ) (Ici 0) := (log_scale_tail_integrable_of_card hcard hb A).indicator
    (by measurability)

theorem strict_log_scale_tail_integral_le (hcard : Fintype.card ι = m + 1)
     (hb : 1 / 2 ≤ b) (hA : 0 ≤ A) :
    ∫ t : ι → ℝ in Ici 0, strictLogScaleTail b A t ≤
      8 ^ (m + 1) * Real.exp (-(b * A)) * (1 + A) ^ m := by
  have hbpos : 0 < b := by positivity
  have hnonneg : ∀ᵐ t : ι → ℝ ∂volume.restrict (Ici 0), 0 ≤ logScaleTail b A t := by
    filter_upwards [ae_restrict_mem (by simp)] with t ht
    unfold logScaleTail
    split_ifs
    · apply Finset.prod_nonneg
      intro j _
      have htj : 0 ≤ t j := ht j
      positivity
    rfl
  calc
    _ ≤ ∫ t : ι → ℝ in Ici 0, logScaleTail b A t :=
      integral_mono_ae (strict_log_scale_tail_integrable_of_card hcard hbpos A)
        (log_scale_tail_integrable_of_card hcard hbpos A) (by
          filter_upwards [hnonneg] with t ht
          unfold strictLogScaleTail
          by_cases hh : t ∈ {t : ι → ℝ | A < ∑ j, Real.log (1 + t j)}
          all_goals simp_all)
    _ ≤ _ := (by
      rw [(by
        rw [← exponential_orthant_measure_eq_restrict, ← exponential_orthant_measure_eq_restrict]
        unfold exponentialOrthantMeasure
        rw [← (measurePreserving_piCongrLeft (fun _ => volume.restrict (Ici (0 : ℝ))) ((Fintype.equivFinOfCardEq hcard).symm)).integral_comp']
        simp_rw [log_scale_tail_reindex] : ∫ t : ι → ℝ in Ici 0, logScaleTail b A t =
        ∫ s : (Fin (m + 1)) → ℝ in Ici 0, logScaleTail b A s)]
      rw [finite_log_scale_tail_integral]
      simpa [(by
        unfold exponentialOrthantMeasure
        rw [← (measurePreserving_piFinSuccAbove
          (fun _ => volume.restrict _) 0).symm.integral_comp']
        simp [finiteOrthantTail, orthantSumTail] : ∫ s : Fin _ → ℝ, finiteOrthantTail b A s
        ∂exponentialOrthantMeasure (Fin (m + 1)) =
        ∫ z : ℝ × (Fin m → ℝ), orthantSumTail b A z
        ∂(volume.restrict (Ici 0)).prod (exponentialOrthantMeasure _))] using orthant_sum_tail_integral_uniform (ι := Fin m) hb hA)

theorem spatial_scale_index_card (i : Fin n) : Fintype.card (SpatialScaleIndex i) = n - 1 := by
  simp

theorem spatial_scale_complement_power_integrable (hn : 2 ≤ n) (i : Fin n)
     (hb : 0 < b) (T) :
    IntegrableOn (fun t => ∏ j, (1 + t j) ^ (-b - 1 : ℝ))
      (Ici 0 \ spatialScaleDomain i T) := by
  have hcard : Fintype.card (SpatialScaleIndex i) = n - 2 + 1 := by
    simp_all
  apply ((strict_log_scale_tail_integrable_of_card hcard hb (2 * Real.log T)).mono_set
    (Set.diff_subset : Ici _ \ spatialScaleDomain i T ⊆ Ici 0)).congr_fun _ (measurableSet_Ici.diff (spatial_scale_domain_isClosed i T).measurableSet)
  intro t ht
  have he : spatialScaleLogSum i t = ∑ j, Real.log (1 + t j) := by
    unfold spatialScaleLogSum
    congr! with j
    have htj : 0 ≤ t j := ht.1 j
    grind
  have hlog : 2 * Real.log T < ∑ j, Real.log (1 + t j) := by
    by_contra hh
    apply ht.2
    use ht.1
    grind
  unfold strictLogScaleTail logScaleTail
  have hm : t ∈ {t : SpatialScaleVector i | 2 * Real.log T < ∑ j, Real.log (1 + t j)} := hlog
  rw [Set.indicator_of_mem hm, ite_eq_left hlog.le]

/-- The scale-domain complement estimate used by the actual cardinal
interpolation defect. The logarithmic power is one less than the number of
scales, exactly as required in the paper's interpolation bound. -/
theorem spatial_scale_complement_power_integral_le (hn : 2 ≤ n) (i : Fin n)
     (hb : 1 / 2 ≤ b) (hT : 1 ≤ T) :
    ∫ t : SpatialScaleVector i in Ici 0 \ spatialScaleDomain i T,
      ∏ j, (1 + t j) ^ (-b - 1) ≤
      16 ^ (n - 1) * T ^ (-2 * b : ℝ) * (1 + Real.log T) ^ (n - 2) := by
  have hcard : Fintype.card (SpatialScaleIndex i) = n - 2 + 1 := by
    simp_all
  have hlogT := Real.log_nonneg hT
  rw [(by
    change ∫ t : SpatialScaleVector i in Ici 0 \ spatialScaleDomain i T,
      ∏ j, (1 + t j) ^ (-b - 1) =
        ∫ t : SpatialScaleVector i in Ici 0,
          {t : SpatialScaleVector i | 2 * Real.log T < ∑ j, Real.log _}.indicator
            _ t
    have hlogs : Measurable fun t : SpatialScaleVector i => ∑ j, Real.log (1 + t j) :=
      by fun_prop
    have hm : MeasurableSet {t : SpatialScaleVector i | 2 * Real.log T < ∑ j, Real.log _} :=
      measurableSet_lt measurable_const hlogs
    rw [integral_indicator hm, Measure.restrict_restrict hm]
    have hs : {t : SpatialScaleVector i | 2 * Real.log T < ∑ j, Real.log (1 + t j)} ∩ Ici 0 =
        Ici 0 \ spatialScaleDomain i T := by
      ext t
      constructor
      · rintro ⟨hlog, ht⟩
        change 2 * Real.log T < ∑ j, Real.log _ at hlog
        use ht
        intro hD
        have he : spatialScaleLogSum i t = ∑ j, Real.log (1 + t j) := by
          unfold spatialScaleLogSum
          congr! with j
          have htj : 0 ≤ t j := ht j
          grind
        rw [← he] at hlog
        exact not_lt_of_ge hD.2 hlog
      · rintro ⟨ht, hD⟩
        refine ⟨?_, ht⟩
        by_contra h
        apply hD
        use ht
        change spatialScaleLogSum i t ≤ 2 * Real.log T
        unfold spatialScaleLogSum
        have hh : ∑ j, Real.log _ ≤ 2 * Real.log T := le_of_not_gt h
        convert hh using 1
        congr! with j
        have htj : 0 ≤ t j := ht j
        grind
    rw [hs]
    apply setIntegral_congr_fun (measurableSet_Ici.diff (spatial_scale_domain_isClosed i T).measurableSet)
    intro t ht
    have hlog : 2 * Real.log T < ∑ j, Real.log (1 + t j) := by
      grind
    exact (if_pos hlog.le).symm : ∫ t : SpatialScaleVector i in Ici 0 \ spatialScaleDomain i T,
    ∏ j, (1 + t j) ^ (-b - 1) =
    ∫ t : SpatialScaleVector i in Ici 0, strictLogScaleTail b (2 * Real.log T) t)]
  have h := strict_log_scale_tail_integral_le hcard hb (by linarith : 0 ≤ 2 * Real.log T)
  have he : Real.exp (-(b * (2 * Real.log T))) = T ^ (-2 * b) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    ring
  rw [he] at h
  have hconst : (8 : ℝ) ^ (n - 2 + 1) * 2 ^ (n - 2) ≤ 16 ^ (n - 1) := by
    have hn' : n - 2 + 1 = n - 1 := by omega
    rw [hn']
    calc
      _ ≤ 8 ^ (n - 1) * 2 ^ (n - 1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have hh := mul_le_mul_of_nonneg_left (by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity)
      (by linarith : 1 + 2 * Real.log T ≤ 2 * (1 + Real.log T)) (n - 2))
    (by positivity : 0 ≤ 8 ^ (n - 2 + 1) * T ^ (-2 * b))
  have hc := mul_le_mul_of_nonneg_right hconst
    (by positivity : 0 ≤ T ^ (-2 * b) * (1 + Real.log T) ^ (n - 2))
  linarith
end

end NearlyMinimax
