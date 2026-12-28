module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part05
public import NearlyMinimax.Part06
public import NearlyMinimax.Part07
public import NearlyMinimax.Part11
public import NearlyMinimax.Part12
public import RoughRegime.Part01

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
def finePairDistanceFactor (N) (x y : Covariate d) :=
  (1 + N * exactEuclideanDistance x y) * Real.exp (-(N * exactEuclideanDistance x y))

theorem finePairDistanceFactor_nonneg (hN : 0 ≤ N) (x y : Covariate d) :
    0 ≤ finePairDistanceFactor N x y := mul_nonneg (by have h := exactEuclideanDistance_nonneg x y; positivity) (by positivity)

theorem finePairDistanceFactor_square_absorption (hN : 0 ≤ N)
    (x y : Covariate d) :
    finePairDistanceFactor N x y^2 ≤ 6 * Real.exp (-(N * exactEuclideanDistance x y)) := by
  unfold finePairDistanceFactor
  rw [mul_pow, ← Real.exp_nat_mul]
  have he : 2 * -(N * exactEuclideanDistance x y) = -(2 * (N * exactEuclideanDistance x y)) := by ring
  exact he ▸ pair_defect_exponential_absorption _
    (mul_nonneg hN (exactEuclideanDistance_nonneg x y))

theorem finePairDistanceFactor_square_integrable (hN : 0 < N) :
    Integrable (fun xy => finePairDistanceFactor N xy.1 xy.2^2)
      ((volume.restrict (spatialPatchBox d)).prod (volume.restrict (spatialPatchBox d))) := by
  have finePairDistanceFactor_measurable : Measurable fun xy : Covariate d × Covariate d => finePairDistanceFactor N xy.1 xy.2 := ((continuous_const.add (exactEuclideanDistance_continuous.const_mul N)).mul
    (exactEuclideanDistance_continuous.const_mul N |>.neg |>.rexp)).measurable
  apply ((Integrable.of_bound
      (exactEuclideanDistance_continuous.const_mul N |>.neg |>.rexp).measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun xy => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg hN.le (exactEuclideanDistance_nonneg _ _))))).const_mul 6).mono' ((finePairDistanceFactor_measurable).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun xy => by
    simpa using finePairDistanceFactor_square_absorption hN.le _ _

theorem finePairDistanceFactor_square_integral_le (hd : 0 < d) (hN : 0 < N) :
    ∫ xy : Covariate d × Covariate d, finePairDistanceFactor N xy.1 xy.2^2
      ∂(volume.restrict (spatialPatchBox d)).prod (volume.restrict (spatialPatchBox d)) ≤
      6 * 2^d * spatialExponentialConstant d / N^d := by
  have he : Integrable _
      ((volume.restrict (spatialPatchBox d)).prod (volume.restrict (spatialPatchBox d))) :=
    Integrable.of_bound
      (exactEuclideanDistance_continuous.const_mul N |>.neg |>.rexp).measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun xy => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg hN.le (exactEuclideanDistance_nonneg _ _))))
  have hi := integral_mono (finePairDistanceFactor_square_integrable hN) (he.const_mul 6)
    fun xy => finePairDistanceFactor_square_absorption hN.le xy.1 xy.2
  rw [integral_const_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left (spatialPatchBox_pair_exponential_integral_le hd hN)
    (by simp)).trans_eq (by ring))

def finePairCountTwoRawNumerator [NeZero d]
    (ad bd T0 N D M q C a V η U p g w)
    (c : HighFrameIndex d F → ℝ) (y : Fin 2 → Fin 3) :=
  finePairThreeRowFirstAction ad bd T0 N D M q C U p c
    (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
    η^2 * (p 0 * p 1) * ∑ i, w i^2 *
      highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i

theorem fine_pair_scalar_product_abs_le (η b L d w0 w1 p0 p1 m0 m1 : ℝ)
    (hb : 0 ≤ b) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hw0 : |w0| ≤ 1) (hw1 : |w1| ≤ 1) (hp0 : |p0| ≤ b) (hp1 : |p1| ≤ b)
    (hm0 : |m0| ≤ L) (hm1 : |m1| ≤ L) :
    |η^2 * w0 * w1 * p0 * p1 * d * m0 * m1| ≤ η^2 * b^2 * L^2 * d := by
  have hp : |p0*p1| ≤ b^2 := by
    rw [abs_mul, pow_two]
    gcongr
  have hm : |m0*m1| ≤ L^2 := by
    rw [abs_mul, pow_two]
    gcongr
  have hprod := mul_le_mul (mul_le_mul (by
    simpa using (mul_le_mul hw0 hw1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)) hp (abs_nonneg _) (by simp)) hm
    (abs_nonneg _) (by positivity)
  calc
    _ = _ := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_sq, abs_of_nonneg hd]
      grind
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (mul_nonneg (sq_nonneg η) hd)
    _ = _ := by ring

theorem finePairCountTwoRawNumerator_sum_square_le [NeZero d] (hF : 3 ≤ F)
    (ad bd T0 N) (haD : 0 < ad) (hab : ad < bd) (hT0 : 0 ≤ T0) (hN : T0 ≤ N)
    (D M q) (hD : 2 ≤ D) (hM : 2 ≤ M) (hq : 2 ≤ q)
    (C a V η ρ) (hC : C ≠ 0) (ha : 0 < a) (hρ : 0 ≤ ρ)
    (U) (hU : ∀ i, U i ∈ hyperplaneCube d)
    (p g w) (hp : ∀ i, p i ∈ Icc ad bd) (hw : ∀ i, |w i| ≤ 1)
    (c : HighFrameIndex d F → ℝ)
    (hf : ∀ i, |coefficientRegression η g w (fun i => highFrameFeature (U i)) c i| ≤ ρ) :
    ∑ y : Fin 2 → Fin 3,
      finePairCountTwoRawNumerator ad bd T0 N D M q C a V η U p g w c y^2 ≤
      9 * (η^2 * bd^2 * ((2*ρ+a)/a^2)^2)^2 * finePairDistanceFactor N (U 0) (U 1)^2 := by
  have hy y := by
    simpa using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by positivity) (finePairDistanceFactor_nonneg (hT0.trans hN) _ _))).mpr ((by
      unfold finePairCountTwoRawNumerator
      exact finePairThreeRow_count_two_numerator hF ad bd T0 N haD hab hT0 hN D M q hD hM hq
        C a V η hC U hU p hp g w c y ▸ fine_pair_scalar_product_abs_le η bd ((2*ρ+a)/a^2) (finePairDistanceFactor N (U 0) (U 1))
        _ _ _ _ _ _ (by linarith) (by positivity)
        (finePairDistanceFactor_nonneg (hT0.trans hN) _ _) (hw 0) (hw 1)
        (by grind)
        (by grind)
        (ternary_mean_derivative_abs_bound a _ ρ ha hρ (hf 0) (y 0))
        (ternary_mean_derivative_abs_bound a _ ρ ha hρ (hf 1) (y 1)) : |finePairCountTwoRawNumerator ad bd T0 N D M q C a V η U p g w c y| ≤
      η^2 * bd^2 * ((2*ρ+a)/a^2)^2 * finePairDistanceFactor N (U 0) (U 1)))
  exact (Finset.sum_le_sum fun y _ => hy y).trans_eq (by simp; ring)

section
attribute [local instance] Classical.propDecidable

theorem finePairTimeSubsetMoment_pair_square_integrable_and_le [NeZero d]
    (hd : 4 < d) (hlo : 0 < lo) (hhi : lo ≤ hi) (hj : j = 2) :
    Integrable (fun U => finePairTimeSubsetMoment lo hi U Finset.univ ^ 2)
      (fullSpatialPatchDesign d j) ∧
    ∫ U : Fin j → Covariate d, finePairTimeSubsetMoment lo hi U Finset.univ ^ 2
      ∂fullSpatialPatchDesign d j ≤ 6 * 2^d * spatialInverseFourConstant d / lo^(d-4) := by
  subst j
  have he : (fun U => finePairTimeSubsetMoment lo hi U Finset.univ ^ 2) =ᵐ[fullSpatialPatchDesign d 2]
      fun U => fineAliasLaplaceKernel lo hi (exactEuclideanDistance (U 0) (U 1)) ^ 2 := by
    filter_upwards [(by
      have hU : ∀ᵐ U ∂fullSpatialPatchDesign d 2, ∀ i, U i ∈ spatialPatchBox d := by
        apply ae_all_iff.mpr
        intro i
        exact Measure.tendsto_eval_ae_ae
          (i := i).eventually (ae_restrict_mem measurableSet_Icc)
      filter_upwards [hU] with U hU i r
      exact abs_le.mpr ⟨(hU i).1 r, (hU i).2 r⟩ : ∀ᵐ U ∂fullSpatialPatchDesign d 2, ∀ i, U i ∈ hyperplaneCube d)] with U hU
    rw [(by
      unfold finePairTimeSubsetMoment
      simp
      rw [finePairTimeFieldValue_weighted_covariance d lo hi hlo.le _ _ (hU 0) (hU 1), exactEuclideanDistance_eq_euclideanNorm]
      unfold fineAliasLaplaceKernel
      rw [intervalIntegral.integral_of_le hhi, ← integral_Icc_eq_integral_Ioc]
      simp : finePairTimeSubsetMoment lo hi U Finset.univ =
      fineAliasLaplaceKernel lo hi (exactEuclideanDistance (U 0) (U 1)))]
  have h : Integrable (fun U =>
    fineAliasLaplaceKernel lo hi (exactEuclideanDistance (U 0) (U 1))^2)
    (fullSpatialPatchDesign d 2) ∧
  ∫ U : Fin 2 → Covariate d,
    fineAliasLaplaceKernel lo hi (exactEuclideanDistance (U 0) (U 1))^2
    ∂fullSpatialPatchDesign d 2 ≤
    6 * 2^d * spatialInverseFourConstant d / lo^(d-4) := by
    have h : Integrable (fun xy =>
      fineAliasLaplaceKernel lo hi (exactEuclideanDistance xy.1 xy.2)^2)
      ((volume.restrict (spatialPatchBox d)).prod (volume.restrict (spatialPatchBox d))) ∧
    ∫ xy : Covariate d × Covariate d,
      fineAliasLaplaceKernel lo hi (exactEuclideanDistance xy.1 xy.2)^2
      ∂(volume.restrict (spatialPatchBox d)).prod (volume.restrict (spatialPatchBox d)) ≤
      6 * 2^d * spatialInverseFourConstant d / lo^(d-4) := by
      have finite_pair_kernel_integrable_and_integral_le (μ) [IsFiniteMeasure μ] (hμ : μ ≤ volume) (f : (Covariate d) × (Covariate d) → ℝ) (hm : Measurable f) (hn : ∀ z, 0 ≤ f z) (K) (hi' : ∀ x, Integrable (fun y => f (x,y)) volume) (hb : ∀ x, ∫ y, f (x,y) ∂volume ≤ K) : Integrable f (μ.prod μ) ∧ ∫ z, f z ∂μ.prod μ ≤ μ.real univ * K := by
        have hsection x := (hi' x).mono_measure hμ
        have hsectionBound x :=
          (integral_mono_measure hμ (Filter.Eventually.of_forall fun y => hn _) (hi' x)).trans (hb x)
        have hinner : Integrable (fun x => ∫ y, ‖f (x,y)‖ ∂μ) μ := by
          apply (integrable_const K).mono' hm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
          apply Filter.Eventually.of_forall
          intro x
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          simp_rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]
          simp_all
        have hf : Integrable f (μ.prod μ) :=
          (integrable_prod_iff hm.aestronglyMeasurable).mpr
            (by simp_all)
        use hf
        rw [integral_prod _ hf]
        simpa using
          integral_mono hf.integral_prod_left (integrable_const K) hsectionBound
      have h := finite_pair_kernel_integrable_and_integral_le (volume.restrict (spatialPatchBox d))
        Measure.restrict_le_self _ (((fineAliasLaplaceKernel_measurable lo hi hhi).comp
        (exactEuclideanDistance_continuous (d := d)).measurable).pow_const 2) (fun _ => sq_nonneg _) _
        (fun x => (fineAlias_spatial_squared_integrable_and_integral_le hd hlo hhi x).1)
        fun x => (fineAlias_spatial_squared_integrable_and_integral_le hd hlo hhi x).2
      refine ⟨h.1, h.2.trans_eq ?_⟩
      rw [measureReal_def, Measure.restrict_apply_univ]
      change volume.real _ * _ = _
      rw [spatialPatchBox_real_volume]
      ring
    have hp := measurePreserving_finTwoArrow (volume.restrict (spatialPatchBox d))
    constructor
    · exact hp.integrable_comp_of_integrable h.1
    · exact (hp.integral_comp MeasurableEquiv.finTwoArrow.measurableEmbedding _).trans_le h.2
  use h.1.congr he.symm
  exact (integral_congr_ae he).trans_le h.2

theorem finePairTimeSubsetMoment_two_subset_square_integrable_and_le [NeZero d]
    (hd : 4 < d) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (S) (hS : S.card = 2) :
    Integrable (fun U => finePairTimeSubsetMoment lo hi U S ^ 2)
      (fullSpatialPatchDesign d n) ∧
    ∫ U : Fin n → Covariate d, finePairTimeSubsetMoment lo hi U S ^ 2
      ∂fullSpatialPatchDesign d n ≤
      2^(d*(n-2)) * (6*2^d*spatialInverseFourConstant d / lo^(d-4)) := by
  have h := finePairTimeSubsetMoment_pair_square_integrable_and_le hd hlo hhi hS
  constructor
  · simp_rw [finePairTimeSubsetMoment_reindex (S := S)]
    exact spatial_subset_square_integrable_enumerated S _ h.1
  · rw [finePairTimeSubsetMoment_square_integral_reindex]
    simp_all

def finePairAliasActionSpatialBudget (d n M q ad bd C a ρ η T0) :=
  (finePairDensityCoefficientBudget ad bd M n *
    (finePairResponseActionBudget d q C a ρ * n^2 * η^2))^2 *
      n.choose 2^2 * 2^(d*(n-2)) *
        (6*2^d*spatialInverseFourConstant d / T0^(d-4))

end

def finePairCountTwoSpatialBudget (d bd a ρ η N) :=
  (η^2*bd^2*((2*ρ+a)/a^2)^2)^2 * (6*2^d*spatialExponentialConstant d/N^d)

section
attribute [local instance] Classical.propDecidable
def clampUnit (x : ℝ) := min 1 (max 0 x)

theorem clampUnit_mem (x) : clampUnit x ∈ Icc 0 1 := ⟨le_min (by norm_num) (by simp), min_le_left _ _⟩

theorem clampUnit_eq (x) (hx : x ∈ Icc 0 1) : clampUnit x = x := by
  grind [clampUnit]

def gridTent (k) (j : Fin (k + 1)) (x) :=
  max 0 (1 - |k * clampUnit x - j.val|)

theorem gridTent_nonneg (k j x) : 0 ≤ gridTent k j x :=
  le_max_left _ _

theorem gridTent_le_one (k j x) : gridTent k j x ≤ 1 := by
  simp [gridTent]

theorem gridTent_continuous (k j) : Continuous (gridTent k j) := by
  unfold gridTent clampUnit
  fun_prop

def gridTentEnergy (k x) := ∑ j : Fin _, gridTent k j x ^ 2

/-- A nearest grid index has tent value at least one half, globally. -/
theorem gridTent_cover (k x) :
    ∃ j, 1 / 2 ≤ gridTent k j x := by
  let t := k * clampUnit x
  have ht0 := mul_nonneg (Nat.cast_nonneg k) (clampUnit_mem x).1
  have htk := mul_le_mul_of_nonneg_left (clampUnit_mem x).2 (Nat.cast_nonneg k)
  let j := Nat.floor (t + 1 / 2)
  have hfloor : j ≤ t + 1 / 2 := Nat.floor_le (by linarith)
  have hlt : t + 1 / 2 < j + 1 := Nat.lt_floor_add_one _
  have hjk : j ≤ k := by
    by_contra h
    have hj : (k : ℝ) + 1 ≤ j := by exact_mod_cast by omega
    linarith
  refine ⟨⟨j, by omega⟩, ?_⟩
  have hdist : |t - j| ≤ 1 / 2 := by grind
  exact le_trans (by linarith)
    (le_max_right _ _)

theorem gridTentEnergy_lower (k x) : 1 / 4 ≤ gridTentEnergy k x := by
  obtain ⟨j, hj⟩ := gridTent_cover k x
  have hsq : 1 / 4 ≤ gridTent k j x ^ 2 := by nlinarith
  exact hsq.trans (Finset.single_le_sum (fun i _ => sq_nonneg (gridTent k i x)) (Finset.mem_univ j))

theorem gridTentEnergy_pos (k x) : 0 < gridTentEnergy k x :=
  by grind [gridTentEnergy_lower]

def gridWindow (k j x) :=
  gridTent k j x / Real.sqrt (gridTentEnergy k x)

theorem gridWindow_nonneg (k j x) : 0 ≤ gridWindow k j x :=
  div_nonneg (gridTent_nonneg k j x) (Real.sqrt_nonneg _)

theorem gridWindow_continuous (k j) : Continuous (gridWindow k j) := (gridTent_continuous k j).div ((continuous_finsetSum _ fun j _ => (gridTent_continuous k j).pow 2)).sqrt
    (by grind [gridTentEnergy_pos])

/-- The normalized windows form an exact squared partition of unity. -/
theorem gridWindow_square_partition (k x) :
    ∑ j : Fin _, gridWindow k j x ^ 2 = 1 := by
  simp [gridWindow, div_pow, Real.sq_sqrt (gridTentEnergy_pos k x).le]
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (gridTentEnergy_pos k x))

theorem gridWindow_le_one (k j x) : gridWindow k j x ≤ 1 := by
  have hs : gridWindow k j x ^ 2 ≤ 1 := by
    simpa [gridWindow_square_partition] using Finset.single_le_sum (fun i _ => sq_nonneg (gridWindow k i x)) (Finset.mem_univ j)
  nlinarith

def gridTensorWindow (d k) (j : Fin d → Fin _) (x : Covariate d) :=
  ∏ i, gridWindow k (j i) (x i)

theorem gridTensorWindow_nonneg (d k j x) :
    0 ≤ gridTensorWindow d k j x := Finset.prod_nonneg (by simp [gridWindow_nonneg])

theorem gridTensorWindow_le_one (d k j x) :
    gridTensorWindow d k j x ≤ 1 :=
  Finset.prod_le_one₀ (by simp [gridWindow_nonneg])
    (by simp [gridWindow_le_one])

def gridTentActive (k x) :=
  Finset.univ.filter fun j => gridTent k j x ≠ 0

private theorem gridTent_active_indices (k x j)
    (hj : j ∈ gridTentActive k x) :
    j.val = Nat.floor (k * clampUnit x) ∨
      j.val = Nat.floor (k * clampUnit x) + 1 := by
  let t := k * clampUnit x
  let m := Nat.floor t
  have hne := (Finset.mem_filter.mp hj).2
  have hd : |t - j.val| < 1 := by
    grind [gridTent]
  have hm : m ≤ t := Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (clampUnit_mem x).1)
  have hlt : t < m + 1 := Nat.lt_floor_add_one t
  have hlow : m ≤ j.val := by
    by_contra h
    have hcast : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast by omega
    grind
  have hhigh : j.val ≤ m + 1 := by
    by_contra h
    have hcast : (m : ℝ) + 2 ≤ j.val := by exact_mod_cast by omega
    grind
  grind

/-- At most two one-dimensional tents are nonzero at any point. -/
theorem gridTent_active_card (k x) : (gridTentActive k x).card ≤ 2 := by
  have hsub : (gridTentActive k x).image Fin.val ⊆
      {Nat.floor (k * clampUnit x), Nat.floor (k * clampUnit x) + 1} := by
    grind [gridTent_active_indices]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
  grind

theorem gridWindow_eq_zero_iff (k j x) :
    gridWindow k j x = 0 ↔ gridTent k j x = 0 := by
  grind [gridWindow, gridTentEnergy_pos]

def gridTensorActive (d k) (x : Covariate d) :=
  Fintype.piFinset fun i => gridTentActive k (x i)

theorem gridTensorWindow_eq_zero_of_not_active (d k j x) (hj : j ∉ gridTensorActive d k x) : gridTensorWindow d k j x = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp (by
    simpa [gridTensorActive] using hj)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    grind [gridWindow_eq_zero_iff, gridTentActive])

theorem gridTensor_active_card (d k x) : (gridTensorActive d k x).card ≤ 2 ^ d := by
  rw [gridTensorActive, Fintype.card_piFinset]
  calc
    _ ≤ ∏ _i : Fin d, 2 := Finset.prod_le_prod (by simp [gridTent_active_card])
    _ = _ := by simp

theorem gridTent_modulus (k j x y) :
    |gridTent k j x - gridTent k j y| ≤ k * |x - y| := by
  have hmax : |gridTent k j x - gridTent k j y| ≤
      abs (|k * clampUnit x - j.val| - |k * clampUnit y - j.val|) := by
    grind [gridTent]
  calc
    _ ≤ _ := hmax
    _ ≤ _ :=
      abs_abs_sub_abs_le_abs_sub _ _
    _ = _ := by
      rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((by grind [clampUnit])) (Nat.cast_nonneg k)

theorem gridTentEnergy_sqrt_lower (k x) :
    1 / 2 ≤ Real.sqrt (gridTentEnergy k x) := by
  nlinarith [Real.sqrt_nonneg (gridTentEnergy k x),
    Real.sq_sqrt (gridTentEnergy_pos k x).le, (by
      obtain ⟨j, hj⟩ := (by
        let t := k * clampUnit x
        have ht0 := mul_nonneg (Nat.cast_nonneg k) (clampUnit_mem x).1
        have htk := mul_le_mul_of_nonneg_left (clampUnit_mem x).2 (Nat.cast_nonneg k)
        let j := Nat.floor (t + 1 / 2)
        have hfloor : j ≤ t + 1 / 2 := Nat.floor_le (by linarith)
        have hlt : t + 1 / 2 < j + 1 := Nat.lt_floor_add_one _
        have hjk : j ≤ k := by
          by_contra h
          have hj : (k : ℝ) + 1 ≤ j := by exact_mod_cast by omega
          linarith
        refine ⟨⟨j, by omega⟩, ?_⟩
        have hdist : |t - j| ≤ 1 / 2 := by grind
        exact le_trans (by linarith)
          (le_max_right _ _) : ∃ j, 1 / 2 ≤ gridTent k j x)
      have hsq : 1 / 4 ≤ gridTent k j x ^ 2 := by nlinarith
      exact hsq.trans (Finset.single_le_sum (fun i _ => sq_nonneg (gridTent k i x)) (Finset.mem_univ j)) : 1 / 4 ≤ gridTentEnergy k x)]

theorem gridTentEnergy_sqrt_modulus (k x y) :
    |Real.sqrt (gridTentEnergy k x) - Real.sqrt (gridTentEnergy k y)| ≤ 8 * k * |x - y| := by
  have hx := gridTentEnergy_sqrt_lower k x
  have hy := gridTentEnergy_sqrt_lower k y
  have hid : |gridTentEnergy k x - gridTentEnergy k y| =
      |Real.sqrt (gridTentEnergy k x) - Real.sqrt (gridTentEnergy k y)| *
        (Real.sqrt (gridTentEnergy k x) + Real.sqrt (gridTentEnergy k y)) := by
    conv_lhs => rw [← Real.sq_sqrt (gridTentEnergy_pos k x).le, ← Real.sq_sqrt (gridTentEnergy_pos k y).le]
    rw [show Real.sqrt _ ^ 2 - Real.sqrt _ ^ 2 =
      (Real.sqrt _ - Real.sqrt (gridTentEnergy k y)) *
        (Real.sqrt _ + Real.sqrt (gridTentEnergy k y)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (by simp)
        (Real.sqrt_nonneg _))]
  have hb : |gridTentEnergy k x - gridTentEnergy k y| ≤ 8 * k * |x - y| := by
    let S := gridTentActive k x ∪ gridTentActive k y
    have hcard : S.card ≤ 4 := by grind [gridTent_active_card]
    have hzero j (hj : j ∉ S) :
        gridTent k j x ^ 2 - gridTent k j y ^ 2 = 0 := by
      grind [gridTentActive]
    have hpoint j :
        |gridTent k j x ^ 2 - gridTent k j y ^ 2| ≤ 2 * k * |x - y| := by
      have hx1 := gridTent_le_one k j x
      have hy1 := gridTent_le_one k j y
      rw [show gridTent k j x ^ 2 - gridTent k j y ^ 2 =
        (gridTent k j x - gridTent k j y) * (gridTent k j x + gridTent k j y) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (gridTent_nonneg k j x) (gridTent_nonneg k j y))]
      nlinarith [gridTent_modulus k j x y, abs_nonneg (gridTent k j x - gridTent k j y)]
    change |∑ j, gridTent k j x ^ 2 - ∑ j, gridTent k j y ^ 2| ≤ _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ S)
      (by grind)]
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S, 2 * k * |x - y| := Finset.sum_le_sum (by grind)
      _ ≤ _ := by
        simp
        have hcast : (S.card : ℝ) ≤ 4 := by simp_all
        nlinarith [mul_nonneg (Nat.cast_nonneg k) (abs_nonneg (x - y))]
  nlinarith [abs_nonneg (Real.sqrt (gridTentEnergy k x) - Real.sqrt (gridTentEnergy k y))]

private theorem bounded_product_modulus [DecidableEq ι] (s)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ i ∈ s, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : |∏ j ∈ s, f j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (by simp) (by grind)
    rw [show f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
      (f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) by ring]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ |f i - g i| + ∑ j ∈ s, |f j - g j| := by
        rw [abs_mul, abs_mul]
        exact add_le_add (by nlinarith [abs_nonneg (f i - g i)])
          (by simpa using mul_le_mul (hg i (by simp)) (ih (by grind)
      (by grind)) (abs_nonneg _) (by simp))

def gridPriorField (d k η) (ξ : (Fin d → Fin _) → Fin 3)
    (x) :=
  η * ∑ j, gridTensorWindow d k j x * ternaryValue 1 (ξ j)

theorem gridPriorField_continuous (d k η ξ) : Continuous (gridPriorField d k η ξ) :=
  (continuous_finsetSum _ fun j _ => ((continuous_finsetProd _ fun i _ => (gridWindow_continuous k _).comp (continuous_apply i))).mul_const _).const_mul _

theorem ternaryValue_one_abs_le (y) : |ternaryValue 1 y| ≤ 1 := by
  fin_cases y <;> norm_num [ternaryValue]

theorem gridPriorField_abs_bound (d k η) (hη : 0 ≤ η)
    (ξ x) :
    |gridPriorField d k η ξ x| ≤ 2 ^ d * η := by
  have heq : ∑ j, gridTensorWindow d k j x * ternaryValue 1 (ξ j) =
      ∑ j ∈ gridTensorActive d k x, gridTensorWindow d k j x * ternaryValue 1 (ξ j) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    grind [gridTensorWindow_eq_zero_of_not_active]
  rw [gridPriorField, abs_mul, abs_of_nonneg hη, heq]
  have hsum : |∑ j ∈ gridTensorActive d k x,
      gridTensorWindow d k j x * ternaryValue 1 (ξ j)| ≤ 2 ^ d := by
    calc
      _ ≤ _ :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ gridTensorActive d k x, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (gridTensorWindow_nonneg d k j x)]
        simpa using mul_le_mul (gridTensorWindow_le_one d k j x)
          (ternaryValue_one_abs_le _) (abs_nonneg _) (by simp)
      _ ≤ _ := by
        simp
        exact_mod_cast gridTensor_active_card d k x
  nlinarith

/-- Interpolation of a uniform oscillation bound and a scale `k` Lipschitz bound. -/
theorem scaled_lipschitz_holder_bound (s b k A r u : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 ≤ b) (hk : 0 < k) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hbounded : u ≤ A * (b / k ^ s)) (hlip : u ≤ A * (b / k ^ s) * k * r) :
    u ≤ A * b * r ^ s := by
  have hkp := Real.rpow_pos_of_pos hk s
  have hrpow : (k * r) ^ s = k ^ s * r ^ s := Real.mul_rpow hk.le hr
  have hcoef : 0 ≤ A * (b / k ^ s) := by positivity
  have heq : A * (b / k ^ s) * (k * r) ^ s = A * b * r ^ s := by
    grind
  by_cases hkr : k * r ≤ 1
  · have hsmall := Real.self_le_rpow_of_le_one (mul_nonneg hk.le hr) hkr hs1
    nlinarith
  · have hlarge := Real.one_le_rpow (le_of_lt (lt_of_not_ge hkr)) hs
    nlinarith

theorem gridPriorField_holder_bound (d k) (s b : ℝ) (hk : 1 ≤ k)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 ≤ b)
    (ξ x y) :
    |gridPriorField d k (b / k ^ s) ξ x - gridPriorField d k (b / k ^ s) ξ y| ≤
      68 * 2 ^ d * (d + 1) * b * euclideanNorm (x - y) ^ s := by
  have hη : 0 ≤ b / k ^ s := by positivity
  apply scaled_lipschitz_holder_bound s b k _ _ _ hs hs1 hb
    (by positivity) (by positivity) (Real.sqrt_nonneg _)
  · have hx := gridPriorField_abs_bound d k _ hη ξ x
    have hy := gridPriorField_abs_bound d k _ hη ξ y
    have hab : |gridPriorField d k (b / k ^ s) ξ x -
        gridPriorField d k (b / k ^ s) ξ y| ≤
          |gridPriorField d k (b / k ^ s) ξ x| + |gridPriorField d k (b / k ^ s) ξ y| :=
      by
        grind
    nlinarith [mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ d) hη]
  · have gridPriorField_lipschitz_bound (η) (hη : 0 ≤ η) : |gridPriorField d k η ξ x - gridPriorField d k η ξ y| ≤
      68 * 2 ^ d * (d + 1) * η * k * euclideanNorm (x - y) := by
      let S := gridTensorActive d k x ∪ gridTensorActive d k y
      have hcard : S.card ≤ 2 * (2 : ℝ) ^ d := by
        have hcast : (gridTensorActive d k x ∪ gridTensorActive d k y).card ≤
            2 ^ d + (2 : ℝ) ^ d := by exact_mod_cast ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (gridTensor_active_card d k x) (gridTensor_active_card d k y)))
        linarith
      have hzero j (hj : j ∉ S) :
          (gridTensorWindow d k j x - gridTensorWindow d k j y) * ternaryValue 1 (ξ j) = 0 := by
        grind [gridTensorWindow_eq_zero_of_not_active]
      have hn : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
      have hpoint j :
          |(gridTensorWindow d k j x - gridTensorWindow d k j y) * ternaryValue 1 (ξ j)| ≤
            34 * k * d * euclideanNorm (x - y) := by
        simpa using mul_le_mul ((by
          calc
            _ ≤ _ := (bounded_product_modulus Finset.univ
            (fun i => gridWindow k (j i) (x i)) (fun i => gridWindow k (j i) (y i))
            (by grind [gridWindow_nonneg, gridWindow_le_one])
            (by grind [gridWindow_nonneg, gridWindow_le_one]))
            _ ≤ _ := by
              apply Finset.sum_le_sum
              intro i _
              have gridWindow_modulus (j x y) : |gridWindow k j x - gridWindow k j y| ≤ 34 * k * |x - y| := by
                let A := Real.sqrt (gridTentEnergy k x)
                let B := Real.sqrt (gridTentEnergy k y)
                have hA := gridTentEnergy_sqrt_lower k x
                have hB := gridTentEnergy_sqrt_lower k y
                have hAp : 0 < A := by linarith
                have hBp : 0 < B := by linarith
                have hAB : 1 / 4 ≤ A * B := by nlinarith
                have hroot : |B - A| ≤ 8 * k * |x - y| := by
                  grind [gridTentEnergy_sqrt_modulus]
                have hfirst : |(gridTent k j x - gridTent k j y) / A| ≤ 2 * k * |x - y| := by
                  rw [abs_div, abs_of_pos hAp]
                  apply (div_le_iff₀ hAp).mpr
                  have htent := gridTent_modulus k j x y
                  nlinarith [mul_nonneg (Nat.cast_nonneg k) (abs_nonneg (x - y))]
                have hsecond : |gridTent k j y * (B - A) / (A * B)| ≤ 32 * k * |x - y| := by
                  rw [abs_div, abs_mul, abs_of_nonneg (gridTent_nonneg k j y), abs_of_pos (mul_pos hAp hBp)]
                  apply (div_le_iff₀ (mul_pos hAp hBp)).mpr
                  have htent := gridTent_le_one k j y
                  have habs := abs_nonneg (B - A)
                  nlinarith
                have hid : gridWindow k j x - gridWindow k j y =
                    (gridTent k j x - gridTent k j y) / A + gridTent k j y * (B - A) / (A * B) := by
                  change gridTent k j x / A - gridTent k j y / B = _
                  grind
                rw [hid]
                exact (abs_add_le _ _).trans (by linarith)
              have coordinate_abs_le_euclideanNorm (x) : |x i| ≤ euclideanNorm x := by
                have hs :=
                  Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
                have he : euclideanNorm x ^ 2 = ∑ j, x j ^ 2 := Real.sq_sqrt (by positivity)
                have hn : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
                nlinarith [sq_abs (x i)]
              exact (gridWindow_modulus _ _ _).trans
                (mul_le_mul_of_nonneg_left (coordinate_abs_le_euclideanNorm (x - y)) (by positivity))
            _ = _ := by simp; ring))
          (ternaryValue_one_abs_le _) (abs_nonneg _) (by positivity)
      have hsum : |∑ j ∈ S, (gridTensorWindow d k j x - gridTensorWindow d k j y) *
          ternaryValue 1 (ξ j)| ≤ 68 * 2 ^ d * (d + 1) * k * euclideanNorm (x - y) := by
        calc
          _ ≤ _ :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ _ :=
            Finset.sum_le_sum fun j _ => hpoint j
          _ = S.card * (34 * k * d * euclideanNorm (x - y)) := by simp
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_right hcard
              (by positivity : 0 ≤ 34 * k * d * euclideanNorm _)
            nlinarith [mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ d * k) hn]
      rw [gridPriorField, gridPriorField, ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hzero j hj,
        abs_mul, abs_of_nonneg hη]
      nlinarith
    exact gridPriorField_lipschitz_bound _ hη

/-- A support patch, defined globally through the same clamp as its window. -/
def gridPatch (d k) (j : Fin d → Fin (k + 1)) : Set (Covariate d) :=
  {x | ∀ i, |k * clampUnit (x i) - (j i).val| ≤ 1}

theorem gridPatch_measurable (d k j) :
    MeasurableSet (gridPatch d k j) := by
  have heq : gridPatch d k j = ⋂ i : Fin d, {x : Covariate d |
      |k * clampUnit (x i) - (j i).val| ≤ 1} := by
    aesop
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  apply measurableSet_le
  · have hc : Continuous fun x : Covariate d => |k * clampUnit (x i) - (j i).val| := by
      unfold clampUnit
      fun_prop
    exact hc.measurable
  fun_prop

/-- Actual uniform-design patch probability has the required volume scaling. -/
theorem gridPatch_cube_probability_bound (d k j) (hk : 0 < k) :
    (cubeVolume d).real (gridPatch d k j) ≤ (2 / k) ^ d := by
  have hkp : 0 < (k : ℝ) := by positivity
  let R := Set.univ.pi
    fun i => Icc (((j i).val - 1 : ℝ) / k) (((j i).val + 1) / k)
  have hsub : gridPatch d k j ∩ unitCube d ⊆ R := by
    intro x hx
    intro i _
    have hi := hx.1 i
    rw [clampUnit_eq _ (hx.2 i)] at hi
    constructor
    · apply (div_le_iff₀ hkp).mpr
      grind
    · apply (le_div_iff₀ hkp).mpr
      grind
  have hvol : volume R = ENNReal.ofReal ((2 / k) ^ d) := by
    rw [volume_pi, Measure.pi_pi]
    simp
    have hwidth i : ((j i).val + 1) / k - ((j i).val - 1 : ℝ) / k = 2 / k := by ring
    simp_rw [hwidth]
    simpa using (ENNReal.ofReal_pow (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hkp.le) d).symm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (by
    rw [cubeVolume, Measure.restrict_apply (gridPatch_measurable d k j), ← hvol]
    gcongr)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end

def lowSmoothnessGridExponent (d : ℕ) (s : ℝ) := 2 / (d + 4 * s)

def lowSmoothnessGrid (d) (s x : ℝ) := Nat.ceil (4 * x ^ lowSmoothnessGridExponent d s)

def lowSmoothnessAmplitude (d) (s b x : ℝ) := b / lowSmoothnessGrid d s x ^ s

theorem lowSmoothnessGridExponent_pos (hs : 0 < s) :
    0 < lowSmoothnessGridExponent d s := by
  unfold lowSmoothnessGridExponent
  positivity

theorem lowSmoothnessGrid_rounding (hs : 0 < s) (hx : 1 ≤ x) :
    4 * x ^ lowSmoothnessGridExponent d s ≤ lowSmoothnessGrid d s x ∧
      lowSmoothnessGrid d s x ≤ 5 * x ^ lowSmoothnessGridExponent d s := by
  have hbase : 1 ≤ x ^ lowSmoothnessGridExponent d s :=
    Real.one_le_rpow hx (lowSmoothnessGridExponent_pos hs).le
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 * x ^ lowSmoothnessGridExponent d s by positivity)
  use Nat.le_ceil _
  grind [lowSmoothnessGrid]

theorem lowSmoothnessGrid_ge_four (hs : 0 < s) (hx : 1 ≤ x) :
    4 ≤ lowSmoothnessGrid d s x := by
  have hbase : 1 ≤ x ^ lowSmoothnessGridExponent d s :=
    Real.one_le_rpow hx (lowSmoothnessGridExponent_pos hs).le
  have hh := (lowSmoothnessGrid_rounding (d := d) hs hx).1
  exact_mod_cast show 4 ≤ (lowSmoothnessGrid d s x : ℝ) by linarith

theorem lowSmoothnessGrid_positive (hs : 0 < s) (hx : 1 ≤ x) :
    0 < (lowSmoothnessGrid d s x : ℝ) := by
  have hh := lowSmoothnessGrid_ge_four (d := d) hs hx
  positivity

/-- The full source factor `n² eta⁴/k^d` is bounded uniformly for every `n>=1`. -/
theorem lowSmoothness_numeric_score_budget
    (hs : 0 < s) (_hb : 0 ≤ b) (hx : 1 ≤ x) :
    x ^ 2 * lowSmoothnessAmplitude d s b x ^ 4 / lowSmoothnessGrid d s x ^ d ≤ b ^ 4 := by
  have hk := lowSmoothnessGrid_positive (d := d) hs hx
  have hbudget : x ^ 2 ≤ lowSmoothnessGrid d s x ^ (d + 4 * s) := by
    have hx0 : 0 < x := by linarith
    have hden : 0 < d + 4 * s := by positivity
    have hbase : x ^ lowSmoothnessGridExponent d s ≤ lowSmoothnessGrid d s x := by
      grind [lowSmoothnessGrid_rounding]
    have hh := Real.rpow_le_rpow (by positivity) hbase hden.le
    rw [← Real.rpow_mul hx0.le] at hh
    have heq : lowSmoothnessGridExponent d s * (d + 4 * s) = 2 := by
      unfold lowSmoothnessGridExponent
      grind
    simp_all
  have hid : x ^ 2 * lowSmoothnessAmplitude d s b x ^ 4 / lowSmoothnessGrid d s x ^ d =
      b ^ 4 * (x ^ 2 / lowSmoothnessGrid d s x ^ (d + 4 * s)) := by
    unfold lowSmoothnessAmplitude
    have hp4 : (lowSmoothnessGrid d s x ^ s) ^ 4 =
        (lowSmoothnessGrid d s x : ℝ) ^ (4 * s) := by
      rw [← Real.rpow_mul_natCast hk.le]
      ring
    rw [div_pow, hp4, Real.rpow_add hk, Real.rpow_natCast]
    field_simp
  rw [hid]
  simpa using mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hbudget) (by positivity)

/-- The actual variance separation has the paper's all-sample polynomial lower rate. -/
theorem lowSmoothness_variance_separation {d : ℕ}
    (hs : 0 < s) (hx : 1 ≤ x) :
    b ^ 2 / 5 ^ (2 * s) * x ^ (-4 * s / ((d : ℝ) + 4 * s)) ≤
      lowSmoothnessAmplitude d s b x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hk := lowSmoothnessGrid_positive (d := d) hs hx
  have hupper := Real.rpow_le_rpow hk.le (lowSmoothnessGrid_rounding (d := d) hs hx).2 (show 0 ≤ 2 * s by positivity)
  rw [Real.mul_rpow (by simp) (by positivity),
    ← Real.rpow_mul hx0.le] at hupper
  have heq : lowSmoothnessGridExponent d s * (2 * s) = 4 * s / (d + 4 * s) := by
    unfold lowSmoothnessGridExponent
    ring
  rw [heq] at hupper
  have hh := div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) hupper
  have hright : lowSmoothnessAmplitude d s b x ^ 2 = b ^ 2 / lowSmoothnessGrid d s x ^ (2 * s) := by
    unfold lowSmoothnessAmplitude
    rw [div_pow, ← Real.rpow_mul_natCast hk.le]
    ring
  have hleft : b ^ 2 / (5 ^ (2 * s) * x ^ (4 * s / (d + 4 * s))) =
      b ^ 2 / 5 ^ (2 * s) * x ^ (-4 * s / (d + 4 * s)) := by
    rw [show -4 * s / (d + 4 * s) = -(4 * s / (d + 4 * s)) by ring,
      Real.rpow_neg hx0.le]
    ring
  linarith

/-- The same rounded grid balances the concrete pair-estimator variance. -/
theorem lowSmoothnessGrid_pair_variance_budget
    (hs : 0 < s) (hx : 1 ≤ x) :
    lowSmoothnessGrid d s x ^ d / x ^ 2 ≤
      5 ^ d * x ^ (-8 * s / (d + 4 * s)) := by
  have hx0 : 0 < x := by linarith
  have hupper := pow_le_pow_left₀ (lowSmoothnessGrid_positive (d := d) hs hx).le (lowSmoothnessGrid_rounding hs hx).2 d
  rw [mul_pow, ← Real.rpow_mul_natCast hx0.le] at hupper
  have heq : lowSmoothnessGridExponent d s * d - 2 = -8 * s / (d + 4 * s) := by
    unfold lowSmoothnessGridExponent
    grind
  have hid : 5 ^ d * x ^ (lowSmoothnessGridExponent d s * d) / x ^ 2 =
      5 ^ d * x ^ (-8 * s / (d + 4 * s)) := by
    rw [← Real.rpow_two, mul_div_assoc, ← Real.rpow_sub hx0, heq]
  rw [← hid]
  gcongr

theorem lowSmoothnessGrid_pair_bias_budget
    (hs : 0 < s) (hx : 1 ≤ x) :
    lowSmoothnessGrid d s x ^ (-4 * s) ≤ x ^ (-8 * s / (d + 4 * s)) := by
  have hx0 : 0 < x := by linarith
  have hbase : x ^ lowSmoothnessGridExponent d s ≤ lowSmoothnessGrid d s x := by
    grind [lowSmoothnessGrid_rounding]
  have hh := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith : -4 * s ≤ 0)
  rw [← Real.rpow_mul hx0.le] at hh
  grind [lowSmoothnessGridExponent]

def effectiveVarianceUpper (C : ModelConstants d) :=
  min C.varianceUpper (Real.sqrt C.fourthBound)

def clippedEstimator (C : ModelConstants d) (T : Estimator d n) :
    Estimator d n :=
  ⟨fun z => clip C.varianceLower (effectiveVarianceUpper C) _,
    (clip_lipschitz _ _).continuous.measurable.comp T.property⟩

/-- The bounded estimator class still quantifies all measurable statistics
with values in the effective variance interval. -/
abbrev BoundedEstimator (C : ModelConstants d) (n) :=
  {T : Estimator d n // ∀ z, T.val z ∈ Icc C.varianceLower (effectiveVarianceUpper C)}

theorem minimaxRisk_eq_inf_bounded (C : ModelConstants d) (n) :
    minimaxRisk C n = ⨅ T : BoundedEstimator C n, worstCaseRisk C T.val := by
  apply le_antisymm
  · apply le_iInf
    intro T
    exact minimaxRisk_le_worstCaseRisk C T.val
  · apply le_iInf
    intro T
    have clippedEstimator_mem_Icc (z : Fin n → Observation d) : (clippedEstimator C T).val z ∈ Icc C.varianceLower (effectiveVarianceUpper C) := clip_mem_Icc (effective_variance_interval_nondegenerate C).le
    exact (iInf_le (fun B : BoundedEstimator C n => worstCaseRisk C B.val)
      ⟨clippedEstimator C T, clippedEstimator_mem_Icc ⟩).trans
      ((by
        apply iSup_le
        intro θ
        exact ((by
          have hV := admissible_variance_effective_interval C θ.val θ.property
          apply lintegral_mono
          intro z
          apply ENNReal.ofReal_le_ofReal
          have h := clip_error_le hV.1 hV.2 (x := T.val z)
          change |clip C.varianceLower (effectiveVarianceUpper C) _ - θ.val.variance| ≤
            |T.val z - θ.val.variance| at h
          change (clip C.varianceLower _ _ - θ.val.variance) ^ 2 ≤ _
          nlinarith [sq_abs (clip C.varianceLower (effectiveVarianceUpper C) (T.val z) - θ.val.variance), sq_abs (T.val z - θ.val.variance), abs_nonneg (clip C.varianceLower (effectiveVarianceUpper C) (T.val z) - θ.val.variance)] : meanSquaredRisk (clippedEstimator C T) θ.val ≤ meanSquaredRisk T θ.val)).trans
          (le_iSup (fun θ => meanSquaredRisk T θ.val) θ)))

end NearlyMinimax
