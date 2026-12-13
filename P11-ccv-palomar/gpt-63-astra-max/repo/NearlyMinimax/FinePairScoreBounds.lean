module

public import NearlyMinimax.FinePairResponsePacket

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Exact count-two action of the genuine three source fine-pair rows.
The density selectors and the Lebesgue/field carrier are evaluated before
the single response variance correction is applied. -/

section
variable {n : ℕ} (hn : n < 2) {a b : ℝ} (ha : 0 < a) (hab : a < b) {m D : ℕ} (hm : 2 ≤ m)
  (hD : 2 ≤ D) (p ψ : Fin 2 → ℝ)

theorem densitySeparatedSym_identical_columns :
    @densitySeparatedSym _ _ 2 (fun i _ => ψ i) Finset.univ = ψ 0 * ψ 1 := by
  classical
  let e :=
    (Equiv.subtypeUnivEquiv (fun i : Fin 2 => Finset.mem_univ i)).symm
  rw [densitySeparatedSym_eq_permutation_average e]
  simp only [e, Equiv.subtypeUnivEquiv_symm_apply, Fin.prod_univ_two]
  simp [Fintype.card_perm]

include ha hab hm hD

theorem ordinaryPairDensity_action :
    densityPacketAction a b m D (fun z eps =>
      ∏ i, @localDensityReset _ a b 2 z eps p (fun i _ => ψ i) i) =
      p 0 * p 1 * ψ 0 * ψ 1 := by
  have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := rfl
  simpa only [Finset.card_univ, Fintype.card_fin, ite_true, hpow, Finset.sum_singleton,
    Fin.prod_univ_two, densitySeparatedSym_identical_columns, mul_assoc] using density_packet_product_count_selector (Finset.univ : Finset (Fin 2))
        a b ha hab 2 D (by omega) (by omega) (by simpa using hD)
        (by simpa using hm) p (B := fun i _ => ψ i)

omit hm hD
include hn

omit ha hab

end

theorem finePairTime_response_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} [NeZero d] {lo hi : ℝ} (hlo : 0 ≤ lo)
    {u v : Covariate d} (hu : u ∈ hyperplaneCube d) (hv : v ∈ hyperplaneCube d)
    (q : ℕ) (C : ℝ) (A : ι → ι → ℝ) (c : ι → ℝ) (Φ : (ι → ℝ) → ℝ) :
    (∫ e, finePairTimeFieldValue e u * finePairTimeFieldValue e v *
      responseMatrixAction q C (finePairTimeMatrix d A e) c Φ
      ∂finePairTimeFieldMeasure d lo hi) =
      (∫ T in Icc lo hi, T * Real.exp (-T * euclideanNorm (fun r => u r - v r))) *
        responseMatrixAction q C A c Φ := by
  change (∫ e, finePairTimeFieldValue e u * finePairTimeFieldValue e v *
    responseMatrixAction q C (fun i j => e.1 * A i j) c Φ
    ∂finePairTimeFieldMeasure d lo hi) = _
  simp_rw [responseMatrixAction_scalar_matrix]
  have he (e : ℝ × FinePairFieldMark d) : finePairTimeFieldValue e u * finePairTimeFieldValue e v *
      (e.1 * responseMatrixAction q C A c Φ) =
      (e.1 * (finePairTimeFieldValue e u * finePairTimeFieldValue e v)) *
        responseMatrixAction q C A c Φ := by ring
  simp_rw [he]
  rw [integral_mul_const, finePairTimeFieldValue_weighted_covariance hlo hu hv]

section SignedPacket
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Z]

section
variable {σ : Measure Z} [IsFiniteMeasure σ] {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
  {m D : ℕ} {p : Fin n → ℝ} (q : ℕ) (hm : 2 ≤ m) (hD : 2 ≤ D) (C : ℝ) (A : Z → ι → ι → ℝ)
  (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ) (c : ι → ℝ) (Φ : (ι → ℝ) → ℝ)

def finePairResponseAtomBound : ℝ :=
  ∑ h : HighResponseMarkIndex ι q,
    |Φ (coefficientReset c (highResponseMarkAtom C h).2 (highResponseMarkAtom C h).1)|

theorem finePairResponseAtomBound_le
    (h : HighResponseMarkIndex ι q) :
    |Φ (coefficientReset c (highResponseMarkAtom C h).2 (highResponseMarkAtom C h).1)| ≤
      finePairResponseAtomBound q C c Φ := by
  unfold finePairResponseAtomBound
  exact Finset.single_le_sum
    (f := fun h : HighResponseMarkIndex ι q =>
      |Φ (coefficientReset c (highResponseMarkAtom C h).2 (highResponseMarkAtom C h).1)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ h)

theorem ordinaryPairReset_measurable
    {ψ : Z → Fin n → ℝ} (hψ : ∀ i, Measurable (fun ζ => ψ ζ i))
    {z : ℝ} {eps : Fin 2 → ℝ} {i : Fin n} :
    Measurable (fun ζ => localDensityReset a b z eps p (fun i _ => ψ ζ i) i) := by
  unfold localDensityReset
  fun_prop

include ha hab

theorem ordinaryPairReset_atom_abs_le
    (hp : ∀ i, p i ∈ Icc a b)
    {ψ : Fin n → ℝ} (hψ : ∀ i, |ψ i| ≤ 1)
    {e : HighDensityMarkIndex m 2 D} (i : Fin n) :
    |localDensityReset a b (densityPacketAtom a b m 2 D e).1
      (densityPacketAtom a b m 2 D e).2 p (fun i _ => ψ i) i| ≤ b := by
  have hz := densityPacketAtom_mem a b hab.le m 2 D e
  have hh := localDensityReset_mem_interval a b ha hab 2 (by omega) hz.1 hz.2 p
    (fun i _ => ψ i) i
    (hp i) (fun _ => hψ i)
  grind

include hm hD hA hcost

theorem ordinaryPairPacket_pair_action
    (p : Fin 2 → ℝ) (hp : ∀ i, p i ∈ Icc a b) {ψ : Z → Fin 2 → ℝ}
    (hmψ : ∀ i, Measurable (fun ζ => ψ ζ i)) (hbψ : ∀ ζ i, |ψ ζ i| ≤ 1)
    (Φ : (ι → ℝ) → ℝ) :
    (∫ᵛ e, highPacketObservable a b C c
      (fun ζ z eps => ∏ i, localDensityReset a b z eps p (fun i _ => ψ ζ i) i) Φ e
      ∂<•highPacketSignedMeasure σ a b m 2 D q C A) =
      (p 0 * p 1) * (∫ ζ, ψ ζ 0 * ψ ζ 1 * responseMatrixAction q C (A ζ) c Φ ∂σ) := by
  rw [highPacketSignedMeasure_factor_integral a b C hA hcost
    (fun z eps => Finset.measurable_fun_prod _ (fun i _ => ordinaryPairReset_measurable hmψ)) (by positivity)
    (fun ζ e => finite_density_product_abs_bound (ha.trans hab).le
      (ordinaryPairReset_atom_abs_le ha hab hp (hbψ ζ))) (finePairResponseAtomBound_le q C c Φ)]
  unfold highSeparatedPacketAction
  simp_rw [densityPacketAction_mul_right, ordinaryPairDensity_action ha hab hm hD]
  have he (ζ : Z) : p 0 * p 1 * ψ ζ 0 * ψ ζ 1 * responseMatrixAction q C (A ζ) c Φ =
      (p 0 * p 1) * (ψ ζ 0 * ψ ζ 1 * responseMatrixAction q C (A ζ) c Φ) := by ring
  simp_rw [he]
  exact integral_const_mul _ _

end

variable {n : ℕ} (hn : n < 2) {σ : Measure Z} [IsFiniteMeasure σ] {a b : ℝ} (ha : 0 < a)
  (hab : a < b) (M m D q : ℕ) (hD : 1 ≤ D) (C : ℝ) (A : Z → ι → ι → ℝ)
  (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ) (c : ι → ℝ) (p : Fin n → ℝ)
  (hp : ∀ i, p i ∈ Icc a b) {ψ : Z → Fin n → ℝ} (hmψ : ∀ i, Measurable (fun ζ => ψ ζ i))
  (hbψ : ∀ ζ i, |ψ ζ i| ≤ 1) (Φ : (ι → ℝ) → ℝ)
include hn ha hab hD hA hcost hp hmψ hbψ

theorem ordinaryPairPacket_small_count :
    (∫ᵛ e, highPacketObservable a b C c
      (fun ζ z eps => ∏ i, localDensityReset a b z eps p (fun i _ => ψ ζ i) i) Φ e
      ∂<•highPacketSignedMeasure σ a b m 2 D q C A) = 0 := by
  rw [highPacketSignedMeasure_factor_integral a b C hA hcost
    (fun z eps => Finset.measurable_fun_prod _ (fun i _ => ordinaryPairReset_measurable hmψ)) (pow_nonneg (ha.trans hab).le n)
    (fun ζ e => finite_density_product_abs_bound (ha.trans hab).le
      (ordinaryPairReset_atom_abs_le ha hab hp (hbψ ζ))) (finePairResponseAtomBound_le q C c Φ)]
  unfold highSeparatedPacketAction
  have ordinaryPairDensity_action_small_count (p ψ : Fin n → ℝ) :
      densityPacketAction a b m D (fun z eps =>
        ∏ i, localDensityReset a b z eps p (fun i _ => ψ i) i) = 0 :=
    density_packet_product_zero_of_small_count Finset.univ a b ha hab 2 D
    (by omega) hD (by simpa using (show n ≤ D by omega)) (by simpa using hn) p
  simp_rw [densityPacketAction_mul_right, ordinaryPairDensity_action_small_count,
    zero_mul]
  exact integral_zero _ _

omit hD

theorem finePairPacket_small_count :
    (∫ᵛ e, finePairPacketObservable a b M q C c
      (fun ζ z eps => ∏ i, finePairDensityReset a b z eps p (ψ ζ) i) Φ e
      ∂<•finePairPacketSignedMeasure σ a b M q C A) = 0 := by
  rw [finePairPacketSignedMeasure_factor_integral σ a b M q C A hA hcost c _
    (fun z eps => Finset.measurable_fun_prod _ (fun i _ => by
      unfold finePairDensityReset
      fun_prop)) (pow_nonneg (ha.trans hab).le n) (fun ζ e => finite_density_product_abs_bound (ha.trans hab).le
      (fun i => finePairFieldReset_abs_le a b ha hab M p hp ψ hbψ (ζ,e) i))
    Φ (finePairResponseAtomBound_le q C c Φ)]
  have finePairDensity_action_small_count (p ψ : Fin n → ℝ) :
      (∫ᵛ e, (∏ i, finePairDensityReset a b e.1 e.2 p ψ i)
        ∂<•finePairDensitySignedRule a b M) = 0 := by
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · simpa only [Finset.univ_eq_empty, Finset.prod_empty] using
        finePairDensitySignedRule_mass_zero a b M
    · simpa only [Fin.prod_univ_one] using
        finePairDensitySignedRule_linear_zero a b M p (0 : Fin 1)
  simp_rw [finePairDensity_action_small_count, zero_mul]
  exact integral_zero _ _

end SignedPacket

theorem responseMatrixAction_matrix_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (C : ℝ) (A B : ι → ι → ℝ) (c : ι → ℝ) (Φ : (ι → ℝ) → ℝ) :
    responseMatrixAction q C (fun i j => A i j + B i j) c Φ =
      responseMatrixAction q C A c Φ + responseMatrixAction q C B c Φ := by
  simp only [responseMatrixAction_entry_sum, add_mul, Finset.sum_add_distrib]

section ActualRows
variable {d F : ℕ} [NeZero d]

section
variable {n : ℕ} (ad bd T0 N : ℝ) (M D q : ℕ) (C : ℝ) (U : Fin n → Covariate d)
  (p : Fin n → ℝ) (c : HighFrameIndex d F → ℝ) (Φ : (HighFrameIndex d F → ℝ) → ℝ)

def finePairUnitFirstAction : ℝ :=
  ∫ᵛ e, highPacketObservable ad bd C c
    (fun _ z eps => ∏ i, localDensityReset ad bd z eps p (fun _ _ => 1) i) Φ e
    ∂<•highPacketSignedMeasure (Measure.dirac ()) ad bd D 2 D q C (fun _ => finePairUnitMatrix d F)

def finePairCoarseFirstAction : ℝ :=
  ∫ᵛ e, highPacketObservable ad bd C c
    (fun ζ z eps => ∏ i, localDensityReset ad bd z eps p
      (fun i _ => finePairTimeFieldValue ζ (U i)) i) Φ e
    ∂<•highPacketSignedMeasure (finePairTimeFieldMeasure d 0 T0) ad bd D 2 D q C
      (finePairTimeMatrix d (finePairDistanceMatrix d F))

def finePairFineFirstAction : ℝ :=
  ∫ᵛ e, finePairPacketObservable ad bd M q C c
    (fun ζ z eps => ∏ i, finePairDensityReset ad bd z eps p
      (fun i => finePairTimeFieldValue ζ (U i)) i) Φ e
    ∂<•finePairPacketSignedMeasure (finePairTimeFieldMeasure d T0 N) ad bd M q C
      (finePairTimeMatrix d (finePairDistanceMatrix d F))

def finePairThreeRowFirstAction (M q : ℕ) (C : ℝ)
    (U : Fin n → Covariate d) (p : Fin n → ℝ) (c : HighFrameIndex d F → ℝ)
    (Φ : (HighFrameIndex d F → ℝ) → ℝ) : ℝ :=
  finePairUnitFirstAction ad bd D q C p c Φ + finePairCoarseFirstAction ad bd T0 D q C U p c Φ +
    finePairFineFirstAction ad bd T0 N M q C U p c Φ

end

section
variable (ad bd T0 : ℝ) (ha : 0 < ad) (hab : ad < bd) (D q : ℕ) (hD : 2 ≤ D) (C : ℝ)
  (U : Fin 2 → Covariate d) (hU : ∀ i, U i ∈ hyperplaneCube d) (p : Fin 2 → ℝ)
  (hp : ∀ i, p i ∈ Icc ad bd) (c : HighFrameIndex d F → ℝ)
  (Φ : (HighFrameIndex d F → ℝ) → ℝ)
include ha hab hD hp

include hU

end

section
variable (hF : 3 ≤ F) {ad bd T0 N : ℝ} (ha : 0 < ad) (hab : ad < bd) (hT0 : 0 ≤ T0)
  (hN : T0 ≤ N) {D M q : ℕ} (hD : 2 ≤ D) (hM : 2 ≤ M) (hq : 2 ≤ q) (C a V η : ℝ)
  (hC : C ≠ 0) {U : Fin 2 → Covariate d} (hU : ∀ i, U i ∈ hyperplaneCube d)
  {p : Fin 2 → ℝ} (hp : ∀ i, p i ∈ Icc ad bd) (g w : Fin 2 → ℝ)
  (c : HighFrameIndex d F → ℝ) (Φ : (HighFrameIndex d F → ℝ) → ℝ)
include ha hab hT0 hM hU hp

include hN hD

theorem finePairThreeRowFirstAction_pair :
    finePairThreeRowFirstAction ad bd T0 N D M q C U p c Φ = (p 0 * p 1) *
      responseMatrixAction q C
        (finePairCombinedMatrix d F (pairLaplaceKernel N (exactEuclideanDistance (U 0) (U 1)))) c Φ := by
  have finePairUnitFirstAction_pair :
      finePairUnitFirstAction ad bd D q C p c Φ =
        p 0 * p 1 * responseMatrixAction q C (finePairUnitMatrix d F) c Φ := by
    rw [finePairUnitFirstAction, ordinaryPairPacket_pair_action ha hab q hD hD C
      (fun _ => finePairUnitMatrix d F) (fun _ _ => measurable_const)
      (integrable_const _) c p hp (fun _ => measurable_const) (by simp)]
    simp
  have finePairCoarseFirstAction_pair :
      finePairCoarseFirstAction ad bd T0 D q C U p c Φ = (p 0 * p 1) *
        ((∫ T in Icc 0 T0, T * Real.exp (-T * euclideanNorm (fun r => U 0 r - U 1 r))) *
          responseMatrixAction q C (finePairDistanceMatrix d F) c Φ) := by
    rw [finePairCoarseFirstAction, @ordinaryPairPacket_pair_action _ _ _ _ _ _ _ _ _ ad bd ha hab D D q hD hD C
      _ (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 T0 _)
      c p hp (fun ζ i => finePairTimeFieldValue ζ (U i))
      (fun i => (boundedHyperplaneFieldValue_section_measurable (U i)).comp measurable_snd)
      (fun ζ i => (finePairTimeFieldValue_abs ζ (U i)).le),
        finePairTime_response_integral (le_refl 0) (hU 0) (hU 1)]
  have finePairFineFirstAction_pair :
      finePairFineFirstAction ad bd T0 N M q C U p c Φ = (p 0 * p 1) *
        ((∫ T in Icc T0 N, T * Real.exp (-T * euclideanNorm (fun r => U 0 r - U 1 r))) *
          responseMatrixAction q C (finePairDistanceMatrix d F) c Φ) := by
    unfold finePairFineFirstAction
    simp only [Fin.prod_univ_two]
    rw [finePairPacketSignedMeasure_pair_action _ ad bd ha hab M q hM C
      _ (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T0 N _)
      c p hp (fun ζ i => finePairTimeFieldValue ζ (U i))
      (fun i => (boundedHyperplaneFieldValue_section_measurable (U i)).comp measurable_snd)
      (fun ζ i => (finePairTimeFieldValue_abs ζ (U i)).le) 0 1
      Φ (finePairResponseAtomBound q C c Φ) (finePairResponseAtomBound_le q C c Φ),
        finePairTime_response_integral hT0 (hU 0) (hU 1)]
  rw [finePairThreeRowFirstAction, finePairUnitFirstAction_pair,
    finePairCoarseFirstAction_pair,
    finePairFineFirstAction_pair]
  change _ = (p 0 * p 1) * responseMatrixAction q C
    (fun i j => finePairUnitMatrix d F i j +
      pairLaplaceKernel N (exactEuclideanDistance (U 0) (U 1)) * finePairDistanceMatrix d F i j) c Φ
  rw [responseMatrixAction_matrix_add, responseMatrixAction_scalar_matrix,
      exactEuclideanDistance_eq_euclideanNorm]
  let r' := euclideanNorm (fun r => U 0 r - U 1 r)
  have hsplit :
      (∫ T in Icc 0 T0, T * Real.exp (-(T*r'))) +
        (∫ T in Icc T0 N, T * Real.exp (-(T*r'))) = pairLaplaceKernel N r' := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT0, ← intervalIntegral.integral_of_le hN]
    exact intervalIntegral.integral_add_adjacent_intervals
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
  grind

include hF hq hC

theorem finePairThreeRow_count_two_numerator
    (y : Fin 2 → Fin 3) :
    finePairThreeRowFirstAction ad bd T0 N D M q C U p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
      η^2 * (p 0 * p 1) * ∑ i, (w i)^2 *
        highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i =
      η^2 * w 0 * w 1 * p 0 * p 1 *
        ((1 + N * exactEuclideanDistance (U 0) (U 1)) *
          Real.exp (-(N * exactEuclideanDistance (U 0) (U 1)))) *
        ternaryMeanDerivative a (coefficientRegression η g w (fun i => highFrameFeature (U i)) c 0) (y 0) *
        ternaryMeanDerivative a (coefficientRegression η g w (fun i => highFrameFeature (U i)) c 1) (y 1) := by
  let W := pairLaplaceKernel N (exactEuclideanDistance (U 0) (U 1))
  have finePairResponseCountTwo_numerator :
      (p 0 * p 1) * responseMatrixAction q C (finePairCombinedMatrix d F W) c
        (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
        η ^ 2 * (p 0 * p 1) * ∑ i, (w i) ^ 2 *
          highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i =
        η ^ 2 * w 0 * w 1 * p 0 * p 1 *
          (1 - W * spatialSquaredDistance (U 0) (U 1)) *
          ternaryMeanDerivative a (coefficientRegression η g w (fun i => highFrameFeature (U i)) c 0) (y 0) *
          ternaryMeanDerivative a (coefficientRegression η g w (fun i => highFrameFeature (U i)) c 1) (y 1) := by
    rw [high_response_matrix_two_general hq hC
      (finePairCombinedMatrix_symmetric d F W), Fin.sum_univ_two]
    simp only [finePairCombinedMatrix_kernel hF, spatialSquaredDistance, sub_self,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero, mul_zero, sub_zero, mul_one]
    ring
  rw [finePairThreeRowFirstAction_pair ha hab hT0 hN hD hM C hU hp,
    finePairResponseCountTwo_numerator]
  have hr : 0 ≤ exactEuclideanDistance (U 0) (U 1) := Real.sqrt_nonneg _
  have hsq : (exactEuclideanDistance (U 0) (U 1))^2 = spatialSquaredDistance (U 0) (U 1) :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [← hsq, mul_comm (pairLaplaceKernel _ _), pairLaplaceKernel_defect hr]

end

theorem finePairThreeRowFirstAction_small_count {n : ℕ} (hn : n < 2)
    {ad bd T0 N : ℝ} (ha : 0 < ad) (hab : ad < bd) {D M q : ℕ} (hD : 1 ≤ D)
    {C : ℝ} {U : Fin n → Covariate d} {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd)
    {c : HighFrameIndex d F → ℝ} (Φ : (HighFrameIndex d F → ℝ) → ℝ) :
    finePairThreeRowFirstAction ad bd T0 N D M q C U p c Φ = 0 := by
  have hunit : finePairUnitFirstAction ad bd D q C p c Φ = 0 := ordinaryPairPacket_small_count hn ha hab D D q hD C
      (fun _ => finePairUnitMatrix d F) (fun _ _ => measurable_const) (integrable_const _) c p hp (fun _ => measurable_const) (by simp) Φ
  have hcoarse : finePairCoarseFirstAction ad bd T0 D q C U p c Φ = 0 := ordinaryPairPacket_small_count hn ha hab D D q hD C _
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 T0 _) c p hp
      (fun i => (boundedHyperplaneFieldValue_section_measurable (U i)).comp measurable_snd)
      (fun ζ i => (finePairTimeFieldValue_abs ζ (U i)).le) Φ
  have hfine : finePairFineFirstAction ad bd T0 N M q C U p c Φ = 0 := finePairPacket_small_count hn ha hab M q C _
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T0 N _) c p hp
      (fun i => (boundedHyperplaneFieldValue_section_measurable (U i)).comp measurable_snd)
      (fun ζ i => (finePairTimeFieldValue_abs ζ (U i)).le) Φ
  simp only [finePairThreeRowFirstAction, hunit, hcoarse, hfine, add_zero]

end ActualRows
end

section
/-! Genuine even-subset expansion of the fine density/response row.
The time-weighted field moments are integrals of the actual hyperplane law. -/

attribute [local instance] Classical.propDecidable

section
variable {d n : ℕ} (lo hi : ℝ) (U : Fin n → Covariate d) (S : Finset (Fin n)) (j : ℕ)

def finePairEvenSelector : ℝ := if j = 0 then 0 else if Even j then 1 else 0

theorem finePairEvenSelector_split :
    finePairEvenSelector j = (if j = 2 then 1 else 0) +
      (if 4 ≤ j ∧ Even j then 1 else 0) := by
  by_cases hj0 : j = 0
  · simp [finePairEvenSelector, hj0]
  by_cases hj2 : j = 2
  · simp [finePairEvenSelector, hj2]
  by_cases hj : Even j
  · have hj4 : 4 ≤ j := by grind
    simp [finePairEvenSelector, hj0, hj2, hj, hj4]
  · simp [finePairEvenSelector, hj0, hj2, hj]

theorem finePairTimeField_product_measurable :
    Measurable (fun e : ℝ × FinePairFieldMark d => ∏ i ∈ S, finePairTimeFieldValue e (U i)) :=
  Finset.measurable_fun_prod S (fun i _ =>
    (boundedHyperplaneFieldValue_section_measurable (U i)).comp measurable_snd)

theorem finePairTimeField_product_abs
    (e : ℝ × FinePairFieldMark d) :
    |∏ i ∈ S, finePairTimeFieldValue e (U i)| = 1 := by
  rw [Finset.abs_prod]
  simp only [finePairTimeFieldValue_abs, Finset.prod_const_one]

def finePairTimeSubsetMoment : ℝ :=
  ∫ e : ℝ × FinePairFieldMark d,
    e.1 * (∏ i ∈ S, finePairTimeFieldValue e (U i)) ∂finePairTimeFieldMeasure d lo hi

theorem finePairTimeSubsetMoment_actual [NeZero d]
    (lo hi : ℝ) (U : Fin n → Covariate d) (S : Finset (Fin n)) :
    finePairTimeSubsetMoment lo hi U S =
      ∫ T in Icc lo hi, T * (∫ z, ∏ i ∈ S, boundedHyperplaneFieldValue z (U i)
        ∂boundedHyperplaneFieldLaw d T) := by
  rw [finePairTimeSubsetMoment, finePairTimeFieldMeasure_integral
    (
      (finePairTimeFieldMeasure_fst_integrable d lo hi).mul_bdd (c := 1)
        (finePairTimeField_product_measurable U S).aestronglyMeasurable
        (Filter.Eventually.of_forall fun e => by
          rw [Real.norm_eq_abs, finePairTimeField_product_abs]))]
  simp only [finePairTimeFieldValue, integral_const_mul]

end

section Generic
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Z]

theorem finePairPacket_even_subset_expansion {n : ℕ}
    {σ : Measure Z} [IsFiniteMeasure σ] {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {M q : ℕ} {C : ℝ} (A : Z → ι → ι → ℝ)
    (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
    (hcost : Integrable (separatedMatrixCost A) σ) {c : ι → ℝ}
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc a b) (ψ : Z → Fin n → ℝ)
    (hmψ : ∀ i, Measurable (fun ζ => ψ ζ i)) (hbψ : ∀ ζ i, |ψ ζ i| ≤ 1)
    (Φ : (ι → ℝ) → ℝ) :
    (∫ᵛ e, finePairPacketObservable a b M q C c
      (fun ζ z eps => ∏ i, finePairDensityReset a b z eps p (ψ ζ) i) Φ e
      ∂<•finePairPacketSignedMeasure σ a b M q C A) =
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
        finePairCountCoefficient a b M n W.card * (∏ i ∈ W, p i) * finePairEvenSelector W.card *
          (∫ ζ, (∏ i ∈ W, ψ ζ i) * responseMatrixAction q C (A ζ) c Φ ∂σ) := by
  rw [finePairPacketSignedMeasure_factor_integral σ a b M q C A hA hcost c _
    (fun z eps => Finset.measurable_fun_prod _ (fun i _ => by
      unfold finePairDensityReset
      fun_prop))
    (L := b^n) (pow_nonneg (ha.trans hab).le n) (fun ζ e =>
      @finite_density_product_abs_bound _ _ b (ha.trans hab).le
        (fun i => finePairFieldReset_abs_le a b ha hab M p hp ψ hbψ (ζ,e) i))
    Φ (R := finePairResponseAtomBound q C c Φ) (finePairResponseAtomBound_le q C c Φ)]
  have hi (W : Finset (Fin n)) :
      Integrable (fun ζ => (∏ i ∈ W, ψ ζ i) * responseMatrixAction q C (A ζ) c Φ) σ := by
    apply (responseMatrixAction_integrable σ q C (A := A) (separatedMatrix_entry_integrable σ A hA hcost) c Φ).bdd_mul (c := 1)
      (Finset.measurable_fun_prod W (fun i _ => hmψ i)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ζ => by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hbψ ζ i)).trans_eq
        (Finset.prod_const_one)
  have hsubset (ζ : Z) :
      (∫ᵛ e, (∏ i, finePairDensityReset a b e.1 e.2 p (ψ ζ) i)
        ∂<•finePairDensitySignedRule a b M) =
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
        finePairCountCoefficient a b M n W.card * ((∏ i ∈ W, p i) * ∏ i ∈ W, ψ ζ i) *
          finePairEvenSelector W.card := by
    simpa only [Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, finePairEvenSelector] using
      finePairDensitySignedRule_product_expansion Finset.univ p (ψ ζ)
  simp_rw [hsubset]
  have he (W : Finset (Fin n)) (ζ : Z) :
      finePairCountCoefficient a b M n W.card * ((∏ i ∈ W, p i) * ∏ i ∈ W, ψ ζ i) *
        finePairEvenSelector W.card * responseMatrixAction q C (A ζ) c Φ =
      (finePairCountCoefficient a b M n W.card * (∏ i ∈ W, p i) * finePairEvenSelector W.card) *
        ((∏ i ∈ W, ψ ζ i) * responseMatrixAction q C (A ζ) c Φ) := by ring
  simp_rw [Finset.sum_mul, he]
  rw [integral_finsetSum _ (fun W _ => (hi W).const_mul _)]
  simp only [integral_const_mul]

end Generic

variable {d n F : ℕ} (ad bd T0 N : ℝ) (ha : 0 < ad) (hab : ad < bd) (M q : ℕ) (hn : 3 ≤ n)
  (hM : n ≤ M) (C : ℝ) (U : Fin n → Covariate d) (p : Fin n → ℝ)
  (c : HighFrameIndex d F → ℝ) (Φ : (HighFrameIndex d F → ℝ) → ℝ)

def finePairPairAliasAction : ℝ :=
  ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
    finePairCountCoefficient ad bd M n W.card * (∏ i ∈ W, p i) * (if W.card = 2 then 1 else 0) *
      finePairTimeSubsetMoment T0 N U W * responseMatrixAction q C (finePairDistanceMatrix d F) c Φ

def finePairEvenFieldAction : ℝ :=
  ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
    finePairCountCoefficient ad bd M n W.card * (∏ i ∈ W, p i) *
      (if 4 ≤ W.card ∧ Even W.card then 1 else 0) *
        finePairTimeSubsetMoment T0 N U W * responseMatrixAction q C (finePairDistanceMatrix d F) c Φ

theorem finePairFineFirstAction_alias_even_field [NeZero d]
    {ad bd T0 N : ℝ} (ha : 0 < ad) (hab : ad < bd) {M q : ℕ} {C : ℝ}
    {U : Fin n → Covariate d} {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd)
    {c : HighFrameIndex d F → ℝ} {Φ : (HighFrameIndex d F → ℝ) → ℝ} :
    finePairFineFirstAction ad bd T0 N M q C U p c Φ =
      finePairPairAliasAction ad bd T0 N M q C U p c Φ +
        finePairEvenFieldAction ad bd T0 N M q C U p c Φ := by
  have finePairFineFirstAction_even_subset_expansion :
      finePairFineFirstAction ad bd T0 N M q C U p c Φ =
        ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
          finePairCountCoefficient ad bd M n W.card * (∏ i ∈ W, p i) * finePairEvenSelector W.card *
            finePairTimeSubsetMoment T0 N U W * responseMatrixAction q C (finePairDistanceMatrix d F) c Φ := by
    rw [finePairFineFirstAction, finePairPacket_even_subset_expansion ha hab _
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T0 N _) hp (fun ζ i => finePairTimeFieldValue ζ (U i))
      (fun i => (boundedHyperplaneFieldValue_section_measurable (U i)).comp measurable_snd)
      (fun ζ i => (finePairTimeFieldValue_abs ζ (U i)).le)]
    apply Finset.sum_congr rfl
    intro W _
    change _ * (∫ e : ℝ × FinePairFieldMark d, (∏ i ∈ W, finePairTimeFieldValue e (U i)) *
      responseMatrixAction q C (fun i j => e.1 * finePairDistanceMatrix d F i j) c Φ
      ∂finePairTimeFieldMeasure d T0 N) = _
    simp_rw [responseMatrixAction_scalar_matrix]
    have he (e : ℝ × FinePairFieldMark d) :
        (∏ i ∈ W, finePairTimeFieldValue e (U i)) *
          (e.1 * responseMatrixAction q C (finePairDistanceMatrix d F) c Φ) =
        (e.1 * (∏ i ∈ W, finePairTimeFieldValue e (U i))) *
          responseMatrixAction q C (finePairDistanceMatrix d F) c Φ := by ring
    simp_rw [he]
    rw [integral_mul_const]
    unfold finePairTimeSubsetMoment
    ring
  rw [finePairFineFirstAction_even_subset_expansion]
  simp only [finePairEvenSelector_split, finePairPairAliasAction, finePairEvenFieldAction,
    mul_add, add_mul, Finset.sum_add_distrib]

include ha hab hn hM

theorem finePairPairAliasAction_zero_selected_count :
    finePairPairAliasAction ad bd T0 N M q C U p c Φ = 0 := by
  unfold finePairPairAliasAction
  apply Finset.sum_eq_zero
  intro W _
  by_cases hW : W.card = 2
  · rw [hW, (show finePairCountCoefficient ad bd M n 2 = if n = 2 then 1 else 0 by
      rw [finePairCountCoefficient_two ad bd ha hab]
      exact densityCountCoefficient_exact ad bd ha hab M (by omega) (by omega) hM)]
    simp [show n ≠ 2 by omega]
  simp [*]
end

/-! Uniform all-count response and density-coefficient bounds for the true
fine-pair row. The dependence on the exterior degree remains explicit. -/

def finePairResponseActionBudget (d q : ℕ) (C a ρ : ℝ) : ℝ :=
  (512 * d * C^2) * (∑ j : Fin (2*q+2), |responseWeight j|) * highSeparatedDerivativeBudget a ρ

section
variable (ad bd : ℝ) (hbd : 0 ≤ bd) (M n : ℕ)

def finePairDensityCoefficientBudget : ℝ :=
  |finePairDensityPrefactor ad bd| * bd^n *
    Real.cosh ((M+2 : ℕ) * exteriorTau ((ad+bd)/(bd-ad)))

include hbd

theorem finePairDensityCoefficientBudget_nonneg :
    0 ≤ finePairDensityCoefficientBudget ad bd M n := by
  unfold finePairDensityCoefficientBudget
  positivity

end

theorem finePairCountCoefficient_product_bound {n : ℕ}
    {ad bd : ℝ} (ha : 0 < ad) (hab : ad < bd) {M : ℕ}
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd) {S : Finset (Fin n)} :
    |finePairCountCoefficient ad bd M n S.card * (∏ i ∈ S, p i)| ≤
      finePairDensityCoefficientBudget ad bd M n := by
  have hb := ha.trans hab
  have hprod : |∏ i ∈ S, p i| ≤ bd^S.card := by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)).trans_eq
      (Finset.prod_const _)
    grind
  have hr0 : 0 ≤ (bd-ad)/(4*bd) := div_nonneg (sub_nonneg.mpr hab.le) (by positivity)
  have hr1 : (bd-ad)/(4*bd) ≤ 1 := by
    bound
  have hcoeff :
      |finePairCountCoefficient ad bd M n S.card| ≤
        |finePairDensityPrefactor ad bd| * (bd ^ (n - S.card) * ((bd - ad) / (4 * bd)) ^ S.card) *
          Real.cosh ((M + 2 : ℕ) * exteriorTau ((ad + bd) / (bd - ad))) := by
    have hb := ha.trans hab
    have hterm (h : Fin (M + 3)) :
        |exteriorNode ad bd (M + 2) h ^ (n - S.card) *
          (densityMargin ad bd (exteriorNode ad bd (M + 2) h) / bd) ^ S.card| ≤
        bd ^ (n - S.card) * ((bd - ad) / (4 * bd)) ^ S.card := by
      have hz := exteriorNode_mem ad bd hab.le (i := h)
      have ht := densityMargin_bounds hab _ hz
      have htle : densityMargin ad bd (exteriorNode ad bd (M + 2) h) / bd ≤ (bd - ad) / (4 * bd) :=
        (div_le_div_of_nonneg_right ht.2.2.2 hb.le).trans_eq (by ring)
      rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (ha.le.trans hz.1), abs_of_nonneg
        (div_nonneg ht.1 hb.le)]
      bound
    unfold finePairCountCoefficient
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans
    calc
      _ ≤ |finePairDensityPrefactor ad bd| *
          ∑ h : Fin (M + 3), |exteriorWeight ad bd h| *
            (bd ^ (n - S.card) * ((bd - ad) / (4 * bd)) ^ S.card) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply Finset.sum_le_sum
        intro h _
        rw [abs_mul]
        bound
      _ = _ := by
        rw [← Finset.sum_mul, exterior_rule_variation ha hab (by omega)]
        ring
  have he : |finePairDensityPrefactor ad bd| *
      (bd^(n-S.card) * ((bd-ad)/(4*bd))^S.card) *
      Real.cosh ((M+2 : ℕ)*exteriorTau ((ad+bd)/(bd-ad))) * bd^S.card =
      finePairDensityCoefficientBudget ad bd M n * ((bd-ad)/(4*bd))^S.card := by
    unfold finePairDensityCoefficientBudget
    have hpow : bd^(n-S.card) * bd^S.card = bd^n := by
      rw [← pow_add, Nat.sub_add_cancel (by simpa using Finset.card_le_univ S)]
    grind
  rw [abs_mul]
  apply (mul_le_mul hcoeff hprod (abs_nonneg _) (by positivity)).trans
  rw [he]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1)
    (finePairDensityCoefficientBudget_nonneg ad bd hb.le M n)).trans_eq (mul_one _)

section
/-! Bounds on the actual pair alias and even-field remainder. The response
cap follows from the genuine finite response packet and chart frame. -/

attribute [local instance] Classical.propDecidable

theorem fine_pair_filtered_sum_abs_bound {I : Type*} {s : Finset I} {P : I → Prop} [DecidablePred P]
    {c H : I → ℝ} {R B K : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i ∈ s, |c i| ≤ B) (hR : |R| ≤ K) :
    |∑ i ∈ s, c i * (if P i then 1 else 0) * H i * R| ≤
      B*K * ∑ i ∈ s, if P i then |H i| else 0 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hP : P i
  · simp only [if_pos hP, mul_one]
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul (hc i hi) hR (abs_nonneg _) hB) (abs_nonneg _))
    rw [abs_mul, abs_mul]; ring
  simp [*]

section Actual
variable {d n F : ℕ}

variable (ad bd T0 N : ℝ) (haD : 0 < ad) (hab : ad < bd) (M q : ℕ) (hn : 1 ≤ n)
  {C a V η ρ : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ/2)
  {U : Fin n → Covariate d} (hU : ∀ i l, |U i l| ≤ 2) {p g w : Fin n → ℝ}
  (hpD : ∀ i, p i ∈ Icc ad bd) {c : HighFrameIndex d F → ℝ} (y : Fin n → Fin 3)
  (hc : ∑ γ, |c γ| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
  (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y)
include hn hC ha hη hρ hηρ hU hc hg hw hp

theorem finePairDistance_response_bound_of_chart :
    |responseMatrixAction q C (finePairDistanceMatrix d F) c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y)| ≤
        finePairResponseActionBudget d q C a ρ * (n : ℝ)^2 * η^2 :=
  by
    have hnonneg : 0 ≤ (∑ j : Fin (2*q+2), |responseWeight j|) *
        (4 * (((2*ρ+a)/a^2)^2 + 2/a^2) * (n : ℝ)^2 * η^2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (finePairDistanceMatrix_l1_le d F) (by positivity : (0 : ℝ) ≤ 2*C^2)) hnonneg
    exact ((high_response_matrix_all_count_bound q hn (lt_of_lt_of_le zero_lt_one hC) ha hη hρ hηρ y hc hg hw
          (fun v hv i => highFrameProfile_abs_le_one hC (hU i) hv) hp).trans hmul).trans_eq (by
      unfold finePairResponseActionBudget highSeparatedDerivativeBudget
      ring)

include haD hab hpD

theorem finePairPairAliasAction_abs_bound_of_chart :
    |finePairPairAliasAction ad bd T0 N M q C U p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y)| ≤
      finePairDensityCoefficientBudget ad bd M n *
        (finePairResponseActionBudget d q C a ρ * (n : ℝ)^2 * η^2) *
          ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
            if W.card = 2 then |finePairTimeSubsetMoment T0 N U W| else 0 := by
  unfold finePairPairAliasAction
  exact fine_pair_filtered_sum_abs_bound
    (finePairDensityCoefficientBudget_nonneg ad bd (haD.trans hab).le M n)
    (fun W _ => finePairCountCoefficient_product_bound haD hab hpD)
    (finePairDistance_response_bound_of_chart q hn hC ha hη hρ hηρ hU y hc hg hw hp)

end Actual
end

/-! Spatial square bounds for the genuine count-two three-row numerator. -/

def finePairDistanceFactor {d : ℕ} (N : ℝ) (x y : Covariate d) : ℝ :=
  (1 + N * exactEuclideanDistance x y) * Real.exp (-(N * exactEuclideanDistance x y))

section
variable {d : ℕ} (hd : 0 < d) {N : ℝ} (hN : 0 ≤ N) {x y : Covariate d}
include hN in
theorem finePairDistanceFactor_nonneg :
    0 ≤ finePairDistanceFactor N x y := by
  unfold finePairDistanceFactor
  exact mul_nonneg (by have h := exactEuclideanDistance_nonneg x y; positivity) (Real.exp_pos _).le

include hN in
theorem finePairDistanceFactor_square_absorption :
    (finePairDistanceFactor N x y)^2 ≤ 6 * Real.exp (-(N * exactEuclideanDistance x y)) := by
  unfold finePairDistanceFactor
  rw [mul_pow, ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  have he : (2 : ℝ) * -(N * exactEuclideanDistance x y) = -(2 * (N * exactEuclideanDistance x y)) := by ring
  rw [he]
  exact pair_defect_exponential_absorption
    (mul_nonneg hN (exactEuclideanDistance_nonneg x y))

theorem finePairDistanceFactor_square_integrable (hN : 0 < N) :
    Integrable (fun xy : Covariate d × Covariate d => (finePairDistanceFactor N xy.1 xy.2)^2)
      ((volume.restrict (spatialPatchBox d)).prod (volume.restrict (spatialPatchBox d))) := by
  have finePairDistanceFactor_measurable :
      Measurable (fun xy : Covariate d × Covariate d => finePairDistanceFactor N xy.1 xy.2) := by
    unfold finePairDistanceFactor
    exact ((continuous_const.add (exactEuclideanDistance_continuous.const_mul N)).mul
      (exactEuclideanDistance_continuous.const_mul N |>.neg |>.rexp)).measurable
  apply ((Integrable.of_bound
      (exactEuclideanDistance_continuous.const_mul N |>.neg |>.rexp).measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun xy => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg hN.le (exactEuclideanDistance_nonneg _ _))))).const_mul 6).mono' (finePairDistanceFactor_measurable.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun xy => by
    rw [Real.norm_eq_abs, abs_sq]
    exact finePairDistanceFactor_square_absorption hN.le

include hd

theorem finePairDistanceFactor_square_integral_le (hN : 0 < N) :
    (∫ xy : Covariate d × Covariate d, (finePairDistanceFactor N xy.1 xy.2)^2
      ∂(volume.restrict (spatialPatchBox d)).prod (volume.restrict (spatialPatchBox d))) ≤
      6 * (2 : ℝ)^d * spatialExponentialConstant d / N^d := by
  have he : Integrable (fun xy : Covariate d × Covariate d =>
      Real.exp (-(N * exactEuclideanDistance xy.1 xy.2)))
      ((volume.restrict (spatialPatchBox d)).prod (volume.restrict (spatialPatchBox d))) :=
    Integrable.of_bound
      (exactEuclideanDistance_continuous.const_mul N |>.neg |>.rexp).measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun xy => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg hN.le (exactEuclideanDistance_nonneg _ _))))
  have hi := integral_mono (finePairDistanceFactor_square_integrable hN) (he.const_mul 6)
    (fun xy => finePairDistanceFactor_square_absorption hN.le)
  rw [integral_const_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left (by
      simpa only [spatialPatchBox_real_volume] using exactEuclideanDistance_pair_exponential_integral_le hd hN
        (spatialPatchBox d) (by rw [spatialPatchBox_volume]; finiteness))
    (by norm_num : (0 : ℝ) ≤ 6)).trans_eq (by ring))

end

variable {d F : ℕ} [NeZero d] (hF : 3 ≤ F) (ad bd T0 N : ℝ) (haD : 0 < ad) (hab : ad < bd)
  (hT0 : 0 ≤ T0) (hN : T0 ≤ N) (D M q : ℕ) (hD : 2 ≤ D) (hM : 2 ≤ M) (hq : 2 ≤ q)
  (C a V η ρ : ℝ) (hC : C ≠ 0) (ha : 0 < a) (hρ : 0 ≤ ρ) (U : Fin 2 → Covariate d)
  (hU : ∀ i, U i ∈ hyperplaneCube d) (p g w : Fin 2 → ℝ) (hp : ∀ i, p i ∈ Icc ad bd)
  (hw : ∀ i, |w i| ≤ 1) (c : HighFrameIndex d F → ℝ)
  (hf : ∀ i, |coefficientRegression η g w (fun i => highFrameFeature (U i)) c i| ≤ ρ)
  (y : Fin 2 → Fin 3)

def finePairCountTwoRawNumerator : ℝ :=
  finePairThreeRowFirstAction ad bd T0 N D M q C U p c
    (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
    η^2 * (p 0 * p 1) * ∑ i, (w i)^2 *
      highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i

theorem fine_pair_scalar_product_abs_le {b L d w0 w1 p0 p1 m0 m1 : ℝ}
    (hb : 0 ≤ b) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hw0 : |w0| ≤ 1) (hw1 : |w1| ≤ 1) (hp0 : |p0| ≤ b) (hp1 : |p1| ≤ b)
    (hm0 : |m0| ≤ L) (hm1 : |m1| ≤ L) :
    |η^2 * w0 * w1 * p0 * p1 * d * m0 * m1| ≤ η^2 * b^2 * L^2 * d := by
  have hw : |w0*w1| ≤ 1 := by
    rw [abs_mul]
    bound
  have hp : |p0*p1| ≤ b^2 := by
    rw [abs_mul, pow_two]
    gcongr
  have hm : |m0*m1| ≤ L^2 := by
    rw [abs_mul, pow_two]
    gcongr
  have hs := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul hw hp (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)) hm
      (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 1 * b^2)) (mul_nonneg (sq_nonneg η) hd)
  refine Eq.trans_le ?_ <| LE.le.trans_eq hs ?_
  · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_sq, abs_of_nonneg hd]
    grind
  · ring

include hF haD hab hT0 hN hD hM hq hC ha hρ hU hp hw hf

theorem finePairCountTwoRawNumerator_sum_square_le :
    (∑ y : Fin 2 → Fin 3,
      (finePairCountTwoRawNumerator ad bd T0 N D M q C a V η U p g w c y)^2) ≤
      9 * (η^2 * bd^2 * ((2*ρ+a)/a^2)^2)^2 * (finePairDistanceFactor N (U 0) (U 1))^2 := by
  have hy (y : Fin 2 → Fin 3) :
      (finePairCountTwoRawNumerator ad bd T0 N D M q C a V η U p g w c y)^2 ≤
      ((η^2 * bd^2 * ((2*ρ+a)/a^2)^2) * finePairDistanceFactor N (U 0) (U 1))^2 := by
    have h :
        |finePairCountTwoRawNumerator ad bd T0 N D M q C a V η U p g w c y| ≤
          (η^2 * bd^2 * ((2*ρ+a)/a^2)^2) * finePairDistanceFactor N (U 0) (U 1) := by
      unfold finePairCountTwoRawNumerator
      rw [finePairThreeRow_count_two_numerator hF haD hab hT0 hN hD hM hq
        C a V η hC hU hp g w c y]
      exact fine_pair_scalar_product_abs_le η (haD.trans hab).le (by positivity)
        (finePairDistanceFactor_nonneg (hT0.trans hN)) (hw 0) (hw 1)
        (by grind)
        (by grind)
        (ternary_mean_derivative_abs_bound ha hρ (hf 0))
        (ternary_mean_derivative_abs_bound ha hρ (hf 1))
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (by positivity) (finePairDistanceFactor_nonneg (hT0.trans hN)))).mpr h
  exact (Finset.sum_le_sum (fun y _ => hy y)).trans_eq (by simp; ring)

end NearlyMinimax
