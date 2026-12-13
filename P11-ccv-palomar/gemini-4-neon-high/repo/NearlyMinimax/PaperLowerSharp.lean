module

public import NearlyMinimax.HighSourceAllGeometry
public import NearlyMinimax.CardinalFactorialEnergy
public import NearlyMinimax.FiniteCountEnergyAssembly
public import NearlyMinimax.FinePairSaddleFactorialEnergy
public import NearlyMinimax.AliasTailSummation
public import NearlyMinimax.FineFieldScaleBudget
public import NearlyMinimax.HighWindowFactorialEnergy
public import NearlyMinimax.HighUnionRawFisher
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.HighPathBudget

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable

private def csEnv {d : ℕ} (C : ModelConstants d) (Q : LowSmoothnessTernaryConstants C)
    (Cfr cf Cω : ℝ) (n : ℕ) : (r : ℕ) → (Fin r → Covariate d) → ℝ :=
  let m := highCompleteSourceSaddleCoefficient C; let θ := highCompleteSourceSaddleTheta C
  let c0 := densityIntervalExponent C.densityLower C.densityUpper + 1
  let τM := shrunkDensityExponent C.densityLower C.densityUpper
  completeSourceGeometryEnvelope (lowerSaddleD d m n) (lowerSaddleM m n)
    (ordinaryFineAliasSaddleTargetBound C.smoothness d C.densityLower C.densityUpper)
    (lowerSaddleResponseOrder C.smoothness d) C.densityLower C.densityUpper c0
    (lowerAliasCutoff C.smoothness d m θ Cω c0 τM n) (lowerSaddleN C.smoothness d m θ Cω τM n)
    (lowerSaddleMu d m θ Cω n) Cfr Q.a Q.ρ (lowerSaddleEta C.smoothness d m θ Cω cf n)
    (highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1)
    (completeSourceSaddleActivity C (lowerSaddleResponseOrder C.smoothness d) Cfr (spatialInterpolationLambda d) Cω n)

private def csCs {d : ℕ} (C : ModelConstants d) (Q : LowSmoothnessTernaryConstants C) : ℝ :=
  highFixedScoreDenominator C.densityLower Q.c * (2 : ℝ) ^ d
private def csK (d : ℕ) : ℝ := ((d : ℝ) + 8) / 4 + 1
private def csRad (d : ℕ) (B a ρ Cs : ℝ) : ℝ :=
  27 * Cs ^ 2 * B ^ 4 * ((2 * ρ + a) / a ^ 2) ^ 4 * (2 : ℝ) ^ d * spatialExponentialConstant d
private def csCard (d q : ℕ) (B C a ρ Cs : ℝ) : ℝ :=
  cardinalInterpolationFactorialConstant d B a (3 * Cs) + cardinalTaylorFactorialConstant d q B C a ρ (3 * Cs)
private def csOrd {d : ℕ} (C : ModelConstants d) (Q : LowSmoothnessTernaryConstants C) (Cfr : ℝ) : ℝ :=
  ordinaryFineAliasFactorialConstant C.smoothness d (lowerSaddleResponseOrder C.smoothness d)
    C.densityLower C.densityUpper Cfr Q.a Q.ρ (csCs C Q)
private def csDef {d : ℕ} (C : ModelConstants d) (Q : LowSmoothnessTernaryConstants C) (Cfr : ℝ) : ℝ :=
  1 + |csRad d C.densityUpper Q.a Q.ρ (csCs C Q)| +
    4 * |csCard d (lowerSaddleResponseOrder C.smoothness d) C.densityUpper Cfr Q.a Q.ρ (csCs C Q)|
private def csFld {d : ℕ} (C : ModelConstants d) (Q : LowSmoothnessTernaryConstants C) (Cfr : ℝ) : ℝ :=
  1 + 4 * |finePairFieldFactorialConstant d (lowerSaddleResponseOrder C.smoothness d)
    C.densityLower C.densityUpper Cfr Q.a Q.ρ (densityIntervalExponent C.densityLower C.densityUpper + 1) (3 * csCs C Q)|
private def csAli {d : ℕ} (C : ModelConstants d) (Q : LowSmoothnessTernaryConstants C) (Cfr : ℝ) : ℝ :=
  1 + 4 * |csOrd C Q Cfr| + 4 * |finePairSaddleAliasFactorialConstant d (lowerSaddleResponseOrder C.smoothness d)
    C.densityLower C.densityUpper Cfr Q.a Q.ρ (densityIntervalExponent C.densityLower C.densityUpper + 1)
    (csK d) (3 * csCs C Q)|
private def csExt {d : ℕ} (C : ModelConstants d) (Q : LowSmoothnessTernaryConstants C) : ℝ :=
  max 1 (csCs C Q * (3 * (2 : ℝ) ^ d * highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1 ^ 2))

private theorem poissonCountWeight_mul_pow (x a : ℝ) (r : ℕ) :
    poissonCountWeight x r * a ^ r = poissonCountWeight (a * x) r := by
  unfold poissonCountWeight; rw [mul_pow]; ring

private theorem cs_higher_integral_eq {d r D : ℕ} [NeZero d] (hd : 5 ≤ d) (hr : 2 ≤ r)
    (aD bD c0 ℓ N μ : ℝ) (M R q : ℕ) (C a ρ η : ℝ) (hℓ : 1 ≤ ℓ) (hℓN : ℓ ≤ N) :
    (∫ U, completeSourceHigherGeometryEnvelope (d := d) (n := r) (D := D) aD bD c0 ℓ N μ M R q C a ρ η U
        ∂fullSpatialPatchDesign d r) =
      4 * ((∫ U, cardinalGeometryEnvelope (d := d) (n := r) (F := D) q (bD - (M : ℝ)⁻¹) C a ρ η
          (max 1 (higherBandTargetScale d r N μ)) U ∂fullSpatialPatchDesign d r) +
        (if M < r then ∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope (F := D)
          (ordinaryFineAliasTargetSet d D ℓ N μ) M R q aD bD c0 C a ρ η ℓ
          (fun t => higherBandTargetScale d t N μ) U ∂fullSpatialPatchDesign d r else 0) +
        (if M < r then ∫ U, finePairAliasGeometryEnvelope (d := d) (n := r)
          (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N M q C a ρ η U ∂fullSpatialPatchDesign d r else 0) +
        (∫ U, fineFieldGeometryEnvelope (d := d) (n := r)
          (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N M q C a ρ η U ∂fullSpatialPatchDesign d r)) := by
  have hA := (cardinalGeometryEnvelope_integrable_and_le (F := D) hd hr q (bD - (M : ℝ)⁻¹) C a ρ η
    (T := max 1 (higherBandTargetScale d r N μ)) (le_max_left _ _)).1
  have hB := ordinaryFineAliasFamilyResponseSquareEnvelope_integrable (n := r) (F := D) hd
    (ordinaryFineAliasTargetSet d D ℓ N μ) M R q aD bD c0 C a ρ η ℓ (fun t => higherBandTargetScale d t N μ) hℓ
    fun t ht => ⟨by have := (Finset.mem_filter.mp ht).2.1; omega, (Finset.mem_filter.mp ht).2.2.le⟩
  have hP := (finePairAliasGeometryEnvelope_integrable_and_le (d := d) (n := r) (by omega)
    (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N (zero_lt_one.trans_le hℓ) hℓN M q C a ρ η).1
  have hF := (fineFieldGeometryEnvelope_integrable_and_le (d := d) (n := r) (by omega)
    (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N (zero_lt_one.trans_le hℓ) M q C a ρ η).1
  unfold completeSourceHigherGeometryEnvelope
  by_cases hMr : M < r
  · simp only [ite_eq_left hMr]; rw [integral_const_mul]
    have h1 := integral_add ((hA.add hB).add hP) hF; have h2 := integral_add (hA.add hB) hP; have h3 := integral_add hA hB
    simp only [Pi.add_apply] at h1 h2 h3; rw [h1, h2, h3]
  · simp only [ite_eq_right hMr, add_zero]; rw [integral_const_mul, integral_add hA hF]

private theorem cs_factorial_assembly {d D : ℕ} [NeZero d] (hd : 5 ≤ d) (hD : 3 ≤ D)
    (M R q n : ℕ) (aD bD c0 K ℓ N μ C a ρ η Chi Bl Cs Cord τ : ℝ)
    (haD : 0 < aD) (ha : 0 < a) (hshrink : aD + (M : ℝ)⁻¹ < bD - (M : ℝ)⁻¹)
    (htauEq : exteriorTau (((aD + (M : ℝ)⁻¹) + (bD - (M : ℝ)⁻¹)) / ((bD - (M : ℝ)⁻¹) - (aD + (M : ℝ)⁻¹))) = τ)
    (htau0 : 0 ≤ τ) (htauLe : τ ≤ c0) (hc0 : 0 ≤ c0) (hK : 0 ≤ K) (hCs : 0 ≤ Cs)
    (hℓ : 1 ≤ ℓ) (hℓN : ℓ ≤ N) (hcut : ℓ = N * Real.exp (-c0 * D)) (hDM : (D : ℝ) ≤ K * M)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hμH : μ * (1 + Real.log N) ≤ 1) (hTaylor : η ^ (4 * q) * N ^ d ≤ 1)
    (hfield : Real.exp (2 * τ * M) * (ℓ ^ (2 - (d : ℝ))) ^ 2 * μ ^ 4 ≤ μ ^ 2 * N ^ (-(d : ℝ)))
    (hCord : 0 ≤ Cord)
    (hord : (∑ j ∈ Finset.range (D - M), poissonCountWeight (Cs * μ) (M + 1 + j) *
      ∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope (d := d) (n := M + 1 + j) (F := D)
        (ordinaryFineAliasTargetSet d D ℓ N μ) M R q aD bD c0 C a ρ η ℓ
        (fun t => higherBandTargetScale d t N μ) U ∂fullSpatialPatchDesign d (M + 1 + j)) ≤
      Cord * (η ^ 4 * Real.exp (2 * τ * M) * N ^ (4 - (d : ℝ))) * poissonCountWeight (Cord * μ) (M + 1)) :
    (∑ r ∈ Finset.range (n + 1), poissonCountWeight (Cs * μ) r *
      ∫ U, completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ℓ N μ C a ρ η Chi Bl r U
        ∂fullSpatialPatchDesign d r) ≤
      3 * ((1 + |csRad d bD a ρ Cs| + 4 * |csCard d q bD C a ρ Cs|) +
        (1 + 4 * |finePairFieldFactorialConstant d q aD bD C a ρ c0 (3 * Cs)|)) * η ^ 4 * μ ^ 2 * N ^ (-(d : ℝ)) +
      3 * (1 + 4 * |Cord| + 4 * |finePairSaddleAliasFactorialConstant d q aD bD C a ρ c0 K (3 * Cs)|) * η ^ 4 *
        (Real.exp (2 * τ * M) * N ^ (4 - (d : ℝ))) *
        poissonCountWeight ((1 + 4 * |Cord| + 4 * |finePairSaddleAliasFactorialConstant d q aD bD C a ρ c0 K (3 * Cs)|) * μ) (M + 1) +
      Real.exp (max 1 (Cs * (3 * (2 : ℝ) ^ d * Chi ^ 2))) * η ^ 4 * (Bl + 1) ^ 2 *
        poissonCountWeight (max 1 (Cs * (3 * (2 : ℝ) ^ d * Chi ^ 2)) * μ) (D + 1) := by
  have hN : 1 ≤ N := hℓ.trans hℓN; have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hℓpos : 0 < ℓ := zero_lt_one.trans_le hℓ
  have had : aD ≤ aD + (M : ℝ)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg M))
  have hbd : bD - (M : ℝ)⁻¹ ≤ bD := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg M))
  have hbd0 : 0 ≤ bD - (M : ℝ)⁻¹ := (haD.trans_le had).le.trans hshrink.le
  have htau : exteriorTau (((aD + (M : ℝ)⁻¹) + (bD - (M : ℝ)⁻¹)) / ((bD - (M : ℝ)⁻¹) - (aD + (M : ℝ)⁻¹))) ≤ c0 := htauEq.trans_le htauLe
  have hmt (r : ℕ) (hr : 2 ≤ r) : max 1 (higherBandTargetScale d r N μ) = matchedCardinalTargetCutoff d (r - 2) N μ := by
    unfold higherBandTargetScale matchedCardinalTargetCutoff; rw [Nat.cast_sub hr]; norm_num
  have hA : (∑ j ∈ Finset.range (D - 2), poissonCountWeight (Cs * μ) (3 + j) *
      ∫ U, cardinalGeometryEnvelope (d := d) (n := 3 + j) (F := D) q (bD - (M : ℝ)⁻¹) C a ρ η
        (max 1 (higherBandTargetScale d (3 + j) N μ)) U ∂fullSpatialPatchDesign d (3 + j)) ≤
      csCard d q bD C a ρ Cs * η ^ 4 * N ^ (-(d : ℝ)) * μ ^ 2 := by
    let f (r : ℕ) := poissonCountWeight ((3 * Cs) * μ) r *
      (cardinalAliasSpatialComponent d r (bD - (M : ℝ)⁻¹) a η (matchedCardinalTargetCutoff d (r - 2) N μ) +
        cardinalTaylorSpatialComponent d r q (bD - (M : ℝ)⁻¹) C a ρ η)
    have hf (r : ℕ) : 0 ≤ f r := by
      have h1 := poissonCountWeight_nonneg (by positivity : 0 ≤ (3 * Cs) * μ) r
      have hT : 1 ≤ matchedCardinalTargetCutoff d (r - 2) N μ := le_max_left _ _
      have hlog : 0 ≤ 1 + Real.log (matchedCardinalTargetCutoff d (r - 2) N μ) := by linarith [Real.log_nonneg hT]
      unfold f cardinalAliasSpatialComponent cardinalTaylorSpatialComponent cardinalRawAliasCoefficient
        cardinalRawTaylorCoefficient spatialScaleIntegralConstant cardinalDefectSquareBudget spatialUnaryIntegralConstant
      positivity
    have hm : (∑ j ∈ Finset.range (D - 2), poissonCountWeight (Cs * μ) (3 + j) *
        ∫ U, cardinalGeometryEnvelope (d := d) (n := 3 + j) (F := D) q (bD - (M : ℝ)⁻¹) C a ρ η
          (max 1 (higherBandTargetScale d (3 + j) N μ)) U ∂fullSpatialPatchDesign d (3 + j)) ≤
        ∑ j ∈ Finset.range (D - 2), f (3 + j) := Finset.sum_le_sum fun j _ => by
      have hi := (cardinalGeometryEnvelope_integrable_and_le (F := D) hd (by omega : 2 ≤ 3 + j) q (bD - (M : ℝ)⁻¹) C a ρ η
        (T := max 1 (higherBandTargetScale d (3 + j) N μ)) (le_max_left _ _)).2
      have h := mul_le_mul_of_nonneg_left hi (poissonCountWeight_nonneg (by positivity : 0 ≤ Cs * μ) (3 + j))
      rw [cardinalRawSpatialEnergyBudget_split] at h
      conv_rhs at h => rw [hmt _ (by omega)]
      exact h.trans_eq (by dsimp [f]; rw [← mul_assoc, poissonCountWeight_mul_pow]; congr 2; ring)
    refine (hm.trans (finite_refined_sum_le_start_two D f hf)).trans ?_
    dsimp [f]; simp_rw [show ∀ j : ℕ, 2 + j - 2 = j from fun j => by omega, mul_add]; rw [Finset.sum_add_distrib]
    exact (add_le_add
      (finite_cardinal_interpolation_budget_le hbd0 hbd (by omega) (D - 1) a η (3 * Cs) ha (by positivity) hN hμ hμH)
      (finite_cardinal_taylor_budget_le hbd0 hbd d q (D - 1) C a ρ η (3 * Cs) (by positivity) hNpos hμ.le hμ1 hTaylor)).trans_eq
      (by unfold csCard; ring)
  have hF : (∑ j ∈ Finset.range (D - 2), poissonCountWeight (Cs * μ) (3 + j) *
      ∫ U, fineFieldGeometryEnvelope (d := d) (n := 3 + j) (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N M q C a ρ η U
        ∂fullSpatialPatchDesign d (3 + j)) ≤
      finePairFieldFactorialConstant d q aD bD C a ρ c0 (3 * Cs) * η ^ 4 * μ ^ 2 * N ^ (-(d : ℝ)) := by
    let f (r : ℕ) := poissonCountWeight (Cs * μ) r *
      ∫ U, fineFieldGeometryEnvelope (d := d) (n := r) (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N M q C a ρ η U
        ∂fullSpatialPatchDesign d r
    have hF1 : (∑ j ∈ Finset.range (D - 2), f (3 + j)) ≤
        finePairFieldFactorialConstant d q aD bD C a ρ c0 (3 * Cs) * η ^ 4 *
          Real.exp (2 * τ * M) * (ℓ ^ (2 - (d : ℝ))) ^ 2 * μ ^ 4 := by
      rw [finite_refined_sum_eq_start_four D hD f (by simp [f, fineFieldGeometryEnvelope_count_three])]
      refine (Finset.sum_le_sum fun j _ => ?_).trans (by rw [← htauEq]; exact finite_fine_pair_field_budget_le haD had hbd hshrink htau d M q (D - 3) C a ρ η ℓ (3 * Cs) μ (by positivity) hμ.le hμ1)
      have h := mul_le_mul_of_nonneg_left
        (fineFieldGeometryEnvelope_integrable_and_le (d := d) (n := 4 + j) (by omega) (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N hℓpos M q C a ρ η).2
        (poissonCountWeight_nonneg (by positivity : 0 ≤ Cs * μ) (4 + j))
      exact h.trans_eq (by rw [← mul_assoc, poissonCountWeight_mul_pow]; congr 2; ring)
    have hFconst : 0 ≤ finePairFieldFactorialConstant d q aD bD C a ρ c0 (3 * Cs) := by
      unfold finePairFieldFactorialConstant fieldTailConstant
      have := finePairUniformSpatialPrefactor_nonneg d q aD bD C a ρ c0
      have := poissonCountWeight_nonneg (by positivity [finePairFieldGeometricBase_nonneg d bD] : 0 ≤ (3 * Cs) * (finePairFieldGeometricBase d bD * 2 ^ 12)) 4
      positivity
    exact hF1.trans (by convert mul_le_mul_of_nonneg_left hfield (mul_nonneg hFconst (by positivity : 0 ≤ η ^ 4)) using 1 <;> ring)
  have hP : (∑ j ∈ Finset.range (D - 2), poissonCountWeight (Cs * μ) (3 + j) *
      (if M < 3 + j then ∫ U, finePairAliasGeometryEnvelope (d := d) (n := 3 + j)
        (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N M q C a ρ η U ∂fullSpatialPatchDesign d (3 + j) else 0)) ≤
      finePairSaddleAliasFactorialConstant d q aD bD C a ρ c0 K (3 * Cs) * (η ^ 4 * N ^ (4 - (d : ℝ))) *
        poissonCountWeight (finePairSaddleAliasFactorialConstant d q aD bD C a ρ c0 K (3 * Cs) * μ) (M + 1) := by
    let f (r : ℕ) := poissonCountWeight ((3 * Cs) * μ) r *
      finePairAliasActionSpatialBudget d r M q (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) C a ρ η ℓ
    have hf (r : ℕ) : 0 ≤ f r := by
      have := poissonCountWeight_nonneg (by positivity : 0 ≤ (3 * Cs) * μ) r
      have := spatialInverseFourConstant_nonneg d; dsimp [f, finePairAliasActionSpatialBudget]; positivity
    refine ((Finset.sum_le_sum fun j _ => ?_).trans (finite_refined_gated_sum_le_tail D M f hf)).trans
      (finite_fine_pair_saddle_alias_budget_le (by omega) haD had hbd hshrink htau hc0 hK M D q (D - M)
        C a ρ η ℓ N (3 * Cs) μ hNpos hcut hDM (by positivity) hμ.le hμ1)
    by_cases hMj : M < 3 + j
    · simp only [ite_eq_left hMj]
      have h := mul_le_mul_of_nonneg_left
        (finePairAliasGeometryEnvelope_integrable_and_le (d := d) (n := 3 + j) (by omega)
          (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N hℓpos hℓN M q C a ρ η).2
        (poissonCountWeight_nonneg (by positivity : 0 ≤ Cs * μ) (3 + j))
      exact h.trans_eq (by dsimp [f]; rw [← mul_assoc, poissonCountWeight_mul_pow]; congr 2; ring)
    · simp only [ite_eq_right hMj, mul_zero, le_rfl]
  let fO (r : ℕ) := poissonCountWeight (Cs * μ) r *
    ∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope (d := d) (n := r) (F := D)
      (ordinaryFineAliasTargetSet d D ℓ N μ) M R q aD bD c0 C a ρ η ℓ
      (fun t => higherBandTargetScale d t N μ) U ∂fullSpatialPatchDesign d r
  have hO := (finite_refined_gated_sum_le_tail D M fO fun r =>
    mul_nonneg (poissonCountWeight_nonneg (mul_nonneg hCs hμ.le) r)
      (integral_nonneg fun U => ordinaryFineAliasFamilyResponseSquareEnvelope_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ U)).trans hord
  let e (r : ℕ) := ∫ U, completeSourceGeometryEnvelope (d := d) D M R q aD bD c0 ℓ N μ C a ρ η Chi Bl r U ∂fullSpatialPatchDesign d r
  have hpair : poissonCountWeight (Cs * μ) 2 * e 2 ≤ csRad d bD a ρ Cs * η ^ 4 * μ ^ 2 * N ^ (-(d : ℝ)) := by
    have hi := completeSourceGeometryEnvelope_pair_integral_le (d := d) D M R q aD bD c0 ℓ N μ C a ρ η Chi Bl (by omega) hNpos
    refine (mul_le_mul_of_nonneg_left hi (poissonCountWeight_nonneg (mul_nonneg hCs hμ.le) 2)).trans ?_
    have hp := pow_le_pow_left₀ hbd0 hbd 4
    have hK0 : 0 ≤ 27 * Cs ^ 2 * ((2 * ρ + a) / a ^ 2) ^ 4 * (2 : ℝ) ^ d * spatialExponentialConstant d * η ^ 4 * μ ^ 2 / N ^ d := by
      have := spatialExponentialConstant_nonneg d; positivity
    have h := mul_le_mul_of_nonneg_right hp hK0
    rw [Real.rpow_neg hNpos.le, Real.rpow_natCast]
    convert h using 1 <;> simp only [poissonCountWeight, finePairCountTwoSpatialBudget, csRad] <;>
      norm_num only [Nat.factorial, Nat.cast_ofNat] <;> ring
  have hhigher : (∑ j ∈ Finset.range (D - 2), poissonCountWeight (Cs * μ) (3 + j) * e (3 + j)) ≤
      4 * (csCard d q bD C a ρ Cs * η ^ 4 * N ^ (-(d : ℝ)) * μ ^ 2 +
        Cord * (η ^ 4 * Real.exp (2 * τ * M) * N ^ (4 - (d : ℝ))) * poissonCountWeight (Cord * μ) (M + 1) +
        finePairSaddleAliasFactorialConstant d q aD bD C a ρ c0 K (3 * Cs) * (η ^ 4 * N ^ (4 - (d : ℝ))) *
          poissonCountWeight (finePairSaddleAliasFactorialConstant d q aD bD C a ρ c0 K (3 * Cs) * μ) (M + 1) +
        finePairFieldFactorialConstant d q aD bD C a ρ c0 (3 * Cs) * η ^ 4 * μ ^ 2 * N ^ (-(d : ℝ))) := by
    have hEq : (∑ j ∈ Finset.range (D - 2), poissonCountWeight (Cs * μ) (3 + j) * e (3 + j)) =
        4 * ((∑ j ∈ Finset.range (D - 2), poissonCountWeight (Cs * μ) (3 + j) *
            ∫ U, cardinalGeometryEnvelope (d := d) (n := 3 + j) (F := D) q (bD - (M : ℝ)⁻¹) C a ρ η
              (max 1 (higherBandTargetScale d (3 + j) N μ)) U ∂fullSpatialPatchDesign d (3 + j)) +
          (∑ j ∈ Finset.range (D - 2), if M < 3 + j then fO (3 + j) else 0) +
          (∑ j ∈ Finset.range (D - 2), poissonCountWeight (Cs * μ) (3 + j) *
            (if M < 3 + j then ∫ U, finePairAliasGeometryEnvelope (d := d) (n := 3 + j)
              (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N M q C a ρ η U ∂fullSpatialPatchDesign d (3 + j) else 0)) +
          (∑ j ∈ Finset.range (D - 2), poissonCountWeight (Cs * μ) (3 + j) *
            ∫ U, fineFieldGeometryEnvelope (d := d) (n := 3 + j)
              (aD + (M : ℝ)⁻¹) (bD - (M : ℝ)⁻¹) ℓ N M q C a ρ η U ∂fullSpatialPatchDesign d (3 + j))) := by
      have hterm (j : ℕ) (hj : j ∈ Finset.range (D - 2)) :
          e (3 + j) = ∫ U, completeSourceHigherGeometryEnvelope (d := d) (n := 3 + j) (D := D)
            aD bD c0 ℓ N μ M R q C a ρ η U ∂fullSpatialPatchDesign d (3 + j) := by
        have hj' := Finset.mem_range.mp hj
        have hc : 3 + j = j + 3 := by omega
        dsimp [e]; rw [hc]; simp only [completeSourceGeometryEnvelope, ite_eq_left (by omega : j + 3 ≤ D)]
      rw [Finset.sum_congr rfl fun j hj => by rw [hterm j hj, cs_higher_integral_eq hd (by omega) aD bD c0 ℓ N μ M R q C a ρ η hℓ hℓN]]
      have halg (w A B P F : ℝ) : w * (4 * (A + B + P + F)) = 4 * (w * A + w * B + w * P + w * F) := by ring
      simp_rw [halg, mul_ite, mul_zero]; rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib, fO]
    rw [hEq]; exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hA hO) hP) hF) (by norm_num)
  have hext : (∑ j ∈ Finset.range (n + 1), poissonCountWeight (Cs * μ) (D + 1 + j) * e (D + 1 + j)) ≤
      Real.exp (max 1 (Cs * (3 * (2 : ℝ) ^ d * Chi ^ 2))) * η ^ 4 * (Bl + 1) ^ 2 *
        poissonCountWeight (max 1 (Cs * (3 * (2 : ℝ) ^ d * Chi ^ 2)) * μ) (D + 1) := by
    let B := 3 * (2 : ℝ) ^ d * Chi ^ 2; let P := η ^ 4 * (Bl + 1) ^ 2; let ch := max 1 (Cs * B)
    have hEq (j : ℕ) : e (D + 1 + j) = B ^ (D + 1 + j) * P := by
      obtain ⟨m, hm⟩ : ∃ m, D + 1 + j = m + 3 := ⟨D + j - 2, by omega⟩
      dsimp [e]; rw [hm]
      simpa only [B, P, mul_assoc] using completeSourceGeometryEnvelope_exterior_integral D M R q m aD bD c0 ℓ N μ C a ρ η Chi Bl (by omega)
    simp_rw [hEq, show ∀ j, poissonCountWeight (Cs * μ) (D + 1 + j) * (B ^ (D + 1 + j) * P) = P * poissonCountWeight (Cs * B * μ) (D + 1 + j) from
      fun j => by unfold poissonCountWeight; rw [mul_pow, mul_pow, mul_pow]; ring]
    rw [← Finset.mul_sum]
    have ht := finite_poissonCountWeight_tail_le (by positivity : 0 ≤ Cs * B * μ) (D + 1) (n + 1)
    have hexp : Real.exp (Cs * B * μ) ≤ Real.exp ch := Real.exp_le_exp.mpr ((mul_le_of_le_one_right (by positivity) hμ1).trans (le_max_right _ _))
    have hw := poissonCountWeight_mono (by positivity : 0 ≤ Cs * B * μ) (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (Cs * B)) hμ.le) (D + 1)
    exact ((mul_le_mul_of_nonneg_left ht (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hexp hw (poissonCountWeight_nonneg (by positivity) _) (Real.exp_pos _).le) (by positivity))).trans_eq
      (by dsimp [P, ch]; ring)
  have hblocks := finite_count_energy_from_blocks (mul_nonneg hCs hμ.le) n D (by omega) e
    (fun r => integral_nonneg fun U => completeSourceGeometryEnvelope_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r U)
    (by simp [e, completeSourceGeometryEnvelope]) (by simp [e, completeSourceGeometryEnvelope]) _ _ _ hpair hhigher hext
  let A2 := csRad d bD a ρ Cs; let Ad := csCard d q bD C a ρ Cs
  let Af := finePairFieldFactorialConstant d q aD bD C a ρ c0 (3 * Cs)
  let Ap := finePairSaddleAliasFactorialConstant d q aD bD C a ρ c0 K (3 * Cs)
  have hAp : 0 ≤ Ap := by
    unfold Ap finePairSaddleAliasFactorialConstant aliasTailConstant
    have := finePairUniformSpatialPrefactor_nonneg d q aD bD C a ρ c0
    have := spatialInverseFourConstant_nonneg d; have := finePairAliasGeometricBase_nonneg d bD; positivity
  let C6 := 1 + 4 * |Cord| + 4 * |Ap|
  have hC6 : 0 ≤ C6 := by dsimp [C6]; positivity
  have hPd : 0 ≤ η ^ 4 * μ ^ 2 * N ^ (-(d : ℝ)) := by positivity
  have hPal : 0 ≤ η ^ 4 * Real.exp (2 * τ * M) * N ^ (4 - (d : ℝ)) := by positivity
  have hPloPal : η ^ 4 * N ^ (4 - (d : ℝ)) ≤ η ^ 4 * Real.exp (2 * τ * M) * N ^ (4 - (d : ℝ)) := by
    convert mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ 2 * τ * M)) (by positivity : 0 ≤ η ^ 4 * N ^ (4 - (d : ℝ))) using 1 <;> ring
  have ho := mul_le_mul_of_nonneg_left (poissonCountWeight_mono (mul_nonneg hCord hμ.le)
    (mul_le_mul_of_nonneg_right (show Cord ≤ C6 by dsimp [C6]; linarith only [le_abs_self Cord, abs_nonneg Cord, abs_nonneg Ap]) hμ.le) (M + 1)) (mul_nonneg hCord hPal)
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left hPloPal hAp)
    (poissonCountWeight_mono (mul_nonneg hAp hμ.le)
      (mul_le_mul_of_nonneg_right (show Ap ≤ C6 by dsimp [C6]; linarith only [le_abs_self Ap, abs_nonneg Cord, abs_nonneg Ap]) hμ.le) (M + 1))
    (poissonCountWeight_nonneg (mul_nonneg hAp hμ.le) _) (mul_nonneg hAp hPal)
  have hAli := mul_le_mul_of_nonneg_right (show 4 * (Cord + Ap) ≤ 3 * C6 by dsimp [C6]; linarith only [le_abs_self Cord, le_abs_self Ap, abs_nonneg Cord, abs_nonneg Ap])
    (mul_nonneg hPal (poissonCountWeight_nonneg (mul_nonneg hC6 hμ.le) (M + 1)))
  have hDef := mul_le_mul_of_nonneg_right (show A2 + 4 * Ad + 4 * Af ≤ 3 * ((1 + |A2| + 4 * |Ad|) + (1 + 4 * |Af|)) by
    linarith only [le_abs_self A2, le_abs_self Ad, le_abs_self Af, abs_nonneg A2, abs_nonneg Ad, abs_nonneg Af]) hPd
  refine hblocks.trans ?_
  have hcomb : A2 * (η ^ 4 * μ ^ 2 * N ^ (-(d : ℝ))) +
      4 * (Ad * (η ^ 4 * N ^ (-(d : ℝ)) * μ ^ 2) + Cord * (η ^ 4 * Real.exp (2 * τ * M) * N ^ (4 - (d : ℝ))) * poissonCountWeight (Cord * μ) (M + 1) +
        Ap * (η ^ 4 * N ^ (4 - (d : ℝ))) * poissonCountWeight (Ap * μ) (M + 1) + Af * (η ^ 4 * μ ^ 2 * N ^ (-(d : ℝ)))) ≤
      3 * ((1 + |A2| + 4 * |Ad|) + (1 + 4 * |Af|)) * (η ^ 4 * μ ^ 2 * N ^ (-(d : ℝ))) +
      3 * C6 * (η ^ 4 * Real.exp (2 * τ * M) * N ^ (4 - (d : ℝ))) * poissonCountWeight (C6 * μ) (M + 1) := by
    nlinarith only [ho, hp, hAli, hDef]
  have hfinal := add_le_add_right hcomb (Real.exp (max 1 (Cs * (3 * (2 : ℝ) ^ d * Chi ^ 2))) * η ^ 4 * (Bl + 1) ^ 2 *
    poissonCountWeight (max 1 (Cs * (3 * (2 : ℝ) ^ d * Chi ^ 2)) * μ) (D + 1))
  convert hfinal using 1 <;> (try dsimp only [e, A2, Ad, Af, Ap, C6]) <;> ring

private theorem eventually_cs_energy {d : ℕ} [NeZero d] (C : ModelConstants d)
    (Q : LowSmoothnessTernaryConstants C) (hs : 1 < C.smoothness) (hd : 4 * C.smoothness < (d : ℝ))
    {cf : ℝ} (hcf : 0 < cf) (Cfr Cω : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let m := highCompleteSourceSaddleCoefficient C; let θ := highCompleteSourceSaddleTheta C
      let k := lowerSaddleGrid d m θ Cω n; let c0 := densityIntervalExponent C.densityLower C.densityUpper + 1
      let τM := shrunkDensityExponent C.densityLower C.densityUpper
      let ℓ := lowerAliasCutoff C.smoothness d m θ Cω c0 τM n
      let N := lowerSaddleN C.smoothness d m θ Cω τM n
      let q := lowerSaddleResponseOrder C.smoothness d
      let E := lowerSaddleRawEnergyBound C.smoothness d m θ Cω cf (csDef C Q Cfr) (csAli C Q Cfr) (csFld C Q Cfr) (csExt C Q)
        (completeSourceSaddleActivity C q Cfr (spatialInterpolationLambda d) Cω n) τM n
      1 ≤ ℓ ∧ ℓ ≤ N ∧ τM (lowerSaddleM m n) ≤ c0 ∧ 0 ≤ E ∧
        (∀ hk0 : NeZero k,
          highSourceSpatialSeries d k n C.densityLower Q.c (fun _ => csEnv C Q Cfr cf Cω n) ≤ (3 ^ d : ℕ) * (k : ℝ) ^ d * E) := by
  let m := highCompleteSourceSaddleCoefficient C; let θ := highCompleteSourceSaddleTheta C
  let τ := densityIntervalExponent C.densityLower C.densityUpper; let c0 := τ + 1
  let τM := shrunkDensityExponent C.densityLower C.densityUpper
  let q := lowerSaddleResponseOrder C.smoothness d
  have hab := C.densityLower_lt_one.trans C.one_lt_densityUpper
  have hτ : 0 < τ := densityIntervalExponent_pos C.densityLower_pos hab
  have hm : 0 < m := lowerSaddleCoefficient_pos hs hd hτ
  have hθ : 0 < θ := lowerSaddleTheta_pos hs hd hτ
  have hd5 : 5 ≤ d := by
    have : 4 < d := by exact_mod_cast (show (4 : ℝ) < d by linarith)
    omega
  have hCs : 0 ≤ csCs C Q := by unfold csCs highFixedScoreDenominator; positivity [C.densityLower_pos, Q.c_pos]
  have hOrd0 : 0 ≤ csOrd C Q Cfr := zero_le_one.trans (ordinaryFineAliasFactorialConstant_ge_one (zero_lt_one.trans C.one_lt_densityUpper).le hCs)
  obtain ⟨_, _, hcontrol⟩ := exists_actual_lowerExponentControl C.densityLower_pos hab
  obtain ⟨Kreg, _, hreg⟩ := actual_lowerSaddle_fixed_regime_window hs hd C.densityLower_pos hab hcf
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hreg Cω 1 0 zero_lt_one),
    tendsto_natCast_atTop_atTop.eventually (actual_lowerAlias_hierarchy (Cact := 1) (Cs := 1) hs hd C.densityLower_pos hab zero_lt_one zero_lt_one Cω),
    tendsto_natCast_atTop_atTop.eventually (eventually_lowerSaddle_fine_field_energy_scale hs hd hm hθ hcontrol Cω c0),
    tendsto_natCast_atTop_atTop.eventually (eventually_completeSourceSaddle_parameters C hs hd hcf zero_lt_one zero_lt_one Cω),
    tendsto_natCast_atTop_atTop.eventually ((lowerSaddleM_tendsto_atTop hm).eventually (eventually_ge_atTop (1 : ℝ))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ordinaryFineAliasSaddleGeometryEnvelope_factorial_tail
      hs hd C.densityLower_pos hab Cω cf q Cfr Q.a Q.ρ (csCs C Q) hCs)] with n hregn hhiern hscalen hpn hMone hO
  rcases hregn with ⟨_, _, hN, hμ, hμ1, _, _, _, _, _, _, hqt⟩
  rcases hhiern with ⟨hℓ, hτle, hμlog, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hpn hscalen ⊢
  obtain ⟨had, hadb⟩ := high_source_interval_numeric C (lowerSaddleM m n : ℝ) hpn.2.2.1
  have hD : 3 ≤ lowerSaddleD d m n := hpn.2.1
  have hsh : C.densityLower + (lowerSaddleM m n : ℝ)⁻¹ < C.densityUpper - (lowerSaddleM m n : ℝ)⁻¹ := by simpa only [one_div] using hadb
  have had' : 0 < C.densityLower + (lowerSaddleM m n : ℝ)⁻¹ := by simpa only [one_div] using had
  have hτ0 : 0 ≤ τM (lowerSaddleM m n) := (densityIntervalExponent_pos had' hsh).le
  have hext : exteriorTau (((C.densityLower + (lowerSaddleM m n : ℝ)⁻¹) + (C.densityUpper - (lowerSaddleM m n : ℝ)⁻¹)) /
      ((C.densityUpper - (lowerSaddleM m n : ℝ)⁻¹) - (C.densityLower + (lowerSaddleM m n : ℝ)⁻¹))) = τM (lowerSaddleM m n) := by
    simpa only [τM, shrunkDensityExponent, densityIntervalExponent] using exteriorTau_sqrt_ratio _ _ had' hsh
  have hsq : ((lowerAliasCutoff C.smoothness d m θ Cω c0 τM n) ^ (2 - (d : ℝ))) ^ 2 =
      (lowerAliasCutoff C.smoothness d m θ Cω c0 τM n) ^ (4 - 2 * (d : ℝ)) := by
    have hℓ0 : 0 ≤ lowerAliasCutoff C.smoothness d m θ Cω c0 τM n := (zero_lt_one.trans hℓ).le
    rw [← Real.rpow_mul_natCast hℓ0]; congr 1; ring
  have hfield : Real.exp (2 * τM (lowerSaddleM m n) * lowerSaddleM m n) *
      ((lowerAliasCutoff C.smoothness d m θ Cω c0 τM n) ^ (2 - (d : ℝ))) ^ 2 * (lowerSaddleMu d m θ Cω n) ^ 4 ≤
      (lowerSaddleMu d m θ Cω n) ^ 2 * (lowerSaddleN C.smoothness d m θ Cω τM n) ^ (-(d : ℝ)) := by
    rw [hsq]; convert hscalen using 1 <;> ring
  have hE0 : 0 ≤ lowerSaddleRawEnergyBound C.smoothness d m θ Cω cf (csDef C Q Cfr) (csAli C Q Cfr) (csFld C Q Cfr) (csExt C Q)
      (completeSourceSaddleActivity C q Cfr (spatialInterpolationLambda d) Cω n) τM n := by
    unfold lowerSaddleRawEnergyBound csDef csAli csFld csExt lowerSaddleMu
    have := lowerSaddleN_positive C.smoothness d m θ Cω τM n
    have := lowerSaddleH_positive d m θ Cω n
    positivity
  have hfac := cs_factorial_assembly hd5 hD (lowerSaddleM m n)
    (ordinaryFineAliasSaddleTargetBound C.smoothness d C.densityLower C.densityUpper) q n
    C.densityLower C.densityUpper c0 (csK d) (lowerAliasCutoff C.smoothness d m θ Cω c0 τM n)
    (lowerSaddleN C.smoothness d m θ Cω τM n) (lowerSaddleMu d m θ Cω n) Cfr Q.a Q.ρ
    (lowerSaddleEta C.smoothness d m θ Cω cf n) (highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1)
    (completeSourceSaddleActivity C q Cfr (spatialInterpolationLambda d) Cω n) (csCs C Q) (csOrd C Q Cfr) (τM (lowerSaddleM m n))
    C.densityLower_pos Q.a_pos hsh hext hτ0 hτle (by dsimp [c0]; linarith) (by unfold csK; positivity) hCs
    hℓ.le hpn.2.2.2.2.1.le rfl (lowerSaddleD_le_fixed_multiple (Nat.cast_nonneg _) hMone)
    hμ hμ1.le hμlog (by simpa only [lowerSaddleResponseQuantity, Real.rpow_natCast, m, θ, τM, q, highCompleteSourceSaddleCoefficient, highCompleteSourceSaddleTheta] using hqt) hfield hOrd0
    (by simpa only [ordinaryFineAliasSaddleGeometryEnvelope, ordinaryFineAliasSaddleCoefficient, ordinaryFineAliasSaddleTheta,
      csOrd, m, θ, c0, τM, q, highCompleteSourceSaddleCoefficient, highCompleteSourceSaddleTheta] using hO (fun _ => lowerSaddleD d m n))
  refine ⟨hℓ.le, hpn.2.2.2.2.1.le, hτle, hE0, fun hk0 => ?_⟩
  letI := hk0
  have hmuEq : lowerSaddleMu d m θ Cω n = (n : ℝ) / (lowerSaddleGrid d m θ Cω n : ℝ) ^ d := by
    unfold lowerSaddleMu lowerSaddleH; rw [Real.rpow_natCast, inv_pow]; rfl
  have hser : highSourceSpatialSeries d (lowerSaddleGrid d m θ Cω n) n C.densityLower Q.c (fun _ => csEnv C Q Cfr cf Cω n) =
      (3 ^ d : ℕ) * (lowerSaddleGrid d m θ Cω n : ℝ) ^ d *
        ∑ r ∈ Finset.range (n + 1), poissonCountWeight (csCs C Q * lowerSaddleMu d m θ Cω n) r *
          ∫ U, csEnv C Q Cfr cf Cω n r U ∂fullSpatialPatchDesign d r := by
    simp only [highSourceSpatialSeries, high_design_factorial_parameter (highFixedScoreDenominator C.densityLower Q.c) _ hmuEq,
      csCs, Finset.sum_const, Finset.card_univ, highWindowLabels_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      poissonCountWeight, fullSpatialPatchDesign]; ring
  rw [hser]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  convert hfac using 1 <;> (try dsimp only [csEnv, lowerSaddleRawEnergyBound, csDef, csAli, csFld, csExt, csK, m, θ, c0, τM, q]) <;>
    (try simp only [poissonCountWeight]) <;> ring

section CostRisk
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] highUnionSourceDensity highUnionSourceRegression highUnionSourceState
  historyMarkedPrior massPowerNormalizer highRawDensityMass highMarginalRealScore highRealSampleKernel

private theorem highCompleteSource_cost_risk_uniform_above {d : ℕ} [NeZero d]
    (C : ModelConstants d) (Q : LowSmoothnessTernaryConstants C) (CfrMin : ℝ) :
    ∃ Cfr eta0 ctr : ℝ, 1 ≤ Cfr ∧ CfrMin ≤ Cfr ∧ 0 < eta0 ∧ 0 < ctr ∧
      ∀ U : ExtensionDomain d, ∀ k D M q : ℕ,
      ∀ (_ : NeZero k) (_ : LinearOrder (HighWindowLabels d k)),
      4 ≤ k → 3 ≤ D → 1 ≤ q → highCenterResolutionThreshold C ≤ (M : ℝ) →
      ∀ lam ell N mu : ℝ, 0 < ell → ell < N →
      let R := completeSourceRows C k D M q Cfr lam ell N mu
      let Ω := HighCompleteSourceHistory C k D M q Cfr lam ell N mu
      ∀ cf : ℝ, 0 ≤ cf → highWindowHolderConstant C * cf ≤ C.holderBound →
      let eta := cf * (k : ℝ) ^ (-C.smoothness)
      eta ≤ eta0 → ∀ cm : ℝ, 0 ≤ cm → cm ≤ 1 / C.densityUpper →
      ∀ n : ℕ, ∀ E : ℝ, 0 ≤ E →
      8 * highHistoryMassParameter d k C.densityLower C.densityUpper * (n : ℝ) ≤ cm / (M : ℝ) →
      let Bl := highRowTotalMass R.rowMass / highCenterMix C
      let delta := localScorePathLength (highPathConstant (3 ^ d) Q.ρ eta0) Bl (Real.sqrt ((3 ^ d : ℕ) * (k : ℝ) ^ d * E))
      ∀ H : ℝ → Ω → HighWindowLabels d k → (r : ℕ) → (Fin r → Covariate d) → ℝ,
      (∀ t ∈ Icc 0 delta, ∀ h j r, Integrable (H t h j r) (Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d)))) →
      (∀ t ∈ Icc 0 delta, ∀ h j r u, 0 ≤ H t h j r u) →
      (∀ t ∈ Icc 0 delta, ∀ h j r x, (∀ i, x i ∈ highTorusPatch d k j) →
        selectedRawSquareEnergy (highUnionSourceRawNumerator C R r Q.a (Q.v - eta ^ 2 * t) eta h j) x ≤
          H t h j r (highPatchProductChart d k j x)) →
      (∀ t ∈ Icc 0 delta, ∀ h, highSourceSpatialSeries d k n C.densityLower Q.c (H t h) ≤ (3 ^ d : ℕ) * (k : ℝ) ^ d * E) →
      ENNReal.ofReal (ctr * eta ^ 4 / (1 + Bl ^ 2 + (k : ℝ) ^ d * E) -
        (effectiveVarianceUpper C - C.varianceLower) ^ 2 *
          (2 * Real.exp (-(cm / (M : ℝ)) ^ 2 / (8 * highHistoryMassParameter d k C.densityLower C.densityUpper)))) ≤
        minimaxRisk (C.withDomain U) n := by
  obtain ⟨Cfm, etam, hCfm, hetam, hmodel⟩ := highUnionSource_original_model_uniform C Q
  obtain ⟨Cfq, etaq, hCfq, hetaq, hfloor⟩ := highUnionSource_ternary_floor_uniform C Q
  let Cfr := max (max Cfm Cfq) CfrMin; let eta0 := min etam etaq
  have hCfr : 1 ≤ Cfr := (hCfm.trans (le_max_left _ _)).trans (le_max_left _ _)
  have heta0 : 0 < eta0 := lt_min hetam hetaq
  let c := highPathConstant (3 ^ d) Q.ρ eta0; have hc : 0 < c := highPathConstant_pos (3 ^ d) Q.ρ_pos heta0
  let ctr := c ^ 2 / (3 * (3 ^ d : ℕ) * (2 + c) ^ 2)
  refine ⟨Cfr, eta0, ctr, hCfr, le_max_right _ _, heta0, div_pos (sq_pos_of_pos hc) (by positivity), ?_⟩
  intro U k D M q hk0 horder hk hD hq hM lam ell N mu hell hellN
  letI := hk0; letI := horder
  let R := completeSourceRows C k D M q Cfr lam ell N mu
  let Ω := HighCompleteSourceHistory C k D M q Cfr lam ell N mu
  let Emark := SourceRowMark d D M q (C.densityLower + 1 / (M : ℝ)) (C.densityUpper - 1 / (M : ℝ)) Cfr lam ell N mu
  have G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hCfr hell hellN
  have hpos := completeSourceRows_mass_positive (k := k) C hD hq hM Cfr lam ell N mu hCfr hell hellN
  letI : StandardBorelSpace (HighUnionMark Emark) := highUnionMark_standardBorel
  letI := highUnionSourceLaw_probability C R G
  dsimp only; intro cf hcf hcfH heta cm hcm hcmU n E hE heps H hH hH0 hdom hbudget
  let eta := cf * (k : ℝ) ^ (-C.smoothness); let Bl := highRowTotalMass R.rowMass / highCenterMix C
  let B := (3 ^ d : ℕ) * (k : ℝ) ^ d * E; let I := Real.sqrt B; let T := localScorePathLength c Bl I
  have hBl : 0 ≤ Bl := div_nonneg G.total_positive.le (highCenterMix_mem C).1.le
  have hB : 0 ≤ B := by positivity
  have hI : 0 ≤ I := Real.sqrt_nonneg _; have hT : 0 < T := localScorePathLength_pos hc hBl hI
  have hsmall := highPath_update_budget (3 ^ d) Q.ρ_pos heta0 hBl hI
  have hVbudget := highPath_variance_budget (3 ^ d) Q.ρ_pos heta0 hBl hI (mul_nonneg hcf (Real.rpow_nonneg (Nat.cast_nonneg _) _)) heta
  let p := highUnionSourceDensity C R; let F := highUnionSourceRegression C R eta
  have hp := highUnionSourceDensity_joint_measurable C R G
  have hF := highUnionSourceRegression_joint_measurable C R G eta
  let π := highUnionLaw R (highCenterMix C); let act := highUnionActivation R (highCenterMix C)
  let ν (t : ℝ) := historyMarkedPrior (fun i j => j ∈ highNeighborLabels d k i) (3 ^ d) t π act
  have hν (t : ℝ) (ht : t ∈ Icc 0 T) : IsProbabilityMeasure (ν t) :=
    completeSourcePrior_probability C hD hq hM Cfr lam ell N mu hCfr hell hellN T hT.le hsmall t ht
  have hV (t : ℝ) (ht : t ∈ Icc 0 T) : |(Q.v - eta ^ 2 * t) - Q.v| ≤ Q.ρ := by
    simp only [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg eta), abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg eta)).trans hVbudget
  have hqFloor (t : ℝ) (ht : t ∈ Icc 0 T) (h : Ω) (x : Covariate d) (y : Fin 3) :
      Q.c ≤ ternaryMass Q.a (F h x) (Q.v - eta ^ 2 * t) y :=
    hfloor k D hk0 horder hk _ inferInstance Emark inferInstance R (M : ℝ)
      (G.mono_frame hCfq ((le_max_right _ _).trans (le_max_left _ _))) cf hcf (heta.trans (min_le_right _ _)) h _ (hV t ht) x y
  have hqPos := fun t ht h x y => Q.c_pos.trans_le (hqFloor t ht h x y)
  let θ := highNormalizedParameterPath T hT.le Q.a Q.v eta Q.a_pos.ne' p F hF fun t ht h x y => (hqPos t ht h x y).le
  let bad : ℝ → Set Ω := fun _ => {h | cm / (M : ℝ) < |highUnionSourceMass C R h - 1|}
  let eps := 2 * Real.exp (-(cm / (M : ℝ)) ^ 2 / (8 * highHistoryMassParameter d k C.densityLower C.densityUpper))
  have hbad (t : ℝ) (_ : t ∈ Icc 0 T) : MeasurableSet (bad t) :=
    measurableSet_lt measurable_const (((highUnionSourceMass_measurable C R G).sub_const 1).abs)
  have hlegal (t : ℝ) (ht : t ∈ Icc 0 T) (h : Ω) (hh : h ∉ bad t) : Admissible (C.withDomain U) (θ t h) := by
    obtain ⟨_, hlegal⟩ := hmodel U k D hk0 horder hk _ inferInstance Emark inferInstance inferInstance R (M : ℝ)
      (G.mono_frame hCfm ((le_max_left _ _).trans (le_max_left _ _))) cf hcf hcfH
      (heta.trans (min_le_left _ _)) cm hcm hcmU h (le_of_not_gt hh) _ (hV t ht)
    change Admissible (C.withDomain U) (highNormalizedParameterPath T hT.le Q.a Q.v eta Q.a_pos.ne' p F hF _ t h)
    rw [highNormalizedParameterPath_apply T hT.le Q.a Q.v eta Q.a_pos.ne' p F hF _ t ht h]; exact hlegal
  have hmassEq : (fun h => highRawDensityMass (p h)) = highUnionSourceMass C R :=
    funext fun h => by simp only [p, highRawDensityMass, highUnionSourceMass]
  have hmass (t : ℝ) (ht : t ∈ Icc 0 T) : Measure.map (fun h => highRawDensityMass (p h)) (ν t) =
      Measure.map (fun h => highRawDensityMass (p h)) (ν 0) := by
    rw [hmassEq]
    exact (completeSourceMass_prior_law C hD hq hM Cfr lam ell N mu hCfr hell hellN T hT.le hsmall t ht).trans
      (completeSourceMass_prior_law C hD hq hM Cfr lam ell N mu hCfr hell hellN T hT.le hsmall 0 ⟨le_rfl, hT.le⟩).symm
  have hbadmass (t : ℝ) (ht : t ∈ Icc 0 T) : (massPowerTilt (ν t) (fun h => highRawDensityMass (p h)) n).real (bad t) ≤ eps := by
    rw [hmassEq]; exact completeSourceMass_prior_tilted_tail C hD hq hM Cfr lam ell N mu hCfr hell hellN (by omega) T hT.le hsmall n (cm / (M : ℝ)) heps t ht
  have hfisher (t : ℝ) (ht : t ∈ Icc 0 T) := by
    letI := hν t ht
    exact highUnionSource_raw_fisher_bound C R G hpos (ν t) n hk Q.a (Q.v - eta ^ 2 * t) eta Q.c Q.a_pos.ne' Q.c_pos (hqFloor t ht)
      (fun j h x => completeSourceDensity_product_zero C hD hq hM Cfr lam ell N mu hCfr hell hellN j h n x)
      (H t) (hH t ht) (hH0 t ht) (hdom t ht) B hB (hbudget t ht)
  have hactm := highUnionActivation_measurable R G.activation_measurable (highCenterMix C)
  have hact := highUnionSourceActivation_centered C R G hpos
  have hab := highUnionSourceActivation_bound C R G hpos
  have hh := historyMarkedPrior_original_minimax_path_bound
    (fun i j => j ∈ highNeighborLabels d k i) (highNeighborLabels_self_mem d k) (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h)
    (3 ^ d) (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 3)) (highNeighbor_dependency_card d k) π act hactm hact Bl T hBl hT.le hab hsmall
    (C.withDomain U) n Q.a Q.v eta C.densityLower C.densityUpper B eps Q.a_pos C.densityLower_pos p F hp hF
    (highUnionSourceDensity_coarse_interval C R G) hqPos hmass θ
    (fun t ht h => highNormalizedParameterPath_apply T hT.le Q.a Q.v eta Q.a_pos.ne' p F hF _ t ht h)
    (fun t ht => Q.effective_interval (hV t ht)) bad hbad hlegal hbadmass
    (fun t ht => (hfisher t ht).1) (fun t ht => (hfisher t ht).2)
  let P (t : ℝ) := (highRealSampleKernel n Q.a (Q.v - eta ^ 2 * t) p F hp hF) ∘ₘ massPowerTilt (ν t) (fun h => highRawDensityMass (p h)) n
  let Score (t : ℝ) := highMarginalRealScore (fun i j => j ∈ highNeighborLabels d k i) (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h)
    (ν t) π act n Q.a (Q.v - eta ^ 2 * t) eta p F
  letI := historyMarkedReference_probability (fun i j => j ∈ highNeighborLabels d k i)
    (highNeighborLabels_self_mem d k) (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h)
    (3 ^ d) (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 3)) (highNeighbor_dependency_card d k) π
  have hscore := intervalIntegral_sqrt_energy_le (fun t => ∫ z, (Score t z) ^ 2 ∂P t) T B hT.le
    (highHistoryScore_sqrt_energy_intervalIntegrable _ _ (3 ^ d) π act hactm Bl hBl hab n Q.a Q.v eta C.densityLower C.densityUpper T B
      Q.a_pos C.densityLower_pos hT.le p F hp hF hν (highUnionSourceDensity_coarse_interval C R G) hqPos
      (fun t ht => (hfisher t ht).1) (fun t ht => (hfisher t ht).2))
    fun t ht => by
      letI := hν t ht
      exact ((highMarginalRealScore_memLp_energy _ _ (ν t) π act hactm Bl hBl hab n Q.a (Q.v - eta ^ 2 * t) eta
        C.densityLower C.densityUpper Q.a_pos C.densityLower_pos p F hp hF (highUnionSourceDensity_coarse_interval C R G) (hqPos t ht)
        (hfisher t ht).1).2).trans (hfisher t ht).2
  have hsc0 : 0 ≤ ∫ t in (0 : ℝ)..T, Real.sqrt (∫ z, (Score t z) ^ 2 ∂P t) :=
    intervalIntegral.integral_nonneg hT.le fun _ _ => Real.sqrt_nonneg _
  have hfrac : eta ^ 4 * T ^ 2 / (2 + T * I) ^ 2 ≤ eta ^ 4 * T ^ 2 / (2 + ∫ t in (0 : ℝ)..T, Real.sqrt (∫ z, (Score t z) ^ 2 ∂P t)) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) ((sq_le_sq₀ (by linarith) (by positivity)).mpr (by linarith))
  have hn := score_cost_scaled_numeric (eta := eta) hc hBl hI (mul_nonneg hT.le hI) (le_rfl : T * I ≤ T * I)
    (by exact_mod_cast one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 3) : (1 : ℝ) ≤ (3 ^ d : ℕ))
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hE) (by simpa only [I, B, mul_assoc] using Real.sq_sqrt hB)
  have hout := (ENNReal.ofReal_le_ofReal (sub_le_sub_right (hn.trans hfrac) _)).trans hh
  simpa only [ModelConstants.withDomain, effectiveVarianceUpper, ctr] using hout
end CostRisk

attribute [local irreducible] sourceRowData highRowTotalMass
  highUnionSourceDensity highUnionSourceState historyMarkedAppend in
theorem paper_lower_sharp {d : ℕ} (C : ModelConstants d) : LowerSharpClaim C := by
  classical
  rintro ⟨hs, hd⟩
  letI : NeZero d := NeZero.of_pos C.dimension_pos
  obtain ⟨Q⟩ := lowSmoothnessTernaryConstants_exists C
  obtain ⟨Cfr0, etaG, hCfr0, hetaG, hcap⟩ := completeSource_original_all_geometry C Q
  obtain ⟨Cfr, eta0, ctr, hCfr, hmin, heta0, hctr, hcost⟩ := highCompleteSource_cost_risk_uniform_above C Q Cfr0
  let cf := C.holderBound / highWindowHolderConstant C; let cm := 1 / C.densityUpper
  have hcf : 0 < cf := div_pos C.holderBound_pos (highWindowHolderConstant_pos C)
  have hHolder : highWindowHolderConstant C * cf ≤ C.holderBound := (mul_div_cancel₀ _ (highWindowHolderConstant_pos C).ne').le
  have hcm : 0 < cm := one_div_pos.mpr (zero_lt_one.trans C.one_lt_densityUpper)
  let q := lowerSaddleResponseOrder C.smoothness d; let lam := spatialInterpolationLambda d
  let CB := completeSourceSaddleActivityConstant C q Cfr lam
  let C5 := csDef C Q Cfr; let C6 := csAli C Q Cfr; let C7 := csFld C Q Cfr; let ch := csExt C Q
  have hCB : 0 ≤ CB := (completeSourceSaddleActivityConstant_pos C q Cfr lam).le
  have hC5 : 0 ≤ C5 := by unfold C5 csDef; positivity
  have hC6 : 0 ≤ C6 := by unfold C6 csAli; positivity
  have hC7 : 0 ≤ C7 := by unfold C7 csFld; positivity
  have hch : 0 ≤ ch := by unfold ch csExt; positivity
  have hd5 : 5 ≤ d := by
    have : 4 < d := by exact_mod_cast (show (4 : ℝ) < d by linarith)
    omega
  have hab := C.densityLower_lt_one.trans C.one_lt_densityUpper
  let Cω := 1 + Real.log (rawCostConstant CB C5 C6 C7 cf ch) +
    ((d : ℝ) ^ 2 - 16 * C.smoothness) / ((d : ℝ) * ((d : ℝ) + 4)) * highCompleteSourceSaddleTheta C +
    2 * d * densityIntervalExponent C.densityLower C.densityUpper / ((d : ℝ) + 4) + 1
  have hCG : 0 < rawCostConstant CB C5 C6 C7 cf ch := zero_lt_one.trans_le (rawCostConstant_ge_one _ _ _ _ _ _)
  obtain ⟨c, hc, hpen⟩ := eventually_actual_lowerSaddle_penalized_rate_square
    (DV := effectiveVarianceUpper C - C.varianceLower) hs hd C.densityLower_pos hab hcf hCG hctr hcm
    (highHistoryMassMomentConstant_pos d C.densityLower C.densityUpper hab) Cω
  have hcost_ev := eventually_actual_lowerSaddle_raw_cost hs hd C.densityLower_pos hab hcf.le hCB hC5 hC6 hC7 hch (C := Cω) (by dsimp [Cω, highCompleteSourceSaddleTheta]; linarith)
  have hall : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∀ U : ExtensionDomain d, ENNReal.ofReal (c * paperRiskScale C n) ≤ minimaxRMS (C.withDomain U) n := by
    filter_upwards [eventually_cs_energy C Q hs hd hcf Cfr Cω,
      tendsto_natCast_atTop_atTop.eventually (eventually_completeSourceSaddle_parameters C hs hd hcf (lt_min heta0 hetaG) hcm Cω),
      tendsto_natCast_atTop_atTop.eventually (completeSourceSaddleActivity_eventually_bound C hs hd q Cfr lam Cω),
      tendsto_natCast_atTop_atTop.eventually (sourceSaddleHigherFamily_eventually_legal d C.smoothness C.densityLower C.densityUpper Cω hs hd C.densityLower_pos hab),
      tendsto_natCast_atTop_atTop.eventually (eventually_ordinaryFineAlias_saddle_guards hs hd C.densityLower_pos hab Cω),
      tendsto_natCast_atTop_atTop.eventually hpen,
      tendsto_natCast_atTop_atTop.eventually hcost_ev,
      eventually_ge_atTop (2 : ℕ)] with n hEev hp hactivity hsel GO hpenn hcostn hn2
    let m := highCompleteSourceSaddleCoefficient C; let θ := highCompleteSourceSaddleTheta C
    let τM := shrunkDensityExponent C.densityLower C.densityUpper
    let k := lowerSaddleGrid d m θ Cω n; let M := lowerSaddleM m n; let D := lowerSaddleD d m n
    let N := lowerSaddleN C.smoothness d m θ Cω τM n
    let c0 := densityIntervalExponent C.densityLower C.densityUpper + 1
    let ℓ := lowerAliasCutoff C.smoothness d m θ Cω c0 τM n
    let μ := lowerSaddleMu d m θ Cω n; let η := cf * (k : ℝ) ^ (-C.smoothness)
    dsimp only at hp hEev hpenn hcostn
    obtain ⟨hk, hD, hM, hℓp, hℓN, hηmin, hε, hB⟩ := hp
    obtain ⟨hℓ1, hℓNle, hτle, hE0, hseries⟩ := hEev
    have hk' : 4 ≤ k := hk
    letI : NeZero k := ⟨by omega⟩
    letI : LinearOrder (HighWindowLabels d k) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    let R := completeSourceRows C k D M q Cfr lam ℓ N μ
    have hq1 : 1 ≤ q := by dsimp [q, lowerSaddleResponseOrder]; omega
    have G := completeSourceRows_guards C k D M q hD hq1 hM Cfr lam ℓ N μ hCfr hℓp hℓN
    let Bl := highRowTotalMass R.rowMass / highCenterMix C
    have hBl : 0 ≤ Bl := div_nonneg G.total_positive.le (highCenterMix_mem C).1.le
    let E := lowerSaddleRawEnergyBound C.smoothness d m θ Cω cf C5 C6 C7 ch Bl τM n
    have hcost' : 1 + Bl ^ 2 + (k : ℝ) ^ d * E ≤ 3 * rawCostConstant CB C5 C6 C7 cf ch *
        (lowerSaddleActivity C.smoothness d m θ Cω τM n) ^ 2 := by
      rw [completeSourceSaddle_inverse_volume C Cω n]
      exact hcostn Bl E hB hBl hactivity le_rfl
    have hmain := lowerSaddle_cost_risk_reduction (cf := cf) τM (by positivity : 0 < 1 + Bl ^ 2 + (k : ℝ) ^ d * E) hCG hctr.le hcost'
    rw [← completeSourceSaddle_eta_eq C Cω cf n] at hmain
    have hrate : (c * paperRiskScale C n) ^ 2 ≤ ctr * η ^ 4 / (1 + Bl ^ 2 + (k : ℝ) ^ d * E) -
        (effectiveVarianceUpper C - C.varianceLower) ^ 2 * highCompleteSourceSaddleTail C Cω cm n := by
      rw [paperRiskScale_eq_rateScale C hn2]; exact hpenn.trans (sub_le_sub_right hmain _)
    refine ⟨hn2, fun U => minimaxRMS_lower_of_squared_lower (C.withDomain U) (mul_pos hc (paperRiskScale_pos C hn2)).le ?_⟩
    let δ := localScorePathLength (highPathConstant (3 ^ d) Q.ρ eta0) Bl (Real.sqrt ((3 ^ d : ℕ) * (k : ℝ) ^ d * E))
    have hvar := highPath_variance_budget (3 ^ d) Q.ρ_pos heta0 hBl (Real.sqrt_nonneg ((3 ^ d : ℕ) * (k : ℝ) ^ d * E))
      (mul_nonneg hcf.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (hηmin.trans (min_le_left _ _))
    have hV (t : ℝ) (ht : t ∈ Icc 0 δ) : |(Q.v - η ^ 2 * t) - Q.v| ≤ Q.ρ := by
      simp only [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg η), abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg η)).trans hvar
    have hηEq : η = lowerSaddleEta C.smoothness d m θ Cω cf n := completeSourceSaddle_eta_eq C Cω cf n
    have hdom (t : ℝ) (ht : t ∈ Icc 0 δ) (h : HighCompleteSourceHistory C k D M q Cfr lam ℓ N μ)
        (j : HighWindowLabels d k) (r : ℕ) (x : Fin r → Covariate d) (hx : ∀ i, x i ∈ highTorusPatch d k j) :
        selectedRawSquareEnergy (highUnionSourceRawNumerator C R r Q.a (Q.v - η ^ 2 * t) η h j) x ≤
          csEnv C Q Cfr cf Cω n r (highPatchProductChart d k j x) := by
      have h1 := hcap k D M q inferInstance inferInstance hk hD (le_max_left _ _) hM Cfr c0 ℓ N μ cf
        hmin hℓ1 hℓN hcf.le (hηmin.trans (min_le_right _ _)) hτle (fun j => hsel.2.1 (j.val + 3)) (fun j => hsel.2.2 (j.val + 3))
        (ordinaryFineAliasSaddleTargetBound C.smoothness d C.densityLower C.densityUpper)
        (fun t ht => ⟨by have := (GO.targets t ht).1; omega, (GO.targets t ht).2⟩) (Q.v - η ^ 2 * t) (hV t ht) j h r x hx
      have hmono : completeSourceGeometryEnvelope D M (ordinaryFineAliasSaddleTargetBound C.smoothness d C.densityLower C.densityUpper)
          q C.densityLower C.densityUpper c0 ℓ N μ Cfr Q.a Q.ρ (lowerSaddleEta C.smoothness d m θ Cω cf n)
          (highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1) (highRowTotalMass R.rowMass) r (highPatchProductChart d k j x) ≤
          csEnv C Q Cfr cf Cω n r (highPatchProductChart d k j x) := by
        have hB1 : highRowTotalMass R.rowMass ≤ Bl :=
          (le_div_iff₀ (highCenterMix_mem C).1).mpr (mul_le_of_le_one_right G.total_positive.le (highCenterMix_mem C).2.le)
        rcases r with _ | _ | _ | r
        · exact le_rfl
        · exact le_rfl
        · exact le_rfl
        · change (if r + 3 ≤ D then _ else (3 * _ ^ 2) ^ (r + 3) * _ ^ 4 * (highRowTotalMass R.rowMass + 1) ^ 2) ≤
            (if r + 3 ≤ D then _ else (3 * _ ^ 2) ^ (r + 3) * _ ^ 4 * (Bl + 1) ^ 2)
          split_ifs
          · exact le_rfl
          · exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by linarith [G.total_positive]) (by linarith)).mpr (by linarith)) (by positivity)
      dsimp only [η] at hηEq; dsimp only at h1; conv_rhs at h1 => rw [hηEq]
      exact h1.trans hmono
    have hout := hcost U k D M q inferInstance inferInstance hk hD hq1 hM lam ℓ N μ hℓp hℓN cf hcf.le hHolder
      (hηmin.trans (min_le_left _ _)) cm hcm.le le_rfl n E hE0 hε
      (fun _ _ _ r => csEnv C Q Cfr cf Cω n r)
      (fun _ _ _ _ r => completeSourceGeometryEnvelope_integrable hd5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hℓ1 hℓNle r)
      (fun _ _ _ _ r u => completeSourceGeometryEnvelope_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r u)
      hdom (fun _ _ _ => hseries inferInstance)
    rw [highHistoryMass_saddle_tail_eq d m θ Cω cm C.densityLower C.densityUpper n] at hout
    exact (ENNReal.ofReal_le_ofReal hrate).trans hout
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hall
  exact ⟨c, hc, n₀, (hn₀ n₀ le_rfl).1, fun U n hn => (hn₀ n hn).2 U⟩

end NearlyMinimax
