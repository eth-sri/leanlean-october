module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part12
public import NearlyMinimax.Part15
public import NearlyMinimax.Part16
public import NearlyMinimax.Part19
public import NearlyMinimax.Part20
public import NearlyMinimax.Part21
public import NearlyMinimax.Part22
public import NearlyMinimax.Part23

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
attribute [local instance] Classical.propDecidable
theorem higherBandRowMass_le_activityCap_of_fine (d r m D q) (hr : 2 ≤ r) (hD : 1 ≤ D)
    (a b) (ha : 0 < a) (hab : a < b) (C lam L T)
    (hT : 1 ≤ T) (fine) (hLT : fine = true → L ≤ T) :
    higherBandRowMass d r m D q a b C lam L T fine ≤ higherBandRowActivityCap d r m D q a b C lam T := by
  cases fine
  · exact higherBandRowMass_le_activityCap d r m D q hr hD a b ha hab C lam 1 T hT hT false
  · exact higherBandRowMass_le_activityCap d r m D q hr hD a b ha hab C lam L T hT (hLT rfl) true

def higherBandFilteredMass (d D M q a b C lam ℓ N μ i) :=
  if HigherBandFamilySelected d D M q a b C lam ℓ N μ i then
    higherBandRowMass d (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q
      a b C lam ℓ (higherBandFamilyUpper d ℓ N μ i) i.2 else 0

def higherBandCoarseActivity (d D M q a b C lam ℓ N μ j) :=
  higherBandFilteredMass d D M q a b C lam ℓ N μ (j,false)

def higherBandFineActivity (d D M q a b C lam ℓ N μ j) :=
  higherBandFilteredMass d D M q a b C lam ℓ N μ (j,true)

theorem higherBandFamily_totalMass_eq (d k D M q a b C lam ℓ N μ) :
    highRowTotalMass (higherBandFamilyData d k D M q a b C lam ℓ N μ).rowMass =
      ∑ j : Fin _, higherBandCoarseActivity d D M q a b C lam ℓ N μ j +
      ∑ j : Fin _, higherBandFineActivity d D M q a b C lam ℓ N μ j := by
  classical
  change ∑ i : HigherBandFamilyIndex d D M q a b C lam ℓ N μ,
    higherBandRowMass d _ _ D q
      a b C lam ℓ _ i.val.2 = _
  rw [← Finset.sum_subtype (Finset.univ.filter (HigherBandFamilySelected d D M q a b C lam ℓ N μ))
    (by simp) fun i => higherBandRowMass d _
      _ D q a b C lam ℓ _ i.2, Finset.sum_filter, Fintype.sum_prod_type]
  simp [higherBandCoarseActivity, higherBandFineActivity, higherBandFilteredMass, Finset.sum_add_distrib]
  ring

theorem sourceRowTotalMass_eq (d k D M q a b C lam ℓ N μ) :
    highRowTotalMass (sourceRowData d k D M q a b C lam ℓ N μ).rowMass =
      highRowTotalMass (finePairRowData d k D M q a b C ℓ N).rowMass + singletonRowMass d D q a b C +
      highRowTotalMass (higherBandFamilyData d k D M q a b C lam ℓ N μ).rowMass := by
  classical
  simp [highRowTotalMass, sourceRowData, sourceRowComponent, highUnionRowRestrict, singletonRowData, higherBandFamilyData, add_assoc]

end

def sourceResponseCost (q C) :=
  (∑ h : Fin _, |responseWeight q h|) * (2*C^2)

theorem sourceResponseCost_nonneg (q C) : 0 ≤ sourceResponseCost q C := by
  unfold sourceResponseCost
  positivity

theorem finePairDensityWeight_le_base (a b) (ha : 0 < a) (hab : a < b)
    (M) :
    ∑ h : FinePairDensityIndex M, |finePairDensityWeight a b M h| ≤
      2 * ordinaryDensityActivityBase a b^2 * Real.exp (M * exteriorTau ((a+b)/(b-a))) := by
  have hp : |finePairDensityPrefactor a b| = |b / densityMargin a b 0|^2 := by
    grind [finePairDensityPrefactor]
  have he : Real.exp (2 * exteriorTau ((a+b)/(b-a))) ≤
      Real.exp (1 + exteriorTau ((a+b)/(b-a)))^2 := by
    rw [← Real.exp_nat_mul]
    simp
  apply (finePairDensityWeight_exponential_cost a b ha hab M).trans
  rw [hp, ordinaryDensityActivityBase, mul_pow]
  have h0 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * |b / densityMargin a b 0|^2)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

theorem finePairRowMass_unit_le (d D M q) (hD : 1 ≤ D)
    (a b) (ha : 0 < a) (hab : a < b) (C ℓ N) :
    finePairRowMass d D M q a b C ℓ N .unit ≤
      ordinaryDensityActivityBase a b^2 * D^2 *
        Real.exp (D * exteriorTau ((a+b)/(b-a))) * sourceResponseCost q C := by
  rw [finePairRowMass_unit]
  have hden := densityPacketWeight_exponential_cost a b ha hab D 2 D (by norm_num) hD
  have hmat := finePairUnitMatrix_l1_le d D
  have hc : 0 ≤ (∑ h : Fin _, |responseWeight q h|) * (2*C^2) := by positivity
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul hden hmat (Finset.sum_nonneg fun _ _ =>
    by positivity) (by positivity)) hc
  unfold ordinaryDensityActivityBase sourceResponseCost spatialMatrixL1 at *
  linarith

theorem finePairRowMass_coarse_le (d) [NeZero d] (D M q) (hD : 1 ≤ D)
    (a b) (ha : 0 < a) (hab : a < b) (C ℓ N) (hℓ : 0 ≤ ℓ) :
    finePairRowMass d D M q a b C ℓ N .coarse ≤
      ordinaryDensityActivityBase a b^2 * D^2 *
        Real.exp (D * exteriorTau ((a+b)/(b-a))) * sourceResponseCost q C *
          (128 * d * ℓ^2) := by
  rw [finePairRowMass_coarse d D M q a b C ℓ N hℓ]
  have hden := densityPacketWeight_exponential_cost a b ha hab D 2 D (by norm_num) hD
  have hmat := mul_le_mul_of_nonneg_right (finePairDistanceMatrix_l1_le d D)
    (by positivity : 0 ≤ ℓ^2/2)
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul hden hmat (by positivity : 0 ≤
    (∑ i, ∑ j, |finePairDistanceMatrix d D i j|) * (ℓ^2/2)) (by positivity)) (sourceResponseCost_nonneg q C)
  unfold ordinaryDensityActivityBase sourceResponseCost spatialMatrixL1 at *
  linarith

theorem finePairRowMass_fine_le (d) [NeZero d] (D M q a b) (ha : 0 < a) (hab : a < b) (C ℓ N) (hℓ : 0 ≤ ℓ) (hℓN : ℓ ≤ N) :
    finePairRowMass d D M q a b C ℓ N .fine ≤
      ordinaryDensityActivityBase a b^2 *
        Real.exp (M * exteriorTau ((a+b)/(b-a))) * sourceResponseCost q C *
          (256 * d * N^2) := by
  rw [finePairRowMass_fine d D M q a b C ℓ N hℓ hℓN]
  have hden := finePairDensityWeight_le_base a b ha hab M
  have hdiff : 0 ≤ (N^2-ℓ^2)/2 := by nlinarith
  have hmat := mul_le_mul_of_nonneg_right (finePairDistanceMatrix_l1_le d D) hdiff
  have hmat' : (∑ i, ∑ j, |finePairDistanceMatrix d D i j|) * ((N^2-ℓ^2)/2) ≤
      128 * d * N^2 := by
    apply hmat.trans
    nlinarith
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul hden hmat' (by positivity) (by positivity)) (sourceResponseCost_nonneg q C)
  unfold ordinaryDensityActivityBase sourceResponseCost spatialMatrixL1 at *
  linarith

theorem finite_geometric_tail_le_two_mul {q : ℝ} (hq : 0 ≤ q) (hqh : q ≤ 1 / 2)
    (m) : ∑ j ∈ Finset.range m, q ^ (j + 1) ≤ 2 * q := by
  calc
    _ = q * ∑ j ∈ Finset.range m, q ^ j := by rw [Finset.mul_sum]; ring
    _ ≤ _ :=
      by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_geometric_two_le m) hq
    _ = _ := mul_comm _ _

section
attribute [local instance] Classical.propDecidable
theorem finite_activity_fin_tail_le (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hqh : q ≤ 1/2) (m) (B : Fin m → ℝ)
    (hB : ∀ j, B j ≤ K*q^(j.val+1)) :
    ∑ j, B j ≤ 2*K*q := by
  calc
    _ ≤ _ := Finset.sum_le_sum (by grind)
    _ = K * ∑ j : Fin m, q^(j.val+1) := (Finset.mul_sum _ _ _).symm
    _ = _ := congrArg _ (Fin.sum_univ_eq_sum_range (fun j => q^(j+1)) m)
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_geometric_tail_le_two_mul hq hqh m) hK
    _ = _ := by ring

theorem higherBandCoarseActivity_geometric_le (hd : 0 < d) (hD : 1 ≤ D)
    (a b C lam ℓ N μ B) (ha : 0 < a) (hab : a < b)
    (hℓ : 0 ≤ ℓ) (hN : 1 ≤ N) (hμ : 0 ≤ μ) (hbase1 : μ*(1+Real.log N) ≤ 1)
    (hB : 0 ≤ B) (hbB : ordinaryDensityActivityBase a b ≤ B) (j) :
    higherBandCoarseActivity d D M q a b C lam ℓ N μ j ≤
      higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C) *
      D^2 * Real.exp (D*exteriorTau ((a+b)/(b-a))) * (N*ℓ) *
      higherBandGeometricRatio d D (higherBandGeometricConstant B (higherBandInterpolationBase d lam))
        (1+Real.log N) (μ*(1+Real.log N)) 1^(j.val+1) := by
  unfold higherBandCoarseActivity higherBandFilteredMass
  split_ifs with hi
  · exact (higherBandRowMass_le_activityCap_of_fine d (j.val+3) D D q (by omega) hD
      a b ha hab C lam ℓ _ hi.1 false (by simp)).trans (higherBandRowActivityCap_coarse_geometric_le (r := j.val+3) (D := D) (q := q)
      hd (by omega) a b C lam N μ ℓ B hN hμ hbase1 hi.1 hB hbB)
  · have hH : 0 ≤ 1+Real.log N := by linarith [Real.log_nonneg hN]
    unfold higherBandGeometricPrefactor higherBandInterpolationBase higherBandGeometricRatio
      higherBandGeometricConstant sourceResponseCost
    positivity

theorem higherBandFineActivity_geometric_le (hd : 0 < d) (hD : 1 ≤ D)
    (a b C lam ℓ N μ B) (ha : 0 < a) (hab : a < b)
    (hN : 1 ≤ N) (hμ : 0 ≤ μ) (hbase1 : μ*(1+Real.log N) ≤ 1)
    (hB : 0 ≤ B) (hbB : ordinaryDensityActivityBase a b ≤ B) (j) :
    higherBandFineActivity d D M q a b C lam ℓ N μ j ≤
      higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C) *
      D^2 * Real.exp (M*exteriorTau ((a+b)/(b-a))) * N^2 *
      higherBandGeometricRatio d D (higherBandGeometricConstant B (higherBandInterpolationBase d lam))
        (1+Real.log N) (μ*(1+Real.log N)) 2^(j.val+1) := by
  unfold higherBandFineActivity higherBandFilteredMass
  split_ifs with hi
  · have hLT := (hi.2.1 rfl).le
    have hmass := higherBandRowMass_le_activityCap_of_fine d (j.val+3) M D q (by omega) hD
      a b ha hab C lam ℓ (higherBandTargetScale d (j.val+3) N μ) hi.1 true (by intro _; exact hLT)
    exact hmass.trans (higherBandRowActivityCap_fine_geometric_le (r := j.val+3) (M := M) (D := D) (q := q)
      hd (by omega) a b C lam N μ B hN hμ hbase1 hi.1 hB hbB)
  · have hH : 0 ≤ 1+Real.log N := by linarith [Real.log_nonneg hN]
    unfold higherBandGeometricPrefactor higherBandInterpolationBase higherBandGeometricRatio
      higherBandGeometricConstant sourceResponseCost
    positivity

/-- The entire actual selected higher family obeys the paper's geometric
activity estimate. Only elementary inequalities on the computed source scales
are inputs; every component measure estimate is derived above. -/
theorem higherBandFamily_activity_bound (hd : 0 < d) (hD : 1 ≤ D)
    (a b C lam ℓ N μ B q1 q2) (ha : 0 < a) (hab : a < b)
    (hℓ : 0 ≤ ℓ) (hN : 1 ≤ N) (hμ : 0 ≤ μ) (hbase1 : μ*(1+Real.log N) ≤ 1)
    (hB : 0 ≤ B) (hbB : ordinaryDensityActivityBase a b ≤ B)
    (hq1 : q1 = higherBandGeometricRatio d D
      (higherBandGeometricConstant B (higherBandInterpolationBase d lam)) (1+Real.log N) (μ*(1+Real.log N)) 1)
    (hq2 : q2 = higherBandGeometricRatio d D
      (higherBandGeometricConstant B (higherBandInterpolationBase d lam)) (1+Real.log N) (μ*(1+Real.log N)) 2)
    (hq1h : q1 ≤ 1/2) (hq21 : q2 ≤ q1) (hsmall : D^2*q1 ≤ 1)
    (hcoarse : Real.exp (D*exteriorTau ((a+b)/(b-a)))*ℓ ≤ N) :
    highRowTotalMass (higherBandFamilyData d k D M q a b C lam ℓ N μ).rowMass ≤
      4 * higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C) *
        N^2 * Real.exp (M*exteriorTau ((a+b)/(b-a))) := by
  let K := higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C)
  let ED := Real.exp (D*exteriorTau ((a+b)/(b-a)))
  let EM := Real.exp (M*exteriorTau ((a+b)/(b-a)))
  have hK : 0 ≤ K := by
    unfold K higherBandGeometricPrefactor higherBandInterpolationBase sourceResponseCost
    positivity
  have hH : 0 ≤ 1+Real.log N := by linarith [Real.log_nonneg hN]
  have hq10 : 0 ≤ q1 := by rw [hq1]; unfold higherBandGeometricRatio higherBandGeometricConstant higherBandInterpolationBase; positivity
  have hq20 : 0 ≤ q2 := by rw [hq2]; unfold higherBandGeometricRatio higherBandGeometricConstant higherBandInterpolationBase; positivity
  have hτ : 0 ≤ exteriorTau ((a+b)/(b-a)) := by
    apply exteriorTau_nonneg
    apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    linarith
  have hEM : 1 ≤ EM := Real.one_le_exp (by positivity)
  have hsmall2 : D^2*q2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hq21 (sq_nonneg _)).trans hsmall
  have hc' : ∑ j, higherBandCoarseActivity d D M q a b C lam ℓ N μ j ≤ 2*K*N^2 := by
    apply (finite_activity_fin_tail_le (K := K*D^2*ED*N*ℓ) (by positivity)
    hq10 hq1h _ (higherBandCoarseActivity d D M q a b C lam ℓ N μ) fun j => by
      have hh := higherBandCoarseActivity_geometric_le (M := M) (q := q) hd hD a b C lam ℓ N μ B ha hab hℓ hN hμ hbase1 hB hbB j
      grind).trans
    calc
      _ = 2*K*N*(ED*ℓ)*(D^2*q1) := by ring
      _ ≤ 2*K*N*N*1 := by gcongr
      _ = _ := by ring
  have hf' : ∑ j, higherBandFineActivity d D M q a b C lam ℓ N μ j ≤ 2*K*N^2*EM := by
    apply (finite_activity_fin_tail_le (K := K*D^2*EM*N^2) (by positivity)
    hq20 (hq21.trans hq1h) _ (higherBandFineActivity d D M q a b C lam ℓ N μ) (by grind [higherBandFineActivity_geometric_le])).trans
    calc
      _ = 2*K*N^2*EM*(D^2*q2) := by ring
      _ ≤ _ := by gcongr
      _ = _ := mul_one _
  rw [higherBandFamily_totalMass_eq]
  have hm := mul_le_mul_of_nonneg_left hEM (by positivity : 0 ≤ 2*K*N^2)
  linarith

end

theorem source_exteriorTau_nonneg (ha : 0 < a) (hab : a < b) :
    0 ≤ exteriorTau ((a+b)/(b-a)) := by
  apply exteriorTau_nonneg
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  linarith

theorem finePairTotalMass_activity_bound (d) [NeZero d] (k D M q : ℕ) (hD : 1 ≤ D)
    (a b C ℓ N) (ha : 0 < a) (hab : a < b) (hℓ : 0 ≤ ℓ) (hℓN : ℓ ≤ N)
    (hunit : D^2*Real.exp (D*exteriorTau ((a+b)/(b-a))) ≤ N^2)
    (hcoarse : D^2*Real.exp (D*exteriorTau ((a+b)/(b-a)))*ℓ^2 ≤ 2*N^2) :
    highRowTotalMass (finePairRowData d k D M q a b C ℓ N).rowMass ≤
      ordinaryDensityActivityBase a b^2 * sourceResponseCost q C * (1+512*d) *
        N^2 * Real.exp (M*exteriorTau ((a+b)/(b-a))) := by
  let K := ordinaryDensityActivityBase a b^2 * sourceResponseCost q C
  let EM := Real.exp (M*exteriorTau ((a+b)/(b-a)))
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (sourceResponseCost_nonneg q C)
  have hEM : 1 ≤ EM := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (source_exteriorTau_nonneg ha hab))
  have hu : finePairRowMass d D M q a b C ℓ N .unit ≤ K*N^2 := by
    apply (finePairRowMass_unit_le d D M q hD a b ha hab C ℓ N).trans
    nlinarith
  have hc : finePairRowMass d D M q a b C ℓ N .coarse ≤ 256*d*K*N^2 := by
    apply (finePairRowMass_coarse_le d D M q hD a b ha hab C ℓ N hℓ).trans
    calc
      _ = 128*d*K*(D^2*Real.exp _*ℓ^2) := by ring
      _ ≤ 128*d*K*(2*N^2) := by gcongr
      _ = _ := by ring
  have hf := finePairRowMass_fine_le d D M q a b ha hab C ℓ N hℓ hℓN
  have hu' : finePairRowMass d D M q a b C ℓ N .unit ≤ K*N^2*EM := by
    apply hu.trans
    simpa using mul_le_mul_of_nonneg_left hEM (by positivity)
  have hc' : finePairRowMass d D M q a b C ℓ N .coarse ≤ 256*d*K*N^2*EM := by
    apply hc.trans
    simpa using mul_le_mul_of_nonneg_left hEM (by positivity)
  have he : (Finset.univ : Finset FinePairRowTag) = {.unit, .coarse, .fine} := by
    rfl
  change ∑ i, finePairRowMass d D M q a b C ℓ N i ≤ _
  grind

def sourceActivityConstant (d q C B lam) :=
  B^2 * sourceResponseCost q C * (1+512*d) + B * sourceResponseCost q C +
    4 * higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C)

theorem sourceActivityConstant_nonneg (d q C B lam) (hB : 0 ≤ B) :
    0 ≤ sourceActivityConstant d q C B lam := by
  unfold sourceActivityConstant higherBandGeometricPrefactor higherBandInterpolationBase sourceResponseCost
  positivity

/-- The actual complete finite row family has a fixed total activity constant.
The hypotheses are elementary inequalities on the computed source scales. -/
theorem sourceRows_activity_bound [NeZero d] (hd : 0 < d) (hD : 1 ≤ D)
    (a b C lam ℓ N μ B q1 q2) (ha : 0 < a) (hab : a < b)
    (hℓ : 0 ≤ ℓ) (hℓN : ℓ ≤ N) (hN : 1 ≤ N) (hμ : 0 ≤ μ) (hbase1 : μ*(1+Real.log N) ≤ 1)
    (hB : 0 ≤ B) (hbB : ordinaryDensityActivityBase a b ≤ B)
    (hq1 : q1 = higherBandGeometricRatio d D
      (higherBandGeometricConstant B (higherBandInterpolationBase d lam)) (1+Real.log N) (μ*(1+Real.log N)) 1)
    (hq2 : q2 = higherBandGeometricRatio d D
      (higherBandGeometricConstant B (higherBandInterpolationBase d lam)) (1+Real.log N) (μ*(1+Real.log N)) 2)
    (hq1h : q1 ≤ 1/2) (hq21 : q2 ≤ q1) (hsmall : D^2*q1 ≤ 1)
    (hcoarse : Real.exp (D*exteriorTau ((a+b)/(b-a)))*ℓ ≤ N)
    (hsingle : D*Real.exp (D*exteriorTau ((a+b)/(b-a))) ≤ N)
    (hpair : D^2*Real.exp (D*exteriorTau ((a+b)/(b-a)))*ℓ^2 ≤ 2*N^2) :
    highRowTotalMass (sourceRowData d k D M q a b C lam ℓ N μ).rowMass ≤
      sourceActivityConstant d q C B lam * N^2 * Real.exp (M*exteriorTau ((a+b)/(b-a))) := by
  let A := ordinaryDensityActivityBase a b
  let EM := Real.exp (M*exteriorTau ((a+b)/(b-a)))
  let ED := Real.exp (D*exteriorTau ((a+b)/(b-a)))
  have hA : 0 ≤ A := by unfold A ordinaryDensityActivityBase; positivity
  have hED : 1 ≤ ED := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (source_exteriorTau_nonneg ha hab))
  have hEM : 1 ≤ EM := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (source_exteriorTau_nonneg ha hab))
  have hunit : D^2*ED ≤ N^2 := by
    have h1 := mul_le_mul_of_nonneg_left hED (by positivity : 0 ≤ D^2*ED)
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ D*ED) hsingle 2
    linarith
  have hp' : highRowTotalMass (finePairRowData d k D M q a b C ℓ N).rowMass ≤
      B^2*sourceResponseCost q C*(1+512*d)*N^2*EM := by
    apply (finePairTotalMass_activity_bound d k D M q hD a b C ℓ N ha hab hℓ hℓN hunit hpair).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hbB 2) (sourceResponseCost_nonneg q C))
        (by positivity)) (sq_nonneg N)) (by positivity)
  have hs := singletonRowMass_exponential_bound d D q hD a b ha hab C
  have hs' : singletonRowMass d D q a b C ≤ B*sourceResponseCost q C*N^2*EM := by
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hbB hsingle (by positivity) hB) (sourceResponseCost_nonneg q C)
    have h3 := mul_le_mul_of_nonneg_left (by
      have hsq : N ≤ N^2 := by nlinarith
      apply hsq.trans
      simpa using mul_le_mul_of_nonneg_left hEM (sq_nonneg N)) (mul_nonneg hB (sourceResponseCost_nonneg q C))
    dsimp [ordinaryDensityActivityBase, sourceResponseCost] at h2
    unfold sourceResponseCost at h3
    dsimp [sourceResponseCost] at hs ⊢
    linarith
  have hh := higherBandFamily_activity_bound (k := k) (M := M) (q := q) hd hD
    a b C lam ℓ N μ B q1 q2 ha hab hℓ hN hμ hbase1 hB hbB hq1 hq2 hq1h hq21 hsmall hcoarse
  rw [sourceRowTotalMass_eq]
  unfold sourceActivityConstant
  linarith

theorem source_pair_polynomial_exponential_le (hD : 0 ≤ D) :
    D^2*Real.exp (-D) ≤ 2 := by
  have hp := Real.pow_div_factorial_le_exp D hD 2
  have hs : D^2 ≤ 2*Real.exp D := by linarith
  have h := mul_le_mul_of_nonneg_right hs (Real.exp_pos (-D)).le
  have he : Real.exp D * Real.exp (-D) = 1 := by rw [← Real.exp_add]; simp
  linarith

/-- The actual common cutoff cancels both scale powers and one exterior exponent. -/
theorem source_pair_coarse_scale_le (hD : 0 ≤ D)
    (hc0 : 1 ≤ c0) (htau : tau ≤ c0) :
    D^2*Real.exp (tau*D)*(N*Real.exp (-c0*D))^2 ≤ 2*N^2 := by
  have he : Real.exp ((tau-2*c0)*D) ≤ Real.exp (-D) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hp := source_pair_polynomial_exponential_le hD
  have hm := mul_le_mul_of_nonneg_left he (sq_nonneg D)
  have hid : D^2*Real.exp (tau*D)*(N*Real.exp (-c0*D))^2 =
      N^2*(D^2*Real.exp ((tau-2*c0)*D)) := by
    rw [mul_pow, ← Real.exp_nat_mul, show (tau-2*c0)*D = tau*D+2*-c0*D by ring, Real.exp_add]
    ring
  nlinarith

theorem sourceRows_shrunk_activity_bound {d k D M q : ℕ} [NeZero d] (hd : 0 < d) (hD : 1 ≤ D)
    (a b C lam N μ c0 q1 q2) (ha : 0 < a)
    (hshrink : a+(M : ℝ)⁻¹ < b-(M : ℝ)⁻¹) (htau : shrunkDensityExponent a b M ≤ c0)
    (hc0 : 1 ≤ c0) (hN : 1 ≤ N) (hμ : 0 ≤ μ) (hbase1 : μ*(1+Real.log N) ≤ 1)
    (hDN : D*Real.exp (c0*D) ≤ N)
    (hq1 : q1 = higherBandGeometricRatio d D (higherBandSourceCact d a b c0 lam)
      (1+Real.log N) (μ*(1+Real.log N)) 1)
    (hq2 : q2 = higherBandGeometricRatio d D (higherBandSourceCact d a b c0 lam)
      (1+Real.log N) (μ*(1+Real.log N)) 2)
    (hq1h : q1 ≤ 1/2) (hq21 : q2 ≤ q1) (hsmall : D^2*q1 ≤ 1) :
    highRowTotalMass (sourceRowData d k D M q (a+(M : ℝ)⁻¹) (b-(M : ℝ)⁻¹) C lam
      (N*Real.exp (-c0*D)) N μ).rowMass ≤
      sourceActivityConstant d q C (uniformOrdinaryDensityActivityBase a b c0) lam *
        N^2 * Real.exp (shrunkDensityExponent a b M*M) := by
  have ht : 0 ≤ (M : ℝ)⁻¹ := by simp
  have hap : 0 < a+(M : ℝ)⁻¹ := by linarith
  have hab : a < b := by linarith
  have hd0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hN0 : 0 ≤ N := by linarith
  have he : exteriorTau ((a+(M : ℝ)⁻¹+(b-(M : ℝ)⁻¹))/(b-(M : ℝ)⁻¹-(a+(M : ℝ)⁻¹))) =
      shrunkDensityExponent a b M := by
    rw [exteriorTau_sqrt_ratio _ _ hap hshrink]
    rfl
  have hℓ : 0 ≤ N*Real.exp (-c0*D) := by positivity
  have hsingle : D*Real.exp (D*shrunkDensityExponent a b M) ≤ N := by
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hd0).trans hDN
  have hpair := source_pair_coarse_scale_le (N := N) hd0 hc0 htau
  have hcoarse : Real.exp (D*shrunkDensityExponent a b M)*(N*Real.exp (-c0*D)) ≤ N := by
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htau) hd0)) hN0
    calc
      _ = N*Real.exp ((shrunkDensityExponent a b M-c0)*D) := by
        rw [sub_mul, Real.exp_sub, show -c0*(D : ℝ) = -(c0*(D : ℝ)) by ring, Real.exp_neg]
        ring
      _ ≤ N := by linarith
  have hh := sourceRows_activity_bound (k := k) (M := M) (q := q) hd hD
    _ _ C lam _ N μ
    _ q1 q2 hap hshrink hℓ (by
    have hh : Real.exp (-c0*D) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith) hN hμ hbase1 (by
    unfold uniformOrdinaryDensityActivityBase
    positivity) (ordinaryDensityActivityBase_shrunk_le ha ht hshrink htau)
    hq1 hq2 hq1h hq21 hsmall (by grind)
    (by grind)
    (by grind)
  grind

def sourceSaddleActivityConstant (d q a b C lam) :=
  1 + sourceActivityConstant d q C
    (uniformOrdinaryDensityActivityBase a b (densityIntervalExponent a b+1)) lam

theorem sourceSaddleActivityConstant_positive (d q a b C lam)
    (ha : 0 < a) (hab : a < b) : 0 < sourceSaddleActivityConstant d q a b C lam := by
  have hB : 0 ≤ uniformOrdinaryDensityActivityBase a b (densityIntervalExponent a b+1) := by
    unfold uniformOrdinaryDensityActivityBase
    positivity
  have h := sourceActivityConstant_nonneg d q C _ lam hB
  unfold sourceSaddleActivityConstant
  linarith

def sourceSaddleTotalMass (d k q : ℕ) (s a b C lam shift x) :=
  let tau := densityIntervalExponent a b
  let m := lowerSaddleCoefficient s d tau
  let theta := lowerSaddleTheta s d tau
  let M := lowerSaddleM m x
  let D := lowerSaddleD d m x
  let N := lowerSaddleN s d m theta shift (shrunkDensityExponent a b) x
  let mu := lowerSaddleMu d m theta shift x
  let ell := lowerAliasCutoff s d m theta shift (tau+1) (shrunkDensityExponent a b) x
  highRowTotalMass (sourceRowData d k D M q (a+(M : ℝ)⁻¹) (b-(M : ℝ)⁻¹) C lam ell N mu).rowMass

/-- A fixed positive constant bounds the entire actual row activity for
all sufficiently large sample scales and every spatial grid. No activity,
row-budget, density-neighborhood, or selected-target hypothesis is assumed. -/
theorem sourceSaddleTotalMass_eventually_bound (d q : ℕ) [NeZero d]
    (s a b C lam shift) (hs : 1 < s) (hd : 4*s < (d : ℝ))
    (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x in atTop, ∀ k,
      sourceSaddleTotalMass d k q s a b C lam shift x ≤
        sourceSaddleActivityConstant d q a b C lam *
          lowerSaddleN s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
            (lowerSaddleTheta s d (densityIntervalExponent a b)) shift (shrunkDensityExponent a b) x^2 *
          Real.exp (shrunkDensityExponent a b (lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent a b)) x)*
            lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent a b)) x) := by
  let tau := densityIntervalExponent a b
  let c0 := tau+1
  let m := lowerSaddleCoefficient s d tau
  let theta := lowerSaddleTheta s d tau
  have hτ : 0 < tau := densityIntervalExponent_pos ha hab
  have hc0 : 1 ≤ c0 := by linarith
  have hm : 0 < m := lowerSaddleCoefficient_pos hs hd hτ
  have htheta : 0 < theta := lowerSaddleTheta_pos hs hd hτ
  have hdR : (0 : ℝ) < d := by linarith
  have hdNat : 0 < d := by simp_all
  obtain ⟨Cτ, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  have hM := lowerSaddleM_tendsto_atTop hm
  filter_upwards [actual_lowerAlias_hierarchy (Cact := higherBandSourceCact d a b c0 lam)
    (Cs := 1) hs hd ha hab (higherBandSourceCact_positive d ha hab) (by norm_num) shift, hM.inv_tendsto_atTop.eventually (gt_mem_nhds (by linarith : 0 < (b-a)/2)), hM.eventually (eventually_ge_atTop 1),
    (lowerSaddleN_tendsto_atTop hs hd hm htheta hcontrol shift).eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with x hx hsh hMx hNx hxp
  intro k
  let M := lowerSaddleM m x
  let D := lowerSaddleD d m x
  let N := lowerSaddleN s d m theta shift (shrunkDensityExponent a b) x
  let mu := lowerSaddleMu d m theta shift x
  let ell := lowerAliasCutoff s d m theta shift c0 (shrunkDensityExponent a b) x
  rcases hx with ⟨hell, htau, hbase, _, _, hq21, hq1, hDq, _, hsingle, _, _⟩
  have hD : 1 ≤ D := by
    have hc : (d+8)/4*M ≤ (D : ℝ) := Nat.le_ceil _
    have hh : (1 : ℝ) ≤ D := by nlinarith
    simp_all
  have hmu : 0 ≤ mu := by
    unfold mu
    rw [lowerSaddleMu_eq_exp hxp]
    positivity
  have hshrink : a+(M : ℝ)⁻¹ < b-(M : ℝ)⁻¹ := by
    change (M : ℝ)⁻¹ < (b-a)/2 at hsh
    linarith
  have hDN : D*Real.exp (c0*D) ≤ N := by
    have he : Real.exp (c0*D) ≤ Real.exp (c0*(D+1)) := Real.exp_le_exp.mpr (by nlinarith)
    have hh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg D)
    linarith
  have hc : sourceActivityConstant d q C (uniformOrdinaryDensityActivityBase a b c0) lam ≤
      sourceSaddleActivityConstant d q a b C lam := by grind [sourceSaddleActivityConstant]
  apply (sourceRows_shrunk_activity_bound (k := k) (q := q) hdNat hD
    a b C lam N mu c0
    _
    _
    ha hshrink htau hc0 hNx hmu hbase hDN rfl rfl hq1 hq21 hDq).trans
  gcongr

section
attribute [local instance] Classical.propDecidable
section
attribute [local irreducible] highUnionSourceDensity highUnionSourceRegression highUnionSourceState
  historyMarkedAppend highRawSampleLikelihood massPowerNormalizer
/-- Exact spatial factorial series in the original normalized experiment. -/
def highSourceSpatialSeries (d k n) [NeZero k] (pMinus cMass)
    (H : HighWindowLabels d k → (r : ℕ) → (Fin r → Covariate d) → ℝ) :=
  (3^d : ℕ)*∑ j : HighWindowLabels d k, ∑ r ∈ Finset.range (n+1),
    (n*highFixedScoreDenominator pMinus cMass*(2/k)^d)^r /
      r.factorial*∫ u, H j r u
        ∂Measure.pi fun _ => volume.restrict (spatialPatchBox d)

variable {d k D : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (R : HighUnionRowData d k D I E)
    {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
    (hpos : ∀ i, 0 < R.rowMass i)

include G hpos in
theorem highUnionSource_raw_fisher_bound
    (ν : Measure (HistoryMarked (fun i j => j ∈ highNeighborLabels d k i) (HighUnionMark E)))
    [IsProbabilityMeasure ν] (n : ℕ) (hk : 4 ≤ k)
    (a V η cMass : ℝ) (ha : a ≠ 0) (hcMass : 0 < cMass)
    (hq : ∀ h x y, cMass ≤ ternaryMass a (highUnionSourceRegression C R η h x) V y)
    (hDensity : ∀ j h (x : Fin n → Covariate d),
      (∫ e, highUnionActivation R (highCenterMix C) e *
        ∏ i, highUnionSourceResetDensity C R j h e (x i) ∂highUnionLaw R (highCenterMix C)) = 0)
    (H : HistoryMarked (fun i j => j ∈ highNeighborLabels d k i) (HighUnionMark E) →
      HighWindowLabels d k → (r : ℕ) → (Fin r → Covariate d) → ℝ)
    (hH : ∀ h j r, Integrable (H h j r)
      (Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d))))
    (hH0 : ∀ h j r u, 0 ≤ H h j r u)
    (hdom : ∀ h j r x, (∀ i, x i ∈ highTorusPatch d k j) →
      selectedRawSquareEnergy (highUnionSourceRawNumerator C R r a V η h j) x ≤
        H h j r (highPatchProductChart d k j x))
    (B : ℝ) (hB : 0 ≤ B)
    (hbudget : ∀ h, highSourceSpatialSeries d k n C.densityLower cMass (H h) ≤ B) :
    let D := highHistoryLikelihoodDerivative (fun i j => j ∈ highNeighborLabels d k i)
      (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h)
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
  have hs (h) := highUnionSource_sample_fisher_bound C R G hpos n hk a V η cMass ha hcMass
    hq hDensity h _ (hH h) (hH0 h) (hdom h)
  have hj := high_raw_joint_fisher_integrable_bound ν n a V p F hp hF
    C.densityLower C.densityUpper C.densityLower_pos
    (highUnionSourceDensity_coarse_interval C R G) (by grind)
    (highHistoryLikelihoodDerivative _
    (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h)
    (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C)) n a V η p F) (highHistoryLikelihoodDerivative_measurable
    _
    (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h)
    (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C))
    (highUnionActivation_measurable R G.activation_measurable _) n a V η p F hp hF) B hB
    (fun h => by exact (hs h).1)
    (fun h => by
      have hb0 := hbudget h
      grind [highSourceSpatialSeries, highHistoryLikelihoodScore])
  have hG :=
    massPowerNormalizer_pos ν _ (highRawDensityMass_joint_measurable p hp) n
      C.densityLower C.densityUpper C.densityLower_pos
      fun h => highRawDensityMass_mem_Icc _ hp.of_uncurry_left
        C.densityLower C.densityUpper C.densityLower_pos
        (Filter.Eventually.of_forall (highUnionSourceDensity_coarse_interval C R G h))
  use hj.1
  exact (mul_le_mul_of_nonneg_left hj.2 (inv_nonneg.mpr hG.le)).trans_eq (by grind)
end

section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
theorem highUnionSourceResetDensity_product_zero_of_density_projection
     [NeZero k] [LinearOrder (HighWindowLabels d k)]
    {I : Type*} [Fintype I] {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)] (C)
    (R : HighUnionRowData d k F I E) (G : HighUnionSourceGuards C M Cfr R)
    (hpos : ∀ i, 0 < R.rowMass i)
    (D : I → Type*) [∀ i, MeasurableSpace (D i)]
    (project : (i : I) → E i → D i) (lift : (i : I) → D i → E i)
    (hlift : ∀ i, Measurable (lift i))
    (hSlope : ∀ j i e x, R.rowSlope j i e x = R.rowSlope j i (lift i (project i e)) x)
    (hIntercept : ∀ i e, R.rowIntercept i e = R.rowIntercept i (lift i (project i e)))
    (hRowZero : ∀ i, ∀ H, Measurable H → ∀ L,
      (∀ z, ‖H z‖ ≤ L) → ∫ e, R.rowActivation i e * H (project i e) ∂(R.rowLaw i) = 0)
    (j h n) (x : Fin n → Covariate d) :
    ∫ e, highUnionActivation R (highCenterMix C) e *
      ∏ i, highUnionSourceResetDensity C R j h e (x i) ∂highUnionLaw R (highCenterMix C) = 0 := by
  let Fobs := fun e => ∏ i, highUnionSourceResetDensity C R j h e (x i)
  have hF : Measurable Fobs := Finset.measurable_fun_prod _ fun i _ =>
    (highUnionSourceResetDensity_measurable C R G j h).comp (measurable_id.prodMk measurable_const)
  have hFb e : ‖Fobs e‖ ≤ C.densityUpper^n := finite_density_product_abs_bound
      _ C.densityUpper
      (by linarith [C.one_lt_densityUpper])
      fun i => highUnionSourceResetDensity_abs_le C R G j h e _
  have hp i e z :
      highUnionSourceResetDensity C R j h (Sum.inl ⟨i,e⟩) z =
      highUnionSourceResetDensity C R j h (Sum.inl ⟨i,lift i (project i e)⟩) z := by
    unfold highUnionSourceResetDensity highUnionSourceDensity
    rw [highUnionSourceState_append,highUnionSourceState_append]
    change (if z ∈ highTorusPatch d k j then R.rowSlope j i e z * _ + R.rowIntercept i e else _) =
      if z ∈ highTorusPatch d k j then R.rowSlope j i (lift i _) z * _ +
        R.rowIntercept i (lift i _) else _
    grind
  have hrow i : ∫ e, R.rowActivation i e * Fobs (Sum.inl ⟨i,e⟩) ∂(R.rowLaw i) = 0 := by
    calc
      _ = _ :=
        by grind
      _ = 0 := hRowZero i (fun z => Fobs (Sum.inl ⟨i,lift i z⟩)) (hF.comp
      (measurable_inl.comp ((rowSigmaMk_measurable i).comp (hlift i)))) _ fun z => hFb _
  rw [highUnionSource_bounded_action C R G hpos Fobs hF _ hFb]
  simp_all

/-- Complete actual singleton, pair, and higher coarse/fine rows have
conditional density-product zero mass at every count. -/
theorem completeSourceDensity_product_zero {d k D M q : ℕ}
    [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C) (hD : 3 ≤ D) (hq : 1 ≤ q)
    (hM : highCenterResolutionThreshold C ≤ M)
    (Cfr lam ℓ N μ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)
    (j h n) (x : Fin n → Covariate d) :
    ∫ e, highUnionActivation (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C) e *
      ∏ i, highUnionSourceResetDensity C (completeSourceRows C k D M q Cfr lam ℓ N μ)
        j h e (x i) ∂highUnionLaw (completeSourceRows C k D M q Cfr lam ℓ N μ) (highCenterMix C) = 0 := by
  let a := C.densityLower+1/M
  let b := C.densityUpper-1/M
  have ha := high_source_interval_numeric C _ hM
  have hpos := sourceRowMass_positive_actual d k D M q hD hq a b ha.1 ha.2 Cfr
    (by linarith) lam ℓ N μ hℓ hℓN
  let β₀ : HighFrameIndex d D := ⟨fun _ => 0,by simp⟩
  let r₀ : HighResponseMarkIndex _ q := ((β₀,β₀),(false,false),0)
  exact highUnionSourceResetDensity_product_zero_of_density_projection C (completeSourceRows C k D M q Cfr lam ℓ N μ)
    (completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN) hpos
    _
    _
    _
    (sourceRowDensityLift_measurable d D M q a b Cfr lam ℓ N μ r₀)
    (sourceRow_density_projection_slope d k D M q a b Cfr lam ℓ N μ r₀)
    (sourceRow_density_projection_intercept d k D M q a b Cfr lam ℓ N μ r₀)
    (sourceRow_density_observable_zero d k D M q a b Cfr lam ℓ N μ hpos) j h n x
end

end

section
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

/-- Tonelli gives the genuine density of the data marginal. -/
theorem map_snd_prod_withDensity (ν : Measure Ω) [SFinite ν] (μ) [SFinite μ]
    (f : Ω × Z → ℝ≥0∞) (hf : Measurable f) :
    ((ν.prod μ).withDensity f).map Prod.snd =
      μ.withDensity fun z => ∫⁻ ω, f (ω,z) ∂ν := by
  apply Measure.ext_of_lintegral
  intro G hG
  have hGm : Measurable fun z : Ω × Z => G z.2 := hG.comp measurable_snd
  rw [lintegral_map hG measurable_snd,
    lintegral_withDensity_eq_lintegral_mul _ hf hGm,
    lintegral_prod_symm' _ (hf.mul hGm),
    lintegral_withDensity_eq_lintegral_mul _ hf.lintegral_prod_left' hG]
  congr with z
  exact lintegral_mul_const (G z) (by fun_prop)

/-- A real bounded nonnegative joint likelihood has its Bochner average
as the genuine data marginal density. -/
theorem map_snd_prod_withDensity_ofReal (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ) [SFinite μ] (f : Ω × Z → ℝ) (hf : Measurable f)
    (C) (hC : 0 ≤ C) (hbound : ∀ z, 0 ≤ f z ∧ f z ≤ C) :
    ((ν.prod μ).withDensity fun z => ENNReal.ofReal (f z)).map Prod.snd =
      μ.withDensity fun z => ENNReal.ofReal (∫ ω, f (ω,z) ∂ν) := by
  rw [map_snd_prod_withDensity ν μ _ hf.ennreal_ofReal]
  congr 1
  funext z
  exact (ofReal_integral_eq_lintegral_ofReal (by
    apply Integrable.of_bound (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by grind)]
      grind) (Eventually.of_forall fun ω => (hbound _).1)).symm

/-- Positive actual likelihoods have a positive data marginal likelihood. -/
theorem integral_likelihood_pos (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f) (hf : Measurable f) (C : ℝ) (hpos : ∀ ω, 0 < f ω)
    (hbound : ∀ ω, f ω ≤ C) : 0 < ∫ ω, f ω ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) (by
    apply Integrable.of_bound hf.aestronglyMeasurable C
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by grind)]
      grind)]
  have hs : Function.support f = univ := by
    ext ω
    simpa using (hpos ω).ne'
  simp_all
end

section
variable {Ω : Type*} [MeasurableSpace Ω]

def highMarginalRawLikelihood (ν : Measure Ω) (n a V)
    (p F : Ω → Covariate d → ℝ) (z) :=
  ∫ ω, highRawSampleLikelihood n a V (p ω) (F ω) z ∂ν

theorem highMarginalRawLikelihood_measurable (ν) [SFinite ν]
    (n a V) (p F : Ω → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable (highMarginalRawLikelihood ν n a V p F) :=
  (highRawSampleLikelihood_joint_measurable n a V p F hp hF).stronglyMeasurable.integral_prod_left'.measurable

theorem highMarginalRawLikelihood_pos (ν) [IsProbabilityMeasure ν]
    (n a V P) (hP : 0 ≤ P) (ha : a ≠ 0)
    (p F : Ω → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
    (hpp : ∀ ω x, 0 < p ω x) (hpb : ∀ ω x, |p ω x| ≤ P)
    (hq : ∀ ω x y, 0 < ternaryMass a (F ω x) V y)
    (z) :
    0 < highMarginalRawLikelihood ν n a V p F z := by
  apply integral_likelihood_pos ν _
    (highRawSampleLikelihood_joint_measurable n a V p F hp hF).of_uncurry_right _
  · exact fun ω => highRawSampleLikelihood_pos n a V p F hpp hq ω z
  · exact fun ω => (le_abs_self _).trans
      (highRawSampleLikelihood_abs_le n a V P hP _ _ (hpb ω) ha
        (by grind) z)

/-- The genuine mixture sample density, with the actual constant G_n. -/
theorem highMassTilt_index_marginal_density (ν) [IsProbabilityMeasure ν]
    (n a V) (p F : Ω → Covariate d → ℝ)
    (hp hF aRaw bRaw) (haRaw : 0 < aRaw) (ha : a ≠ 0)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y) :
    highSampleIndexKernel n a V p F hp hF ∘ₘ
        massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n =
      (highSampleReference d n).withDensity fun z => ENNReal.ofReal
        (highMarginalRawLikelihood ν n a V p F z /
          massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n) := by
  let m := fun ω => highRawDensityMass (p ω)
  have hm := highRawDensityMass_joint_measurable p hp
  have hb ω :=
    highRawDensityMass_mem_Icc (p ω) hp.of_uncurry_left aRaw bRaw haRaw
      (by simp_all)
  have hG := massPowerNormalizer_pos ν m hm n aRaw bRaw haRaw hb
  let _ := massPowerTilt_isProbability ν m hm n aRaw bRaw haRaw hb
  have hpabs ω x : |p ω x| ≤ |bRaw| := by
    grind
  let L : Ω × (Fin n → Covariate d) × (Fin n → Fin 3) → ℝ := fun z =>
    highRawSampleLikelihood n a V (p z.1) (F z.1) z.2 / massPowerNormalizer ν m n
  have hLb (z) : 0 ≤ L z ∧ L z ≤ |bRaw|^n / massPowerNormalizer ν m n := by
    have hlb := highRawSampleLikelihood_abs_le n a V _ (abs_nonneg _) _ _ (hpabs z.1) ha (hq z.1) z.2
    exact ⟨div_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (by grind) (by grind)) hG.le, div_le_div_of_nonneg_right (by grind) hG.le⟩
  rw [← Measure.snd_compProd, Measure.snd,
    massPowerTilt_highSample_compProd ν n a V p F hp hF aRaw bRaw haRaw hraw, map_snd_prod_withDensity_ofReal ν _ L ((highRawSampleLikelihood_joint_measurable n a V p F hp hF).div_const _)
    _ (by positivity) hLb]
  simp [L, integral_div, highMarginalRawLikelihood, m]
end

section
attribute [local instance] Classical.propDecidable
def decodeTernaryResponse (a y : ℝ) : Fin 3 :=
  if y = -a then 0 else if y = 0 then 1 else 2

theorem decodeTernaryResponse_measurable (a) : Measurable (decodeTernaryResponse a) := by
  apply Measurable.ite (by simp) measurable_const
  exact Measurable.ite (by simp) measurable_const measurable_const

theorem decodeTernaryResponse_value (a) (ha : 0 < a) (y) :
    decodeTernaryResponse a (ternaryValue a y) = y := by
  have han : a ≠ -a := by linarith
  fin_cases y <;> simp [decodeTernaryResponse, ternaryValue, ha.ne', han]

def decodeDesignResponse (a) (z : Fin n → Observation d) :=
  (fun i => (z i).1, fun i => decodeTernaryResponse a (z i).2)

theorem decodeDesignResponse_measurable (a) :
    Measurable (decodeDesignResponse (d := d) (n := n) a) := by
  apply Measurable.prodMk
  · fun_prop
  · apply measurable_pi_lambda
    intro i
    exact (decodeTernaryResponse_measurable a).comp (by fun_prop)

theorem decodeDesignResponse_encode (a) (ha : 0 < a)
    (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :
    decodeDesignResponse a (encodeDesignResponse a z) = z := by
  apply Prod.ext
  · rfl
  · funext i
    exact decodeTernaryResponse_value a ha _

end

section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A marginal likelihood derivative has no more Fisher energy than
its genuine latent likelihood derivative. -/
theorem weighted_score_energy_contraction (ν : Measure Ω) (L D : Ω → ℝ)
    (hL : ∀ ω, 0 < L ω) (hiL : Integrable L ν) (hiD : Integrable D ν)
    (hiE : Integrable (fun ω => D ω ^ 2 / L ω) ν)
    (hmean : 0 < ∫ ω, L ω ∂ν) :
    (∫ ω, D ω ∂ν)^2 / ∫ ω, L ω ∂ν ≤ ∫ ω, D ω ^ 2 / L ω ∂ν := by
  let r := (∫ ω, D ω ∂ν) / ∫ ω, L ω ∂ν
  have he ω : (D ω - r * L ω)^2 / L ω =
      D ω^2 / L ω - 2*r*D ω + r^2*L ω := by
    grind
  have hn : 0 ≤ ∫ ω, (D ω - r * L ω)^2 / L ω ∂ν :=
    integral_nonneg fun ω => div_nonneg (sq_nonneg _) (by grind)
  have hv : ∫ ω, (D ω - r * L ω)^2 / L ω ∂ν =
      ∫ ω, D ω^2 / L ω ∂ν - 2*r*∫ ω, D ω ∂ν + r^2*∫ ω, L ω ∂ν := by
    have hv1 := integral_add (hiE.sub (hiD.const_mul (2*r))) (hiL.const_mul (r^2))
    rw [integral_sub' hiE (by fun_prop), integral_const_mul, integral_const_mul] at hv1
    simp_all
  have hr : -2*r*∫ ω, D ω ∂ν + r^2*∫ ω, L ω ∂ν =
      -(∫ ω, D ω ∂ν)^2 / ∫ ω, L ω ∂ν := by
    grind
  grind
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

def highMarginalLikelihoodDerivative [MeasurableSpace E]
    (dependent : J → J → Prop) (hsymm)
    (ν : Measure (HistoryMarked dependent E)) (π activation n a V η p F)
    (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :=
  ∫ ω, highHistoryLikelihoodDerivative dependent hsymm π activation n a V η p F ω z ∂ν

def highMarginalIndexScore [MeasurableSpace E]
    (dependent : J → J → Prop) (hsymm ν π activation n a V η) (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (z) :=
  highMarginalLikelihoodDerivative dependent hsymm ν π activation n a V η p F z /
    highMarginalRawLikelihood ν n a V p F z

def highMarginalRealScore [MeasurableSpace E]
    (dependent : J → J → Prop) (hsymm ν π activation n a V η) (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (z) :=
  highMarginalIndexScore dependent hsymm ν π activation n a V η p F (decodeDesignResponse a z)

theorem highMarginalIndexScore_measurable [MeasurableSpace E]
    [StandardBorelSpace E]
    (dependent : J → J → Prop) (hsymm)
    (ν : Measure (HistoryMarked dependent E)) [SFinite ν] (π) [SFinite π]
    (activation) (ham : Measurable activation) (n a V η)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable (highMarginalIndexScore dependent hsymm ν π activation n a V η p F) := (highHistoryLikelihoodDerivative_measurable dependent hsymm π activation ham n a V η p F hp hF).stronglyMeasurable.integral_prod_left'.measurable.div
    (highMarginalRawLikelihood_measurable ν n a V p F hp hF)

theorem highMarginalRealScore_measurable [MeasurableSpace E]
    [StandardBorelSpace E]
    (dependent : J → J → Prop) (hsymm)
    (ν : Measure (HistoryMarked dependent E)) [SFinite ν] (π) [SFinite π]
    (activation) (ham : Measurable activation) (n a V η)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable (highMarginalRealScore dependent hsymm ν π activation n a V η p F) :=
  (highMarginalIndexScore_measurable dependent hsymm ν π activation ham n a V η p F hp hF).comp
    (decodeDesignResponse_measurable a)

/-- Actual marginal score testing has the genuine averaged derivative
as its density; all Fubini integrability is derived from primitive bounds. -/
theorem highMarginalIndexScore_integral [MeasurableSpace E]
    [StandardBorelSpace E]
    (dependent : J → J → Prop) (hsymm)
    (ν : Measure (HistoryMarked dependent E)) [IsProbabilityMeasure ν]
    (π) [IsProbabilityMeasure π] (activation) (ham : Measurable activation)
    (Ba) (hBa : 0 ≤ Ba) (habound : ∀ e, |activation e| ≤ Ba)
    (n a V η aRaw bRaw B) (ha : 0 < a) (haRaw : 0 < aRaw) (hB : 0 ≤ B)
    (p F)
    (hp : Measurable (Function.uncurry p)) (hF)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ ω x y, 0 < ternaryMass a (F ω x) V y)
    (H) (hH : Measurable H) (hHb : ∀ z, |H z| ≤ B) :
    ∫ z, H (encodeDesignResponse a z) *
      highMarginalIndexScore dependent hsymm ν π activation n a V η p F z
      ∂highSampleIndexKernel n a V p F hp hF ∘ₘ
        massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n =
      (massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
        ∫ z : HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3),
          H (encodeDesignResponse a z.2) *
            highHistoryLikelihoodDerivative dependent hsymm π activation n a V η p F z.1 z.2
          ∂ν.prod (highSampleReference d n) := by
  let m := fun ω => highRawDensityMass (p ω)
  have hm := highRawDensityMass_joint_measurable p hp
  have hb (ω) :=
    highRawDensityMass_mem_Icc _ hp.of_uncurry_left aRaw bRaw haRaw
      (Eventually.of_forall (hraw ω))
  have hpb ω x : |p ω x| ≤ |bRaw| := by
    grind
  have hL (z) := highMarginalRawLikelihood_pos ν n a V _ (abs_nonneg _) ha.ne' p F hp hF
    (by grind) hpb hq z
  have hdens : Measurable fun z => ENNReal.ofReal
      (highMarginalRawLikelihood ν n a V p F z / massPowerNormalizer ν m n) :=
    ((highMarginalRawLikelihood_measurable ν n a V p F hp hF).div_const _).ennreal_ofReal
  rw [highMassTilt_index_marginal_density ν n a V p F hp hF aRaw bRaw haRaw ha.ne' hraw
    (by grind),
    integral_withDensity_eq_integral_toReal_smul hdens (by simp)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (hL _).le (massPowerNormalizer_pos ν m hm n aRaw bRaw haRaw hb).le), smul_eq_mul]
  calc
    _ = (massPowerNormalizer ν m n)⁻¹ *
        ∫ z, H (encodeDesignResponse a z) *
          highMarginalLikelihoodDerivative dependent hsymm ν π activation n a V η p F z
          ∂highSampleReference d n := by
      rw [← integral_const_mul]
      grind [highMarginalIndexScore]
    _ = _ := by
      congr 1
      rw [MeasureTheory.integral_prod_symm _ (by
    apply Integrable.of_bound
      (((hH.comp (encodeDesignResponse_measurable a)).comp measurable_snd).mul
        (highHistoryLikelihoodDerivative_measurable dependent hsymm π activation ham n a V η p F hp hF)).aestronglyMeasurable
      _
    exact Eventually.of_forall fun z => by
      change ‖H _ *
        highHistoryLikelihoodDerivative dependent hsymm π activation n a V η p F z.1 z.2‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hHb _) (highHistoryLikelihoodDerivative_abs_le π dependent hsymm activation Ba hBa
        habound n a V η _ (abs_nonneg _) ha p F hpb (by grind) z.1 z.2)
        (abs_nonneg _) hB)]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp [highMarginalLikelihoodDerivative]
        rw [integral_const_mul]

theorem highMarginalRealScore_integral [MeasurableSpace E]
    [StandardBorelSpace E]
    (dependent : J → J → Prop) (hsymm)
    (ν : Measure (HistoryMarked dependent E)) [IsProbabilityMeasure ν]
    (π) [IsProbabilityMeasure π] (activation) (ham : Measurable activation)
    (Ba) (hBa : 0 ≤ Ba) (habound : ∀ e, |activation e| ≤ Ba)
    (n a V η aRaw bRaw B) (ha : 0 < a) (haRaw : 0 < aRaw) (hB : 0 ≤ B)
    (p F)
    (hp : Measurable (Function.uncurry p)) (hF)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ ω x y, 0 < ternaryMass a (F ω x) V y)
    (H) (hH : Measurable H) (hHb : ∀ z, |H z| ≤ B) :
    ∫ z, H z * highMarginalRealScore dependent hsymm ν π activation n a V η p F z
      ∂highRealSampleKernel n a V p F hp hF ∘ₘ
        massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n =
      (massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
        ∫ z : HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3),
          H (encodeDesignResponse a z.2) *
            highHistoryLikelihoodDerivative dependent hsymm π activation n a V η p F z.1 z.2
          ∂ν.prod (highSampleReference d n) := by
  have hm : Measurable fun z => H z *
      highMarginalRealScore dependent hsymm ν π activation n a V η p F z :=
    hH.mul (by grind [highMarginalRealScore_measurable])
  rw [highRealSampleKernel, ← Measure.map_comp _ _ (encodeDesignResponse_measurable a),
    integral_map_of_stronglyMeasurable (encodeDesignResponse_measurable a) hm.stronglyMeasurable]
  convert highMarginalIndexScore_integral dependent hsymm ν π activation ham Ba hBa habound
    n a V η aRaw bRaw B ha haRaw hB p F hp hF hraw hq H hH hHb using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp [highMarginalRealScore]
    rw [decodeDesignResponse_encode a ha]
end

section
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

def posteriorMeanScore (ν : Measure Ω) (L D : Ω × Z → ℝ) (z) :=
  (∫ ω, D (ω,z) ∂ν) / ∫ ω, L (ω,z) ∂ν

theorem posteriorMeanScore_measurable (ν) [SFinite ν]
    (L D : Ω × Z → ℝ) (hL : Measurable L) (hD : Measurable D) :
    Measurable (posteriorMeanScore ν L D) :=
  hD.stronglyMeasurable.integral_prod_left'.measurable.div
    hL.stronglyMeasurable.integral_prod_left'.measurable

/-- Genuine marginal Fisher energy contracts the true latent Fisher
energy. The premises are primitive likelihood/derivative integrability. -/
theorem posteriorMeanScore_memLp_energy (ν) [IsProbabilityMeasure ν]
    (μ) [SFinite μ] (L D : Ω × Z → ℝ)
    (hLm : Measurable L) (hDm : Measurable D) (hLp : ∀ z, 0 < L z)
    (LC DC G) (hG : 0 < G) (hLb : ∀ z, L z ≤ LC) (hDb : ∀ z, |D z| ≤ DC)
    (hE : Integrable (fun z => D z^2 / L z) (ν.prod μ)) :
    let ρ := μ.withDensity fun z => ENNReal.ofReal ((∫ ω, L (ω,z) ∂ν) / G)
    MemLp (posteriorMeanScore ν L D) 2 ρ ∧
      ∫ z, posteriorMeanScore ν L D z^2 ∂ρ ≤
        G⁻¹ * ∫ z, D z^2 / L z ∂ν.prod μ := by
  let M := fun z => ∫ ω, L (ω,z) ∂ν
  let E := fun z => ∫ ω, D (ω,z)^2 / L (ω,z) ∂ν
  let R := posteriorMeanScore ν L D
  have hM : Measurable M := hLm.stronglyMeasurable.integral_prod_left'.measurable
  have hR := posteriorMeanScore_measurable ν L D hLm hDm
  have hden (z) : 0 < M z := integral_likelihood_pos ν _
    (by fun_prop) LC
    (by grind) (by grind)
  have hiL (z) : Integrable (fun ω => L (ω,z)) ν := by
    apply Integrable.of_bound (hLm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable LC
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by grind)]
      grind
  have hiD (z) : Integrable (fun ω => D (ω,z)) ν := by
    apply Integrable.of_bound (hDm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable DC
    simp_all
  have hEnergy : ∀ᵐ z ∂μ, M z / G * R z^2 ≤ G⁻¹ * E z := by
    filter_upwards [hE.prod_left_ae] with z hEz
    have hc := weighted_score_energy_contraction ν _ _
      (by grind) (hiL z) (hiD z) hEz (hden z)
    have halg : M z / G * R z^2 = G⁻¹ * ((fun z => ∫ ω, D (ω,z) ∂ν) z^2 / M z) := by
      grind [posteriorMeanScore]
    rw [halg]
    gcongr
  have hiE : Integrable (fun z => G⁻¹ * E z) μ := hE.integral_prod_right.const_mul _
  have hweighted : Integrable (fun z => M z/G * R z^2) μ := by
    apply hiE.mono' ((hM.div_const _).mul (hR.pow_const 2)).aestronglyMeasurable
    filter_upwards [hEnergy] with z hz
    change ‖M z/G * R z^2‖ ≤ _
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (hden z).le hG.le) (sq_nonneg _))]
  have hdens : Measurable fun z => ENNReal.ofReal (M z/G) := by fun_prop
  use (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).2 (by
    apply (integrable_withDensity_iff_integrable_smul' hdens (by simp)).2
    simpa [ENNReal.toReal_ofReal (div_nonneg (hden _).le hG.le)] using hweighted)
  rw [integral_withDensity_eq_integral_toReal_smul hdens (by simp)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (hden _).le hG.le)]
  exact (integral_mono_ae hweighted hiE hEnergy).trans_eq (by rw [integral_const_mul, ← MeasureTheory.integral_prod_symm _ hE])
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

theorem highMarginalRealScore_memLp_energy [MeasurableSpace E]
    [StandardBorelSpace E]
    (dependent : J → J → Prop) (hsymm)
    (ν : Measure (HistoryMarked dependent E)) [IsProbabilityMeasure ν]
    (π) [IsProbabilityMeasure π] (activation) (ham : Measurable activation)
    (Ba) (hBa : 0 ≤ Ba) (habound : ∀ e, |activation e| ≤ Ba)
    (n a V η aRaw bRaw) (ha : 0 < a) (haRaw : 0 < aRaw)
    (p F hp hF)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ ω x y, 0 < ternaryMass a (F ω x) V y)
    (hE : Integrable (fun z : HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3) =>
      highHistoryLikelihoodDerivative dependent hsymm π activation n a V η p F z.1 z.2^2 /
        highRawSampleLikelihood n a V (p z.1) (F z.1) z.2) (ν.prod (highSampleReference d n))) :
    let P := highRealSampleKernel n a V p F hp hF ∘ₘ
      massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n
    MemLp (highMarginalRealScore dependent hsymm ν π activation n a V η p F) 2 P ∧
      ∫ z, highMarginalRealScore dependent hsymm ν π activation n a V η p F z^2 ∂P ≤
        (massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
          ∫ z : HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3),
            highHistoryLikelihoodDerivative dependent hsymm π activation n a V η p F z.1 z.2^2 /
              highRawSampleLikelihood n a V (p z.1) (F z.1) z.2 ∂ν.prod (highSampleReference d n) := by
  let μ := highSampleReference d n
  let L : HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3) → ℝ := fun z =>
    highRawSampleLikelihood n a V (p z.1) (F z.1) z.2
  let D : HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3) → ℝ := fun z =>
    highHistoryLikelihoodDerivative dependent hsymm π activation n a V η p F z.1 z.2
  let m := fun ω => highRawDensityMass (p ω)
  let G := massPowerNormalizer ν m n
  have hm := highRawDensityMass_joint_measurable p hp
  have hb (ω) :=
    highRawDensityMass_mem_Icc _ hp.of_uncurry_left aRaw bRaw haRaw
      (Eventually.of_forall (hraw ω))
  have hpb ω x : |p ω x| ≤ |bRaw| := by
    grind
  have hLp (z) : 0 < L z := highRawSampleLikelihood_pos n a V p F
    (by grind) hq z.1 z.2
  have hLb (z) : L z ≤ |bRaw|^n := (le_abs_self _).trans
    (highRawSampleLikelihood_abs_le n a V _ (abs_nonneg _) _ _ (hpb z.1) ha.ne'
      (by grind) z.2)
  have hDb (z) : |D z| ≤ Fintype.card J * (Ba * |bRaw|^n) +
      η^2 * (|bRaw|^n * (n/a^2)) :=
    highHistoryLikelihoodDerivative_abs_le π dependent hsymm activation Ba hBa habound
      n a V η _ (abs_nonneg _) ha p F hpb (by grind) z.1 z.2
  have he := posteriorMeanScore_memLp_energy ν μ L D
    (highRawSampleLikelihood_joint_measurable n a V p F hp hF)
    (highHistoryLikelihoodDerivative_measurable dependent hsymm π activation ham n a V η p F hp hF)
    hLp _ _ G (massPowerNormalizer_pos ν m hm n aRaw bRaw haRaw hb) hLb hDb hE
  have hden := highMassTilt_index_marginal_density ν n a V p F hp hF aRaw bRaw haRaw ha.ne'
    hraw (by grind)
  let Pi := highSampleIndexKernel n a V p F hp hF ∘ₘ massPowerTilt ν m n
  have hpost : posteriorMeanScore ν L D = highMarginalIndexScore dependent hsymm ν π activation n a V η p F := rfl
  rw [hpost] at he
  change Pi = μ.withDensity fun z => ENNReal.ofReal ((∫ ω, L (ω,z) ∂ν) / G) at hden
  rw [← hden] at he
  have hmap : highRealSampleKernel n a V p F hp hF ∘ₘ massPowerTilt ν m n =
      Pi.map (encodeDesignResponse a) := (Measure.map_comp _ _ (encodeDesignResponse_measurable a)).symm
  have hR := highMarginalRealScore_measurable dependent hsymm ν π activation ham n a V η p F hp hF
  have hcomp : (fun z => highMarginalRealScore dependent hsymm ν π activation n a V η p F
      (encodeDesignResponse a z)) = highMarginalIndexScore dependent hsymm ν π activation n a V η p F := by
    funext z
    exact congrArg (highMarginalIndexScore dependent hsymm ν π activation n a V η p F)
      (decodeDesignResponse_encode a ha z)
  rw [hmap]
  constructor
  · apply (memLp_map_measure_iff hR.aestronglyMeasurable (encodeDesignResponse_measurable a).aemeasurable).2
    simpa [Function.comp_def, hcomp] using he.1
  · rw [integral_map_of_stronglyMeasurable (encodeDesignResponse_measurable a) (by fun_prop)]
    grind
end

section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem highTiltedObservableMean_eq_dataMean (ν) [IsProbabilityMeasure ν]
    (n a V aRaw bRaw B) (ha : a ≠ 0) (haRaw : 0 < aRaw) (hB : 0 ≤ B)
    (p F : Ω → Covariate d → ℝ)
    (hp hF)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y)
    (H) (hH : Measurable H) (hHb : ∀ z, |H z| ≤ B) :
    highTiltedObservableMean ν n a V p F hp hF H =
      ∫ z, H z ∂highRealSampleKernel n a V p F hp hF ∘ₘ
        massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n := by
  have hb (ω) :=
    highRawDensityMass_mem_Icc (p ω) hp.of_uncurry_left aRaw bRaw haRaw
      (by simp_all)
  let _ := massPowerTilt_isProbability ν _ (highRawDensityMass_joint_measurable p hp) n aRaw bRaw haRaw hb
  let _ := highRealSampleKernel_markov n a V p F hp hF aRaw bRaw haRaw hraw ha hq
  exact (probability_kernel_integral _ _ H (by
    apply Integrable.of_bound hH.aestronglyMeasurable B
    simp_all)).symm
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

theorem historyMarkedPrior_dataMean_score_hasDerivAt (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T Ba) (hBa : 0 ≤ Ba)
     [MeasurableSpace E] [StandardBorelSpace E]
    (π) [IsProbabilityMeasure π] (activation) (hactivation : Measurable activation)
    (hcenter : ∫ e, activation e ∂π = 0) (habound : ∀ e, |activation e| ≤ Ba)
    (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
     (n a v η aRaw bRaw) (ha : 0 < a) (haRaw : 0 < aRaw)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp hF)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ u ∈ Icc 0 T, ∀ ω x y, 0 < ternaryMass a (F ω x) (v - η ^ 2 * u) y)
    (hmass : ∀ u ∈ Icc 0 T,
      (historyMarkedPrior dependent Δ u π activation).map (fun ω => highRawDensityMass (p ω)) =
      (historyMarkedPrior dependent Δ 0 π activation).map fun ω => highRawDensityMass (p ω))
    (H) (hH : Measurable H)
    (B) (hB : 0 ≤ B) (hHb : ∀ z, |H z| ≤ B)
    (t) (ht : 0 < t) (htT : t < T) :
    HasDerivAt (fun u => ∫ z, H z ∂highRealSampleKernel n a (v - η^2*u) p F hp hF ∘ₘ
      massPowerTilt (historyMarkedPrior dependent Δ u π activation)
        (fun ω => highRawDensityMass (p ω)) n)
      (∫ z, H z * highMarginalRealScore dependent hsymm
        (historyMarkedPrior dependent Δ t π activation) π activation n a (v - η^2*t) η p F z
        ∂highRealSampleKernel n a (v - η^2*t) p F hp hF ∘ₘ
          massPowerTilt (historyMarkedPrior dependent Δ t π activation)
            (fun ω => highRawDensityMass (p ω)) n) t := by
  have hq0 u hu ω x y :=
    (hq u hu ω x y).le
  have hprob u (hu : u ∈ Icc 0 T) := by
    exact historyMarkedPrior_probability dependent hrefl hsymm Δ hΔ hlabels u Ba hu.1 hBa π
      activation (by
    apply Integrable.of_bound hactivation.aestronglyMeasurable Ba
    exact Eventually.of_forall fun e => habound e) hcenter habound ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hBa)
        (historyReferenceRho_pos Δ).le).trans hsmall)
  let _ := hprob t (by grind)
  have hpb ω x : |p ω x| ≤ |bRaw| := by
    grind
  have he := highMarginalRealScore_integral dependent hsymm
    (historyMarkedPrior dependent Δ t π activation) π activation hactivation Ba hBa habound
    n a (v - η^2*t) η aRaw bRaw B ha haRaw hB p F hp hF hraw
    (by grind) H hH hHb
  rw [highHistoryLikelihoodDerivative_observable π dependent hsymm
    (historyMarkedPrior dependent Δ t π activation) activation hactivation Ba hBa habound
    n a (v - η^2*t) η _ B (abs_nonneg _) hB ha p F hp hF hpb
    (by grind) H hH hHb, massPowerNormalizer_eq_of_massLaw _ _ _ (highRawDensityMass_joint_measurable p hp)
    n (hmass t (by grind))] at he
  rw [he]
  apply (historyMarkedPrior_tiltedObservable_hasDerivAt dependent hrefl hsymm Δ hΔ hlabels
    T Ba hBa π activation hactivation hcenter habound hsmall n a v η aRaw bRaw ha haRaw p F hp hF
    hraw hq0 hmass H hH B hB hHb t ht htT).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht htT] with u hu
  let _ := hprob u (by grind)
  exact (highTiltedObservableMean_eq_dataMean _
    n a _ aRaw bRaw B ha.ne' haRaw hB p F hp hF hraw
    (by grind) H hH hHb).symm

theorem historyMarkedPrior_dataMean_absolutelyContinuous (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T Ba) (hBa : 0 ≤ Ba)
     [MeasurableSpace E] [StandardBorelSpace E]
    (π) [IsProbabilityMeasure π] (activation) (hactivation : Measurable activation)
    (hcenter : ∫ e, activation e ∂π = 0) (habound : ∀ e, |activation e| ≤ Ba)
    (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
     (n a v η aRaw bRaw) (ha : 0 < a) (haRaw : 0 < aRaw)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp hF)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ u ∈ Icc 0 T, ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v - η ^ 2 * u) y)
    (hmass : ∀ u ∈ Icc 0 T,
      (historyMarkedPrior dependent Δ u π activation).map (fun ω => highRawDensityMass (p ω)) =
      (historyMarkedPrior dependent Δ 0 π activation).map fun ω => highRawDensityMass (p ω))
    (H) (hH : Measurable H)
    (B : ℝ) (hB : 0 ≤ B) (hHb : ∀ z, |H z| ≤ B)
    (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval
      (fun u => ∫ z, H z ∂highRealSampleKernel n a (v - η^2*u) p F hp hF ∘ₘ
        massPowerTilt (historyMarkedPrior dependent Δ u π activation)
          (fun ω => highRawDensityMass (p ω)) n) 0 T := by
  obtain ⟨K, hK⟩ := historyMarkedPrior_tiltedObservable_exists_lipschitz dependent hrefl hsymm
    Δ hΔ hlabels T Ba hBa π activation hactivation hcenter habound hsmall
    n a v η aRaw bRaw ha haRaw p F hp hF hraw hq hmass H hH B hB hHb
  have he u (hu : u ∈ Icc 0 T) :
      highTiltedObservableMean (historyMarkedPrior dependent Δ u π activation)
        n a (v - η^2*u) p F hp hF H =
      ∫ z, H z ∂highRealSampleKernel n a (v - η^2*u) p F hp hF ∘ₘ
        massPowerTilt (historyMarkedPrior dependent Δ u π activation)
          (fun ω => highRawDensityMass (p ω)) n := by
    let _ := historyMarkedPrior_probability dependent hrefl hsymm Δ hΔ hlabels u Ba hu.1 hBa π
      activation (by
    apply Integrable.of_bound hactivation.aestronglyMeasurable Ba
    simp_all) hcenter habound ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hBa)
        (historyReferenceRho_pos Δ).le).trans hsmall)
    exact highTiltedObservableMean_eq_dataMean _
      n a _ aRaw bRaw B ha.ne' haRaw hB p F hp hF hraw (by grind) H hH hHb
  have hKd : LipschitzOnWith K
      (fun u => ∫ z, H z ∂highRealSampleKernel n a (v - η^2*u) p F hp hF ∘ₘ
        massPowerTilt (historyMarkedPrior dependent Δ u π activation)
          (fun ω => highRawDensityMass (p ω)) n) (Icc 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu w hw
    rw [← he u hu, ← he w hw]
    exact hK.dist_le_mul u hu w hw
  rw [← uIcc_of_le hT] at hKd
  exact hKd.absolutelyContinuousOnInterval

end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

theorem historyMarkedPrior_dataScore_centered (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T Ba) (hBa : 0 ≤ Ba)
     [MeasurableSpace E] [StandardBorelSpace E]
    (π) [IsProbabilityMeasure π] (activation) (hactivation : Measurable activation)
    (hcenter : ∫ e, activation e ∂π = 0) (habound : ∀ e, |activation e| ≤ Ba)
    (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
     (n a v η aRaw bRaw) (ha : 0 < a) (haRaw : 0 < aRaw)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp hF)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ u ∈ Icc 0 T, ∀ ω x y, 0 < ternaryMass a (F ω x) (v - η ^ 2 * u) y)
    (hmass : ∀ u ∈ Icc 0 T,
      (historyMarkedPrior dependent Δ u π activation).map (fun ω => highRawDensityMass (p ω)) =
      (historyMarkedPrior dependent Δ 0 π activation).map fun ω => highRawDensityMass (p ω))
    (t) (ht : 0 < t) (htT : t < T) :
    ∫ z, highMarginalRealScore dependent hsymm
      (historyMarkedPrior dependent Δ t π activation) π activation n a (v - η^2*t) η p F z
      ∂highRealSampleKernel n a (v - η^2*t) p F hp hF ∘ₘ
        massPowerTilt (historyMarkedPrior dependent Δ t π activation)
          (fun ω => highRawDensityMass (p ω)) n = 0 := by
  have he : (fun u => ∫ z, (1 : ℝ) ∂(highRealSampleKernel n a (v - η^2*u) p F hp hF) ∘ₘ
      (massPowerTilt (historyMarkedPrior dependent Δ u π activation)
        (fun ω => highRawDensityMass (p ω)) n)) =ᶠ[𝓝 t] (fun _ => 1) := by
    filter_upwards [Ioo_mem_nhds ht htT] with u hu
    let _ := historyMarkedPrior_probability dependent hrefl hsymm Δ hΔ hlabels u Ba hu.1.le hBa π
      activation (by
      apply Integrable.of_bound hactivation.aestronglyMeasurable Ba
      simp_all) hcenter habound ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2.le hBa)
        (historyReferenceRho_pos Δ).le).trans hsmall)
    have hb (ω) :=
      highRawDensityMass_mem_Icc _ hp.of_uncurry_left aRaw bRaw haRaw
        (Eventually.of_forall (hraw ω))
    let _ := massPowerTilt_isProbability (historyMarkedPrior dependent Δ u π activation)
      _ (highRawDensityMass_joint_measurable p hp) n aRaw bRaw haRaw hb
    let _ := highRealSampleKernel_markov n a (v - η^2*u) p F hp hF aRaw bRaw haRaw hraw ha.ne'
      (by grind)
    simp
  simpa using (historyMarkedPrior_dataMean_score_hasDerivAt dependent hrefl hsymm Δ hΔ hlabels
    T Ba hBa π activation hactivation hcenter habound hsmall n a v η aRaw bRaw ha haRaw p F hp hF
    hraw hq hmass (fun _ => 1) measurable_const 1 (by norm_num) (by simp) t ht htT).unique ((hasDerivAt_const t _).congr_of_eventuallyEq he)

theorem historyMarkedPrior_dataScore_centered_ae (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T Ba) (hBa : 0 ≤ Ba)
     [MeasurableSpace E] [StandardBorelSpace E]
    (π) [IsProbabilityMeasure π] (activation) (hactivation : Measurable activation)
    (hcenter : ∫ e, activation e ∂π = 0) (habound : ∀ e, |activation e| ≤ Ba)
    (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
     (n a v η aRaw bRaw) (ha : 0 < a) (haRaw : 0 < aRaw)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp hF)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ u ∈ Icc 0 T, ∀ ω x y, 0 < ternaryMass a (F ω x) (v - η ^ 2 * u) y)
    (hmass : ∀ u ∈ Icc 0 T,
      (historyMarkedPrior dependent Δ u π activation).map (fun ω => highRawDensityMass (p ω)) =
      (historyMarkedPrior dependent Δ 0 π activation).map fun ω => highRawDensityMass (p ω))
    : ∀ᵐ t ∂volume, t ∈ Icc 0 T →
      ∫ z, highMarginalRealScore dependent hsymm
        (historyMarkedPrior dependent Δ t π activation) π activation n a (v - η^2*t) η p F z
        ∂highRealSampleKernel n a (v - η^2*t) p F hp hF ∘ₘ
          massPowerTilt (historyMarkedPrior dependent Δ t π activation)
            (fun ω => highRawDensityMass (p ω)) n = 0 := by
  have h0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by simp [ae_iff]
  have hT : ∀ᵐ t ∂volume, t ≠ T := by simp [ae_iff]
  filter_upwards [h0, hT] with t ht0 htT
  intro ht
  exact historyMarkedPrior_dataScore_centered dependent hrefl hsymm Δ hΔ hlabels
    T Ba hBa π activation hactivation hcenter habound hsmall n a v η aRaw bRaw ha haRaw p F hp hF
    hraw hq hmass t (by grind) (by grind)
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

theorem highRawSampleLikelihood_time_measurable [MeasurableSpace Ω]
    (n a v η p F)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable fun z : ℝ × Ω × (Fin n → Covariate d) × (Fin n → Fin 3) =>
      highRawSampleLikelihood n a (v-η^2*z.1) (p z.2.1) (F z.2.1) z.2.2 := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun t (z : Ω × (Fin n → Covariate d) × (Fin n → Fin 3)) =>
      highRawSampleLikelihood n a (v-η^2*t) (p z.1) (F z.1) z.2)
  · intro z
    exact continuous_iff_continuousAt.mpr fun t =>
      (highRawSampleLikelihood_hasDerivAt_path n a v η t _ _ z.2).continuousAt
  · exact fun t => highRawSampleLikelihood_joint_measurable n a _ p F hp hF

theorem ternaryMass_continuous_variance (a f y) :
    Continuous fun V => ternaryMass a f V y := by
  fin_cases y <;> simp [ternaryMass]
  all_goals fun_prop

theorem highRawSampleVarianceDerivative_time_measurable [MeasurableSpace Ω]
    (n a v η p F)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable fun z : ℝ × Ω × (Fin n → Covariate d) × (Fin n → Fin 3) =>
      highRawSampleVarianceDerivative n a (v-η^2*z.1) (p z.2.1) (F z.2.1) z.2.2 := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun t (z : Ω × (Fin n → Covariate d) × (Fin n → Fin 3)) =>
      highRawSampleVarianceDerivative n a (v-η^2*t) (p z.1) (F z.1) z.2)
  · intro z
    apply Continuous.mul continuous_const
    apply continuous_finset_sum
    intro i _
    apply Continuous.mul _ continuous_const
    apply continuous_finset_prod
    intro j _
    exact (ternaryMass_continuous_variance a _ _).comp (by fun_prop)
  · exact fun t => highRawSampleVarianceDerivative_joint_measurable n a _ p F hp hF

theorem highAppendLikelihoodAction_time_measurable [MeasurableSpace E]
    [StandardBorelSpace E]
    (dependent : J → J → Prop) (hsymm π) [SFinite π] (activation) (ham : Measurable activation)
    (n a v η p F)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) (j) :
    Measurable fun z : ℝ × HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3) =>
      highAppendLikelihoodAction dependent hsymm π activation n a (v-η^2*z.1) p F j z.2.1 z.2.2 := by
  have hc : Measurable fun z :
      (ℝ × HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3)) × E =>
      (z.1.1,(historyMarkedAppend dependent hsymm j (z.1.2.1,z.2),z.1.2.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (((historyMarkedAppend_measurable dependent hsymm j).comp
        (by fun_prop)).prodMk
        (by fun_prop))
  exact ((ham.comp measurable_snd).mul
      ((highRawSampleLikelihood_time_measurable n a v η p F hp hF).comp hc)).stronglyMeasurable.integral_prod_right'.measurable

theorem highHistoryLikelihoodDerivative_time_measurable [MeasurableSpace E]
    [StandardBorelSpace E]
    (dependent : J → J → Prop) (hsymm π) [SFinite π] (activation) (ham : Measurable activation)
    (n a v η p F)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable fun z : ℝ × HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3) =>
      highHistoryLikelihoodDerivative dependent hsymm π activation n a (v-η^2*z.1) η p F z.2.1 z.2.2 := (Finset.measurable_sum _ fun j _ =>
    highAppendLikelihoodAction_time_measurable dependent hsymm π activation ham n a v η p F hp hF j).sub
      ((highRawSampleVarianceDerivative_time_measurable n a v η p F hp hF).const_mul _)
end

end NearlyMinimax
