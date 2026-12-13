module

public import NearlyMinimax.CompleteSourceRows
public import NearlyMinimax.LowerActivityHierarchy

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory Set
open scoped Topology

namespace NearlyMinimax

section
/-! Exact finite source activity bookkeeping, with costs derived from
the actual positive separated measures and signed atoms. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

variable (d k r m D M q : ℕ) (hr : 2 ≤ r) (hD : 1 ≤ D) (a b : ℝ) (ha : 0 < a)
  (hab : a < b) (C lam ℓ N μ : ℝ) (j : Fin (D-2))
include hr hD ha hab in
theorem higherBandRowMass_le_activityCap_of_fine {L T : ℝ}
    (hT : 1 ≤ T) (fine : Bool) (hLT : fine = true → L ≤ T) :
    higherBandRowMass d r m D q a b C lam L T fine ≤ higherBandRowActivityCap d r m D q a b C lam T := by
  cases fine
  · exact higherBandRowMass_le_activityCap d r m D q hr hD ha hab hT hT false
  · exact higherBandRowMass_le_activityCap d r m D q hr hD ha hab hT (hLT rfl) true

def higherBandFilteredMass (i : Fin (D-2) × Bool) : ℝ :=
  if HigherBandFamilySelected d D M q a b C lam ℓ N μ i then
    higherBandRowMass d (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q
      a b C lam ℓ (higherBandFamilyUpper d ℓ N μ i) i.2 else 0

def higherBandCoarseActivity : ℝ :=
  higherBandFilteredMass d D M q a b C lam ℓ N μ (j,false)

def higherBandFineActivity : ℝ :=
  higherBandFilteredMass d D M q a b C lam ℓ N μ (j,true)

theorem higherBandFamily_totalMass_eq :
    highRowTotalMass (higherBandFamilyData d k D M q a b C lam ℓ N μ).rowMass =
      (∑ j : Fin (D-2), higherBandCoarseActivity d D M q a b C lam ℓ N μ j) +
      (∑ j : Fin (D-2), higherBandFineActivity d D M q a b C lam ℓ N μ j) := by
  classical
  change (∑ i : HigherBandFamilyIndex d D M q a b C lam ℓ N μ,
    higherBandRowMass d (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q
      a b C lam ℓ (higherBandFamilyUpper d ℓ N μ i.val) i.val.2) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (HigherBandFamilySelected d D M q a b C lam ℓ N μ))
    (by intro i; simp) (fun i => higherBandRowMass d (higherBandFamilyTarget i)
      (higherBandFamilyGuardDegree M i) D q a b C lam ℓ (higherBandFamilyUpper d ℓ N μ i) i.2),
      Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, higherBandCoarseActivity, higherBandFineActivity,
    higherBandFilteredMass, Finset.sum_add_distrib]
  ring

theorem sourceRowTotalMass_eq :
    highRowTotalMass (sourceRowData d k D M q a b C lam ℓ N μ).rowMass =
      highRowTotalMass (finePairRowData d k D M q a b C ℓ N).rowMass + singletonRowMass d D q a b C +
      highRowTotalMass (higherBandFamilyData d k D M q a b C lam ℓ N μ).rowMass := by
  classical
  simp only [highRowTotalMass, Fintype.sum_sum_type, sourceRowData, sourceRowComponent,
    highUnionRowRestrict, Fintype.sum_unique, singletonRowData, higherBandFamilyData, add_assoc]
end

section
/-! Activity bounds of all three genuine fine-pair rows. -/

set_option backward.isDefEq.respectTransparency false

section
variable (d D : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b) (M q : ℕ) (C : ℝ)

def sourceResponseCost : ℝ :=
  (∑ h : Fin (2*q+2), |responseWeight h|) * (2*C^2)

theorem sourceResponseCost_nonneg : 0 ≤ sourceResponseCost q C := by
  unfold sourceResponseCost
  positivity

theorem finePairRowMass_unit_le (hD : 1 ≤ D)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (C ℓ N : ℝ) :
    finePairRowMass d D M q a b C ℓ N .unit ≤
      (ordinaryDensityActivityBase a b)^2 * (D : ℝ)^2 *
        Real.exp ((D : ℝ) * exteriorTau ((a+b)/(b-a))) * sourceResponseCost q C := by
  rw [finePairRowMass_unit]
  have hc : 0 ≤ (∑ h : Fin (2*q+2), |responseWeight h|) * (2*C^2) := by positivity
  have hm := mul_le_mul (densityPacketWeight_exponential_cost a b ha hab D 2 (by norm_num) hD) (finePairUnitMatrix_l1_le d D) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hm hc
  dsimp [ordinaryDensityActivityBase, sourceResponseCost, spatialMatrixL1] at *
  linarith

end

variable (d : ℕ) [NeZero d] (D M q : ℕ) (hD : 1 ≤ D) {a b : ℝ} (ha : 0 < a) (hab : a < b)
  (C ℓ N : ℝ) (hℓ : 0 ≤ ℓ)
include hD ha hab hℓ

theorem finePairRowMass_coarse_le :
    finePairRowMass d D M q a b C ℓ N .coarse ≤
      (ordinaryDensityActivityBase a b)^2 * (D : ℝ)^2 *
        Real.exp ((D : ℝ) * exteriorTau ((a+b)/(b-a))) * sourceResponseCost q C *
          ((128 * (d : ℝ)) * ℓ^2) := by
  rw [finePairRowMass_coarse d hℓ]
  have hm := mul_le_mul (densityPacketWeight_exponential_cost a b ha hab D 2 (by norm_num) hD)
    (mul_le_mul_of_nonneg_right (finePairDistanceMatrix_l1_le d D)
      (by positivity : 0 ≤ ℓ^2/2)) (by positivity : 0 ≤
    (∑ i, ∑ j, |finePairDistanceMatrix d D i j|) * (ℓ^2/2)) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hm (sourceResponseCost_nonneg q C)
  dsimp [ordinaryDensityActivityBase, sourceResponseCost, spatialMatrixL1] at *
  linarith

omit hD

theorem finePairRowMass_fine_le
    (hℓN : ℓ ≤ N) :
    finePairRowMass d D M q a b C ℓ N .fine ≤
      (ordinaryDensityActivityBase a b)^2 *
        Real.exp ((M : ℝ) * exteriorTau ((a+b)/(b-a))) * sourceResponseCost q C *
          ((256 * (d : ℝ)) * N^2) := by
  rw [finePairRowMass_fine d hℓ hℓN]
  have hden :
      (∑ h : FinePairDensityIndex M, |finePairDensityWeight a b M h|) ≤
        2 * (ordinaryDensityActivityBase a b)^2 * Real.exp ((M : ℝ) * exteriorTau ((a+b)/(b-a))) := by
    have hp : |finePairDensityPrefactor a b| = |b / densityMargin a b 0|^2 := by
      simp only [finePairDensityPrefactor, abs_div, abs_pow, div_pow]
    have he : Real.exp (2 * exteriorTau ((a+b)/(b-a))) ≤
        Real.exp (1 + exteriorTau ((a+b)/(b-a)))^2 := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      norm_num
    apply (finePairDensityWeight_exponential_cost a b ha hab M).trans
    rw [hp, ordinaryDensityActivityBase, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    nlinarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * |b / densityMargin a b 0|^2)]
  have hdiff : 0 ≤ (N^2-ℓ^2)/2 := by nlinarith
  have hmat' : (∑ i, ∑ j, |finePairDistanceMatrix d D i j|) * ((N^2-ℓ^2)/2) ≤
      (128 * (d : ℝ)) * N^2 := by
    apply (mul_le_mul_of_nonneg_right (finePairDistanceMatrix_l1_le d D) hdiff).trans
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [hd0, sq_nonneg ℓ]
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul hden hmat' (by positivity : 0 ≤
      (∑ i, ∑ j, |finePairDistanceMatrix d D i j|) * ((N^2-ℓ^2)/2)) (by positivity)) (sourceResponseCost_nonneg q C)
  dsimp [ordinaryDensityActivityBase, sourceResponseCost, spatialMatrixL1] at *
  linarith
end

/-! Finite geometric summation of the actual higher-target row activity bounds.
The estimate preserves the leading exp(tau_M * M) activity factor. -/

section
/-! Fixed geometric-ratio conversion of the genuine higher-band activation
caps. Density and interpolation constants are chosen before the degree and
sample size; no final activity estimate is assumed. -/

set_option backward.isDefEq.respectTransparency false

def higherBandInterpolationBase (d : ℕ) (lam : ℝ) : ℝ := 1024 * |lam| *(d : ℝ)^2

def higherBandGeometricConstant (B Ci : ℝ) : ℝ := 2*(1+B)*(1+Ci)
def higherBandGeometricPrefactor (B Ci Rsp : ℝ) : ℝ := 8*Rsp*(1+B)^2*(1+Ci)
def higherBandGeometricRatio (d D : ℕ) (Cact H base a : ℝ) : ℝ :=
  Cact*(D : ℝ)*H*base^(a/(d : ℝ))

section
variable {d r : ℕ} (_hd : 0 < d) {m D q : ℕ} (hr : 2 ≤ r)
include hr

theorem higherBandTargetScale_eq {N mu : ℝ}
    (hbase : 0 ≤ mu*(1+Real.log N)) :
    higherBandTargetScale d r N mu =
      N*((mu*(1+Real.log N))^(1/(d : ℝ)))^(r-2) := by
  unfold higherBandTargetScale
  congr 1
  have he : ((r : ℝ)-2)/(d : ℝ) = (1/(d : ℝ))*(r-2 : ℕ) := by
    rw [Nat.cast_sub hr]
    push_cast
    ring
  rw [he, Real.rpow_mul_natCast hbase]

/-- A generic true cap is a geometric-ratio row bound once its T² and
logarithmic scale are bounded by the actual target powers. -/
theorem higherBandRowActivityCap_geometric_le
    {a b C lam T B H base P alpha : ℝ} (hT : 1 ≤ T) (hB : 0 ≤ B)
    (hbase : 0 ≤ base) (hP : 0 ≤ P) (_hH : 0 ≤ H)
    (hbB : ordinaryDensityActivityBase a b ≤ B)
    (hlog : 1+Real.log T ≤ H)
    (hT2 : T^2 ≤ P*(base^(alpha/(d : ℝ)))^(r-2)) :
    higherBandRowActivityCap d r m D q a b C lam T ≤
      higherBandGeometricPrefactor B (higherBandInterpolationBase d lam)
        ((∑ h : Fin (2*q+2), |responseWeight h|)*(2*C^2)) *
      (D : ℝ)^2 * Real.exp ((m : ℝ)*exteriorTau ((a+b)/(b-a))) * P *
      (higherBandGeometricRatio d D (higherBandGeometricConstant B (higherBandInterpolationBase d lam)) H base alpha)^(r-2) := by
  have hb0 : 0 ≤ ordinaryDensityActivityBase a b := by unfold ordinaryDensityActivityBase; positivity
  have hCi : 0 ≤ higherBandInterpolationBase d lam := by unfold higherBandInterpolationBase; positivity
  have hcoef :
      (ordinaryDensityActivityBase a b)^r * (higherBandInterpolationBase d lam)^(r-1) * (2*(r : ℝ)) ≤
        (8*(1+B)^2*(1+(higherBandInterpolationBase d lam))) * (higherBandGeometricConstant B
          (higherBandInterpolationBase d lam))^(r-2) := by
    let b := ordinaryDensityActivityBase a b
    let Ci := higherBandInterpolationBase d lam
    have hrEq : r = (r-2)+2 := by omega
    have hrEq1 : r-1 = (r-2)+1 := by omega
    have hbpow : b^r ≤ (1+B)^2*(1+B)^(r-2) := by
      calc b^r ≤ (1+B)^r := pow_le_pow_left₀ hb0 (by linarith) r
           _ = _ := by grind
    have hcipow : Ci^(r-1) ≤ (1+Ci)*(1+Ci)^(r-2) := by
      calc _ ≤ (1+Ci)^(r-1) := pow_le_pow_left₀ hCi (by linarith) _
           _ = _ := by grind
    have hrpow : (r : ℝ) ≤ (2 : ℝ)^r := by exact_mod_cast (show r < 2^r from Nat.lt_two_pow_self).le
    have hrcoef : 2*(r : ℝ) ≤ 8*(2 : ℝ)^(r-2) := by
      have he : (2 : ℝ)^r = 4*(2 : ℝ)^(r-2) := by rw [hrEq, pow_add]; norm_num; ring
      linarith
    have h := mul_le_mul (mul_le_mul hbpow hcipow (by positivity) (by positivity)) hrcoef
      (by positivity) (by positivity)
    apply h.trans_eq
    unfold higherBandGeometricConstant
    rw [mul_pow, mul_pow]
    ring
  have hlog0 : 0 ≤ 1+Real.log T := by bound
  have hlogpow := pow_le_pow_left₀ hlog0 hlog (r-2)
  have hCact : 0 ≤ higherBandGeometricConstant B (higherBandInterpolationBase d lam) := by
    unfold higherBandGeometricConstant
    positivity
  have hDpower : (D : ℝ)^r = (D : ℝ)^2*(D : ℝ)^(r-2) := by
    nth_rw 1 [show r=(r-2)+2 by omega]
    ring
  have h := mul_le_mul hcoef (mul_le_mul hT2 hlogpow (by positivity) (by positivity)) (by positivity) (by positivity)
  convert mul_le_mul_of_nonneg_left h
      (show 0 ≤ (D : ℝ)^r * Real.exp ((m : ℝ)*exteriorTau ((a+b)/(b-a))) *
        ((∑ h : Fin (2*q+2), |responseWeight h|)*(2*C^2)) by positivity) using 1 <;>
    simp only [higherBandRowActivityCap, higherBandInterpolationCap, higherBandGeometricPrefactor,
      higherBandGeometricRatio, higherBandInterpolationBase, hDpower, mul_pow] <;> ring

include _hd

theorem higherBandTargetScale_le_N
    {N mu : ℝ} (hN : 1 ≤ N) (hmu : 0 ≤ mu) (hbase1 : mu*(1+Real.log N) ≤ 1) :
    higherBandTargetScale d r N mu ≤ N := by
  have hH : 0 ≤ 1+Real.log N := by linarith [Real.log_nonneg hN]
  have hpower := Real.rpow_le_one (mul_nonneg hmu hH) hbase1
    (show 0 ≤ ((r : ℝ)-2)/(d : ℝ) by
      refine div_nonneg (sub_nonneg.mpr ?_) (Nat.cast_nonneg _)
      exact_mod_cast hr)
  unfold higherBandTargetScale
  nlinarith

end

section
variable {d r M D q : ℕ} (hd : 0 < d) (hr : 2 ≤ r) {a b C lam N mu ell B : ℝ} (hN : 1 ≤ N)
  (hmu : 0 ≤ mu) (hbase1 : mu*(1+Real.log N) ≤ 1)
include hd hr hN hmu hbase1

/-- Actual coarse target cap, uniformly for every legal selected target. -/
theorem higherBandRowActivityCap_coarse_geometric_le
    (hT : 1 ≤ min ell (higherBandTargetScale d r N mu)) (hB : 0 ≤ B)
    (hbB : ordinaryDensityActivityBase a b ≤ B) :
    higherBandRowActivityCap d r D D q a b C lam (min ell (higherBandTargetScale d r N mu)) ≤
      higherBandGeometricPrefactor B (higherBandInterpolationBase d lam)
        ((∑ h : Fin (2*q+2), |responseWeight h|)*(2*C^2)) *
      (D : ℝ)^2 * Real.exp ((D : ℝ)*exteriorTau ((a+b)/(b-a))) * (N*ell) *
      (higherBandGeometricRatio d D (higherBandGeometricConstant B (higherBandInterpolationBase d lam))
        (1+Real.log N) (mu*(1+Real.log N)) 1)^(r-2) := by
  have hH : 0 ≤ 1+Real.log N := by bound
  have hbase := mul_nonneg hmu hH
  have hell : 0 ≤ ell := by order
  have hTN : min ell (higherBandTargetScale d r N mu) ≤ N := (min_le_right _ _).trans
    (higherBandTargetScale_le_N hd hr hN hmu hbase1)
  apply higherBandRowActivityCap_geometric_le hr hT hB hbase (by positivity) hH hbB
  · gcongr
  · have h := mul_le_mul (min_le_left ell (higherBandTargetScale d r N mu))
      (min_le_right ell (higherBandTargetScale d r N mu)) (by linarith) hell
    calc
      _ ≤ ell * higherBandTargetScale d r N mu := by linarith
      _ = _ := by rw [higherBandTargetScale_eq hr hbase]; ring

/-- Actual fine target cap with the exact q2 power, uniformly over all legal selected targets. -/
theorem higherBandRowActivityCap_fine_geometric_le
    (hT : 1 ≤ higherBandTargetScale d r N mu)
    (hB : 0 ≤ B) (hbB : ordinaryDensityActivityBase a b ≤ B) :
    higherBandRowActivityCap d r M D q a b C lam (higherBandTargetScale d r N mu) ≤
      higherBandGeometricPrefactor B (higherBandInterpolationBase d lam)
        ((∑ h : Fin (2*q+2), |responseWeight h|)*(2*C^2)) *
      (D : ℝ)^2 * Real.exp ((M : ℝ)*exteriorTau ((a+b)/(b-a))) * N^2 *
      (higherBandGeometricRatio d D (higherBandGeometricConstant B (higherBandInterpolationBase d lam))
        (1+Real.log N) (mu*(1+Real.log N)) 2)^(r-2) := by
  have hH : 0 ≤ 1+Real.log N := by bound
  have hbase := mul_nonneg hmu hH
  have hnu := higherBandTargetScale_le_N hd hr hN hmu hbase1
  apply higherBandRowActivityCap_geometric_le hr hT hB hbase (by positivity) hH hbB
  · gcongr
  · apply le_of_eq
    rw [higherBandTargetScale_eq hr hbase, mul_pow]
    have he : ((mu*(1+Real.log N))^(1/(d : ℝ)))^2 = (mu*(1+Real.log N))^(2/(d : ℝ)) := by
      rw [← Real.rpow_mul_natCast hbase]
      ring
    rw [← pow_mul, Nat.mul_comm, pow_mul, he]

end

variable (d : ℕ) {a b t c0 lam : ℝ} (ha : 0 < a) (hab : a < b)
include ha hab in
/-- Exact elementary density-base simplification, including the true exterior interval exponent. -/
theorem ordinaryDensityActivityBase_eq :
    ordinaryDensityActivityBase a b = Real.exp (1+densityIntervalExponent a b)*((b-a)/a) := by
  have he : b/densityMargin a b 0 = -((b-a)/a) := by
    unfold densityMargin
    grind
  unfold ordinaryDensityActivityBase
  rw [he, abs_neg, abs_of_pos (div_pos (sub_pos.mpr hab) ha), exteriorTau_sqrt_ratio ha hab]
  rfl

def uniformOrdinaryDensityActivityBase (a b c0 : ℝ) : ℝ :=
  Real.exp (1+c0)*((b-a)/a)

include ha in
/-- One fixed density base bounds every legal shrunk interval with tauM<=c0. -/
theorem ordinaryDensityActivityBase_shrunk_le
    (ht : 0 ≤ t) (hshrink : a+t < b-t)
    (htau : densityIntervalExponent (a+t) (b-t) ≤ c0) :
    ordinaryDensityActivityBase (a+t) (b-t) ≤ uniformOrdinaryDensityActivityBase a b c0 := by
  have hap : 0 < a+t := by linarith
  rw [ordinaryDensityActivityBase_eq hap hshrink]
  refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ?_
    (div_pos (sub_pos.mpr hshrink) hap).le (Real.exp_pos _).le
  bound

def higherBandSourceCact (a b c0 lam : ℝ) : ℝ :=
  higherBandGeometricConstant (uniformOrdinaryDensityActivityBase a b c0) (higherBandInterpolationBase d lam)

include ha hab

end

section
/-! Summation of the actual selected higher rows under elementary source
scale inequalities. All component cap estimates come from actual measures. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

theorem finite_activity_fin_tail_le {K q : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hqh : q ≤ 1/2) {m : ℕ} {B : Fin m → ℝ}
    (hB : ∀ j, B j ≤ K*q^(j.val+1)) :
    (∑ j, B j) ≤ 2*K*q := by
  apply le_trans (Finset.sum_le_sum fun j _ => hB j)
  apply Eq.trans_le (Finset.mul_sum _ _ _).symm
  apply Eq.trans_le (congrArg (fun t : ℝ => K*t) (Fin.sum_univ_eq_sum_range (fun j => q^(j+1)) m))
  apply LE.le.trans_eq (mul_le_mul_of_nonneg_left (by
      calc
        _ = q * ∑ j ∈ Finset.range m, q ^ j := by simp_rw [pow_succ]; rw [Finset.mul_sum]; ring
        _ ≤ q * ∑ j ∈ Finset.range m, (1 / (2 : ℝ)) ^ j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hq hqh j) hq
        _ ≤ q * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le m) hq
        _ = _ := mul_comm _ _) hK)
  ring

variable {d k D M q : ℕ} (hd : 0 < d) (hD : 1 ≤ D) {a b C lam ℓ N μ B q1 q2 : ℝ}
  (ha : 0 < a) (hab : a < b) (hℓ : 0 ≤ ℓ) (hN : 1 ≤ N) (hμ : 0 ≤ μ)
  (hbase1 : μ*(1+Real.log N) ≤ 1) (hB : 0 ≤ B) (hbB : ordinaryDensityActivityBase a b ≤ B)
  (j : Fin (D-2))
include hd hD ha hab hℓ hN hμ hbase1 hB hbB

/-- The entire actual selected higher family obeys the paper's geometric
activity estimate. Only elementary inequalities on the computed source scales
are inputs; every component measure estimate is derived above. -/
theorem higherBandFamily_activity_bound
    (hq1 : q1 = higherBandGeometricRatio d D
      (higherBandGeometricConstant B (higherBandInterpolationBase d lam)) (1+Real.log N) (μ*(1+Real.log N)) 1)
    (hq2 : q2 = higherBandGeometricRatio d D
      (higherBandGeometricConstant B (higherBandInterpolationBase d lam)) (1+Real.log N) (μ*(1+Real.log N)) 2)
    (hq1h : q1 ≤ 1/2) (hq21 : q2 ≤ q1) (hsmall : (D : ℝ)^2*q1 ≤ 1)
    (hcoarse : Real.exp ((D : ℝ)*exteriorTau ((a+b)/(b-a)))*ℓ ≤ N) :
    highRowTotalMass (higherBandFamilyData d k D M q a b C lam ℓ N μ).rowMass ≤
      4 * higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C) *
        N^2 * Real.exp ((M : ℝ)*exteriorTau ((a+b)/(b-a))) := by
  let K := higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C)
  let ED := Real.exp ((D : ℝ)*exteriorTau ((a+b)/(b-a)))
  let EM := Real.exp ((M : ℝ)*exteriorTau ((a+b)/(b-a)))
  have hK : 0 ≤ K := by
    dsimp [K, higherBandGeometricPrefactor, higherBandInterpolationBase, sourceResponseCost]
    positivity
  have hH : 0 ≤ 1+Real.log N := by linarith [Real.log_nonneg hN]
  have hq10 : 0 ≤ q1 := by rw [hq1]; unfold higherBandGeometricRatio higherBandGeometricConstant higherBandInterpolationBase; positivity
  have hq20 : 0 ≤ q2 := by rw [hq2]; unfold higherBandGeometricRatio higherBandGeometricConstant higherBandInterpolationBase; positivity
  have hτ : 0 ≤ exteriorTau ((a+b)/(b-a)) := by
    apply exteriorTau_nonneg
    apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    linarith
  have hc := finite_activity_fin_tail_le (K := K*(D : ℝ)^2*ED*N*ℓ) (by positivity)
    hq10 hq1h (fun j => by
      have hh :
          higherBandCoarseActivity d D M q a b C lam ℓ N μ j ≤
            higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C) *
            (D : ℝ)^2 * Real.exp ((D : ℝ)*exteriorTau ((a+b)/(b-a))) * (N*ℓ) *
            (higherBandGeometricRatio d D (higherBandGeometricConstant B (higherBandInterpolationBase d lam))
              (1+Real.log N) (μ*(1+Real.log N)) 1)^(j.val+1) := by
        unfold higherBandCoarseActivity higherBandFilteredMass
        split_ifs with hi
        · simpa [higherBandFamilyTarget, higherBandFamilyGuardDegree, higherBandFamilyUpper,
            sourceResponseCost] using (higherBandRowMass_le_activityCap_of_fine d (j.val+3) D D q (by omega) hD
                  a b ha hab C lam hi.1 false
                    (by simp)).trans
              (higherBandRowActivityCap_coarse_geometric_le (r := j.val+3) (D := D) (q := q)
                hd (by omega) hN hμ hbase1 hi.1 hB hbB)
        · have hH : 0 ≤ 1+Real.log N := by bound
          unfold higherBandGeometricPrefactor higherBandInterpolationBase higherBandGeometricRatio
            higherBandGeometricConstant sourceResponseCost
          positivity
      simpa only [← hq1, K, ED, mul_assoc] using hh)
  have hf := finite_activity_fin_tail_le (K := K*(D : ℝ)^2*EM*N^2) (by positivity)
    hq20 (hq21.trans hq1h) (fun j => by
      have hh :
          higherBandFineActivity d D M q a b C lam ℓ N μ j ≤
            higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C) *
            (D : ℝ)^2 * Real.exp ((M : ℝ)*exteriorTau ((a+b)/(b-a))) * N^2 *
            (higherBandGeometricRatio d D (higherBandGeometricConstant B (higherBandInterpolationBase d lam))
              (1+Real.log N) (μ*(1+Real.log N)) 2)^(j.val+1) := by
        unfold higherBandFineActivity higherBandFilteredMass
        split_ifs with hi
        · have hLT : ℓ ≤ higherBandTargetScale d (j.val+3) N μ := by
            simpa [higherBandFamilyTarget] using (hi.2.1 rfl).le
          simpa [higherBandFamilyTarget, higherBandFamilyGuardDegree, higherBandFamilyUpper,
            sourceResponseCost] using (higherBandRowMass_le_activityCap_of_fine d (j.val+3) M D q (by omega) hD
                a b ha hab C lam (T := higherBandTargetScale d (j.val+3) N μ) hi.1 true (by simp [*])).trans
              (higherBandRowActivityCap_fine_geometric_le (r := j.val+3) (M := M) (D := D) (q := q)
                hd (by omega) hN hμ hbase1 hi.1 hB hbB)
        · have hH : 0 ≤ 1+Real.log N := by bound
          unfold higherBandGeometricPrefactor higherBandInterpolationBase higherBandGeometricRatio
            higherBandGeometricConstant sourceResponseCost
          positivity
      simpa only [← hq2, K, EM] using hh)
  have hsmall2 :=
    (mul_le_mul_of_nonneg_left hq21 (sq_nonneg _)).trans hsmall
  have hc' : (∑ j, higherBandCoarseActivity d D M q a b C lam ℓ N μ j) ≤ 2*K*N^2 := by
    apply hc.trans
    calc
      _ = (2*K*N)*(ED*ℓ)*((D : ℝ)^2*q1) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hcoarse (by positivity))
        hsmall (by positivity) (by positivity)
      _ = _ := by ring
  have hf' : (∑ j, higherBandFineActivity d D M q a b C lam ℓ N μ j) ≤ 2*K*N^2*EM := by
    apply hf.trans
    refine Eq.trans_le ?_ <| LE.le.trans_eq (mul_le_mul_of_nonneg_left hsmall2 (by positivity)) (mul_one _)
    ring
  rw [higherBandFamily_totalMass_eq]
  have hm := mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg M) hτ)) (by positivity : 0 ≤ 2*K*N^2)
  linarith
end

section
/-! Total activity of the actual finite source family, including singleton,
three genuine pair rows, and every selected higher target. -/

set_option backward.isDefEq.respectTransparency false

theorem source_exteriorTau_nonneg {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 ≤ exteriorTau ((a+b)/(b-a)) := by
  apply exteriorTau_nonneg
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  linarith

section
variable (d q : ℕ) (C B lam : ℝ)

def sourceActivityConstant : ℝ :=
  B^2 * sourceResponseCost q C * (1+512*(d : ℝ)) + B * sourceResponseCost q C +
    4 * higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C)

end

/-- The actual complete finite row family has a fixed total activity constant.
The hypotheses are elementary inequalities on the computed source scales. -/
theorem sourceRows_activity_bound {d k D M q : ℕ} [NeZero d] (hd : 0 < d) (hD : 1 ≤ D)
    {a b C lam ℓ N μ B q1 q2 : ℝ} (ha : 0 < a) (hab : a < b)
    (hℓ : 0 ≤ ℓ) (hℓN : ℓ ≤ N) (hN : 1 ≤ N) (hμ : 0 ≤ μ) (hbase1 : μ*(1+Real.log N) ≤ 1)
    (hB : 0 ≤ B) (hbB : ordinaryDensityActivityBase a b ≤ B)
    (hq1 : q1 = higherBandGeometricRatio d D
      (higherBandGeometricConstant B (higherBandInterpolationBase d lam)) (1+Real.log N) (μ*(1+Real.log N)) 1)
    (hq2 : q2 = higherBandGeometricRatio d D
      (higherBandGeometricConstant B (higherBandInterpolationBase d lam)) (1+Real.log N) (μ*(1+Real.log N)) 2)
    (hq1h : q1 ≤ 1/2) (hq21 : q2 ≤ q1) (hsmall : (D : ℝ)^2*q1 ≤ 1)
    (hcoarse : Real.exp ((D : ℝ)*exteriorTau ((a+b)/(b-a)))*ℓ ≤ N)
    (hsingle : (D : ℝ)*Real.exp ((D : ℝ)*exteriorTau ((a+b)/(b-a))) ≤ N)
    (hpair : (D : ℝ)^2*Real.exp ((D : ℝ)*exteriorTau ((a+b)/(b-a)))*ℓ^2 ≤ 2*N^2) :
    highRowTotalMass (sourceRowData d k D M q a b C lam ℓ N μ).rowMass ≤
      sourceActivityConstant d q C B lam * N^2 * Real.exp ((M : ℝ)*exteriorTau ((a+b)/(b-a))) := by
  let A := ordinaryDensityActivityBase a b
  let EM := Real.exp ((M : ℝ)*exteriorTau ((a+b)/(b-a)))
  let ED := Real.exp ((D : ℝ)*exteriorTau ((a+b)/(b-a)))
  have hA : 0 ≤ A := by dsimp [A, ordinaryDensityActivityBase]; positivity
  have hED : 1 ≤ ED := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (source_exteriorTau_nonneg ha hab))
  have hEM : 1 ≤ EM := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (source_exteriorTau_nonneg ha hab))
  have hunit : (D : ℝ)^2*ED ≤ N^2 := by
    have h1 := mul_le_mul_of_nonneg_left hED (by positivity : 0 ≤ (D : ℝ)^2*ED)
    nlinarith only [h1, pow_le_pow_left₀ (by positivity : 0 ≤ (D : ℝ)*ED) hsingle 2]
  have hp :
      highRowTotalMass (finePairRowData d k D M q a b C ℓ N).rowMass ≤
        (ordinaryDensityActivityBase a b)^2 * sourceResponseCost q C * (1+512*(d : ℝ)) *
          N^2 * Real.exp ((M : ℝ)*exteriorTau ((a+b)/(b-a))) := by
    let K := (ordinaryDensityActivityBase a b)^2 * sourceResponseCost q C
    let EM := Real.exp ((M : ℝ)*exteriorTau ((a+b)/(b-a)))
    have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (sourceResponseCost_nonneg q C)
    have hEM : 1 ≤ EM := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (source_exteriorTau_nonneg ha hab))
    have hu : finePairRowMass d D M q a b C ℓ N .unit ≤ K*N^2 := by
      apply (finePairRowMass_unit_le d D M q hD ha hab C ℓ N).trans
      refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left hunit hK)
      dsimp [K]; ring
    have hc : finePairRowMass d D M q a b C ℓ N .coarse ≤ 256*(d : ℝ)*K*N^2 := by
      apply (finePairRowMass_coarse_le d D M q hD ha hab C ℓ N hℓ).trans
      calc
        _ = (128*(d : ℝ)*K)*((D : ℝ)^2*Real.exp ((D : ℝ)*exteriorTau ((a+b)/(b-a)))*ℓ^2) := by dsimp [K]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpair (by positivity)
        _ = _ := by ring
    have hf := finePairRowMass_fine_le d D M q ha hab C ℓ N hℓ hℓN
    have hu' : finePairRowMass d D M q a b C ℓ N .unit ≤ K*N^2*EM := by
      apply hu.trans
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hEM (by positivity : 0 ≤ K*N^2)
    have hc' : finePairRowMass d D M q a b C ℓ N .coarse ≤ 256*(d : ℝ)*K*N^2*EM := by
      apply hc.trans
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hEM (by positivity : 0 ≤ 256*(d : ℝ)*K*N^2)
    have he : (Finset.univ : Finset FinePairRowTag) = {.unit, .coarse, .fine} := by
      ext i; cases i <;> simp
    change (∑ i, finePairRowMass d D M q a b C ℓ N i) ≤ _
    grind
  have hp' : highRowTotalMass (finePairRowData d k D M q a b C ℓ N).rowMass ≤
      B^2*sourceResponseCost q C*(1+512*(d : ℝ))*N^2*EM := by
    apply hp.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hbB 2) (sourceResponseCost_nonneg q C))
        (by positivity)) (sq_nonneg N)) (Real.exp_pos _).le
  have hs :
      singletonRowMass d D q a b C ≤
        (Real.exp (1+exteriorTau ((a+b)/(b-a))) * |b/densityMargin a b 0|) * D *
        Real.exp ((D : ℝ)*exteriorTau ((a+b)/(b-a))) *
        (∑ h : Fin (2*q+2), |@responseWeight q h|) * (2*C^2) := by
    rw [singletonRowMass, @highPacketMarkMass_eq_variation _ _ _ _ _ _ _ (Measure.dirac ()) _ a b D 1 D q C
      (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _)]
    have h := highPacketSignedMeasure_exponential_cost (σ := Measure.dirac ()) a b ha hab D 1 (D := D) q
      (by norm_num) hD C (A := fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _)
    simp only [pow_one, separatedMatrixCost, integral_dirac] at h
    apply h.trans
    exact (mul_le_mul_of_nonneg_left (finePairUnitMatrix_l1_le d D) (by positivity)).trans_eq (mul_one _)
  have hs' : singletonRowMass d D q a b C ≤ B*sourceResponseCost q C*N^2*EM := by
    apply hs.trans
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hbB hsingle (by positivity : 0 ≤ (D : ℝ)*ED) hB) (sourceResponseCost_nonneg q C)
    have h3 := mul_le_mul_of_nonneg_left (by
        have hsq : N ≤ N^2 := by nlinarith
        apply hsq.trans
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hEM (sq_nonneg N)) (mul_nonneg hB (sourceResponseCost_nonneg q C))
    dsimp [A, ED, ordinaryDensityActivityBase, sourceResponseCost] at h2
    dsimp [sourceResponseCost] at h3
    dsimp [ordinaryDensityActivityBase, sourceResponseCost] at hs ⊢
    nlinarith only [h2, h3]
  have hh := higherBandFamily_activity_bound (k := k) (M := M) (q := q) hd hD (C := C) ha hab hℓ hN hμ hbase1 hB hbB hq1 hq2 hq1h hq21 hsmall hcoarse
  rw [sourceRowTotalMass_eq]
  dsimp [sourceActivityConstant]
  linarith
end

section
/-! Actual source-scale absorption of the unit/coarse/fine pair caps.
No degree-dependent exponential is added to the local activity. -/

set_option backward.isDefEq.respectTransparency false

variable {D N tau c0 : ℝ} (hD : 0 ≤ D)
include hD

theorem source_pair_polynomial_exponential_le :
    D^2*Real.exp (-D) ≤ 2 := by
  have hp := Real.pow_div_factorial_le_exp D hD 2
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one] at hp
  have hs : D^2 ≤ 2*Real.exp D := by linarith
  have h := mul_le_mul_of_nonneg_right hs (Real.exp_pos (-D)).le
  have he : Real.exp D * Real.exp (-D) = 1 := by rw [← Real.exp_add]; simp
  linarith

end

section
/-! The complete source activity bound at the actual common cutoff and
actual shrunk density interval. Its constant is fixed before M and N. -/

set_option backward.isDefEq.respectTransparency false

theorem sourceRows_shrunk_activity_bound {d k D M q : ℕ} [NeZero d] (hd : 0 < d) (hD : 1 ≤ D)
    {a b C lam N μ c0 q1 q2 : ℝ} (ha : 0 < a)
    (hshrink : a+(M : ℝ)⁻¹ < b-(M : ℝ)⁻¹) (htau : shrunkDensityExponent a b M ≤ c0)
    (hc0 : 1 ≤ c0) (hN : 1 ≤ N) (hμ : 0 ≤ μ) (hbase1 : μ*(1+Real.log N) ≤ 1)
    (hDN : (D : ℝ)*Real.exp (c0*(D : ℝ)) ≤ N)
    (hq1 : q1 = higherBandGeometricRatio d D (higherBandSourceCact d a b c0 lam)
      (1+Real.log N) (μ*(1+Real.log N)) 1)
    (hq2 : q2 = higherBandGeometricRatio d D (higherBandSourceCact d a b c0 lam)
      (1+Real.log N) (μ*(1+Real.log N)) 2)
    (hq1h : q1 ≤ 1/2) (hq21 : q2 ≤ q1) (hsmall : (D : ℝ)^2*q1 ≤ 1) :
    highRowTotalMass (sourceRowData d k D M q (a+(M : ℝ)⁻¹) (b-(M : ℝ)⁻¹) C lam
      (N*Real.exp (-c0*(D : ℝ))) N μ).rowMass ≤
      sourceActivityConstant d q C (uniformOrdinaryDensityActivityBase a b c0) lam *
        N^2 * Real.exp (shrunkDensityExponent a b M*(M : ℝ)) := by
  have ht : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
  have hap : 0 < a+(M : ℝ)⁻¹ := by linarith
  have hab : a < b := by linarith
  have hd0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hN0 : 0 ≤ N := by linarith
  have hB : 0 ≤ uniformOrdinaryDensityActivityBase a b c0 := by
    unfold uniformOrdinaryDensityActivityBase
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (sub_pos.mpr hab).le ha.le)
  have hbB := ordinaryDensityActivityBase_shrunk_le ha ht hshrink htau
  have he : exteriorTau (((a+(M : ℝ)⁻¹)+(b-(M : ℝ)⁻¹))/((b-(M : ℝ)⁻¹)-(a+(M : ℝ)⁻¹))) =
      shrunkDensityExponent a b M := by
    rw [exteriorTau_sqrt_ratio hap hshrink]
    rfl
  have hsingle : (D : ℝ)*Real.exp ((D : ℝ)*shrunkDensityExponent a b M) ≤ N := by
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith :
      (D : ℝ)*shrunkDensityExponent a b M ≤ c0*(D : ℝ))) hd0).trans hDN
  let D' := (D : ℝ)
  let tau := shrunkDensityExponent a b M
  have hpair : D'^2*Real.exp (tau*D')*(N*Real.exp (-c0*D'))^2 ≤ 2*N^2 := by
    have he : Real.exp ((tau-2*c0)*D') ≤ Real.exp (-D') :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hp := source_pair_polynomial_exponential_le hd0
    have hm := mul_le_mul_of_nonneg_left he (sq_nonneg D')
    have hid : D'^2*Real.exp (tau*D')*(N*Real.exp (-c0*D'))^2 =
        N^2*(D'^2*Real.exp ((tau-2*c0)*D')) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      rw [show (tau-2*c0)*D' = tau*D'+((2:ℕ):ℝ)*(-c0*D') by norm_num; ring, Real.exp_add]
      ring
    nlinarith
  have hcoarse : Real.exp ((D : ℝ)*shrunkDensityExponent a b M)*(N*Real.exp (-c0*(D : ℝ))) ≤ N := by
    have h := mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htau) hd0)) hN0
    calc
      _ = N*Real.exp (((shrunkDensityExponent a b M)-c0)*(D : ℝ)) := by
        rw [sub_mul, Real.exp_sub]
        rw [show -c0*(D : ℝ) = -(c0*(D : ℝ)) by ring, Real.exp_neg,
          mul_comm (D : ℝ) (shrunkDensityExponent a b M)]
        ring
      _ ≤ N := by simpa only [mul_one] using h
  have hh := sourceRows_activity_bound (k := k) (M := M) (q := q) hd hD (C := C) (ℓ := N*Real.exp (-c0*(D : ℝ))) hap hshrink (by positivity) (by
        have hh : Real.exp (-c0*(D : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hN0) hN hμ hbase1 hB hbB
    hq1 hq2 hq1h hq21 hsmall (by simpa only [he] using hcoarse)
    (by simpa only [he] using hsingle)
    (by simpa only [he, mul_comm (D : ℝ) (shrunkDensityExponent a b M)] using hpair)
  grind
end

section
/-! Eventual total activity of the actual complete row family at the
paper's rounded canonical saddle parameters. -/

set_option backward.isDefEq.respectTransparency false

variable (d k q : ℕ) (s a b C lam : ℝ)

def sourceSaddleActivityConstant : ℝ :=
  1 + sourceActivityConstant d q C
    (uniformOrdinaryDensityActivityBase a b (densityIntervalExponent a b+1)) lam

theorem sourceSaddleActivityConstant_positive (ha : 0 < a) (hab : a < b) : 0 < sourceSaddleActivityConstant d q a b C lam := by
  have hB : 0 ≤ uniformOrdinaryDensityActivityBase a b (densityIntervalExponent a b+1) := by
    unfold uniformOrdinaryDensityActivityBase
    positivity
  have h :
      0 ≤ sourceActivityConstant d q C (uniformOrdinaryDensityActivityBase a b ((densityIntervalExponent a b) +
        1)) lam := by
    unfold sourceActivityConstant higherBandGeometricPrefactor higherBandInterpolationBase sourceResponseCost
    positivity
  unfold sourceSaddleActivityConstant
  linarith

def sourceSaddleTotalMass (shift x : ℝ) : ℝ :=
  let tau := densityIntervalExponent a b
  let m := lowerSaddleCoefficient s (d : ℝ) tau
  let theta := lowerSaddleTheta s (d : ℝ) tau
  let M := lowerSaddleM m x
  let D := lowerSaddleD (d : ℝ) m x
  let N := lowerSaddleN s (d : ℝ) m theta shift (shrunkDensityExponent a b) x
  let mu := lowerSaddleMu (d : ℝ) m theta shift x
  let ell := lowerAliasCutoff s (d : ℝ) m theta shift (tau+1) (shrunkDensityExponent a b) x
  highRowTotalMass (sourceRowData d k D M q (a+(M : ℝ)⁻¹) (b-(M : ℝ)⁻¹) C lam ell N mu).rowMass

/-- A fixed positive constant bounds the entire actual row activity for
all sufficiently large sample scales and every spatial grid. No activity,
row-budget, density-neighborhood, or selected-target hypothesis is assumed. -/
theorem sourceSaddleTotalMass_eventually_bound [NeZero d]
    (s a b C lam shift : ℝ) (hs : 1 < s) (hd : 4*s < (d : ℝ))
    (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x in atTop, ∀ k : ℕ,
      sourceSaddleTotalMass d k q s a b C lam shift x ≤
        sourceSaddleActivityConstant d q a b C lam *
          (lowerSaddleN s (d : ℝ) (lowerSaddleCoefficient s (d : ℝ) (densityIntervalExponent a b))
            (lowerSaddleTheta s (d : ℝ) (densityIntervalExponent a b)) shift (shrunkDensityExponent a b) x)^2 *
          Real.exp (shrunkDensityExponent a b (lowerSaddleM (lowerSaddleCoefficient s (d : ℝ) (densityIntervalExponent a b)) x)*
            (lowerSaddleM (lowerSaddleCoefficient s (d : ℝ) (densityIntervalExponent a b)) x : ℝ)) := by
  let tau := densityIntervalExponent a b
  let c0 := tau+1
  let m := lowerSaddleCoefficient s (d : ℝ) tau
  let theta := lowerSaddleTheta s (d : ℝ) tau
  have hτ := densityIntervalExponent_pos ha hab
  have hm := lowerSaddleCoefficient_pos hs hd hτ
  have hdR : (0 : ℝ) < d := by linarith
  obtain ⟨Cτ, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  have hM := lowerSaddleM_tendsto_atTop hm
  have hN := lowerSaddleN_tendsto_atTop hs hd hm (lowerSaddleTheta_pos hs hd hτ) hcontrol shift
  filter_upwards [actual_lowerAlias_hierarchy (Cact := higherBandSourceCact d a b c0 lam)
      (Cs := 1) hs hd ha hab (by
          have hB : 0 < uniformOrdinaryDensityActivityBase a b c0 :=
            mul_pos (Real.exp_pos _) (div_pos (sub_pos.mpr hab) ha)
          unfold higherBandSourceCact higherBandGeometricConstant higherBandInterpolationBase
          positivity) (by norm_num) shift, hM.inv_tendsto_atTop.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (b-a)/2)), hM.eventually (eventually_ge_atTop (1 : ℝ)),
    hN.eventually (eventually_ge_atTop (1 : ℝ)), eventually_gt_atTop (0 : ℝ)] with x hx hsh hMx hNx hxp
  intro k
  let M := lowerSaddleM m x
  let D := lowerSaddleD (d : ℝ) m x
  let N := lowerSaddleN s (d : ℝ) m theta shift (shrunkDensityExponent a b) x
  let mu := lowerSaddleMu (d : ℝ) m theta shift x
  change LowerAliasHierarchy s (d : ℝ) m theta shift (higherBandSourceCact d a b c0 lam) 1 c0
    (shrunkDensityExponent a b) x at hx
  rcases hx with ⟨hell, htau, hbase, _, _, hq21, hq1, hDq, _, hsingle, _, _⟩
  have hD : 1 ≤ D := by
    have hc : ((d : ℝ)+8)/4*(M : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
    have hh : (1 : ℝ) ≤ D := by change (1 : ℝ) ≤ lowerSaddleD (d : ℝ) m x; change (1 : ℝ) ≤ M at hMx; nlinarith
    exact_mod_cast hh
  have hb := sourceRows_shrunk_activity_bound (k := k) (M := M) (q := q) (by exact_mod_cast hdR) hD (C := C) (μ := mu)
    ha (by
      change (M : ℝ)⁻¹ < (b-a)/2 at hsh
      linarith) htau (by dsimp [c0]; linarith) hNx (by
        dsimp [mu]
        rw [lowerSaddleMu_eq_exp hxp]
        exact (Real.exp_pos _).le) hbase (by
        have he : Real.exp (c0*(D : ℝ)) ≤ Real.exp (c0*((D : ℝ)+1)) := Real.exp_le_exp.mpr (by nlinarith)
        have hh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg D)
        apply hh.trans
        simpa only [one_mul] using hsingle) rfl rfl hq1 hq21 hDq
  have hc : sourceActivityConstant d q C (uniformOrdinaryDensityActivityBase a b c0) lam ≤
      sourceSaddleActivityConstant d q a b C lam := by unfold sourceSaddleActivityConstant; dsimp [c0, tau]; linarith
  apply hb.trans
  gcongr
end

section
/-! The physical higher-family omission and fine-count guards follow
from the actual rounded canonical saddle, before any signed action is tested. -/

set_option backward.isDefEq.respectTransparency false

theorem sourceSaddleHigherFamily_eventually_legal {d : ℕ}
    {s a b shift : ℝ} (hs : 1 < s) (hd : 4*s < (d : ℝ)) (ha : 0 < a) (hab : a < b) :
    let tau := densityIntervalExponent a b
    let m := lowerSaddleCoefficient s (d : ℝ) tau
    let theta := lowerSaddleTheta s (d : ℝ) tau
    ∀ᶠ x in atTop,
      let M := lowerSaddleM m x
      let N := lowerSaddleN s (d : ℝ) m theta shift (shrunkDensityExponent a b) x
      let mu := lowerSaddleMu (d : ℝ) m theta shift x
      let ell := lowerAliasCutoff s (d : ℝ) m theta shift (tau+1) (shrunkDensityExponent a b) x
      1 ≤ ell ∧ (∀ r : ℕ, 0 < higherBandTargetScale d r N mu) ∧
        (∀ r : ℕ, ell < higherBandTargetScale d r N mu → r ≤ M) := by
  dsimp only
  let tau := densityIntervalExponent a b
  let m := lowerSaddleCoefficient s (d : ℝ) tau
  let theta := lowerSaddleTheta s (d : ℝ) tau
  have hτ := densityIntervalExponent_pos ha hab
  obtain ⟨Cτ, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  have hN := lowerSaddleN_tendsto_atTop hs hd (lowerSaddleCoefficient_pos hs hd hτ) (lowerSaddleTheta_pos hs hd hτ) hcontrol shift
  filter_upwards [actual_lowerAlias_hierarchy (Cact := 1) (Cs := 1) hs hd ha hab (by norm_num) (by norm_num) shift, hN.eventually (eventually_ge_atTop (1 : ℝ)), eventually_gt_atTop (0 : ℝ)]
    with x hx hNx hxp
  change LowerAliasHierarchy s (d : ℝ) m theta shift 1 1 (tau+1) (shrunkDensityExponent a b) x at hx
  rcases hx with ⟨hell, _, _, _, _, _, _, _, _, _, hRM, hFine⟩
  have hmu : 0 < lowerSaddleMu (d : ℝ) m theta shift x := by
    rw [lowerSaddleMu_eq_exp hxp]
    positivity
  have hH : 0 < 1+Real.log (lowerSaddleN s (d : ℝ) m theta shift (shrunkDensityExponent a b) x) := by
    linarith [Real.log_nonneg hNx]
  refine ⟨hell.le, ?_, ?_⟩
  · intro r
    unfold higherBandTargetScale
    positivity
  · intro r hr
    exact (hFine r hr).trans hRM
end

end NearlyMinimax
