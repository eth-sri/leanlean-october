module

public import NearlyMinimax.HigherBandFamily
public import NearlyMinimax.FinePairRowNondegenerate
public import NearlyMinimax.FinePairRowMass
public import NearlyMinimax.FinePairMatrixPositivity
public import NearlyMinimax.FinePairMatrixCost
public import NearlyMinimax.FinePairRowActivity
public import NearlyMinimax.HigherBandActivityConversion
public import NearlyMinimax.FactorialSeriesTail
public import NearlyMinimax.LowerActivityHierarchy
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Complete finite source row family (singleton, pair rows, higher bands),
activity bounds, and canonical saddle selection guards. -/
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

def highUnionRowRestrict {d k D : ℕ} {I : Type*} {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    (R : HighUnionRowData d k D I E) (i : I) : HighUnionRowData d k D Unit (fun _ => E i) where
  rowLaw := fun _ => R.rowLaw i
  rowMass := fun _ => R.rowMass i
  rowActivation := fun _ => R.rowActivation i
  rowIntercept := fun _ => R.rowIntercept i
  rowSlope := fun j _ => R.rowSlope j i
  rowVector := fun _ => R.rowVector i
  rowTime := fun _ => R.rowTime i

abbrev SingletonRowMark (d D q : ℕ) := Unit × HighPacketMarkIndex (HighFrameIndex d D) D 1 D q

def singletonRowMass (d D q : ℕ) (a b C : ℝ) : ℝ :=
  highPacketMarkMass (Measure.dirac ()) a b D 1 D q C (fun _ => finePairUnitMatrix d D)

def singletonRowData (d k D q : ℕ) (a b C : ℝ) :
    HighUnionRowData d k D Unit (fun _ => SingletonRowMark d D q) where
  rowLaw := fun _ => highPacketAbsoluteLaw (Measure.dirac ()) a b D 1 D q C (fun _ => finePairUnitMatrix d D)
  rowMass := fun _ => singletonRowMass d D q a b C
  rowActivation := fun _ => highPacketActivation (Measure.dirac ()) a b D 1 D q C (fun _ => finePairUnitMatrix d D)
  rowIntercept := fun _ => highPacketIntercept a b D 1 D q
  rowSlope := fun _ _ e _ => highPacketSlope a b D 1 D q (fun _ _ => 1) e
  rowVector := fun _ e => (highResponseMarkAtom C q e.2.2).2
  rowTime := fun _ e => (highResponseMarkAtom 0 q e.2.2).1

theorem singletonRowMass_positive (d D q : ℕ) (hq : 1 ≤ q)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (C : ℝ) (hC : 0 < C) :
    0 < singletonRowMass d D q a b C := by
  rw [singletonRowMass, highPacketMarkMass_eq_variation (Measure.dirac ()) a b D 1 D q C
      (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _),
    highPacketSignedMeasure_totalVariation (Measure.dirac ()) a b D 1 D q C
      (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _)]
  simp only [separatedMatrixCost, integral_dirac]
  rw [densityPacketWeight_variation a b ha hab D 1 D (by norm_num)]
  have hp : densityPacketPrefactor a b 1 ≠ 0 := by
    simp only [densityPacketPrefactor, Nat.factorial_one, Nat.cast_one, one_pow, one_div, inv_one, pow_one, one_mul]
    exact div_ne_zero (ha.trans hab).ne' (densityMargin_zero_ne a b ha hab)
  have hn : 0 < (derivativeOrder D : ℝ) := by exact_mod_cast (show 0 < derivativeOrder D by unfold derivativeOrder; omega)
  have hr : 0 < ∑ h : Fin (2 * q + 2), |responseWeight q h| := lt_of_lt_of_le zero_lt_one (response_absolute_cost_ge_one q hq)
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (abs_pos.mpr hp) (Real.cosh_pos _)) (pow_pos hn _)) hr)
    (mul_pos (by norm_num) (pow_pos hC _))) (finePairUnitMatrix_l1_pos d D)

theorem singletonRow_probability (d k D q : ℕ) (hq : 1 ≤ q)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (C : ℝ) (hC : 0 < C) :
    IsProbabilityMeasure ((singletonRowData d k D q a b C).rowLaw ()) :=
  highPacketAbsoluteLaw_probability (Measure.dirac ()) a b D 1 D q C (fun _ => finePairUnitMatrix d D)
    (fun _ _ => measurable_const) (integrable_const _) (singletonRowMass_positive d D q hq a b ha hab C hC)

abbrev SourceRowIndex (d D M q : ℕ) (a b C lam ℓ N μ : ℝ) :=
  FinePairRowTag ⊕ (Unit ⊕ HigherBandFamilyIndex d D M q a b C lam ℓ N μ)

def SourceRowMark (d D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    SourceRowIndex d D M q a b C lam ℓ N μ → Type
  | .inl p => FinePairRowMark d D M q p
  | .inr (.inl _) => SingletonRowMark d D q
  | .inr (.inr i) => HigherBandFamilyMark d D M q a b C lam ℓ N μ i

instance sourceRowMark_measurable (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) : MeasurableSpace (SourceRowMark d D M q a b C lam ℓ N μ i) := by
  cases i with
  | inl p => exact finePairRowMark_measurable d D M q p
  | inr i => cases i <;> dsimp [SourceRowMark] <;> infer_instance

instance sourceRowMark_standardBorel (d D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) : StandardBorelSpace (SourceRowMark d D M q a b C lam ℓ N μ i) := by
  cases i with
  | inl p => exact finePairRowMark_standardBorel d D M q p
  | inr i => cases i <;> dsimp [SourceRowMark, sourceRowMark_measurable] <;> infer_instance

def sourceRowComponent (d k D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) →
      HighUnionRowData d k D Unit (fun _ => SourceRowMark d D M q a b C lam ℓ N μ i)
  | .inl p => highUnionRowRestrict (finePairRowData d k D M q a b C ℓ N) p
  | .inr (.inl _) => singletonRowData d k D q a b C
  | .inr (.inr i) => higherBandFamilyComponent d k D M q a b C lam ℓ N μ i

def sourceRowData (d k D M q : ℕ) (a b C lam ℓ N μ : ℝ) :
    HighUnionRowData d k D (SourceRowIndex d D M q a b C lam ℓ N μ)
      (SourceRowMark d D M q a b C lam ℓ N μ) where
  rowLaw := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowLaw ()
  rowMass := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowMass ()
  rowActivation := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowActivation ()
  rowIntercept := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowIntercept ()
  rowSlope := fun j i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowSlope j ()
  rowVector := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowVector ()
  rowTime := fun i => (sourceRowComponent d k D M q a b C lam ℓ N μ i).rowTime ()

theorem sourceRowMass_nonneg (d k D M q : ℕ) (a b C lam ℓ N μ : ℝ)
    (i : SourceRowIndex d D M q a b C lam ℓ N μ) :
    0 ≤ (sourceRowData d k D M q a b C lam ℓ N μ).rowMass i := by
  cases i with
  | inl p => exact finePairRowMass_nonneg d D M q a b C ℓ N p
  | inr i =>
    cases i with
    | inl _ => exact signedMarkMass_nonneg _ _
    | inr i => exact (higherBandFamily_mass_positive d k D M q a b C lam ℓ N μ i).le

theorem sourceRowTotalMass_positive (d k D M q : ℕ) (hq : 1 ≤ q)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (C : ℝ) (hC : 0 < C) (lam ℓ N μ : ℝ) :
    0 < highRowTotalMass (sourceRowData d k D M q a b C lam ℓ N μ).rowMass :=
  (singletonRowMass_positive d D q hq a b ha hab C hC).trans_le
    (Finset.single_le_sum (fun i _ => sourceRowMass_nonneg d k D M q a b C lam ℓ N μ i)
      (Finset.mem_univ (Sum.inr (Sum.inl ()))))

def sourceActivityConstant (d q : ℕ) (C B lam : ℝ) : ℝ :=
  B ^ 2 * sourceResponseCost q C * (1 + 512 * (d : ℝ)) + B * sourceResponseCost q C +
    4 * higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C)

def sourceSaddleActivityConstant (d q : ℕ) (a b C lam : ℝ) : ℝ :=
  1 + sourceActivityConstant d q C (uniformOrdinaryDensityActivityBase a b (densityIntervalExponent a b + 1)) lam

theorem sourceSaddleActivityConstant_positive (d q : ℕ) (a b C lam : ℝ)
    (ha : 0 < a) (hab : a < b) : 0 < sourceSaddleActivityConstant d q a b C lam := by
  have hB : 0 ≤ uniformOrdinaryDensityActivityBase a b (densityIntervalExponent a b + 1) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (sub_pos.mpr hab).le ha.le)
  unfold sourceSaddleActivityConstant sourceActivityConstant higherBandGeometricPrefactor
    higherBandInterpolationBase sourceResponseCost; positivity

def sourceSaddleTotalMass (d k q : ℕ) (s a b C lam shift x : ℝ) : ℝ :=
  let tau := densityIntervalExponent a b
  let m := lowerSaddleCoefficient s (d : ℝ) tau
  let theta := lowerSaddleTheta s (d : ℝ) tau
  let M := lowerSaddleM m x
  let D := lowerSaddleD (d : ℝ) m x
  let N := lowerSaddleN s (d : ℝ) m theta shift (shrunkDensityExponent a b) x
  let mu := lowerSaddleMu (d : ℝ) m theta shift x
  let ell := lowerAliasCutoff s (d : ℝ) m theta shift (tau + 1) (shrunkDensityExponent a b) x
  highRowTotalMass (sourceRowData d k D M q (a + (M : ℝ)⁻¹) (b - (M : ℝ)⁻¹) C lam ell N mu).rowMass

private lemma source_fin_tail_le {K q : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hqh : q ≤ 1 / 2)
    (m : ℕ) (B : Fin m → ℝ) (hB : ∀ j, B j ≤ K * q ^ (j.val + 1)) : (∑ j, B j) ≤ 2 * K * q := by
  have hgeom : (∑ j ∈ Finset.range m, q ^ (j + 1)) ≤ 2 * q := by
    calc _ = q * ∑ j ∈ Finset.range m, q ^ j := by simp_rw [pow_succ]; rw [Finset.mul_sum]; ring
      _ ≤ q * ∑ j ∈ Finset.range m, (1 / (2 : ℝ)) ^ j := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hq hqh j) hq
      _ ≤ q * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le m) hq
      _ = _ := mul_comm _ _
  calc _ ≤ ∑ j : Fin m, K * q ^ (j.val + 1) := Finset.sum_le_sum fun j _ => hB j
    _ = K * ∑ j ∈ Finset.range m, q ^ (j + 1) := by rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => q ^ (j + 1)) m]
    _ ≤ K * (2 * q) := mul_le_mul_of_nonneg_left hgeom hK
    _ = _ := by ring

theorem sourceSaddleTotalMass_eventually_bound (d q : ℕ) [NeZero d]
    (s a b C lam shift : ℝ) (hs : 1 < s) (hd : 4 * s < (d : ℝ)) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x in atTop, ∀ k : ℕ,
      sourceSaddleTotalMass d k q s a b C lam shift x ≤
        sourceSaddleActivityConstant d q a b C lam *
          (lowerSaddleN s (d : ℝ) (lowerSaddleCoefficient s (d : ℝ) (densityIntervalExponent a b))
            (lowerSaddleTheta s (d : ℝ) (densityIntervalExponent a b)) shift (shrunkDensityExponent a b) x) ^ 2 *
          Real.exp (shrunkDensityExponent a b (lowerSaddleM (lowerSaddleCoefficient s (d : ℝ) (densityIntervalExponent a b)) x) *
            (lowerSaddleM (lowerSaddleCoefficient s (d : ℝ) (densityIntervalExponent a b)) x : ℝ)) := by
  let tau := densityIntervalExponent a b; let c0 := tau + 1
  let m := lowerSaddleCoefficient s (d : ℝ) tau; let theta := lowerSaddleTheta s (d : ℝ) tau
  have hτ : 0 < tau := densityIntervalExponent_pos ha hab
  have hc0 : 1 ≤ c0 := by dsimp [c0]; linarith
  have hm : 0 < m := lowerSaddleCoefficient_pos hs hd hτ
  have htheta : 0 < theta := lowerSaddleTheta_pos hs hd hτ
  have hdNat : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith)
  obtain ⟨_, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  have hhier := actual_lowerAlias_hierarchy (Cact := higherBandSourceCact d a b c0 lam) (Cs := 1)
    hs hd ha hab (higherBandSourceCact_positive d ha hab) (by norm_num) shift
  have hM := lowerSaddleM_tendsto_atTop hm
  have hN := lowerSaddleN_tendsto_atTop hs hd hm htheta hcontrol shift
  filter_upwards [hhier, hM.inv_tendsto_atTop.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (b - a) / 2)),
    hM.eventually (eventually_ge_atTop (1 : ℝ)), hN.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with x hx hsh hMx hNx hxp k
  let M := lowerSaddleM m x; let D := lowerSaddleD (d : ℝ) m x
  let N := lowerSaddleN s (d : ℝ) m theta shift (shrunkDensityExponent a b) x
  let mu := lowerSaddleMu (d : ℝ) m theta shift x
  let ell := lowerAliasCutoff s (d : ℝ) m theta shift c0 (shrunkDensityExponent a b) x
  let a' := a + (M : ℝ)⁻¹; let b' := b - (M : ℝ)⁻¹
  let B := uniformOrdinaryDensityActivityBase a b c0
  let q1 := lowerAliasQ s (d : ℝ) m theta shift (higherBandSourceCact d a b c0 lam) 1 (shrunkDensityExponent a b) x
  let q2 := lowerAliasQ s (d : ℝ) m theta shift (higherBandSourceCact d a b c0 lam) 2 (shrunkDensityExponent a b) x
  change LowerAliasHierarchy s (d : ℝ) m theta shift (higherBandSourceCact d a b c0 lam) 1 c0 (shrunkDensityExponent a b) x at hx
  rcases hx with ⟨_, htau, hbase, _, _, hq21, hq1, hDq, _, hsingle, _, _⟩
  have hD : 1 ≤ D := by
    have hc : ((d : ℝ) + 8) / 4 * (M : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
    exact_mod_cast (show (1 : ℝ) ≤ D by change (1 : ℝ) ≤ M at hMx; nlinarith)
  have hmu : 0 ≤ mu := by dsimp [mu]; rw [lowerSaddleMu_eq_exp hxp]; exact (Real.exp_pos _).le
  have hshrink : a' < b' := by change (M : ℝ)⁻¹ < (b - a) / 2 at hsh; dsimp [a', b']; linarith
  have hap : 0 < a' := by dsimp [a']; positivity
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (div_nonneg (sub_pos.mpr hab).le ha.le)
  have hbB : ordinaryDensityActivityBase a' b' ≤ B := ordinaryDensityActivityBase_shrunk_le ha (by positivity) hshrink htau
  have he : exteriorTau ((a' + b') / (b' - a')) = shrunkDensityExponent a b M := by
    rw [exteriorTau_sqrt_ratio _ _ hap hshrink]; rfl
  have hτ' : 0 ≤ shrunkDensityExponent a b M := by
    rw [← he]; exact exteriorTau_nonneg _ ((one_le_div (sub_pos.mpr hshrink)).mpr (by linarith [hap] : b' - a' ≤ a' + b'))
  have hℓ : 0 ≤ ell := by dsimp [ell, lowerAliasCutoff]; positivity
  have hℓN : ell ≤ N := by
    have hh : Real.exp (-c0 * (D : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    simpa only [ell, lowerAliasCutoff, mul_one] using mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ N)
  have hDN : (D : ℝ) * Real.exp (c0 * (D : ℝ)) ≤ N :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith : c0 * (D : ℝ) ≤ c0 * ((D : ℝ) + 1))) (Nat.cast_nonneg D)).trans
      (by simpa only [one_mul] using hsingle)
  have hsingle' : (D : ℝ) * Real.exp ((D : ℝ) * shrunkDensityExponent a b M) ≤ N :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Nat.cast_nonneg D)).trans hDN
  have hcoarse : Real.exp ((D : ℝ) * shrunkDensityExponent a b M) * ell ≤ N := by
    have hh : Real.exp ((shrunkDensityExponent a b M - c0) * (D : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htau) (Nat.cast_nonneg D))
    have h := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ N)
    calc _ = N * Real.exp ((shrunkDensityExponent a b M - c0) * (D : ℝ)) := by
          dsimp [ell, lowerAliasCutoff]; rw [sub_mul, Real.exp_sub, show -c0 * (D : ℝ) = -(c0 * (D : ℝ)) by ring, Real.exp_neg, mul_comm (D : ℝ)]; ring
      _ ≤ N := by simpa only [mul_one] using h
  have hpair : (D : ℝ) ^ 2 * Real.exp ((D : ℝ) * shrunkDensityExponent a b M) * ell ^ 2 ≤ 2 * N ^ 2 := by
    have hp := Real.pow_div_factorial_le_exp (D : ℝ) (Nat.cast_nonneg D) 2
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one] at hp
    have hpe : (D : ℝ) ^ 2 * Real.exp (-(D : ℝ)) ≤ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith : (D : ℝ) ^ 2 ≤ 2 * Real.exp (D : ℝ)) (Real.exp_pos _).le).trans_eq
        (by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
    have hb2 : (D : ℝ) ^ 2 * Real.exp ((shrunkDensityExponent a b M - 2 * c0) * (D : ℝ)) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg (D : ℝ))).trans hpe
    calc _ = N ^ 2 * ((D : ℝ) ^ 2 * Real.exp ((shrunkDensityExponent a b M - 2 * c0) * (D : ℝ))) := by
          dsimp [ell, lowerAliasCutoff]; rw [mul_pow, ← Real.exp_nat_mul,
            show (shrunkDensityExponent a b M - 2 * c0) * (D : ℝ) = (D : ℝ) * shrunkDensityExponent a b M + ((2 : ℕ) : ℝ) * (-c0 * (D : ℝ)) by norm_num; ring,
            Real.exp_add]; ring
      _ ≤ 2 * N ^ 2 := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb2 (sq_nonneg N)
  let EM := Real.exp (shrunkDensityExponent a b M * (M : ℝ))
  let ED := Real.exp ((D : ℝ) * shrunkDensityExponent a b M)
  have hED : 1 ≤ ED := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hτ')
  have hEM : 1 ≤ EM := Real.one_le_exp (mul_nonneg hτ' (Nat.cast_nonneg _))
  -- 1. Fine pair rows
  have hpair_tot : highRowTotalMass (finePairRowData d k D M q a' b' C ell N).rowMass ≤
      B ^ 2 * sourceResponseCost q C * (1 + 512 * (d : ℝ)) * N ^ 2 * EM := by
    let Kp := ordinaryDensityActivityBase a' b' ^ 2 * sourceResponseCost q C
    have hKp : 0 ≤ Kp := mul_nonneg (sq_nonneg _) (sourceResponseCost_nonneg q C)
    have hunit : (D : ℝ) ^ 2 * ED ≤ N ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hED (by positivity : 0 ≤ (D : ℝ) ^ 2 * ED)
      have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ (D : ℝ) * ED) hsingle' 2; nlinarith only [h1, h2]
    have hu : finePairRowMass d D M q a' b' C ell N .unit ≤ Kp * N ^ 2 * EM :=
      ((finePairRowMass_unit_le d D M q hD a' b' hap hshrink C ell N).trans
        ((by dsimp [Kp, ED]; rw [he]; ring : _ = Kp * ((D : ℝ) ^ 2 * ED)).trans_le (mul_le_mul_of_nonneg_left hunit hKp))).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hEM (by positivity : 0 ≤ Kp * N ^ 2))
    have hc0' : finePairRowMass d D M q a' b' C ell N .coarse ≤ 256 * (d : ℝ) * Kp * N ^ 2 :=
      (finePairRowMass_coarse_le d D M q hD a' b' hap hshrink C ell N hℓ).trans
        ((by dsimp [Kp, ED]; rw [he]; ring : _ = 128 * (d : ℝ) * Kp * ((D : ℝ) ^ 2 * ED * ell ^ 2)).trans_le
          ((mul_le_mul_of_nonneg_left hpair (by positivity)).trans_eq (by ring)))
    have hc : finePairRowMass d D M q a' b' C ell N .coarse ≤ 256 * (d : ℝ) * Kp * N ^ 2 * EM :=
      hc0'.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hEM (by positivity : 0 ≤ 256 * (d : ℝ) * Kp * N ^ 2))
    have hf := finePairRowMass_fine_le d D M q a' b' hap hshrink C ell N hℓ hℓN
    rw [he, mul_comm (M : ℝ)] at hf
    have heu : (Finset.univ : Finset FinePairRowTag) = {.unit, .coarse, .fine} := by ext i; cases i <;> simp
    have hsum : highRowTotalMass (finePairRowData d k D M q a' b' C ell N).rowMass ≤ Kp * (1 + 512 * (d : ℝ)) * N ^ 2 * EM := by
      change (∑ i, finePairRowMass d D M q a' b' C ell N i) ≤ _
      rw [heu, Finset.sum_insert (show FinePairRowTag.unit ∉ ({.coarse, .fine} : Finset FinePairRowTag) by decide),
        Finset.sum_insert (show FinePairRowTag.coarse ∉ ({.fine} : Finset FinePairRowTag) by decide), Finset.sum_singleton]
      dsimp [Kp, EM] at hu hc ⊢; nlinarith only [hu, hc, hf]
    have hbp : ordinaryDensityActivityBase a' b' ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by unfold ordinaryDensityActivityBase; positivity) hbB 2
    exact hsum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbp (sourceResponseCost_nonneg q C)) (by positivity)) (sq_nonneg N)) (Real.exp_pos _).le)
  -- 2. Singleton row
  have hsing_tot : singletonRowMass d D q a' b' C ≤ B * sourceResponseCost q C * N ^ 2 * EM := by
    have hs0 : singletonRowMass d D q a' b' C ≤ ordinaryDensityActivityBase a' b' * (D : ℝ) * ED * sourceResponseCost q C := by
      rw [singletonRowMass, highPacketMarkMass_eq_variation (Measure.dirac ()) a' b' D 1 D q C
        (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _)]
      have h := highPacketSignedMeasure_exponential_cost (Measure.dirac ()) a' b' hap hshrink D 1 D q
        (by norm_num) hD C (fun _ => finePairUnitMatrix d D) (fun _ _ => measurable_const) (integrable_const _)
      simp only [pow_one, separatedMatrixCost, integral_dirac] at h
      exact (h.trans ((mul_le_mul_of_nonneg_left (finePairUnitMatrix_l1_le d D) (by positivity)).trans_eq (mul_one _))).trans_eq
        (by unfold ordinaryDensityActivityBase sourceResponseCost; dsimp [ED]; rw [he]; ring)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hbB hsingle' (by positivity) hB) (sourceResponseCost_nonneg q C)
    have hN2 : N ≤ N ^ 2 * EM := (show N ≤ N ^ 2 by nlinarith).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hEM (sq_nonneg N))
    have h2 := mul_le_mul_of_nonneg_left hN2 (mul_nonneg hB (sourceResponseCost_nonneg q C))
    nlinarith only [hs0, h1, h2]
  -- 3. Higher band family
  have hhigh_tot : highRowTotalMass (higherBandFamilyData d k D M q a' b' C lam ell N mu).rowMass ≤
      4 * higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C) * N ^ 2 * EM := by
    let Kh := higherBandGeometricPrefactor B (higherBandInterpolationBase d lam) (sourceResponseCost q C)
    have hKh : 0 ≤ Kh := by dsimp [Kh, higherBandGeometricPrefactor, higherBandInterpolationBase, sourceResponseCost]; positivity
    have hH : 0 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hNx]
    have hq10 : 0 ≤ q1 := by dsimp [q1, lowerAliasQ, higherBandGeometricRatio, higherBandSourceCact, higherBandGeometricConstant, higherBandInterpolationBase]; positivity
    have hq20 : 0 ≤ q2 := by dsimp [q2, lowerAliasQ, higherBandGeometricRatio, higherBandSourceCact, higherBandGeometricConstant, higherBandInterpolationBase]; positivity
    let fmass (i : Fin (D - 2) × Bool) : ℝ := if HigherBandFamilySelected d D M q a' b' C lam ell N mu i then
      higherBandRowMass d (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q a' b' C lam ell (higherBandFamilyUpper d ell N mu i) i.2 else 0
    have htot_eq : highRowTotalMass (higherBandFamilyData d k D M q a' b' C lam ell N mu).rowMass =
        (∑ j : Fin (D - 2), fmass (j, false)) + (∑ j : Fin (D - 2), fmass (j, true)) := by
      change (∑ i : HigherBandFamilyIndex d D M q a' b' C lam ell N mu,
        higherBandRowMass d (higherBandFamilyTarget i.val) (higherBandFamilyGuardDegree M i.val) D q a' b' C lam ell (higherBandFamilyUpper d ell N mu i.val) i.val.2) = _
      rw [← Finset.sum_subtype (Finset.univ.filter (HigherBandFamilySelected d D M q a' b' C lam ell N mu)) (by intro i; simp)
        (fun i => higherBandRowMass d (higherBandFamilyTarget i) (higherBandFamilyGuardDegree M i) D q a' b' C lam ell (higherBandFamilyUpper d ell N mu i) i.2),
        Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, fmass, Finset.sum_add_distrib]; exact add_comm _ _
    have hc_sum := source_fin_tail_le (K := Kh * (D : ℝ) ^ 2 * ED * N * ell) (by positivity) hq10 hq1 (D - 2) (fun j => fmass (j, false)) fun j => by
      dsimp [fmass]; split_ifs with hi
      · have hmass : higherBandRowMass d (j.val + 3) D D q a' b' C lam ell (min ell (higherBandTargetScale d (j.val + 3) N mu)) false ≤
            higherBandRowActivityCap d (j.val + 3) D D q a' b' C lam (min ell (higherBandTargetScale d (j.val + 3) N mu)) :=
          higherBandRowMass_le_activityCap d (j.val + 3) D D q (by omega) hD a' b' hap hshrink C lam 1 _ hi.1 hi.1 false
        have hcap := higherBandRowActivityCap_coarse_geometric_le (r := j.val + 3) (D := D) (q := q)
          hdNat (by omega) a' b' C lam N mu ell B hNx hmu hbase hi.1 hB hbB
        have hexp : j.val + 3 - 2 = j.val + 1 := by omega
        rw [hexp, he] at hcap
        simpa [higherBandFamilyTarget, higherBandFamilyGuardDegree, higherBandFamilyUpper] using
          (hmass.trans hcap).trans_eq (by
            dsimp only [Kh, ED, q1, lowerAliasQ, higherBandSourceCact, sourceResponseCost,
              higherBandGeometricRatio, lowerAliasH, B, D, N, mu, c0, tau, m, theta]
            ring)
      · positivity
    have hf_sum := source_fin_tail_le (K := Kh * (D : ℝ) ^ 2 * EM * N ^ 2) (by positivity) hq20 (hq21.trans hq1) (D - 2) (fun j => fmass (j, true)) fun j => by
      dsimp [fmass]; split_ifs with hi
      · have hmass := higherBandRowMass_le_activityCap d (j.val + 3) M D q (by omega) hD a' b' hap hshrink C lam ell
          (higherBandTargetScale d (j.val + 3) N mu) hi.1 (by simpa [higherBandFamilyTarget] using (hi.2.1 rfl).le) true
        have hcap := higherBandRowActivityCap_fine_geometric_le (r := j.val + 3) (M := M) (D := D) (q := q)
          hdNat (by omega) a' b' C lam N mu B hNx hmu hbase hi.1 hB hbB
        have hexp : j.val + 3 - 2 = j.val + 1 := by omega
        rw [hexp, he, mul_comm (M : ℝ)] at hcap
        simpa [higherBandFamilyTarget, higherBandFamilyGuardDegree, higherBandFamilyUpper] using
          (hmass.trans hcap).trans_eq (by
            dsimp only [Kh, EM, q2, lowerAliasQ, higherBandSourceCact, sourceResponseCost,
              higherBandGeometricRatio, lowerAliasH, B, D, N, mu, c0, tau, m, theta])
      · positivity
    have hc' : (∑ j : Fin (D - 2), fmass (j, false)) ≤ 2 * Kh * N ^ 2 :=
      hc_sum.trans ((by ring : _ = (2 * Kh * N) * (ED * ell) * ((D : ℝ) ^ 2 * q1)).trans_le
        ((mul_le_mul (mul_le_mul_of_nonneg_left hcoarse (by positivity)) hDq (by positivity) (by positivity)).trans_eq (by ring)))
    have hf' : (∑ j : Fin (D - 2), fmass (j, true)) ≤ 2 * Kh * N ^ 2 * EM :=
      hf_sum.trans ((by ring : _ = (2 * Kh * N ^ 2 * EM) * ((D : ℝ) ^ 2 * q2)).trans_le
        ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hq21 (sq_nonneg _)).trans hDq) (by positivity)).trans_eq (mul_one _)))
    rw [htot_eq]; have := mul_le_mul_of_nonneg_left hEM (by positivity : 0 ≤ 2 * Kh * N ^ 2); nlinarith only [hc', hf', this]
  -- Combine all three parts
  have hsum_eq : sourceSaddleTotalMass d k q s a b C lam shift x =
      highRowTotalMass (finePairRowData d k D M q a' b' C ell N).rowMass + singletonRowMass d D q a' b' C +
      highRowTotalMass (higherBandFamilyData d k D M q a' b' C lam ell N mu).rowMass := by
    simp only [sourceSaddleTotalMass, highRowTotalMass, Fintype.sum_sum_type, sourceRowData, sourceRowComponent,
      highUnionRowRestrict, Fintype.sum_unique, singletonRowData, higherBandFamilyData, add_assoc, a', b', M, D, N, mu, ell, c0, tau, m, theta]
  rw [hsum_eq]
  have htot : highRowTotalMass (finePairRowData d k D M q a' b' C ell N).rowMass + singletonRowMass d D q a' b' C +
      highRowTotalMass (higherBandFamilyData d k D M q a' b' C lam ell N mu).rowMass ≤
      sourceActivityConstant d q C B lam * N ^ 2 * EM := by
    dsimp [sourceActivityConstant]; nlinarith only [hpair_tot, hsing_tot, hhigh_tot]
  exact htot.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by unfold sourceSaddleActivityConstant; dsimp [B, c0, tau]; linarith) (sq_nonneg N)) (Real.exp_pos _).le)

theorem sourceSaddleHigherFamily_eventually_legal (d : ℕ)
    (s a b shift : ℝ) (hs : 1 < s) (hd : 4 * s < (d : ℝ)) (ha : 0 < a) (hab : a < b) :
    let tau := densityIntervalExponent a b
    let m := lowerSaddleCoefficient s (d : ℝ) tau
    let theta := lowerSaddleTheta s (d : ℝ) tau
    ∀ᶠ x in atTop,
      let M := lowerSaddleM m x
      let N := lowerSaddleN s (d : ℝ) m theta shift (shrunkDensityExponent a b) x
      let mu := lowerSaddleMu (d : ℝ) m theta shift x
      let ell := lowerAliasCutoff s (d : ℝ) m theta shift (tau + 1) (shrunkDensityExponent a b) x
      1 ≤ ell ∧ (∀ r : ℕ, 0 < higherBandTargetScale d r N mu) ∧
        (∀ r : ℕ, ell < higherBandTargetScale d r N mu → r ≤ M) := by
  dsimp only
  let tau := densityIntervalExponent a b
  let m := lowerSaddleCoefficient s (d : ℝ) tau
  let theta := lowerSaddleTheta s (d : ℝ) tau
  have hτ := densityIntervalExponent_pos ha hab
  have hm := lowerSaddleCoefficient_pos hs hd hτ
  have htheta := lowerSaddleTheta_pos hs hd hτ
  obtain ⟨_, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  have hN := lowerSaddleN_tendsto_atTop hs hd hm htheta hcontrol shift
  have hhier := actual_lowerAlias_hierarchy (Cact := 1) (Cs := 1) hs hd ha hab (by norm_num) (by norm_num) shift
  filter_upwards [hhier, hN.eventually (eventually_ge_atTop (1 : ℝ)), eventually_gt_atTop (0 : ℝ)] with x hx hNx hxp
  change LowerAliasHierarchy s (d : ℝ) m theta shift 1 1 (tau + 1) (shrunkDensityExponent a b) x at hx
  rcases hx with ⟨hell, _, _, _, _, _, _, _, _, _, hRM, hFine⟩
  have hmu : 0 < lowerSaddleMu (d : ℝ) m theta shift x := by rw [lowerSaddleMu_eq_exp hxp]; exact Real.exp_pos _
  have hH : 0 < 1 + Real.log (lowerSaddleN s (d : ℝ) m theta shift (shrunkDensityExponent a b) x) := by linarith [Real.log_nonneg hNx]
  exact ⟨hell.le, fun r => mul_pos (by linarith) (Real.rpow_pos_of_pos (mul_pos hmu hH) _), fun r hr => (hFine r hr).trans hRM⟩

end NearlyMinimax
