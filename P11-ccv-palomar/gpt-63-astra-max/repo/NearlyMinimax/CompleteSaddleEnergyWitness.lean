module

public import NearlyMinimax.HighCompleteGeometry

@[expose] public section

noncomputable section
set_option maxHeartbeats 2000000
open Filter MeasureTheory Set
open scoped Topology

namespace NearlyMinimax

section
/-! Exact canonical complete-row parameters and their eventual numerical guards.
All constants in these statements precede the extension domain. -/

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [local irreducible] sourceRowData highRowTotalMass

variable {d : ℕ} (C : ModelConstants d) (q : ℕ) (Cfr lam Cω cf x : ℝ)

def completeSourceSaddleRows :=
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  completeSourceRows C (lowerSaddleGrid d m theta Cω x)
    (lowerSaddleD d m x) (lowerSaddleM m x) q Cfr lam
    (lowerAliasCutoff C.smoothness d m theta Cω
      (densityIntervalExponent C.densityLower C.densityUpper+1)
      (shrunkDensityExponent C.densityLower C.densityUpper) x)
    (lowerSaddleN C.smoothness d m theta Cω
      (shrunkDensityExponent C.densityLower C.densityUpper) x)
    (lowerSaddleMu d m theta Cω x)

def completeSourceSaddleActivity : ℝ :=
  highRowTotalMass (completeSourceSaddleRows C q Cfr lam Cω x).rowMass/highCenterMix C

def completeSourceSaddleActivityConstant : ℝ :=
  sourceSaddleActivityConstant d q C.densityLower C.densityUpper Cfr lam/highCenterMix C

/-- The source's physical amplitude is exactly the rounded saddle amplitude. -/
theorem completeSourceSaddle_eta_eq :
    cf*(lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
      (highCompleteSourceSaddleTheta C) Cω x : ℝ)^(-C.smoothness) =
      lowerSaddleEta C.smoothness d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω cf x := by
  unfold lowerSaddleEta lowerSaddleH
  rw [Real.inv_rpow (lowerSaddleGrid_positive _ _ _ _ _).le,
    Real.rpow_neg (lowerSaddleGrid_positive _ _ _ _ _).le]

/-- Exact inverse-volume accounting for the physical rounded grid. -/
theorem completeSourceSaddle_inverse_volume :
    (lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
      (highCompleteSourceSaddleTheta C) Cω x : ℝ)^d =
      (lowerSaddleH d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω x)^(-(d : ℝ)) := by
  unfold lowerSaddleH
  simp [*]

/-- All elementary source, amplitude and mass guards hold at the actual
rounded grid, for constants fixed independently of the extension domain. -/
theorem eventually_completeSourceSaddle_parameters [NeZero d]
    {C : ModelConstants d} (hs : 1 < C.smoothness) (hd : 4*C.smoothness < (d : ℝ))
    {cf eta0 cm : ℝ} (_hcf : 0 < cf) (heta0 : 0 < eta0) (hcm : 0 < cm) (Cω : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      let m := highCompleteSourceSaddleCoefficient C
      let theta := highCompleteSourceSaddleTheta C
      let k := lowerSaddleGrid d m theta Cω x
      let M := lowerSaddleM m x
      let D := lowerSaddleD d m x
      let N := lowerSaddleN C.smoothness d m theta Cω
        (shrunkDensityExponent C.densityLower C.densityUpper) x
      let ell := lowerAliasCutoff C.smoothness d m theta Cω
        (densityIntervalExponent C.densityLower C.densityUpper+1)
        (shrunkDensityExponent C.densityLower C.densityUpper) x
      4 ≤ k ∧ 3 ≤ D ∧ highCenterResolutionThreshold C ≤ (M : ℝ) ∧
      0 < ell ∧ ell < N ∧ cf*(k : ℝ)^(-C.smoothness) ≤ eta0 ∧
      8*highHistoryMassParameter d k C.densityLower C.densityUpper*x ≤ cm/(M : ℝ) ∧
      1 ≤ lowerSaddleActivity C.smoothness d m theta Cω
        (shrunkDensityExponent C.densityLower C.densityUpper) x := by
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  let tau := densityIntervalExponent C.densityLower C.densityUpper
  have hab := C.densityLower_lt_one.trans C.one_lt_densityUpper
  have htau := densityIntervalExponent_pos C.densityLower_pos hab
  have hm : 0 < m := lowerSaddleCoefficient_pos hs hd htau
  have htheta : 0 < theta := lowerSaddleTheta_pos hs hd htau
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨Ctau,_,hcontrol⟩ := exists_actual_lowerExponentControl C.densityLower_pos hab
  filter_upwards [(tendsto_natCast_atTop_iff.mp (lowerSaddleGrid_tendsto_atTop hd0 hm htheta Cω)).eventually (eventually_ge_atTop 4),
    (lowerSaddleM_tendsto_atTop hm).eventually
      (eventually_ge_atTop (max (highCenterResolutionThreshold C) 3)),
    (lowerSaddleN_tendsto_atTop hs hd hm htheta hcontrol Cω).eventually
      (eventually_ge_atTop (1 : ℝ)),
    (lowerSaddleEta_tends_zero C.smoothness_pos hd0 hm htheta Cω cf).eventually
      (gt_mem_nhds heta0),
    (show ∀ᶠ x : ℝ in atTop, 2 ≤ lowerSaddleGrid d m theta Cω x ∧
      8 * highHistoryMassParameter d (lowerSaddleGrid d m theta Cω x) C.densityLower C.densityUpper * x ≤ cm /
        lowerSaddleM m x by
      have hdR : (0 : ℝ) < d := by exact_mod_cast (NeZero.pos d)
      filter_upwards [eventually_lowerSaddle_grid_and_mass hdR hm htheta hcm
        (highHistoryMassMomentConstant_pos d C.densityLower C.densityUpper hab) Cω 2] with x hx
      refine ⟨hx.1, ?_⟩
      rw [highHistoryMassParameter_lowerSaddle]
      unfold lowerSaddleMu at hx
      linarith),(lowerSaddleM_nat_tendsto_atTop hm).eventually hcontrol] with x hk hM hN heta heps htauMx
  dsimp only
  have hM3 := (le_max_right _ _).trans hM
  have hD : 3 ≤ lowerSaddleD d m x := by
    have hceil := Nat.le_ceil ((d+8)/4*(lowerSaddleM m x : ℝ))
    have hDr : (3 : ℝ) ≤ lowerSaddleD d m x := by
      dsimp only [lowerSaddleD] at ⊢
      nlinarith
    exact_mod_cast hDr
  have hDpos : (0 : ℝ) < lowerSaddleD d m x := by positivity
  have hcut : Real.exp (-(tau+1)*(lowerSaddleD d m x : ℝ)) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    nlinarith
  have hell : 0 < lowerAliasCutoff C.smoothness d m theta Cω (tau+1)
      (shrunkDensityExponent C.densityLower C.densityUpper) x := by
    unfold lowerAliasCutoff
    positivity
  have hB : 1 ≤ lowerSaddleActivity C.smoothness d m theta Cω
      (shrunkDensityExponent C.densityLower C.densityUpper) x := by
    have hexp : 1 ≤ Real.exp (shrunkDensityExponent C.densityLower C.densityUpper
        (lowerSaddleM m x)*(lowerSaddleM m x : ℝ)) := by
      apply Real.one_le_exp_iff.mpr
      exact mul_nonneg (htau.le.trans htauMx.1) (Nat.cast_nonneg _)
    unfold lowerSaddleActivity
    bound
  refine ⟨hk,hD,(le_max_left _ _).trans hM,hell,?_,
    (completeSourceSaddle_eta_eq C Cω cf x).trans_le heta.le,heps.2,hB⟩
  unfold lowerAliasCutoff
  nlinarith
end

section
/-! The true source activation budget dominates its unbalanced row mass,
and the complete geometry H increases with this budget. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

end

section
/-! The concrete geometry-only envelope at the actual rounded source
saddle. Its count profile uses the true normalized activation budget. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

variable {d : ℕ} {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C)
  (Cfr cf Cω : ℝ) (n : ℕ)

def completeSaddleGeometryEnvelope :
    (r : ℕ) → (Fin r → Covariate d) → ℝ :=
  let q := lowerSaddleResponseOrder C.smoothness d
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  let c0 := densityIntervalExponent C.densityLower C.densityUpper+1
  let M := lowerSaddleM m n
  let D := lowerSaddleD d m n
  let N := lowerSaddleN C.smoothness d m theta Cω (shrunkDensityExponent C.densityLower C.densityUpper) n
  let mu := lowerSaddleMu d m theta Cω n
  let ell := lowerAliasCutoff C.smoothness d m theta Cω c0 (shrunkDensityExponent C.densityLower C.densityUpper) n
  let eta := lowerSaddleEta C.smoothness d m theta Cω cf n
  let Rbound := ordinaryFineAliasSaddleTargetBound C.smoothness d C.densityLower C.densityUpper
  let Chi := highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1
  let Bl := completeSourceSaddleActivity C q Cfr (spatialInterpolationLambda d) Cω n
  completeSourceGeometryEnvelope D M Rbound q C.densityLower C.densityUpper c0 ell N mu Cfr Q.a Q.ρ eta Chi Bl

theorem completeSaddleGeometryEnvelope_nonneg (r : ℕ) (U : Fin r → Covariate d) :
    0 ≤ completeSaddleGeometryEnvelope Q Cfr cf Cω n r U :=
  by
    unfold completeSaddleGeometryEnvelope
    exact completeSourceGeometryEnvelope_nonneg

end

/-! Fixed regularity and physical higher-row guards at the actual natural
sample sequence. These are consequences of the rounded saddle definitions. -/

section
variable {d : ℕ} (C : ModelConstants d) (hs : 1 < C.smoothness)
  (hd : 4*C.smoothness < (d : ℝ))
include hs hd

end

section
/-! Every scalar guard used in the complete-source factorial energy bound
is a conclusion of the actual rounded saddle. Constants precede its shift
and sample size; no energy, regularity or desired-rate guard is assumed. -/

set_option backward.isDefEq.respectTransparency false

section
variable {d : ℕ} (C : ModelConstants d) (Cω cf x : ℝ)

abbrev completeSaddleM :=
  lowerSaddleM (highCompleteSourceSaddleCoefficient C) x
abbrev completeSaddleD :=
  lowerSaddleD d (highCompleteSourceSaddleCoefficient C) x
abbrev completeSaddleN :=
  lowerSaddleN C.smoothness d (highCompleteSourceSaddleCoefficient C)
    (highCompleteSourceSaddleTheta C) Cω (shrunkDensityExponent C.densityLower C.densityUpper) x
abbrev completeSaddleMu :=
  lowerSaddleMu d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω x
abbrev completeSaddleEta :=
  lowerSaddleEta C.smoothness d (highCompleteSourceSaddleCoefficient C)
    (highCompleteSourceSaddleTheta C) Cω cf x
abbrev completeSaddleC0 :=
  densityIntervalExponent C.densityLower C.densityUpper+1
abbrev completeSaddleEll :=
  lowerAliasCutoff C.smoothness d (highCompleteSourceSaddleCoefficient C)
    (highCompleteSourceSaddleTheta C) Cω (completeSaddleC0 C)
    (shrunkDensityExponent C.densityLower C.densityUpper) x
abbrev completeSaddleTau :=
  shrunkDensityExponent C.densityLower C.densityUpper (completeSaddleM C x)
abbrev completeSaddleAD :=
  C.densityLower+1/(completeSaddleM C x : ℝ)
abbrev completeSaddleBD :=
  C.densityUpper-1/(completeSaddleM C x : ℝ)

end

structure CompleteSaddleEnergyGuards {d : ℕ} (C : ModelConstants d) (Cω cf x : ℝ) : Prop where
  resolution : highCenterResolutionThreshold C ≤ (completeSaddleM C x : ℝ)
  resolution_one : 1 ≤ (completeSaddleM C x : ℝ)
  N_one : 1 ≤ completeSaddleN C Cω x
  mu_positive : 0 < completeSaddleMu C Cω x
  mu_one : completeSaddleMu C Cω x ≤ 1
  mu_log : completeSaddleMu C Cω x*(1+Real.log (completeSaddleN C Cω x)) ≤ 1
  eta_positive : 0 < completeSaddleEta C Cω cf x
  response_taylor : (completeSaddleEta C Cω cf x)^(4*lowerSaddleResponseOrder C.smoothness d)*
    (completeSaddleN C Cω x)^d ≤ 1
  tau_nonneg : 0 ≤ completeSaddleTau C x
  tau_le : completeSaddleTau C x ≤ completeSaddleC0 C
  degree_multiple : (completeSaddleD C x : ℝ) ≤
    (((d : ℝ)+8)/4+1)*(completeSaddleM C x : ℝ)
  ell_one : 1 ≤ completeSaddleEll C Cω x
  ell_lt_N : completeSaddleEll C Cω x < completeSaddleN C Cω x
  field_scale : Real.exp (2*completeSaddleTau C x*(completeSaddleM C x : ℝ))*
    (completeSaddleMu C Cω x)^4*(completeSaddleEll C Cω x)^(4-2*(d : ℝ)) ≤
      (completeSaddleMu C Cω x)^2*(completeSaddleN C Cω x)^(-(d : ℝ))
  field_scale_square : Real.exp (2*completeSaddleTau C x*(completeSaddleM C x : ℝ))*
    (completeSaddleMu C Cω x)^4*((completeSaddleEll C Cω x)^(2-(d : ℝ)))^2 ≤
      (completeSaddleMu C Cω x)^2*(completeSaddleN C Cω x)^(-(d : ℝ))
  ad_ge : C.densityLower ≤ completeSaddleAD C x
  bd_nonneg : 0 ≤ completeSaddleBD C x
  bd_le : completeSaddleBD C x ≤ C.densityUpper
  ad_positive : 0 < completeSaddleAD C x
  density_interval : completeSaddleAD C x < completeSaddleBD C x

theorem eventually_completeSaddleEnergyGuards {d : ℕ} [NeZero d]
    {C : ModelConstants d} (hs : 1 < C.smoothness) (hd : 4*C.smoothness < (d : ℝ))
    {cf : ℝ} (hcf : 0 < cf) (Cω : ℝ) :
    ∀ᶠ n : ℕ in atTop, CompleteSaddleEnergyGuards C Cω cf n := by
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  let tau := densityIntervalExponent C.densityLower C.densityUpper
  have hab := C.densityLower_lt_one.trans C.one_lt_densityUpper
  have htau := densityIntervalExponent_pos C.densityLower_pos hab
  have hm := lowerSaddleCoefficient_pos hs hd htau
  obtain ⟨Ctau,_,hcontrol⟩ := exists_actual_lowerExponentControl C.densityLower_pos hab
  obtain ⟨K,_,hreg⟩ :
      ∃ K : ℝ, 1 ≤ K ∧ ∀ (Cω eta0 : ℝ) (M0 : ℕ), 0 < eta0 →
        ∀ᶠ n : ℕ in atTop,
          LowerSaddleReg K eta0 C.smoothness d (highCompleteSourceSaddleCoefficient C)
            (highCompleteSourceSaddleTheta C) Cω cf M0
            (shrunkDensityExponent C.densityLower C.densityUpper) n := by
    obtain ⟨K,hK,h⟩ := actual_lowerSaddle_fixed_regime_window hs hd C.densityLower_pos
      (C.densityLower_lt_one.trans C.one_lt_densityUpper) hcf
    refine ⟨K,hK,fun Cω eta0 M0 heta0 => ?_⟩
    exact tendsto_natCast_atTop_atTop.eventually (h Cω eta0 M0 heta0)
  have hscale := eventually_lowerSaddle_fine_field_energy_scale hs hd hm
    (lowerSaddleTheta_pos hs hd htau) hcontrol Cω (tau+1)
  filter_upwards [hreg Cω 1 0 (by norm_num),tendsto_natCast_atTop_atTop.eventually
    (actual_lowerAlias_hierarchy (Cact := 1) (Cs := 1) hs hd
      C.densityLower_pos hab (by norm_num) (by norm_num) Cω),
    tendsto_natCast_atTop_atTop.eventually hscale,
    tendsto_natCast_atTop_atTop.eventually
      (eventually_completeSourceSaddle_parameters hs hd hcf
        (by norm_num : (0 : ℝ)<1) (by norm_num : (0 : ℝ)<1) Cω),
    tendsto_natCast_atTop_atTop.eventually
      ((lowerSaddleM_tendsto_atTop hm).eventually (eventually_ge_atTop (1 : ℝ)))]
    with n hregn hhiern hscalen hpn hMone
  change LowerSaddleReg K 1 C.smoothness d m theta Cω cf 0
    (shrunkDensityExponent C.densityLower C.densityUpper) n at hregn
  rcases hregn with ⟨_,_,hN,hmu,hmu1,_,_,_,_,heta,_,hqt⟩
  change LowerAliasHierarchy C.smoothness d m theta Cω 1 1 (tau+1)
    (shrunkDensityExponent C.densityLower C.densityUpper) n at hhiern
  rcases hhiern with ⟨hell,htaule,hmulog,_,_,_,_,_,_,_,_,_⟩
  dsimp only at hpn
  obtain ⟨had,hadb⟩ := high_source_interval_numeric C hpn.2.2.1
  have htn : 0 ≤ completeSaddleTau C n := by
    have hia : 0 < C.densityLower+(completeSaddleM C n : ℝ)⁻¹ := by simpa only [one_div] using had
    refine (densityIntervalExponent_pos hia ?_).le
    simpa only [one_div] using hadb
  have hfield := hscalen
  have hsquare : ((completeSaddleEll C Cω n)^(2-(d : ℝ)))^2 =
      (completeSaddleEll C Cω n)^(4-2*(d : ℝ)) := by
    rw [← Real.rpow_mul_natCast (by linarith only [hell] : 0 ≤ completeSaddleEll C Cω n)]
    congr 1
    ring
  refine ⟨hpn.2.2.1,hMone,hN,hmu,hmu1.le,hmulog,heta,?_,htn,htaule,
    lowerSaddleD_le_fixed_multiple (Nat.cast_nonneg _) hMone,hell.le,hpn.2.2.2.2.1,
    hfield,?_,?_,had.le.trans hadb.le,?_,had,hadb⟩
  · simpa only [lowerSaddleResponseQuantity,Real.rpow_natCast] using hqt
  · rw [hsquare]
    exact hfield
  · dsimp only [completeSaddleAD]
    exact le_add_of_nonneg_right (one_div_nonneg.mpr (Nat.cast_nonneg _))
  simp
end

section
/-! Actual full-count geometry energy at the canonical rounded saddle.
The constants are numerical model data and precede the saddle shift. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

variable {d : ℕ} {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C)
  (Cfr cf Cω : ℝ) (n : ℕ)

def completeSaddleScoreFactor : ℝ :=
  highFixedScoreDenominator C.densityLower Q.c*(2 : ℝ)^d
def completeSaddleDegreeFactor (d : ℕ) : ℝ := ((d : ℝ)+8)/4+1
def completeSaddleOrdinaryConstant : ℝ :=
  ordinaryFineAliasFactorialConstant C.smoothness d (lowerSaddleResponseOrder C.smoothness d)
    C.densityLower C.densityUpper Cfr Q.a Q.ρ (completeSaddleScoreFactor Q)
def completeSaddleDefectConstant : ℝ :=
  completeGeometryDefectConstant d (lowerSaddleResponseOrder C.smoothness d) C.densityUpper Cfr Q.a Q.ρ
    (completeSaddleScoreFactor Q)
def completeSaddleFieldConstant : ℝ :=
  completeGeometryFieldConstant d (lowerSaddleResponseOrder C.smoothness d) C.densityLower C.densityUpper Cfr Q.a Q.ρ
    (completeSaddleC0 C) (completeSaddleScoreFactor Q)
def completeSaddleAliasConstant : ℝ :=
  completeGeometryAliasConstant d (lowerSaddleResponseOrder C.smoothness d) C.densityLower C.densityUpper Cfr Q.a Q.ρ
    (completeSaddleC0 C) (completeSaddleDegreeFactor d) (completeSaddleScoreFactor Q) (completeSaddleOrdinaryConstant Q Cfr)
def completeSaddleExteriorConstant : ℝ :=
  completeGeometryExteriorConstant d (completeSaddleScoreFactor Q)
    (highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1)

def completeSaddleEnergyBudget : ℝ :=
  lowerSaddleRawEnergyBound C.smoothness d (highCompleteSourceSaddleCoefficient C)
    (highCompleteSourceSaddleTheta C) Cω cf (completeSaddleDefectConstant Q Cfr)
    (completeSaddleAliasConstant Q Cfr) (completeSaddleFieldConstant Q Cfr) (completeSaddleExteriorConstant Q)
    (completeSourceSaddleActivity C (lowerSaddleResponseOrder C.smoothness d) Cfr (spatialInterpolationLambda d) Cω n)
    (shrunkDensityExponent C.densityLower C.densityUpper) n

theorem completeSaddleDefectConstant_pos :
    0 < completeSaddleDefectConstant Q Cfr := completeGeometryDefectConstant_pos _ _ _ _ _ _ _
theorem completeSaddleAliasConstant_pos :
    0 < completeSaddleAliasConstant Q Cfr := completeGeometryAliasConstant_pos _ _ _ _ _ _ _ _ _ _ _
theorem completeSaddleFieldConstant_pos :
    0 < completeSaddleFieldConstant Q Cfr := completeGeometryFieldConstant_pos _ _ _ _ _ _ _ _ _
theorem completeSaddleExteriorConstant_pos :
    0 < completeSaddleExteriorConstant Q := completeGeometryExteriorConstant_pos _ _ _

theorem eventually_completeSaddleGeometry_factorial [NeZero d]
    {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C) (hs : 1 < C.smoothness)
    (hd : 4*C.smoothness < (d : ℝ)) {cf : ℝ} (hcf : 0 < cf) (Cfr Cω : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (∑ r ∈ Finset.range (n+1), poissonCountWeight
        (completeSaddleScoreFactor Q*completeSaddleMu C Cω n) r *
        ∫ U, completeSaddleGeometryEnvelope Q Cfr cf Cω n r U ∂fullSpatialPatchDesign d r) ≤
          @completeSaddleEnergyBudget _ C Q Cfr cf Cω n := by
  have hCs := (show 0 < completeSaddleScoreFactor Q by
      unfold completeSaddleScoreFactor highFixedScoreDenominator
      positivity [C.densityLower_pos, Q.c_pos]).le
  have hd5 : 5 ≤ d := by
    have h : (4 : ℝ)<d := by bound
    have h' : 4<d := by exact_mod_cast h
    omega
  have hbd := (zero_lt_one.trans C.one_lt_densityUpper).le
  have hCal : 0 ≤ finePairSaddleAliasFactorialConstant d (lowerSaddleResponseOrder C.smoothness d)
      C.densityLower C.densityUpper Cfr Q.a Q.ρ (completeSaddleC0 C) (completeSaddleDegreeFactor d)
        (3*completeSaddleScoreFactor Q) := by
    unfold finePairSaddleAliasFactorialConstant aliasTailConstant
    have hP := finePairUniformSpatialPrefactor_nonneg d (lowerSaddleResponseOrder C.smoothness d)
      C.densityLower C.densityUpper Cfr Q.a Q.ρ (completeSaddleC0 C)
    have hI := spatialInverseFourConstant_nonneg d
    have hB := finePairAliasGeometricBase_nonneg d C.densityUpper
    positivity
  let q' := lowerSaddleResponseOrder C.smoothness d
  let Csharp := completeSaddleScoreFactor Q
  have eventually_ordinaryFineAliasSaddleGeometryEnvelope_factorial_tail :
      ∀ᶠ x in atTop,
        let m := ordinaryFineAliasSaddleCoefficient C.smoothness d C.densityLower C.densityUpper
        let theta := ordinaryFineAliasSaddleTheta C.smoothness d C.densityLower C.densityUpper
        let M := lowerSaddleM m x
        let D := lowerSaddleD d m x
        let N := lowerSaddleN C.smoothness d m theta Cω (shrunkDensityExponent C.densityLower C.densityUpper) x
        let mu := lowerSaddleMu d m theta Cω x
        let eta := lowerSaddleEta C.smoothness d m theta Cω cf x
        let C6 := ordinaryFineAliasFactorialConstant C.smoothness d q' C.densityLower C.densityUpper Cfr Q.a Q.ρ
          Csharp
        ∀ F : ℕ → ℕ,
          (∑ j ∈ Finset.range (D-M), poissonCountWeight (Csharp*mu) (M+1+j) *
            (∫ U, ordinaryFineAliasSaddleGeometryEnvelope C.smoothness d q' C.densityLower C.densityUpper Cω cf Cfr
              Q.a Q.ρ x
              (M+1+j) (F (M+1+j)) U ∂fullSpatialPatchDesign d (M+1+j))) ≤
          C6 * (eta^4 * Real.exp (2*shrunkDensityExponent C.densityLower C.densityUpper M*M) * N^(4-(d : ℝ))) *
            poissonCountWeight (C6*mu) (M+1) := by
    let m := ordinaryFineAliasSaddleCoefficient C.smoothness d C.densityLower C.densityUpper
    let theta := ordinaryFineAliasSaddleTheta C.smoothness d C.densityLower C.densityUpper
    have htau := densityIntervalExponent_pos C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper)
    have hm := lowerSaddleCoefficient_pos hs hd htau
    have htheta := lowerSaddleTheta_pos hs hd htau
    have hd0 : (0 : ℝ)<d := by linarith
    have hd4 : 4 ≤ d := by
      have h' : 4<d := by exact_mod_cast by linarith
      omega
    filter_upwards [eventually_ordinaryFineAliasSaddleGeometryEnvelope_integrable_and_scale_le hs hd
      C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper) Cω cf q' Cfr Q.a Q.ρ,
      (lowerSaddleMu_tends_zero hd0 hm htheta Cω).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
      eventually_gt_atTop (0 : ℝ)] with x henergy hmu1 hx
    dsimp only
    intro F
    let M := lowerSaddleM m x
    let mu := lowerSaddleMu d m theta Cω x
    let eta := lowerSaddleEta C.smoothness d m theta Cω cf x
    let A := ordinaryFineAliasSaddleTailPrefactor C.smoothness d q' C.densityLower C.densityUpper Cfr Q.a Q.ρ
    let L := ordinaryFineAliasSaddleTailExponent C.smoothness d C.densityLower C.densityUpper
    let B := ordinaryAliasSpatialResponseBase d C.densityUpper
    let P := eta^4 * Real.exp (2*shrunkDensityExponent C.densityLower C.densityUpper M*M) * lowerSaddleN C.smoothness d m theta Cω (shrunkDensityExponent C.densityLower C.densityUpper) x^(4-(d : ℝ))
    have hmu0 : 0 ≤ mu := by dsimp [mu]; rw [lowerSaddleMu_eq_exp hx]; positivity
    have hA : 0 ≤ A := ordinaryAliasFamilySpatialPrefactor_nonneg _ _ _ _ _ _ _ _ _
    have hP : 0 ≤ P := by
      dsimp [P]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (Real.rpow_nonneg (lowerSaddleN_positive _ _ _ _ _ _ _).le _)
    have hB : 0 ≤ B := by unfold B ordinaryAliasSpatialResponseBase ordinaryAliasSpatialCountBase; positivity
    have hL : 0 ≤ L := lowerAliasSpatialFixedL_nonneg hd4 (by linarith)
    apply finite_alias_energy_tail_le hA hP hCs hB hL hmu0 hmu1.le M (lowerSaddleD d m x-M)
      (fun n => ∫ U, ordinaryFineAliasSaddleGeometryEnvelope C.smoothness d q' C.densityLower C.densityUpper Cω cf
        Cfr Q.a Q.ρ x
        n (F n) U ∂fullSpatialPatchDesign d n)
    intro j hj
    have he := (henergy (M+1+j) (F (M+1+j))).2
    linarith
  filter_upwards [eventually_completeSaddleEnergyGuards hs hd hcf Cω,
    tendsto_natCast_atTop_atTop.eventually eventually_ordinaryFineAliasSaddleGeometryEnvelope_factorial_tail,
    tendsto_natCast_atTop_atTop.eventually (eventually_completeSourceSaddle_parameters hs hd hcf
      (by norm_num : (0 : ℝ)<1) (by norm_num : (0 : ℝ)<1) Cω)] with n G hO hphysical
  let M := completeSaddleM C n
  let D := completeSaddleD C n
  let q := lowerSaddleResponseOrder C.smoothness d
  let N := completeSaddleN C Cω n
  let mu := completeSaddleMu C Cω n
  let ell := completeSaddleEll C Cω n
  let eta := completeSaddleEta C Cω cf n
  let tau := completeSaddleTau C n
  let c0 := completeSaddleC0 C
  let Cs := completeSaddleScoreFactor Q
  let K := completeSaddleDegreeFactor d
  let R := ordinaryFineAliasSaddleTargetBound C.smoothness d C.densityLower C.densityUpper
  let Cord := completeSaddleOrdinaryConstant Q Cfr
  let Bl := completeSourceSaddleActivity C q Cfr (spatialInterpolationLambda d) Cω n
  let Chi := highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1
  have hD := hphysical.2.1
  have hext : exteriorTau (((C.densityLower+(M : ℝ)⁻¹)+(C.densityUpper-(M : ℝ)⁻¹))/
      ((C.densityUpper-(M : ℝ)⁻¹)-(C.densityLower+(M : ℝ)⁻¹))) = tau := by
    have h := exteriorTau_sqrt_ratio G.ad_positive G.density_interval
    simpa only [tau,completeSaddleTau,shrunkDensityExponent,densityIntervalExponent,completeSaddleAD,completeSaddleBD,one_div] using h
  have hHigher := finite_complete_higher_geometry_energy_le hd5 hD C.densityLower C.densityUpper c0 K ell N mu
    M R q Cfr Q.a Q.ρ eta Cs _ C.densityLower_pos Q.a_pos
    (by simpa only [completeSaddleAD,completeSaddleBD,one_div] using G.density_interval) (hext.trans_le G.tau_le)
    (by dsimp [c0,completeSaddleC0]; linarith [densityIntervalExponent_pos C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper)])
    (by dsimp [K,completeSaddleDegreeFactor]; positivity) hCs G.ell_one G.ell_lt_N.le rfl G.degree_multiple
    G.mu_positive G.mu_one G.mu_log G.response_taylor (by
      rw [hext]
      convert G.field_scale_square using 1 <;> ring) (by
      simpa only [ordinaryFineAliasSaddleGeometryEnvelope,ordinaryFineAliasSaddleCoefficient,ordinaryFineAliasSaddleTheta,
        M,D,q,N,mu,ell,eta,tau,c0,Cs,R,Cord,completeSaddleOrdinaryConstant,
        highCompleteSourceSaddleCoefficient,highCompleteSourceSaddleTheta,completeSaddleM,completeSaddleD,
        completeSaddleN,completeSaddleMu,completeSaddleEll,completeSaddleEta,completeSaddleTau,completeSaddleC0] using hO (fun _ => D))
  have h := completeSourceGeometryEnvelope_factorial_from_higher (NeZero.pos d) n hD (Chi := Chi) (Bl := Bl) (Cord := Cord)
    (lt_of_lt_of_le zero_lt_one G.N_one) hCs G.mu_positive.le G.mu_one
    (by simpa only [completeSaddleBD,one_div] using G.bd_nonneg) (by simp)

      (zero_le_one.trans (show 1 ≤ ordinaryFineAliasFactorialConstant C.smoothness d (lowerSaddleResponseOrder
        C.smoothness
      (↑d)) C.densityLower C.densityUpper Cfr Q.a Q.ρ (completeSaddleScoreFactor Q) by
            unfold ordinaryFineAliasFactorialConstant
            exact aliasTailConstant_ge_one (ordinaryAliasFamilySpatialPrefactor_nonneg _ _ _ _ _ _ _ _ _)
              hCs (by unfold ordinaryAliasSpatialResponseBase ordinaryAliasSpatialCountBase; positivity))) hCal G.tau_nonneg hHigher
  convert h using 1 <;> (try dsimp only [completeSaddleGeometryEnvelope,completeSaddleEnergyBudget,
    completeSaddleDefectConstant,completeSaddleAliasConstant,completeSaddleFieldConstant,completeSaddleExteriorConstant,
    lowerSaddleRawEnergyBound,M,D,q,N,mu,ell,eta,tau,c0,Cs,K,R,Cord,Bl,Chi,
    completeSaddleM,completeSaddleD,completeSaddleN,completeSaddleMu,completeSaddleEll,
    completeSaddleEta,completeSaddleTau,completeSaddleC0]) <;> (try simp only [poissonCountWeight]) <;> ring
end

section
/-! Exact finite-window accounting for the concrete saddle envelope. The
full source series has the factor 3^d k^d and the proved actual factorial
energy budget. -/

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

theorem completeSaddleSpatialSeries_eq (C : ModelConstants d)
    (Q : LowSmoothnessTernaryConstants C) (Cfr cf Cω : ℝ) (n : ℕ)
    [NeZero (lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
      (highCompleteSourceSaddleTheta C) Cω n)] :
    highSourceSpatialSeries (k := lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
      (highCompleteSourceSaddleTheta C) Cω n) n C.densityLower Q.c
      (fun _j => completeSaddleGeometryEnvelope Q Cfr cf Cω n) =
    (3^d : ℕ)*(lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
      (highCompleteSourceSaddleTheta C) Cω n : ℝ)^d *
      (∑ r ∈ Finset.range (n+1), poissonCountWeight
        (completeSaddleScoreFactor Q*completeSaddleMu C Cω n) r *
        ∫ u, completeSaddleGeometryEnvelope Q Cfr cf Cω n r u ∂fullSpatialPatchDesign d r) := by
  let k := lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
    (highCompleteSourceSaddleTheta C) Cω n
  have hmu : completeSaddleMu C Cω n = (n : ℝ)/(k : ℝ)^d := by
    dsimp only [completeSaddleMu,lowerSaddleMu,lowerSaddleH,k]
    rw [Real.rpow_natCast,inv_pow]
    rfl
  have hparameter : (n : ℝ)*highFixedScoreDenominator C.densityLower Q.c*(2/(k : ℝ))^d =
      completeSaddleScoreFactor Q*completeSaddleMu C Cω n :=
    show (n : ℝ) * (highFixedScoreDenominator C.densityLower Q.c) * (2 / (k : ℝ)) ^ d =
      ((highFixedScoreDenominator C.densityLower Q.c) * (2 : ℝ) ^ d) * (completeSaddleMu C Cω n) by
      rw [hmu, div_pow]
      ring
  change @highSourceSpatialSeries d k n _ C.densityLower Q.c _ = _
  simp only [highSourceSpatialSeries,hparameter,Finset.sum_const,Finset.card_univ,
    highWindowLabels_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp only [poissonCountWeight,fullSpatialPatchDesign]
  ring

end

section
/-! The actual canonical H/E witness for the complete-source lower path.
Every geometric and factorial guard is derived at the rounded saddle. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend

theorem completeSaddleGeometry_witness {d : ℕ} [NeZero d]
    {C : ModelConstants d} (Q : LowSmoothnessTernaryConstants C)
    (hs : 1 < C.smoothness) (hd : 4*C.smoothness < (d : ℝ)) :
    ∃ Cfr0 eta0 : ℝ, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
      ∀ Cfr cf : ℝ, Cfr0 ≤ Cfr → 0 < cf → ∀ Cω : ℝ,
      ∀ᶠ n : ℕ in atTop,
      let m := highCompleteSourceSaddleCoefficient C
      let theta := highCompleteSourceSaddleTheta C
      let k := lowerSaddleGrid d m theta Cω n
      let D := completeSaddleD C n
      let M := completeSaddleM C n
      let q := lowerSaddleResponseOrder C.smoothness d
      let ell := completeSaddleEll C Cω n
      let N := completeSaddleN C Cω n
      let mu := completeSaddleMu C Cω n
      let eta := completeSaddleEta C Cω cf n
      ∀ (_ : NeZero k) (_ : LinearOrder (HighWindowLabels d k)),
      let R := completeSourceRows C k D M q Cfr (spatialInterpolationLambda d) ell N mu
      ∃ E : ℝ, 0 ≤ E ∧
        E ≤ lowerSaddleRawEnergyBound C.smoothness d m theta Cω cf (completeSaddleDefectConstant Q Cfr)
          (completeSaddleAliasConstant Q Cfr) (completeSaddleFieldConstant Q Cfr) (completeSaddleExteriorConstant Q)
          (highRowTotalMass R.rowMass/highCenterMix C) (shrunkDensityExponent C.densityLower C.densityUpper) n ∧
        (∀ r, Integrable (completeSaddleGeometryEnvelope Q Cfr cf Cω n r) (fullSpatialPatchDesign d r)) ∧
        (∀ r U, 0 ≤ completeSaddleGeometryEnvelope Q Cfr cf Cω n r U) ∧
        (∀ V : ℝ, |V-Q.v| ≤ Q.ρ →
          ∀ h : HighCompleteSourceHistory C k D M q Cfr (spatialInterpolationLambda d) ell N mu,
          ∀ j r x, (∀ i, x i ∈ highTorusPatch d k j) →
          selectedRawSquareEnergy (highUnionSourceRawNumerator C R r Q.a V eta h j) x ≤
            completeSaddleGeometryEnvelope Q Cfr cf Cω n r (highPatchProductChart j x)) ∧
        @highSourceSpatialSeries d k n _ C.densityLower Q.c (fun _j => completeSaddleGeometryEnvelope Q Cfr cf Cω n) ≤
          (3^d : ℕ)*(k : ℝ)^d*E := by
  obtain ⟨Cfr0,eta0,hfr0,heta0,hcap⟩ := completeSource_original_all_geometry Q
  refine ⟨Cfr0,eta0,hfr0,heta0,?_⟩
  intro Cfr cf hfr hcf Cω
  have hd5 : 5 ≤ d := by
    have h : (4 : ℝ)<d := by bound
    have h' : 4<d := by exact_mod_cast h
    omega
  filter_upwards [eventually_completeSaddleGeometry_factorial Q hs hd hcf Cfr Cω,
    (show ∀ᶠ n : ℕ in atTop,
      ∀ hk0 : NeZero (lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω n),
      highSourceSpatialSeries n C.densityLower Q.c
        (fun _j => completeSaddleGeometryEnvelope Q Cfr cf Cω n) ≤
      (3^d : ℕ)*(lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω n : ℝ)^d *
          completeSaddleEnergyBudget Q Cfr cf Cω n by
      filter_upwards [eventually_completeSaddleGeometry_factorial Q hs hd hcf Cfr Cω] with n hn
      intro hk0
      letI := hk0
      rw [completeSaddleSpatialSeries_eq]
      gcongr),
    eventually_completeSaddleEnergyGuards hs hd hcf Cω,
    (show ∀ᶠ n : ℕ in atTop,
      let m := highCompleteSourceSaddleCoefficient C
      let theta := highCompleteSourceSaddleTheta C
      let M := lowerSaddleM m n
      let N := lowerSaddleN C.smoothness d m theta Cω
        (shrunkDensityExponent C.densityLower C.densityUpper) n
      let mu := lowerSaddleMu d m theta Cω n
      let ell := lowerAliasCutoff C.smoothness d m theta Cω
        (densityIntervalExponent C.densityLower C.densityUpper+1)
        (shrunkDensityExponent C.densityLower C.densityUpper) n
      1 ≤ ell ∧ (∀ r : ℕ, 0 < higherBandTargetScale d r N mu) ∧
        (∀ r : ℕ, ell < higherBandTargetScale d r N mu → r ≤ M) from tendsto_natCast_atTop_atTop.eventually
    (sourceSaddleHigherFamily_eventually_legal
      hs hd C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ordinaryFineAlias_saddle_guards hs hd
      C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper) Cω),
    tendsto_natCast_atTop_atTop.eventually (eventually_completeSourceSaddle_parameters hs hd hcf
      heta0 (by norm_num : (0 : ℝ)<1) Cω)] with n henergy hseries G hselection GO hphysical
  dsimp only
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  let k := lowerSaddleGrid d m theta Cω n
  let D := completeSaddleD C n
  let M := completeSaddleM C n
  let q := lowerSaddleResponseOrder C.smoothness d
  let ell := completeSaddleEll C Cω n
  let N := completeSaddleN C Cω n
  let mu := completeSaddleMu C Cω n
  let eta := completeSaddleEta C Cω cf n
  let lam := spatialInterpolationLambda d
  let Rbound := ordinaryFineAliasSaddleTargetBound C.smoothness d C.densityLower C.densityUpper
  intro hk0 horder
  letI := hk0
  letI := horder
  let R := completeSourceRows C k D M q Cfr lam ell N mu
  have hD := hphysical.2.1
  have hq : 2 ≤ q := le_max_left _ _
  have hfr1 := hfr0.trans hfr
  have GS := completeSourceRows_guards C k D M q hD (by omega) G.resolution Cfr lam ell N mu
    hfr1 (lt_of_lt_of_le zero_lt_one G.ell_one) G.ell_lt_N
  refine ⟨completeSaddleEnergyBudget Q Cfr cf Cω n,by
    change 0 ≤ completeSaddleEnergyBudget Q Cfr cf Cω n
    unfold completeSaddleEnergyBudget lowerSaddleRawEnergyBound
    have h5 := (completeSaddleDefectConstant_pos Q Cfr).le
    have h6 := (completeSaddleAliasConstant_pos Q Cfr).le
    have h7 := (completeSaddleFieldConstant_pos Q Cfr).le
    have hch := (completeSaddleExteriorConstant_pos Q).le
    have hN := lowerSaddleN_positive C.smoothness d (highCompleteSourceSaddleCoefficient C)
      (highCompleteSourceSaddleTheta C) Cω (shrunkDensityExponent C.densityLower C.densityUpper) n
    have hmu : 0 ≤ lowerSaddleMu d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω n :=
      by
      unfold lowerSaddleMu
      positivity [lowerSaddleH_positive d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C)
        Cω n]
    positivity,le_rfl,?_,?_,?_,?_⟩
  · intro r
    unfold completeSaddleGeometryEnvelope
    apply completeSourceGeometryEnvelope_integrable hd5
    · exact G.ell_one
    order
  · exact completeSaddleGeometryEnvelope_nonneg Q Cfr cf Cω n
  · intro V hV h j r x hx
    have hI (t : ℕ) (ht : t ∈ ordinaryFineAliasTargetSet d D ell N mu) : 1 ≤ t ∧ t ≤ Rbound :=
      ⟨by have hh := (GO.targets t ht).1; omega,(GO.targets t ht).2⟩
    have hdom := hcap k D M q hk0 horder hphysical.1 hD hq G.resolution Cfr (completeSaddleC0 C) ell N mu cf
      hfr G.ell_one G.ell_lt_N hcf.le hphysical.2.2.2.2.2.1 G.tau_le
      (fun j => hselection.2.1 (j.val+3)) (fun j => hselection.2.2 (j.val+3)) Rbound hI V hV j h r x hx
    have hmass := GS.total_positive.le
    have hB : highRowTotalMass R.rowMass ≤ highRowTotalMass R.rowMass/highCenterMix C := by
      apply (le_div_iff₀ (highCenterMix_mem C).1).mpr
      exact mul_le_of_le_one_right hmass (highCenterMix_mem C).2.le
    let c0 := completeSaddleC0 C
    let Chi := highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1
    let B1 := highRowTotalMass (completeSourceRows C k D M q Cfr lam ell N mu).rowMass
    let B2 := (highRowTotalMass R.rowMass) / (highCenterMix C)
    let U' := highPatchProductChart j x
    have heta := completeSourceSaddle_eta_eq C Cω cf n
    dsimp only at hdom
    rw [heta] at hdom
    apply hdom.trans
    rcases r with _|_|_|r
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · change (if r+3 ≤ D then _ else (3*Chi^2)^(r+3)*eta^4*(B1+1)^2) ≤
        (if r+3 ≤ D then _ else (3*Chi^2)^(r+3)*eta^4*(B2+1)^2)
      split_ifs
      · exact le_rfl
      gcongr
  · exact hseries hk0
end

section
/-! Numerical ending of the true complete-source cost construction. The
hypotheses are actual activity and primitive energy caps, never a desired
statistical rate or minimax conclusion. -/

set_option backward.isDefEq.respectTransparency false

end

/-! Exact passage from extended squared-risk lower bounds to root risk. -/

section
/-! Exact ending of the complete-source lower construction. This module
turns the actual raw-energy cost and exceptional-mass estimate into the
paper's root-risk scale. Its premise is the intermediate constructed cost,
not an assumed target rate. -/

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

def CompleteSaddleCostRiskBudget (C : ModelConstants d)
    (cf CB C5 C6 C7 ch ctr cm Cω : ℝ) (n : ℕ) : Prop :=
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  let tauM := shrunkDensityExponent C.densityLower C.densityUpper
  let k := lowerSaddleGrid d m theta Cω n
  let eta := cf*(k : ℝ)^(-C.smoothness)
  let B := lowerSaddleActivity C.smoothness d m theta Cω tauM n
  ∃ Bl E : ℝ, 1 ≤ B ∧ 0 ≤ Bl ∧ 0 ≤ E ∧ Bl ≤ CB*B ∧
    E ≤ lowerSaddleRawEnergyBound C.smoothness d m theta Cω cf C5 C6 C7 ch Bl tauM n ∧
    ∀ U : ExtensionDomain d,
      ENNReal.ofReal (ctr*eta^4/(1+Bl^2+(k : ℝ)^d*E)-
        (effectiveVarianceUpper C-C.varianceLower)^2*highCompleteSourceSaddleTail C Cω cm n) ≤
        minimaxRisk (C.withDomain U) n

/-- Fixed constants for the primitive raw cost precede the saddle shift,
the extension domain and the sample size. -/
theorem completeSaddle_lower_rate_of_actual_cost_budget [NeZero d]
    {C : ModelConstants d} (hs : 1 < C.smoothness) (hd : 4*C.smoothness < (d : ℝ))
    {cf CB C5 C6 C7 ch ctr cm : ℝ}
    (hcf : 0 < cf) (hCB : 0 ≤ CB) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6)
    (hC7 : 0 ≤ C7) (hch : 0 ≤ ch) (hctr : 0 < ctr) (hcm : 0 < cm)
    (hcost : ∀ Cω : ℝ, ∀ᶠ n : ℕ in atTop,
      CompleteSaddleCostRiskBudget C cf CB C5 C6 C7 ch ctr cm Cω n) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (U : ExtensionDomain d) (n : ℕ), n₀ ≤ n →
        ENNReal.ofReal (c*paperRiskScale C n) ≤ minimaxRMS (C.withDomain U) n := by
  let Cω := 1+Real.log (rawCostConstant CB C5 C6 C7 cf ch)+
    ((d : ℝ)^2-16*C.smoothness)/((d : ℝ)*((d : ℝ)+4))*highCompleteSourceSaddleTheta C+
    2*d*densityIntervalExponent C.densityLower C.densityUpper/((d : ℝ)+4)+1
  obtain ⟨c,hc,hrate⟩ :
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        let m := highCompleteSourceSaddleCoefficient C
        let theta := highCompleteSourceSaddleTheta C
        let tauM := shrunkDensityExponent C.densityLower C.densityUpper
        let k := lowerSaddleGrid d m theta Cω n
        let eta := cf*(k : ℝ)^(-C.smoothness)
        let B := lowerSaddleActivity C.smoothness d m theta Cω tauM n
        ∀ Bl E : ℝ, 1 ≤ B → 0 ≤ Bl → 0 ≤ E → Bl ≤ CB*B →
        E ≤ lowerSaddleRawEnergyBound C.smoothness d m theta Cω cf C5 C6 C7 ch Bl tauM n →
        (c*paperRiskScale C n)^2 ≤ ctr*eta^4/(1+Bl^2+(k : ℝ)^d*E)-
          (effectiveVarianceUpper C-C.varianceLower)^2*highCompleteSourceSaddleTail C Cω cm n := by
    have hshift : 1+Real.log (rawCostConstant CB C5 C6 C7 cf ch)+
      ((d : ℝ)^2-16*C.smoothness)/((d : ℝ)*((d : ℝ)+4))*highCompleteSourceSaddleTheta C+ 2*d*densityIntervalExponent
      C.densityLower C.densityUpper/((d : ℝ)+4) < Cω := by linarith
    have hab := C.densityLower_lt_one.trans C.one_lt_densityUpper
    let CG := rawCostConstant CB C5 C6 C7 cf ch
    have hCG : 0 < CG := lt_of_lt_of_le zero_lt_one (rawCostConstant_ge_one _ _ _ _ _ _)
    obtain ⟨c,hc,hpen⟩ := eventually_actual_lowerSaddle_penalized_rate_square
      hs hd C.densityLower_pos hab hcf hCG hctr hcm
        (highHistoryMassMomentConstant_pos d C.densityLower C.densityUpper hab) Cω
    refine ⟨c,hc,?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hpen,
      tendsto_natCast_atTop_atTop.eventually
        (eventually_actual_lowerSaddle_raw_cost hs hd C.densityLower_pos hab
          hcf.le hCB hC5 hC6 hC7 hch hshift),eventually_ge_atTop (2 : ℕ)] with n hn hcst hn2
    dsimp only at hn hcst ⊢
    intro Bl E hB hBl hE hBlcap hEcap
    have hcost' : 1+Bl^2+
        (lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
          (highCompleteSourceSaddleTheta C) Cω n : ℝ)^d*E ≤
        3*CG*(lowerSaddleActivity C.smoothness d (highCompleteSourceSaddleCoefficient C)
          (highCompleteSourceSaddleTheta C) Cω
          (shrunkDensityExponent C.densityLower C.densityUpper) n)^2 := by
      rw [completeSourceSaddle_inverse_volume C Cω (n : ℝ)]
      exact hcst Bl E hB hBl hBlcap hEcap
    have hmain := lowerSaddle_cost_risk_reduction (cf := cf) (by positivity) hCG hctr.le hcost'
    rw [← completeSourceSaddle_eta_eq C Cω cf (n : ℝ)] at hmain
    rw [paperRiskScale_eq_rateScale C hn2]
    apply hn.trans
    exact sub_le_sub_right hmain _
  have hall : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ ∀ U : ExtensionDomain d,
        ENNReal.ofReal (c*paperRiskScale C n) ≤ minimaxRMS (C.withDomain U) n := by
    filter_upwards [hcost Cω,hrate,eventually_ge_atTop (2 : ℕ)] with n hcostn hraten hn
    rcases hcostn with ⟨Bl,E,hB,hBl,hE,hBlcap,hEcap,hrisk⟩
    refine ⟨hn,fun U => ?_⟩
    have minimaxRMS_lower_of_squared_lower
        (h : ENNReal.ofReal ((c * (paperRiskScale C n))^2) ≤ minimaxRisk (C.withDomain U) n) :
        ENNReal.ofReal (c * (paperRiskScale C n)) ≤ minimaxRMS (C.withDomain U) n := by
      rw [ENNReal.ofReal_pow (mul_pos hc (paperRiskScale_pos C hn)).le] at h
      have hh := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1/2)
      rw [← ENNReal.rpow_natCast_mul] at hh
      norm_num only [Nat.cast_ofNat, mul_one_div_cancel, ENNReal.rpow_one] at hh
      exact hh
    apply minimaxRMS_lower_of_squared_lower
    exact (ENNReal.ofReal_le_ofReal (hraten Bl E hB hBl hE hBlcap hEcap)).trans (hrisk U)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 hall
  exact ⟨c,hc,n₀,(hn₀ n₀ le_rfl).1,fun U n hn => (hn₀ n hn).2 U⟩
end

section
/-! The original sharp lower bound. The actual complete singleton, pair,
and higher-band source supplies the raw spatial energy, legal normalized
model path and exceptional mass estimate. Every constant precedes the
extension domain and sample size. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable
attribute [local irreducible] sourceRowData highRowTotalMass
  highUnionSourceDensity highUnionSourceState historyMarkedAppend

theorem paper_lower_sharp {d : ℕ} {C : ModelConstants d} : LowerSharpClaim C := by
  classical
  intro hreg
  obtain ⟨hs,hd⟩ := hreg
  letI : NeZero d := NeZero.of_pos C.dimension_pos
  obtain ⟨Q⟩ := lowSmoothnessTernaryConstants_exists C
  obtain ⟨Cfr0,etaG,hCfr0,hetaG,hgeometry⟩ := completeSaddleGeometry_witness Q hs hd
  obtain ⟨Cfr,eta0,ctr,hCfr,hmin,heta0,hctr,hcost⟩ :=
    highCompleteSource_cost_risk_uniform_above Q Cfr0
  obtain ⟨cf,cm,hcf,hHolder,hcm,hcmU⟩ :
      ∃ cf cm : ℝ, 0 < cf ∧ highWindowHolderConstant C*cf ≤ C.holderBound ∧
        0 < cm ∧ cm ≤ 1/C.densityUpper := by
    let cf := C.holderBound/highWindowHolderConstant C
    refine ⟨cf,1/C.densityUpper,div_pos C.holderBound_pos (highWindowHolderConstant_pos C),?_,
      one_div_pos.mpr (lt_trans zero_lt_one C.one_lt_densityUpper),le_rfl⟩
    dsimp only [cf]
    rw [mul_div_cancel₀ _ (highWindowHolderConstant_pos C).ne']
  let q := lowerSaddleResponseOrder C.smoothness d
  let lam := spatialInterpolationLambda d
  let ch := completeSaddleExteriorConstant Q
  apply completeSaddle_lower_rate_of_actual_cost_budget hs hd hcf
    (show 0 < completeSourceSaddleActivityConstant C q Cfr lam from div_pos
      (sourceSaddleActivityConstant_positive d
    q _ _ _ _ C.densityLower_pos
          (C.densityLower_lt_one.trans C.one_lt_densityUpper)) (highCenterMix_mem C).1).le
    (completeSaddleDefectConstant_pos Q Cfr).le
    (completeSaddleAliasConstant_pos Q Cfr).le
    (completeSaddleFieldConstant_pos Q Cfr).le
    (completeSaddleExteriorConstant_pos Q).le hctr hcm
  intro Cω
  have completeSourceSaddleActivity_eventually_bound :
      ∀ᶠ x : ℝ in atTop,
        completeSourceSaddleActivity C q Cfr lam Cω x ≤
          completeSourceSaddleActivityConstant C q Cfr lam *
            lowerSaddleActivity C.smoothness d (highCompleteSourceSaddleCoefficient C)
              (highCompleteSourceSaddleTheta C) Cω
                (shrunkDensityExponent C.densityLower C.densityUpper) x := by
    filter_upwards [sourceSaddleTotalMass_eventually_bound d q C.smoothness
      C.densityLower C.densityUpper Cfr lam Cω hs hd C.densityLower_pos
      (C.densityLower_lt_one.trans C.one_lt_densityUpper)] with x hx
    let m := highCompleteSourceSaddleCoefficient C
    let theta := highCompleteSourceSaddleTheta C
    let M := lowerSaddleM m x
    let D := lowerSaddleD d m x
    let k := lowerSaddleGrid d m theta Cω x
    let N := lowerSaddleN C.smoothness d m theta Cω
      (shrunkDensityExponent C.densityLower C.densityUpper) x
    let ell := lowerAliasCutoff C.smoothness d m theta Cω
      (densityIntervalExponent C.densityLower C.densityUpper+1)
      (shrunkDensityExponent C.densityLower C.densityUpper) x
    let mu := lowerSaddleMu d m theta Cω x
    have hmass : highRowTotalMass (completeSourceSaddleRows C q Cfr lam Cω x).rowMass =
        sourceSaddleTotalMass d k q C.smoothness C.densityLower C.densityUpper Cfr lam Cω x := by
      dsimp only [completeSourceSaddleRows,completeSourceRows,sourceSaddleTotalMass,
        m,theta,M,D,k,N,ell,mu,highCompleteSourceSaddleCoefficient,highCompleteSourceSaddleTheta]
      let z1 := (C.densityLower+1/(M:ℝ),C.densityUpper-1/(M:ℝ))
      let z2 := (C.densityLower+(M:ℝ)⁻¹,C.densityUpper-(M:ℝ)⁻¹)
      have h := @congrArg (ℝ×ℝ) ℝ z1 z2
        (fun z =>
          highRowTotalMass (sourceRowData d k D M q z.1 z.2 Cfr lam ell N mu).rowMass) (by grind)
      exact h
    have h := div_le_div_of_nonneg_right (hmass.trans_le (hx k)) (highCenterMix_mem C).1.le
    change completeSourceSaddleActivity C q Cfr lam Cω x ≤ _ at h
    apply h.trans_eq
    dsimp only [completeSourceSaddleActivityConstant,lowerSaddleActivity,
      highCompleteSourceSaddleCoefficient,highCompleteSourceSaddleTheta]
    ring
  filter_upwards [hgeometry Cfr cf hmin hcf Cω,
    tendsto_natCast_atTop_atTop.eventually
      (eventually_completeSourceSaddle_parameters hs hd hcf heta0 hcm Cω),
    tendsto_natCast_atTop_atTop.eventually
      completeSourceSaddleActivity_eventually_bound] with n hgeo hp hactivity
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  let k := lowerSaddleGrid d m theta Cω n
  let M := completeSaddleM C n
  let D := completeSaddleD C n
  let N := completeSaddleN C Cω n
  let ell := completeSaddleEll C Cω n
  let mu := completeSaddleMu C Cω n
  let eta := cf*(k : ℝ)^(-C.smoothness)
  dsimp only at hp hgeo
  obtain ⟨hk,hD,hM,hell,hellN,heta,heps,hB⟩ := hp
  have hk' : 4 ≤ k := hk
  have hD' : 3 ≤ D := hD
  have hM' := hM
  letI : NeZero k := ⟨by omega⟩
  letI : LinearOrder (HighWindowLabels d k) :=
    LinearOrder.lift' (Fintype.equivFin (HighWindowLabels d k))
      (Fintype.equivFin (HighWindowLabels d k)).injective
  obtain ⟨E,hE,hEcap,hHI,hH0,hdom,hseries⟩ := hgeo inferInstance inferInstance
  have hq : 1 ≤ q := by dsimp only [q,lowerSaddleResponseOrder]; omega
  let Bl := highRowTotalMass (completeSourceRows C k D M q Cfr lam ell N mu).rowMass/highCenterMix C
  have hBl : 0 ≤ Bl := div_nonneg
    (completeSourceRows_guards C k D M q hD' hq hM' Cfr lam ell N mu hCfr hell hellN).total_positive.le (highCenterMix_mem C).1.le
  change CompleteSaddleCostRiskBudget C cf (completeSourceSaddleActivityConstant C q Cfr lam) (completeSaddleDefectConstant Q Cfr) (completeSaddleAliasConstant Q Cfr) (completeSaddleFieldConstant Q Cfr) ch ctr cm Cω n
  dsimp only [CompleteSaddleCostRiskBudget]
  refine ⟨Bl,E,hB,hBl,hE,hactivity,hEcap,?_⟩
  intro U
  let delta := localScorePathLength (highPathConstant (3^d) Q.ρ eta0) Bl
    (Real.sqrt ((3^d : ℕ)*(k : ℝ)^d*E))
  have hvariance : eta^2*delta ≤ Q.ρ := highPath_variance_budget Q.ρ_pos heta0 hBl
    (Real.sqrt_nonneg _) (mul_nonneg hcf.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) heta
  have hout := hcost U k D M q inferInstance inferInstance hk' hD' hq hM' lam ell N mu hell hellN
    cf hcf.le hHolder heta cm hcm.le hcmU n E hE heps
    (fun _t _h _j r => completeSaddleGeometryEnvelope Q Cfr cf Cω n r)
    (fun _t _ht _h _j r => hHI r)
    (fun _t _ht _h _j r u => hH0 r u)
    (fun t ht h j r x hx => by
      simpa only [← completeSourceSaddle_eta_eq C Cω cf n] using hdom (Q.v-eta^2*t) (by
          simp only [sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg eta),abs_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg eta)).trans hvariance) h j r x hx)
    (fun _t _ht _h => hseries)
  have htail : 2*Real.exp (-(cm/(M : ℝ))^2/
      (8*highHistoryMassParameter d k C.densityLower C.densityUpper)) =
      highCompleteSourceSaddleTail C Cω cm n :=
    show 2 * Real.exp (-(cm / (lowerSaddleM m n : ℝ))^2 /
      (8 * highHistoryMassParameter d (lowerSaddleGrid d m theta Cω n) C.densityLower C.densityUpper)) =
      lowerSaddleExceptionalTail d m theta Cω (cm^2 / (8 * highHistoryMassMomentConstant d C.densityLower
        C.densityUpper)) n by
      rw [highHistoryMassParameter_lowerSaddle]
      unfold lowerSaddleExceptionalTail
      ring
  grind
end

end NearlyMinimax
