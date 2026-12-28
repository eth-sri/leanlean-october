module

public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Brownian.ReflectionJointInputLaw
import DOZZ.Brownian.Coupling.GridIdentification
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.ReflectionExponentBounds
import DOZZ.Brownian.Reflection.Entrance
import DOZZ.Brownian.Reflection.MassBlocks
import DOZZ.Brownian.Reflection.Moments
import DOZZ.Brownian.Reflection.PositiveFinite
import DOZZ.Brownian.ReflectionRLimit
import DOZZ.Brownian.ConditionedFDDUniqueness
import DOZZ.Statements.Correlations.ComplexifyNCharges
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Hom.ContinuousEval
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp

public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
  (B : ℝ → Ω → BrownianPath × BrownianPath) {Z : Ω → Measure ℝ} (hZ : IsLateralGMCOf P γ Z)

include hZ

/-- A lateral GMC is almost surely nonzero: its unit-block mass has finite inverse moments. -/
theorem lateralGMC_ne_zero_ae : ∀ᵐ ω ∂P, Z ω ≠ 0 := by
  filter_upwards [ae_pos_of_lintegral_rpow_neg_lt_top ((Measure.measurable_coe measurableSet_Icc).comp_aemeasurable hZ.2.2.2.1) one_pos
    (lateralGMC_unit_inverse_moment_lt_top hZ 1 one_pos)] with ω hω h0
  simp_all

include hγ hγ2

/-- The last-cut estimate for the two-sided reflection integral; it does not assume that the
discarded and retained masses are independent. -/
theorem reflectionMass_lastCut_bound {Kν Kp : Set ℝ} (hKν : IsCompact Kν) (hKp : IsCompact Kp) (hB : ∀ ν ∈ Kν,
      0 < ν ∧ IsTwoSidedConditionedBrownianProcess P (B ν) ν) (hInd : ∀ ν ∈ Kν, IndepFun (B ν) Z P) (hp : ∀ p ∈ Kp, 0 < p ∧ p < 4 / γ ^ 2) :
    ∃ C , 0 ≤ C ∧
      ∀ ν ∈ Kν, ∀ p ∈ Kp, ∀ c , 0 ≤ c →
        0 ≤
          (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) p ∂P).toReal -
          (∫⁻ ω, ENNReal.rpow (twoSidedReflectionCutMass γ c (B ν) Z ω) p ∂P).toReal ∧
        (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) p ∂P).toReal -
          (∫⁻ ω, ENNReal.rpow (twoSidedReflectionCutMass γ c (B ν) Z ω) p ∂P).toReal ≤
            C * Real.exp (-γ * c) := by
  have hinv := (lateralGMC_unit_inverse_moment_lt_top hZ)
  rcases Kν.eq_empty_or_nonempty with hKν0 | hKν0
  · exact ⟨0, le_rfl, fun ν hν => by grind⟩
  rcases Kp.eq_empty_or_nonempty with hKp0 | hKp0
  · exact ⟨0, le_rfl, fun _ _ p hpK => by grind⟩
  have hP  := hZ.2.2.1
  -- the compact parameter ranges
  set ν₁ := sInf Kν with hν₁def
  set ν₂ := sSup Kν with hν₂def
  set p₁ := sInf Kp with hp₁def
  set p₂ := sSup Kp with hp₂def
  have hν₁  := (hB ν₁ (hKν.sInf_mem hKν0)).1
  have hνb : ∀ ν ∈ Kν, ν₁ ≤ ν ∧ ν ≤ ν₂ := fun ν hν =>
    ⟨csInf_le hKν.bddBelow hν, le_csSup hKν.bddAbove hν⟩
  have hpb : ∀ p ∈ Kp, p₁ ≤ p ∧ p ≤ p₂ := fun p hpK =>
    ⟨csInf_le hKp.bddBelow hpK, le_csSup hKp.bddAbove hpK⟩
  have hp₁  := (hp p₁ (hKp.sInf_mem hKp0)).1
  set M : ℝ := 4 / γ ^ 2 with hMdef
  have hp₂M  := (hp p₂ (hKp.sSup_mem hKp0)).2
  have hγsq : γ ^ 2 < 4 := by
    nlinarith
  have hM1 : 1 < M := by
    bound
  have hp₁₂  := (hpb p₁ (hKp.sInf_mem hKp0)).2
  -- the Hölder exponent and its conjugate
  have hden : 0 < M - p₂ + 1 := by linarith
  have hfrac : M / (M - p₂ + 1) < M := by
    bound
  set r : ℝ := max ((1 + M) / 2) ((M / (M - p₂ + 1) + M) / 2) with hrdef
  have hr1 : 1 < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hrM : r < M := max_lt (by linarith) (by linarith)
  have hrfrac : M / (M - p₂ + 1) < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set r' : ℝ := r / (r - 1) with hr'def
  have hr'0 : 0 < r' := div_pos (by linarith) (by linarith)
  -- top order of the full mass, and top inverse order of the retained mass
  set sTop : ℝ := max p₂ ((p₂ - 1) * r') with hsTopdef
  have hsTop : sTop < M := by
    refine max_lt hp₂M ?_
    rcases le_or_gt p₂ 1 with h | h
    · nlinarith
    · rw [hr'def, mul_div_assoc', div_lt_iff₀ (by linarith)]
      rw [div_lt_iff₀ hden] at hrfrac
      linarith
  have hsTop0 : 0 < sTop := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set wTop : ℝ := max 1 ((1 - p₁) * r') with hwTopdef
  have hwTop0 : 0 < wTop := lt_of_lt_of_le one_pos (le_max_left _ _)
  -- uniform moment bounds
  obtain ⟨CJ, hCJ, hCJb⟩ := twoSidedReflectionMass_rpow_lintegral_le_compact ν₂ hγ hsTop0 hν₁ hZ hsTop
  have hZfinIoc : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤ := by
    filter_upwards [hZ.2.2.2.2.1] with ω hω a b
    exact lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) (hω a b)
  have hLr : (∫⁻ ω, (Z ω (Ioc 0 1)) ^ r ∂P) < ⊤ :=
    lateralGMC_interval_nonnegative_moment_finite 0 1 hZ (by linarith) hrM
  have hLrb : ∀ n : ℕ, (∫⁻ ω, (Z ω (Ioc n ((n : ℝ) + 1))) ^ r ∂P) ≤
      ∫⁻ ω, (Z ω (Ioc 0 1)) ^ r ∂P := by
    intro n
    have h := lateralGMC_interval_moment_translation_eq 0 1 r hZ (n : ℝ)
    grind
  obtain ⟨CD, hCD, hCDb⟩ := positiveLateralMass_rpow_lintegral_le_compact_drift ν₂ hγ (by linarith) hν₁ hZ.2.2.2.1 hLr hZfinIoc hLrb
  obtain ⟨C0, hC0, hC0b⟩ := initialUnitBlockMass_inverse_moment_le ν₂ hγ hZ.2.2.2.1 hZ.2.2.2.2.1 hwTop0
  set CI : ℝ≥0∞ := 1 + C0 * ∫⁻ ω, (Z ω (Icc 0 1)) ^ (-wTop) ∂P with hCIdef
  have hCI : CI < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    ENNReal.mul_lt_top hC0 (hinv wTop hwTop0)⟩
  set A : ℝ≥0∞ := ENNReal.ofReal p₂ * (CD ^ (1 / r) * (max CI CJ) ^ (1 / r')) with hAdef
  have hA : A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCD.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (max_lt hCI hCJ).ne))
  refine ⟨max CJ.toReal A.toReal, le_max_of_le_left ENNReal.toReal_nonneg, ?_⟩
  intro ν hν p hpK c hc
  obtain ⟨hν0, hBν⟩ := hB ν hν
  have hνr := hνb ν hν
  have hpr := hpb p hpK
  have hp0 : 0 < p := (hp p hpK).1
  set J : Ω → ℝ≥0∞ := (twoSidedReflectionMass γ (B ν) Z) with hJdef
  set Jc : Ω → ℝ≥0∞ := (twoSidedReflectionCutMass γ c (B ν) Z) with hJcdef
  have hJm  := twoSidedReflectionMass_aemeasurable_of_lateral γ (aemeasurable_of_twoSidedConditioned hBν) hZ
  have hJcm  := twoSidedReflectionCutMass_aemeasurable (B ν) Z γ c (aemeasurable_of_twoSidedConditioned hBν) hZ.2.2.2.1 hZ.2.2.2.2.1
  have hJpCJ  :=
    hCJb ν hνr.1 hνr.2 p hp0.le (hpr.2.trans (le_max_left _ _)) (B ν) hBν (hInd ν hν)
  have hJp : (∫⁻ ω, J ω ^ p ∂P) < ⊤ := lt_of_le_of_lt hJpCJ hCJ
  have hJcle : (∫⁻ ω, Jc ω ^ p ∂P) ≤ ∫⁻ ω, J ω ^ p ∂P :=
    lintegral_mono fun ω => ENNReal.rpow_le_rpow
      (twoSidedReflectionCutMass_le_mass (B ν) Z ω γ c) hp0.le
  have hJcp  := lt_of_le_of_lt hJcle hJp
  refine ⟨sub_nonneg.mpr (ENNReal.toReal_mono hJp.ne hJcle), ?_⟩
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · -- no cut: the difference is at most the full moment
    have hexp : Real.exp (-γ * c) = 1 := by simp [← hc0]
    rw [hexp, mul_one]
    exact ((sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hCJ.ne hJpCJ)).trans (by simp)
  · -- a genuine cut
    set k : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-γ * c)) with hkdef
    set D : Ω → ℝ≥0∞ := (lastCutDiscardMass γ c (B ν) Z) with hDdef
    have hIndDZ  := (hInd ν hν).comp measurable_snd measurable_id
    have hDm : AEMeasurable D P :=
      positiveLateralMass_aemeasurable_of_finite γ (lastExitReflectedMeasure_law_independent c hBν.2.1.1 hZ hIndDZ).1 ((measurable_negativeConditionedPostLastExitPath c).comp_aemeasurable hBν.2.1.1) (by
    filter_upwards [hZ.2.2.2.2.1] with ω hω a b
    unfold lastExitReflectedMeasure
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioc]
    refine lt_of_le_of_lt (measure_mono ?_) (hω (-b -  negativeLastExitTime ((B ν) ω).2 c )
      (-a -  negativeLastExitTime ((B ν) ω).2 c ))
    grind)
    have hDr : (∫⁻ ω, D ω ^ r ∂P) ≤ CD := by
      have he := postLastExit_entranceMass_rpow_lintegral_eq (q := r) (B ν) Z hBν.2.1 hν0 hcpos hZ (hInd ν hν)
      change (∫⁻ ω, (positiveLateralMass γ (negativeConditionedPostLastExitPath c (B ν ω).2)
        (lastExitReflectedMeasure c (B ν) Z ω)) ^ r ∂P) ≤ CD
      rw [he]
      exact hCDb ν hνr.1 hνr.2 _ hBν.2.1 hIndDZ
    -- inverse moments of the retained mass through the initial block
    have hblock := hC0b ν hνr.2 (fun ω => (B ν ω).1) hBν.1
      ((hInd ν hν).comp measurable_fst measurable_id)
    have hblockm : AEMeasurable (fun ω => initialUnitBlockMass γ (B ν ω).1 (Z ω)) P :=
      initialUnitBlockMass_aemeasurable  hBν.1.1 hZ.2.2.2.1 hZ.2.2.2.2.1
    have hblockfin : (∫⁻ ω, (initialUnitBlockMass γ (B ν ω).1 (Z ω)) ^ (-wTop) ∂P) < ⊤ :=
      lt_of_le_of_lt hblock (ENNReal.mul_lt_top hC0 (hinv wTop hwTop0))
    have hJcpos : ∀ᵐ ω ∂P, 0 < Jc ω := by
      filter_upwards [ae_pos_of_lintegral_rpow_neg_lt_top hblockm hwTop0 hblockfin] with ω hω
      grind [initialUnitBlockMass_le_cutMass]
    have hJcinv : ∀ w : ℝ, 0 ≤ w → w ≤ wTop → (∫⁻ ω, Jc ω ^ (-w) ∂P) ≤ CI := fun w hw hwle => (lintegral_mono fun ω => ennreal_rpow_antitone_nonpos _ (initialUnitBlockMass_le_cutMass (B ν) Z ω γ c) (by linarith)).trans (((lintegral_mono fun ω => ennreal_rpow_neg_le_one_add hw hwle).trans_eq (by
                                                                                  rw [lintegral_add_left measurable_const]
                                                                                  simp)).trans (add_le_add le_rfl hblock))
    have hsplit : ∀ᵐ ω ∂P, J ω = Jc ω + k * D ω := ae_of_all _ fun ω =>
      twoSidedReflectionMass_eq_cut_add_discard (B ν) Z ω γ c
    have hJfin := ae_lt_top_of_lintegral_rpow_lt_top hJm hp0 hJp
    have hDfin := ae_lt_top_of_lintegral_rpow_lt_top hDm (by linarith) (lt_of_le_of_lt hDr hCD)
    have hstep := lastCut_moment_le_add hp0 ENNReal.ofReal_lt_top hJm hJcm hDm hsplit hJcpos hJfin hDfin hr1
    -- the Hölder bracket is at most `A`
    have hG : (∫⁻ ω, (if p ≤ 1 then Jc ω else J ω) ^ ((p - 1) * (r / (r - 1))) ∂P) ≤
        max CI CJ := by
      by_cases hp1 : p ≤ 1
      · simp only [hp1, ite_true]
        have hw : (p - 1) * (r / (r - 1)) = -((1 - p) * r') := by rw [hr'def]; ring
        rw [hw]
        refine (hJcinv _ (by positivity) ?_).trans (by simp)
        exact (mul_le_mul_of_nonneg_right (by linarith [hpr.1]) hr'0.le).trans (le_max_right _ _)
      · simp only [hp1, ite_false]
        refine le_trans ?_ (le_max_right _ _)
        exact hCJb ν hνr.1 hνr.2 _ (mul_nonneg (by linarith [not_le.mp hp1]) hr'0.le)
          ((mul_le_mul_of_nonneg_right (by linarith [hpr.2]) hr'0.le).trans (le_max_right _ _))
          (B ν) hBν (hInd ν hν)
    have hbracket : ENNReal.ofReal p * k * ((∫⁻ ω, D ω ^ r ∂P) ^ (1 / r) *
        (∫⁻ ω, (if p ≤ 1 then Jc ω else J ω) ^ ((p - 1) * (r / (r - 1))) ∂P) ^
          (1 / (r / (r - 1)))) ≤ k * A := by
      rw [hAdef, mul_comm (ENNReal.ofReal p) k, mul_assoc]
      refine mul_le_mul_right ?_ k
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal hpr.2) (mul_le_mul'
        (ENNReal.rpow_le_rpow hDr (by positivity)) (ENNReal.rpow_le_rpow hG (by positivity)))
    have hfinal  :=
      hstep.trans (add_le_add le_rfl hbracket)
    have hkA : k * A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA
    have hreal := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hJcp, hkA⟩).ne hfinal
    rw [ENNReal.toReal_add hJcp.ne hkA.ne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at hreal
    calc (∫⁻ ω, J ω ^ p ∂P).toReal - (∫⁻ ω, Jc ω ^ p ∂P).toReal
        ≤ Real.exp (-γ * c) * A.toReal := by linarith
      _ ≤ max CJ.toReal A.toReal * Real.exp (-γ * c) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by simp) (by positivity)

/-- The law-level Brownian/GMC input to [KRV, Lemma 10.6], with small power `ν/γ`. The local
epsilon domain and zero-mode evaluation are handled in `structureConstant_lastone_limit`;
this declaration states only the conditioned integral limit. -/
theorem lastone_brownian_smallPower_limit (hB : ∀ ν , 0 < ν → IsTwoSidedConditionedBrownianProcess P (B ν) ν) (hInd : ∀ ν , 0 < ν → IndepFun (B ν) Z P) :
    Tendsto (fun ν  =>
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) (ν / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 1) := twoSidedReflectionMass_rpow_tendsto_one_of_ne_zero hγ one_pos hZ B (fun ν hν _ => hB ν hν) (fun ν hν _ => hInd ν hν) (lateralGMC_ne_zero_ae hZ) (by
                      simpa using ((show Continuous (fun ν  => ν / γ) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds )) fun ν hν => (div_pos hν hγ).le

end DOZZ.Proofs
