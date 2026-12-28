module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Hypergeom.Planar.RadialCriteria
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.Moments.GaussianFDD
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.Construction.RootedContinuousCutoff
public import DOZZ.GMC.Moments.InversionKernelLaw
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Construction.GMCGeneralTiltBasisProxy
import Mathlib.MeasureTheory.Measure.Prod
public import DOZZ.GMC.Construction.RootedPairLawBridge

@[expose] public noncomputable section

open MeasureTheory Filter Topology ProbabilityTheory Metric
open scoped NNReal ENNReal Distributions BoundedContinuousFunction

namespace DOZZ.Proofs

variable {Ω : Type*} {N : ℕ} {Ω' : Type*} (μ : Measure ℂ) [MeasurableSpace Ω] {ι : Type*}
  [MeasurableSpace Ω'] {P : Measure Ω} (α : Fin N → ℝ) (γ : ℝ) {X : Ω → Distr} [Fintype ι]
  (z : Fin N → ℂ) {P' : Measure Ω'} (αinf : ℝ) (hX : IsEquatorGFF P X) {δ p Rr : ℝ}
  (hRr1 : 1 ≤ Rr) (hzRr : ∀ j, 2 * ‖z j‖ ≤ Rr)

/-- Equality in law of finite-cutoff approximants passes to limits in measure. Separate
subsequences on the two probability spaces are synchronized by taking a further subsequence of the
first one; bounded continuous tests then pass by dominated convergence. -/
theorem map_eq_of_seq_map_eq_of_tendstoInMeasure {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E] [BorelSpace E] [SecondCountableTopology E] [HasOuterApproxClosed E] [IsFiniteMeasure P] [IsFiniteMeasure P'] {f : ℕ → Ω → E} {g : ℕ → Ω' → E} {fLimit : Ω → E} {gLimit : Ω' → E} (hf : ∀ n, AEMeasurable (f n) P) (hg : ∀ n, AEMeasurable (g n) P') (hflimit : AEMeasurable fLimit P) (hglimit : AEMeasurable gLimit P') (hmap : ∀ n, Measure.map (f n) P = Measure.map (g n) P') (hfconv : TendstoInMeasure P f atTop fLimit) (hgconv : TendstoInMeasure P' g atTop gLimit) :
    Measure.map fLimit P = Measure.map gLimit P' := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  exact (integral_map hflimit φ.continuous.measurable.aestronglyMeasurable).trans (((show ∀ φ : BoundedContinuousFunction E ℝ,
      (∫ ω, φ _ ∂P) = ∫ ω, φ _ ∂P' by
      intro φ
      obtain ⟨ns, hns, hfae⟩ := hfconv.exists_seq_tendsto_ae
      obtain ⟨ms, hms, hgae⟩ := (hgconv.comp hns.tendsto_atTop).exists_seq_tendsto_ae
      exact integral_bcf_eq_of_map_eq_of_ae_tendsto (fun n => f (ns (ms n))) (fun n => g (ns (ms n))) (fun n => hf _) (fun n => hg _) (by grind) (by
          filter_upwards [hfae] with ω hω
          exact hω.comp hms.tendsto_atTop) (by assumption) φ) φ).trans (integral_map hglimit φ.continuous.measurable.aestronglyMeasurable).symm)

/-- Coordinatewise convergence in measure implies convergence in measure for a finite real vector.
The sup norm event is contained in the finite union of its coordinate events. -/
theorem tendstoInMeasure_pi_finite {μ : Measure Ω} {f : ℕ → Ω → ι → ℝ} {g : Ω → ι → ℝ} (hcoord : ∀ i, TendstoInMeasure μ (fun n ω => f n ω i) atTop (fun ω => g ω i)) :
    TendstoInMeasure μ f atTop g := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hsubset n : {ω | ε ≤ ‖f n ω - g ω‖} ⊆
      ⋃ i, {ω | ε ≤ ‖f n ω i - g ω i‖} := by
    intro ω hω
    by_contra hnot
    have hcoord : ∀ i, ‖(f n ω - g ω) i‖ < ε := by
      simp_all
    have hnorm  :=
      (pi_norm_lt_iff hε).2 (by assumption)
    grind
  have hle n  := (measure_mono (hsubset n)).trans (measure_iUnion_fintype_le μ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa using  tendsto_finsetSum
                                        
                Finset.univ
               fun i hi => (tendstoInMeasure_iff_norm.mp (hcoord i)) ε hε )
    (fun _ => zero_le) hle

/-- Finite-cutoff equality of all test-vector laws passes to arbitrary chaos limits specified by
test-integral convergence in measure. This is the limit transfer needed for `IsGMCOf`; it does not
construct a preferred GMC version. -/
theorem gmc_limit_test_vector_law [IsFiniteMeasure P] [IsFiniteMeasure P'] {m : ℕ} (cutoffX : ℕ → Ω → Fin m → ℝ) (cutoffY : ℕ → Ω' → Fin m → ℝ) {limitX : Ω → Fin m → ℝ} {limitY : Ω' → Fin m → ℝ} (hcutoffX : ∀ n, AEMeasurable (cutoffX n) P) (hcutoffY : ∀ n, AEMeasurable (cutoffY n) P') (hlimitX : AEMeasurable limitX P) (hlimitY : AEMeasurable limitY P') (hcutoffLaw : ∀ n, Measure.map (cutoffX n) P = Measure.map (cutoffY n) P') (hconvX : ∀ j, TendstoInMeasure P (fun n ω => cutoffX n ω j) atTop
      (fun ω => limitX ω j)) (hconvY : ∀ j, TendstoInMeasure P' (fun n ω => cutoffY n ω j) atTop
      (fun ω => limitY ω j)) :
    Measure.map limitX P = Measure.map limitY P' := map_eq_of_seq_map_eq_of_tendstoInMeasure hcutoffX hcutoffY hlimitX hlimitY hcutoffLaw (tendstoInMeasure_pi_finite hconvX) (tendstoInMeasure_pi_finite hconvY)

include hX

/-- The second-moment covariance `DOZZ.gaussianCovariance` of compact field tests is
`DOZZ.gffCov`. -/
theorem equatorGFF_test_gaussianCovariance (f g : TestFn) :
    gaussianCovariance P (fun ω => X ω f) (fun ω => X ω g) = gffCov f g := by
  unfold gaussianCovariance
  exact Eq.trans (by simp [ProbabilityTheory.covariance, equatorGFF_test_integral X hX f, equatorGFF_test_integral X hX g]) (equatorGFF_test_covariance X hX ..)

/-- Local compact test evaluations of the inverted field have the ordinary equator GFF law.
The two field models and their probability spaces may be different. -/
theorem equatorGFF_inversion_local_test_fdd_law {X' : Ω' → Distr} (hX' : IsEquatorGFF P' X') {f : ι → TestFn} (hf : ∀ i, tsupport (f i) ⊆ inversionChart) :
    P.map (fun ω i => X ω (inversionTest (f i) (hf i))) =
      P'.map  fun ω i => X' ω (f i)  := by
  classical
  apply map_eq_of_centeredJointlyGaussian_of_covariance_eq (equatorGFF_finite_evaluations_jointly_gaussian hX _) (equatorGFF_finite_evaluations_jointly_gaussian hX' f)
  simp [equatorGFF_test_gaussianCovariance hX, equatorGFF_test_gaussianCovariance hX', gffCov_inversionTest]

/-- Jacobian transport preserves the random L² distance of compact tests in the punctured chart.
-/
theorem equatorGFF_inversion_testL2_dist [IsProbabilityMeasure P] (f g : TestFn) (hf : tsupport f ⊆ inversionChart) (hg : tsupport g ⊆ inversionChart) :
    dist ((equatorGFF_test_memLp X hX (inversionTest f hf)).toLp
       fun ω => X ω (inversionTest f hf) )
      ((equatorGFF_test_memLp X hX (inversionTest g hg)).toLp
         fun ω => X ω (inversionTest g hg) ) =
      dist ((equatorGFF_test_memLp X hX f).toLp  fun ω => X ω f )
        ((equatorGFF_test_memLp X hX g).toLp  fun ω => X ω g ) := by
  rw [dist_eq_norm, dist_eq_norm]
  have hi := equatorGFF_testL2_sub_norm_sq _ hX (inversionTest f hf) (inversionTest g hg)
  have ho := equatorGFF_testL2_sub_norm_sq _ hX f g
  rw [gffCov_sub_self, gffCov_inversionTest, gffCov_inversionTest,
    gffCov_inversionTest] at hi
  rw [gffCov_sub_self] at ho
  nlinarith [norm_nonneg
    ((equatorGFF_test_memLp X hX ..).toLp
      (fun ω => X ω (inversionTest f hf)) -
      (equatorGFF_test_memLp X hX ..).toLp
        fun ω => X ω (inversionTest g hg)),
    norm_nonneg ((equatorGFF_test_memLp X hX f).toLp (fun ω => X ω f) -
      (equatorGFF_test_memLp X hX g).toLp fun ω => X ω g)]

omit hX in
/-- A uniform extended-power bound for a sequence of real random variables passes to a limit
in measure. The use of `max · 0` lets the lemma apply to test integrals whose nonnegativity is
known only almost everywhere. -/
theorem lintegral_ennreal_rpow_le_of_tendstoInMeasure {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (C : ℝ≥0∞) (hfg : TendstoInMeasure P f atTop g) (hfmeas : ∀ n, AEMeasurable
      (fun ω => ENNReal.rpow (ENNReal.ofReal (max (f n ω) 0)) p) P) (hgbound : ∀ᵐ ω ∂P, 0 ≤ g ω) (hbound : ∀ n, ∫⁻ ω,
      ENNReal.rpow (ENNReal.ofReal (max (f n ω) 0)) p ∂P ≤ C) :
    ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (g ω)) p ∂P ≤ C := by
  obtain ⟨ns, hns, hsub⟩ := hfg.exists_seq_tendsto_ae
  let ψ (x : ℝ) := ENNReal.rpow (ENNReal.ofReal (max x 0)) p
  have hψ : Continuous ψ := ENNReal.continuous_rpow_const.comp
                        (ENNReal.continuous_ofReal.comp
                          (by fun_prop))
  have hlim : ∀ᵐ ω ∂P,
      Filter.liminf (fun i => ψ (f (ns i) ω)) atTop = ψ (g ω) := by
    filter_upwards [hsub] with ω hω
    exact Filter.Tendsto.liminf_eq (hψ.continuousAt.tendsto.comp hω)
  have htarget : ∀ᵐ ω ∂P, ψ (g ω) = ENNReal.rpow (ENNReal.ofReal (g ω)) p := by
    filter_upwards [hgbound] with ω hω
    grind
  calc
    _ ≤ Filter.limsup (fun i => ∫⁻ ω, ψ (f (ns i) ω) ∂P) atTop := ((lintegral_congr_ae (by
      filter_upwards [hlim, htarget] with ω hlimω htargetω
      grind)).trans_le (lintegral_liminf_le' fun i => hfmeas (ns i))).trans Filter.liminf_le_limsup
    _ ≤ C := Filter.limsup_le_of_le (by isBoundedDefault)
      (Filter.Eventually.of_forall fun i => hbound (ns i))

/-- Every measurable or nonmeasurable set mass is bounded in subunit moment by the total mass;
the measure-mono argument is pointwise and does not require measurability of the set evaluation. -/
theorem gmc_mass_subunit_moment_bound {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (O : Set ℂ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gmcMassMoment P M O p ≤ 1 + gmcReferenceMeasure Set.univ := by
  calc
    _ ≤
        ∫⁻ ω, ENNReal.rpow (M ω Set.univ) p ∂P := by
          apply lintegral_mono
          intro ω
          exact ENNReal.rpow_le_rpow (measure_mono (Set.subset_univ O)) hp0
    _ ≤ _ :=
      (by
      obtain ⟨Xc, hXc, hMlim⟩ := hM.2
      let one : BoundedContinuousFunction ℂ ℝ := 1
      let cutoff : ℕ → Ω → ℝ := (fun r ω => ∫ x, one x ∂regularizedGMC P Xc γ r ω) ∘ Nat.cast
      let limit (ω : Ω) := ∫ x, one x ∂M ω
      have hconvReal := (hMlim one).comp tendsto_natCast_atTop_atTop
      have href  := gmcReferenceMeasure_univ_ne_top
      have hmass n  :=
        regularizedGMC_mass_aemeasurable γ n hX hXc MeasurableSet.univ
      have hmean n  :=
        regularizedGMC_lintegral_eq_reference γ hX hXc n MeasurableSet.univ
      have hmassFinite n : ∀ᵐ ω ∂P,
          regularizedGMC P Xc γ n ω Set.univ < ∞ := by
        apply ae_lt_top' (hmass n)
        simp_all
      have hcutoffEq n : ∀ᵐ ω ∂P,
          ENNReal.ofReal (max (cutoff n ω) 0) = regularizedGMC P Xc γ n ω Set.univ := by
        filter_upwards [hmassFinite n] with ω hω
        rw [show cutoff .. = (regularizedGMC P Xc γ n ω Set.univ).toReal by simp [cutoff, one, measureReal_def], max_eq_left (ENNReal.toReal_nonneg), ENNReal.ofReal_toReal hω.ne]
      have hcutoffMeas n : AEMeasurable (cutoff n) P := by
        apply AEMeasurable.congr ((hmass n).ennreal_toReal)
        simp [cutoff, one, measureReal_def]
      have hpowerMeas n : AEMeasurable
          (fun ω => ENNReal.rpow (ENNReal.ofReal (max (cutoff n ω) 0)) p) P := by
        measurability
      have hbound n : ∫⁻ ω,
          ENNReal.rpow (ENNReal.ofReal (max (cutoff n ω) 0)) p ∂P ≤
            _ := Eq.trans_le (by
                                                  apply lintegral_congr_ae
                                                  filter_upwards [hcutoffEq n] with ω hω
                                                  grind) (regularizedGMC_subunit_moment_le γ n hX hXc hp0 MeasurableSet.univ hp1)
      have hfatou := lintegral_ennreal_rpow_le_of_tendstoInMeasure (g := limit) _ (by assumption) hpowerMeas (by
          filter_upwards with ω
          rw [show limit ω = (M ω Set.univ).toReal by simp [limit, one, measureReal_def]]
          positivity) hbound
      have htarget ω : ENNReal.ofReal (limit ω) = M ω Set.univ := by
        have hmassTop  := ne_of_lt (hM.1 ω).measure_univ_lt_top
        simp_all [limit, one]
      grind)

omit hX

theorem measurableSet_coulombBulk :
    MeasurableSet {y  | ‖y‖ ≤ Rr ∧ ∀ k, δ ≤ ‖y - z k‖} := by
  measurability

/-- The exterior radius used in the decomposition. -/
theorem coulomb_exterior_radius_bounds :
    1 ≤ 1 + 2 * ∑ j, ‖z j‖ ∧ ∀ j, 2 * ‖z j‖ ≤ 1 + 2 * ∑ j, ‖z j‖ := by
  have hsum : 0 ≤ ∑ j, ‖z j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ⟨by linarith, fun j => ?_⟩
  have := Finset.single_le_sum (f := fun j => ‖z j‖) (fun j _ => norm_nonneg _)
    (Finset.mem_univ j)
  linarith

include hRr1 hzRr

/-- For a measure without atoms at the roots, the Coulomb mass is bounded by its root, bulk and
exterior pieces. -/
theorem coulombMass_le_pieces (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsep : ∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖) (hatom : ∀ k, μ {z k} = 0) :
    coulombMass γ μ α z αinf ≤
      ∑ k, ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) *
          weightedGmcBallMass γ μ (α k) (z k) δ +
        ENNReal.ofReal (((1 + Rr + ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) *
          μ (Metric.closedBall 0 Rr) +
        ENNReal.ofReal (2 ^  ∑ j, |γ * α j| ) *
          ∫⁻ x in {x  | Rr < ‖x‖}, ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ∂μ := by
  set F : ℂ → ℝ≥0∞ := coulombWeight γ α z αinf with hF
  have hFm  := measurable_coulombWeight α γ z αinf
  set K : Set ℂ := {y  | ‖y‖ ≤ Rr ∧ ∀ k, δ ≤ ‖y - z k‖} with hK
  set E : Set ℂ := {y  | Rr < ‖y‖} with hE
  have hKm  := measurableSet_coulombBulk (δ := δ) (Rr := Rr) z
  have hBm k : MeasurableSet (Metric.ball (z k) δ) := Metric.isOpen_ball.measurableSet
  have hg : Measurable fun x : ℂ => ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) :=
    (ENNReal.continuous_rpow_const ).measurable.comp
      (ENNReal.measurable_ofReal.comp measurable_norm)
  rw [coulombMass_eq_lintegral_coulombWeight]
  calc ∫⁻ x, F x ∂μ ≤ ∑ k, ∫⁻ x in Metric.ball (z k) δ, F x ∂μ + ∫⁻ x, K.indicator F x ∂μ +
          ∫⁻ x, E.indicator F x ∂μ := (lintegral_mono (show ∀ (x : ℂ), coulombWeight γ α z αinf x ≤ ∑ k, (Metric.ball (z k) δ).indicator (coulombWeight γ α z αinf) x + {y  | ‖y‖ ≤ Rr ∧ ∀ k, δ ≤ ‖y - z k‖}.indicator (coulombWeight γ α z αinf) x + {y  | Rr < ‖y‖}.indicator (coulombWeight γ α z αinf) x by
      intro x
      by_cases hext : Rr < ‖x‖
      · simp_all
      · by_cases hroot : ∃ k, ‖x - z k‖ < δ
        · obtain ⟨k, hk⟩ := hroot
          exact ((Set.indicator_of_mem (by rwa [Metric.mem_ball, dist_eq_norm]) _).symm.trans_le (Finset.single_le_sum
                         (f := fun k => (Metric.ball _ δ).indicator _ x)
                         (fun _ _ => zero_le) (Finset.mem_univ k))).trans (le_self_add.trans le_self_add)
        simp_all)).trans_eq (by
          have hS : Measurable fun x => ∑ k, (Metric.ball (z k) δ).indicator F x :=
            Finset.measurable_fun_sum _ fun k _ => hFm.indicator (hBm k)
          have hSK : Measurable fun x => _ +
              K.indicator F x := hS.add (hFm.indicator hKm)
          rw [lintegral_add_left hSK, lintegral_add_left hS,
            lintegral_finsetSum _ fun k _ => hFm.indicator (hBm k)]
          simp_all)
    _ ≤ _ := by
        gcongr with k hk
        · have hw : Measurable fun x : ℂ => ENNReal.rpow (ENNReal.ofReal ‖x - z k‖) (-γ * α k) :=
            (ENNReal.continuous_rpow_const ).measurable.comp
              (ENNReal.measurable_ofReal.comp (measurable_id.sub_const _).norm)
          unfold weightedGmcBallMass
          rw [← lintegral_const_mul _ hw]
          apply lintegral_mono_ae
          filter_upwards [ ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hatom k)) , ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxk hx
          apply coulombWeight_le_root <;> grind
        · rw [← lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
          apply lintegral_mono
          intro x
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by simp_all)]
            apply coulombWeight_le_bulk <;> grind
          simp_all
        · rw [← lintegral_const_mul _ hg, ← lintegral_indicator (by measurability)]
          apply lintegral_mono
          intro x
          by_cases hx : x ∈ E
          · grind [Set.indicator_of_mem, coulombWeight_le_exterior]
          simp_all

/-- A fixed exterior disk bounds the Coulomb mass from below by a positive multiple of its
mass. -/
theorem coulombMass_ge_exterior_ball :
    ENNReal.ofReal (2 ^ (-∑ j, |γ * α j|)) * ENNReal.ofReal ((Rr + 2) ^ (-|γ * αinf|)) *
        μ (Metric.ball  (Rr + 1 : ℝ)  (1 / 8)) ≤
      coulombMass γ μ α z αinf := by
  set B : Set ℂ := Metric.ball _ _ with hB
  rw [coulombMass_eq_lintegral_coulombWeight]
  exact ((setLIntegral_const ..).symm.trans_le (by
apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
intro x hx
obtain ⟨h1, h2⟩ := (show ∀ x ∈ B, Rr + 7 / 8 < ‖x‖ ∧ ‖x‖ < Rr + 9 / 8 by
    grind [Metric.mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos, norm_sub_norm_le, norm_sub_rev]) x hx
refine le_trans ?_ (coulombWeight_ge_exterior α γ z αinf _ hRr1 hzRr (by linarith))
gcongr
grind [ennreal_ofReal_le_rpow_ofReal_of_mem_Icc, inv_le_one_of_one_le₀])).trans (setLIntegral_le_lintegral ..)

omit hRr1 hzRr

def gmcLowerBoxApproxGapIntegrand (i : ℚ × ℚ) (n : ℕ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal |(gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z - gmcLowerBoxApprox i n z|

include hX in
/-- At a fixed circle radius, a general Gaussian L² tilt transports the test field and the
regularized chaos cutoff jointly. -/
theorem equatorGFF_tilted_test_regularizedGMC_cutoff_lintegral {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (r : ℝ) {L : Ω → ℝ} (hL : IsGaussianL2Limit P X L) (H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞) (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) *
        H (fun f => X ω f) (regularizedGMC P Xc γ r ω) ∂P) =
      ∫⁻ ω, H (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
        ((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
          (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L)))) ∂P := by
  classical
  let V (x : ℂ) := ∫ ω', Xc ω' x r ^ 2 ∂P
  let field : Ω → TestFn → ℝ := fun ω => X ω
  let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (L ω - gaussianVariance P L / 2))
  let covCircle (x : ℂ) := gaussianCovariance P (fun ω' => Xc ω' x r) L
  have hcovCont : Continuous covCircle := continuous_gaussianCovariance_circle_of_IsGaussianL2Limit hX r hXc hL
  obtain ⟨Z, hZeach, hZae, hZmeas⟩ :=
    exists_measurable_continuousCircleProfile hX r hXc
  have hTransport := equatorGFF_tilted_test_continuousCircle_cutoff_lintegral hX hXc γ 1 hZmeas hZae hL hcovCont hH
  have hDensity : AEMeasurable density P := by
    have hlog : AEMeasurable (fun ω => _ - gaussianVariance P L / 2) P := hL.1.aemeasurable.sub measurable_const.aemeasurable
    fun_prop
  have hHrawMeas : Measurable (fun ω => H (field ω)
      (regularizedGMC P Xc γ r ω)) :=
    hH.comp (Measurable.prodMk (by
      rw [measurable_pi_iff]
      exact fun f => (hX.2 f).1) (regularizedGMC_measurable γ r hX hXc))
  have hTiltDensityEq : (fun ω => ENNReal.ofReal (Real.exp
      (1 * L ω - 1 ^ 2 / 2 * gaussianVariance P L))) =ᵐ[P] density := by
    filter_upwards [] with ω
    grind
  have hTiltMeasureEq  :=
    withDensity_congr_ae hTiltDensityEq
  exact (Eq.trans (by
symm
rw [lintegral_withDensity_eq_lintegral_mul₀ hDensity hHrawMeas.aemeasurable]
rfl) (show (∫⁻ ω, H (field ω) (continuousCircleCutoffMeasure V γ (Z ω))
        ∂P.withDensity density) =
      ∫⁻ ω, H .. ∂P.withDensity density by
      apply lintegral_congr_ae
      filter_upwards [((withDensity_absolutelyContinuous ..).ae_le (continuousCircleCutoffMeasure_ae_eq_regularizedGMC hX hXc γ hZmeas hZae))] with ω hω
      grind).symm).trans ((show (∫⁻ ω, H ..
        ∂P.withDensity density) =
      (∫⁻ ω, H (fun f => X ω f +
          gaussianCovariance P (fun ω' => X ω' f) L)
        (continuousCircleCutoffMeasure V γ
          (continuousCircleProfileShift Z covCircle hcovCont 1 ω)) ∂P) by grind).trans (by
      apply lintegral_congr_ae
      filter_upwards [(continuousCircleCutoffMeasure_shift_ae_eq_regularizedGMC_withDensity hX hXc γ 1 hZmeas hZae hcovCont)] with ω hω
      grind))

/-- Sets indexing the total mass and rational lower-box masses of a planar measure. -/
def gmcTiltCoordinateSet : Option (ℚ × ℚ) → Set ℂ
  | none => Set.univ
  | some i => gmcLowerBox i

def gmcTiltCoordinateIndex := TestFn ⊕ Option (ℚ × ℚ)

/-- The joint coordinates of a test field and planar measure, with measure values converted
into real coordinates for convergence-in-measure arguments. -/
def gmcTiltCoordinatePath (q : TestFn → ℝ) (μ : Measure ℂ) :
    gmcTiltCoordinateIndex → ℝ
  | .inl f => q f
  | .inr i => (μ (gmcTiltCoordinateSet i)).toReal

/-- Restriction of the joint field/measure path to a finite coordinate set. -/
def gmcTiltFiniteCoordinatePath (s : Finset gmcTiltCoordinateIndex)
    (q : TestFn → ℝ) (μ : Measure ℂ) : ∀ _i : {i // i ∈ s}, ℝ :=
  fun i => gmcTiltCoordinatePath q μ i.1

theorem measurable_gmcTiltCoordinatePath : Measurable
     fun p : (TestFn → ℝ) × Measure ℂ => gmcTiltCoordinatePath p.1 p.2  := by
  rw [measurable_pi_iff]
  intro i
  cases i with
  | inl f => exact (measurable_pi_apply f).comp measurable_fst
  | inr j =>
      exact (ENNReal.measurable_toReal.comp
        (Measure.measurable_coe (by
          cases j with
          | none => exact MeasurableSet.univ
          | some j => exact gmcLowerBox_measurableSet j))).comp measurable_snd

theorem measurable_gmcTiltFiniteCoordinatePath (s : Finset gmcTiltCoordinateIndex) :
    Measurable  fun p : (TestFn → ℝ) × Measure ℂ =>
      gmcTiltFiniteCoordinatePath s p.1 p.2  := by
  rw [measurable_pi_iff]
  intro i
  exact (measurable_pi_apply i.1).comp measurable_gmcTiltCoordinatePath

end DOZZ.Proofs
