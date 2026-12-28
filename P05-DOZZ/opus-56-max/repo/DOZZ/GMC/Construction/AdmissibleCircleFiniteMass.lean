module

public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.GMC.SharpMoments.PaleyZygmund
import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.SharpMoments.SeibergWeight
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.ContinuousMap.CompactlySupported

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal CompactlySupported

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] (R : ℕ) {P : Measure Ω} (n : ℕ) {X : Ω → Distr} (x : ℂ)
  (hX : IsEquatorGFF P X) (f : BoundedContinuousFunction ℂ ℝ) {Xc : Ω → ℂ → ℝ → ℝ}
  (hXc : IsCircleAverage P X Xc) {γ : ℝ} {M : Ω → Measure ℂ}

include hX hXc in
/-- A nonnegative compact circle test against any admissible limit has expected mass at most its
reference mass. The proof uses cutoff intensity and Fatou along convergence in measure. -/
theorem admissibleCircleVersion_expected_test_le (hM : IsAdmissibleGMCVersion P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ M) (hf : ∀ x, 0 ≤ f x) (hfc : HasCompactSupport f) :
    ∫⁻ ω, ENNReal.ofReal (∫ x, f x ∂M ω) ∂P ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂gmcReferenceMeasure := by
  classical
  rcases hM with ⟨_, _, _, hMlim⟩
  let φ (x : ℂ) := ENNReal.ofReal (f x)
  have hφ : Measurable φ := ENNReal.measurable_ofReal.comp f.continuous.measurable
  let F : ℝ → Ω → ℝ := fun r ω =>
    (∫⁻ x, φ x ∂regularizedGMC P Xc γ r ω).toReal
  let G (ω : Ω) := ∫ x, f x ∂M ω
  have hIntegral r : ∀ᵐ ω ∂P,
      F r ω = ∫ x, f x ∂regularizedGMC P Xc γ r ω := by
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hfinite
    let μ  := regularizedGMC P Xc γ r ω
    let _ := hfinite
    have hnonneg : 0 ≤ᵐ[μ] f := ae_of_all _ hf
    have hlin := ofReal_integral_eq_lintegral_ofReal ((MemLp.of_bound f.continuous.measurable.aestronglyMeasurable _ (ae_of_all _ f.norm_coe_le_norm)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1)) hnonneg
    grind [ENNReal.toReal_ofReal, integral_nonneg_of_ae]
  have hcut r : (fun ω => regularizedLogChaosTestMass P Set.univ
        (fun x => normPlus x ^ (-4 : ℝ))
        (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ r ω f) =ᵐ[P] F r := by
    filter_upwards [hIntegral r] with ω hω
    grind [circleCutoff_testMass_eq_regularizedGMC]
  have hbound r : ∫⁻ ω, ENNReal.ofReal (F r ω) ∂P ≤
      _ := Eq.trans_le (by
                                          apply lintegral_congr_ae
                                          filter_upwards [hIntegral r, (show ∀ r : ℝ, ∀ᵐ ω ∂P,
      ENNReal.ofReal (∫ x, f x ∂regularizedGMC P Xc γ r ω) =
        ∫⁻ x, φ x ∂regularizedGMC P Xc γ r ω by
                                              intro r
                                              filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hfinite
                                              let _ := hfinite
                                              exact ofReal_integral_eq_lintegral_ofReal ((MemLp.of_bound f.continuous.measurable.aestronglyMeasurable _ (ae_of_all _ f.norm_coe_le_norm)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1)) (ae_of_all _ hf)) r] with ω hω hlin
                                          grind) (le_of_eq
                                    (regularizedGMC_lintegral_test_eq_reference γ r hX hXc hφ))
  exact lintegral_ofReal_limit_le_of_tendstoInMeasure G (by
intro r
change Measurable fun ω =>
 _
exact ENNReal.measurable_toReal.comp
  ((Measure.measurable_lintegral hφ).comp
    (regularizedGMC_measurable γ r hX hXc))) (by apply TendstoInMeasure.congr hcut (Filter.Eventually.of_forall fun _ => rfl) (by grind)) hbound

def massCutoffFun (n : ℕ) : ℂ → ℝ :=
  fun x => max 0 (min 1 ((n : ℝ) + 1 - ‖x‖))

theorem massCutoffFun_continuous : Continuous (massCutoffFun n) := by
  change Continuous fun x : ℂ => max ..
  fun_prop

theorem massCutoffFun_support :
    Function.support (massCutoffFun n) ⊆ Metric.closedBall 0 (n + 1) := by
  intro x hx
  by_contra hout
  have hn : n + 1 - ‖x‖ ≤ 0 := by
    rw [Metric.mem_closedBall, show dist .. = ‖x‖ by simp] at hout
    linarith
  simp_all [massCutoffFun]

def massCutoffCc (n : ℕ) : C_c(ℂ, ℝ) := by
  let f : C(ℂ, ℝ) := ⟨massCutoffFun n, massCutoffFun_continuous n⟩
  have hcompact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)) (massCutoffFun_support n)
  exact ⟨f, hcompact⟩

def massCutoff (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  (massCutoffCc n).toBoundedContinuousFunction

theorem massCutoff_hasCompactSupport :
    HasCompactSupport (massCutoff n) := (massCutoffCc n).hasCompactSupport

theorem massCutoff_nonneg (n : ℕ) (x : ℂ) : 0 ≤ massCutoff n x := by
  simp [massCutoff, massCutoffCc, massCutoffFun]

theorem massCutoff_le_one : massCutoff n x ≤ 1 := by
  simp only [massCutoff, massCutoffCc,
    CompactlySupportedContinuousMap.toBoundedContinuousFunction]
  change max .. ≤ 1
  norm_num

def cutoffTest (f : BoundedContinuousFunction ℂ ℝ) (R : ℕ) :
    BoundedContinuousFunction ℂ ℝ := f * massCutoff R

theorem cutoffTest_hasCompactSupport :
    HasCompactSupport (cutoffTest f R) := by
  let g (x : ℂ) := f x * massCutoff R x
  have hgsupport : Function.support g ⊆ Metric.closedBall (0 : ℂ) (R + 1) := by
    intro x hx
    change _ ≠ 0 at hx
    by_contra hout
    have hzero : massCutoff R x = 0 := by
        have hnorm : R + 1 < ‖x‖ := by
          simp_all
        have harg : R + 1 - ‖x‖ ≤ 0 := by linarith
        simp_all [massCutoff, massCutoffCc, massCutoffFun]
    grind
  exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall ..) (by assumption)

/-- A bounded continuous test changes by at most its sup norm times the mass outside the radius-R
disk when cut off by the compact radial exhaustion. -/
theorem circleIntegral_cutoff_error_le
    (μ : Measure ℂ) [IsFiniteMeasure μ]
    (f : BoundedContinuousFunction ℂ ℝ) (R : ℕ) :
    ‖∫ x, f x ∂μ - ∫ x, cutoffTest f R x ∂μ‖ ≤
      ‖f‖ * (μ (Metric.closedBall 0 R)ᶜ).toReal := by
  classical
  let tail  := (Metric.closedBall (0 : ℂ) R)ᶜ
  have htail : MeasurableSet tail :=
    (Metric.isClosed_closedBall  ).measurableSet.compl
  have hfmem : MemLp  f  1 μ :=
    MemLp.of_bound f.continuous.aestronglyMeasurable _
      (ae_of_all _ f.norm_coe_le_norm)
  have hfint  := hfmem.integrable (by norm_num)
  have hgmem : MemLp (cutoffTest f R) 1 μ :=
    MemLp.of_bound (by fun_prop) _
      (ae_of_all _ (cutoffTest ..).norm_coe_le_norm)
  have hgint  := hgmem.integrable (by norm_num)
  let d (x : ℂ) := f x - cutoffTest f R x
  have hpoint x : ‖d x‖ ≤ tail.indicator (fun _ : ℂ => ‖f‖) x := by
    by_cases hx : x ∈ tail
    · have hχnonneg  := massCutoff_nonneg R x
      have hχle  := massCutoff_le_one R x
      have habs : |1 - massCutoff R x| ≤ 1 := by
        grind
      have hdeq : d x = f x * (1 - massCutoff R x) := by
        change _ - _ * _ = _ * (1 - massCutoff R x)
        ring
      rw [hdeq, Real.norm_eq_abs, abs_mul]
      simp [hx]
      calc
        _ ≤ |f x| := by
          bound
        _ ≤ _ := by exact f.norm_coe_le_norm x
    · have hxball : x ∈ Metric.closedBall (0 : ℂ) (R : ℝ) := by
        grind
      have hχ : massCutoff R x = 1 := by
          have hnorm : ‖x‖ ≤ R := by
            simp_all
          have harg : 1 ≤ R + 1 - ‖x‖ := by linarith
          simp [massCutoff, massCutoffCc, massCutoffFun, min_eq_left harg]
      simp_all [d, cutoffTest]
  exact (Eq.trans_le (by rw [integral_sub hfint hgint]) (norm_integral_le_integral_norm _)).trans ((integral_mono (by fun_prop) (by fun_prop) hpoint).trans_eq (by
rw [integral_indicator_const _ htail, Measure.real_def]
ring))

theorem massCutoff_mono (x : ℂ) : Monotone fun n => massCutoff n x := by
  intro n m hnm
  simp only [massCutoff, massCutoffCc,
    CompactlySupportedContinuousMap.toBoundedContinuousFunction]
  change max .. ≤
    max 0 (min 1 (_ - ‖x‖))
  gcongr

theorem massCutoff_tendsto_one :
    Tendsto (fun n  => massCutoff n x) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  have hEvent : ∀ᶠ n : ℕ in atTop, n + 1 - ‖x‖ ≥ 1 := Filter.eventually_atTop.2 ⟨N, fun n hn => by
                                                  have hnReal : N ≤ (n : ℝ) := by gcongr
                                                  linarith⟩
  have hEq : ∀ᶠ n : ℕ in atTop, massCutoff n x = 1 := by
    filter_upwards [hEvent] with n hn
    simp [massCutoff, massCutoffCc, massCutoffFun, hn]
  exact tendsto_const_nhds.congr' (hEq.mono fun _ hn => hn.symm)

def tailInnerFun (R : ℕ) (x : ℂ) : ℝ :=
  max 0 (min 1 (‖x‖ - (R : ℝ)))

theorem tailInnerFun_nonneg : 0 ≤ tailInnerFun R x :=
  le_max_left _ _

def tailTestFun (R n : ℕ) (x : ℂ) : ℝ :=
  tailInnerFun R x * massCutoffFun n x

theorem tailTestFun_continuous : Continuous (tailTestFun R n) := (show Continuous _ by
      change Continuous fun x : ℂ => max ..
      fun_prop).mul (massCutoffFun_continuous n)

theorem tailTestFun_support :
    Function.support (tailTestFun R n) ⊆ Metric.closedBall 0 (n + 1) := by
  intro x hx
  change _ ≠ 0 at hx
  by_contra hout
  have hzero : tailTestFun R n x = 0 := by simp [tailTestFun, show massCutoffFun .. = 0 by
                                               by_contra hne
                                               apply hout
                                               apply massCutoffFun_support <;> assumption]
  grind

def tailTestCc (R n : ℕ) : C_c(ℂ, ℝ) := by
  let f : C(ℂ, ℝ) := ⟨tailTestFun R n, tailTestFun_continuous R n⟩
  have hcompact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)) (tailTestFun_support R n)
  exact ⟨f, hcompact⟩

def tailTest (R n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  (tailTestCc R n).toBoundedContinuousFunction

theorem tailTest_hasCompactSupport :
    HasCompactSupport (tailTest R n) := (tailTestCc R n).hasCompactSupport

theorem tailTest_nonneg (R n : ℕ) (x : ℂ) : 0 ≤ tailTest R n x := mul_nonneg (tailInnerFun_nonneg R x) (massCutoff_nonneg n x)

theorem tailTest_le_inner :
    tailTest R n x ≤ tailInnerFun R x := by
  simp only [tailTest, tailTestCc, CompactlySupportedContinuousMap.toBoundedContinuousFunction]
  change _ * _ ≤ tailInnerFun ..
  have hleft := tailInnerFun_nonneg R x
  have hcut := massCutoff_le_one n x
  bound

theorem tailTest_mono (R : ℕ) (x : ℂ) :
    Monotone fun n => tailTest R n x := fun n m hnm => mul_le_mul_of_nonneg_left (massCutoff_mono x hnm) (tailInnerFun_nonneg R x)

theorem tailInner_one_of_mem_compl_closedBall (hx : x ∈ (Metric.closedBall 0 (R + 1))ᶜ) : tailInnerFun R x = 1 := by
  have hnorm : R + 1 < ‖x‖ := by
    simp_all
  dsimp [tailInnerFun]
  grind

include hX hXc

/-- An admissible whole-plane circle-chaos version is finite almost surely. -/
theorem admissibleCircleVersion_finite_ae (hM : IsAdmissibleGMCVersion P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ M) :
    ∀ᵐ ω ∂P, IsFiniteMeasure (M ω) := by
  filter_upwards [ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp hM.1) (ne_of_lt (lt_of_le_of_lt (by
      classical
      let A (n : ℕ) (ω : Ω) := ∫⁻ x, ENNReal.ofReal (massCutoff n x) ∂M ω
      have hAmeas n  := (Measure.measurable_lintegral
                                            ((ENNReal.measurable_ofReal.comp (massCutoff n).continuous.measurable)))
                                            |>.comp hM.1
      have hABound n : ∫⁻ ω, A n ω ∂P ≤ gmcReferenceMeasure Set.univ := by
        have hconv ω : ∫⁻ x, ENNReal.ofReal (massCutoff n x) ∂M ω =
              ENNReal.ofReal (∫ x, massCutoff n x ∂M ω) := by
          have hlin := ofReal_integral_eq_lintegral_ofReal (@Continuous.integrable_of_hasCompactSupport ℂ ℝ _ _ _ _ inferInstance
                                                              _ ⟨fun K hK =>
                                                    hM.2.2.1 ω K hK (Set.subset_univ K)⟩ (massCutoff n).continuous (massCutoff_hasCompactSupport n)) (ae_of_all _ (massCutoff_nonneg n))
          grind
        exact (Eq.trans_le (by grind) (admissibleCircleVersion_expected_test_le hX _ hXc hM (massCutoff_nonneg n) (massCutoff_hasCompactSupport n))).trans (by
                calc
                  _ ≤
                      ∫⁻ x, (1 : ℝ≥0∞) ∂gmcReferenceMeasure := by
                        apply lintegral_mono
                        intro x
                        simpa using ENNReal.ofReal_le_ofReal (massCutoff_le_one n x)
                  _ = _ := by simp)
      exact le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
                 (fun n => (hAmeas n).aemeasurable) (by
          apply ae_of_all
          intro ω n m hnm
          exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (massCutoff_mono x hnm)) (by
          apply ae_of_all
          intro ω
          have hmeas n : AEMeasurable (fun x => ENNReal.ofReal (massCutoff n x)) (M ω) := by
            fun_prop
          have h := lintegral_tendsto_of_tendsto_of_monotone hmeas (ae_of_all _ fun x n m hnm => ENNReal.ofReal_le_ofReal (massCutoff_mono x hnm)) (by
              filter_upwards [] with x
              exact ENNReal.tendsto_ofReal (massCutoff_tendsto_one x))
          simpa using h)) hABound) (lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top)))] with ω hω
  exact ⟨hω⟩

/-- Expected mass outside a growing disk for an admissible whole-plane version is bounded by the
reference tail, uniformly with a one-unit exhaustion offset. -/
theorem admissibleCircleVersion_expected_tail_le (hM : IsAdmissibleGMCVersion P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ M) :
    ∫⁻ ω, M ω (Metric.closedBall 0 (R + 1))ᶜ ∂P ≤
      gmcReferenceMeasure (Metric.closedBall 0 R)ᶜ := by
  classical
  let tail  := (Metric.closedBall (0 : ℂ) R)ᶜ
  let tailLarge  := (Metric.closedBall (0 : ℂ) (R + 1))ᶜ
  have htail : MeasurableSet tail := by
    measurability
  have htailLarge : MeasurableSet tailLarge := by
    measurability
  let A (n : ℕ) (ω : Ω) := ∫⁻ x, ENNReal.ofReal (tailTest R n x) ∂M ω
  let B (ω : Ω) := ∫⁻ x, ENNReal.ofReal (tailInnerFun R x) ∂M ω
  have hAmeas n  := (Measure.measurable_lintegral
                                        (ENNReal.measurable_ofReal.comp (tailTest R n).continuous.measurable)).comp hM.1
  have hABound n : ∫⁻ ω, A n ω ∂P ≤ gmcReferenceMeasure tail := by
    have hconv ω : A .. =
 ENNReal.ofReal (∫ x, _ ∂_) := (ofReal_integral_eq_lintegral_ofReal (@Continuous.integrable_of_hasCompactSupport ℂ ℝ _ _ _ _ inferInstance
                                                           _ ⟨fun K hK =>
                                                 hM.2.2.1 ω K hK (Set.subset_univ K)⟩ (by fun_prop) (tailTest_hasCompactSupport ..)) (ae_of_all _ (tailTest_nonneg R n))).symm
    have hcompare x :
        ENNReal.ofReal (tailTest R n x) ≤ tail.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      by_cases hx : x ∈ tail
      · simpa [hx] using ENNReal.ofReal_le_ofReal
          (tailTest_le_inner R n x |>.trans (show tailInnerFun R x ≤ 1 by
            dsimp [tailInnerFun]
            norm_num))
      · have hball : x ∈ Metric.closedBall (0 : ℂ) R := by
          grind
        have hzero : tailTest R n x = 0 := by
          have hle := tailTest_le_inner R n x
          rw [show tailInnerFun .. = 0 by
              simp_all [tailInnerFun]] at hle
          grind [tailTest_nonneg]
        simp_all
    exact (Eq.trans_le (by grind) (admissibleCircleVersion_expected_test_le hX _ hXc hM (tailTest_nonneg R n) (tailTest_hasCompactSupport ..))).trans ((lintegral_mono hcompare).trans_eq (by simp_all))
  have hpoint ω : M ω tailLarge ≤ B ω := by
    have hcompare x :
        tailLarge.indicator (fun _ => (1 : ℝ≥0∞)) x ≤
          ENNReal.ofReal (tailInnerFun R x) := by
      by_cases hx : x ∈ tailLarge
      · have hone := tailInner_one_of_mem_compl_closedBall R x (by assumption)
        simp_all
      simp_all
    exact Eq.trans_le (by simp_all) (lintegral_mono hcompare)
  exact (lintegral_mono hpoint).trans (le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
                                        (fun n => (hAmeas n).aemeasurable) (by
      apply ae_of_all
      intro ω n m hnm
      exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (tailTest_mono R x hnm)) (by
      apply ae_of_all
      intro ω
      have hmeas n : AEMeasurable (fun x => ENNReal.ofReal (tailTest R n x)) (M ω) :=
        (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
      exact lintegral_tendsto_of_tendsto_of_monotone hmeas (ae_of_all _ fun x n m hnm => ENNReal.ofReal_le_ofReal (tailTest_mono R x hnm)) (by
          filter_upwards [] with x
          exact ENNReal.tendsto_ofReal (by
              have hconst : Tendsto (fun _ : ℕ => tailInnerFun R x) atTop _ :=
                tendsto_const_nhds
              have h := hconst.mul (massCutoff_tendsto_one x)
              aesop)))) hABound)

/-- An admissible whole-plane circle version, after modification on one null set, satisfies the
global bounded-continuous-test convergence predicate `IsGMCOf`. -/
theorem admissibleCircleVersion_to_IsGMCOf (hM : IsAdmissibleGMCVersion P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ M) :
    ∃ N ,
      (∀ ω, IsFiniteMeasure (N ω)) ∧ IsGMCOf P X γ N ∧ ∀ᵐ ω ∂P, N ω = M ω := by
  classical
  obtain ⟨N, hNmeas, hNfinite, hNM⟩ :=
    exists_everywhere_finite_measure_version  P hM.1 (admissibleCircleVersion_finite_ae      hX hXc hM)
  have hNtail (n : ℕ) :
      ∫⁻ ω, N ω (Metric.closedBall (0 : ℂ) (n + 1))ᶜ ∂P ≤
        gmcReferenceMeasure (Metric.closedBall (0 : ℂ) n)ᶜ := by
    exact Eq.trans_le (by
            apply lintegral_congr_ae
            filter_upwards [hNM] with ω hω
            grind) (admissibleCircleVersion_expected_tail_le      n hX hXc hM)
  have hGlobal : ∀ f : BoundedContinuousFunction ℂ ℝ,
      TendstoInMeasure P
        (fun r ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) atTop
        (fun ω => ∫ x, f x ∂N ω) := by
    intro f
    apply (tendstoInMeasure_iff_norm).2
    intro ε hε
    let B  := ‖f‖ + 1
    let q  := ENNReal.ofReal (ε / (3 * B))
    have hqpos : 0 < q := ENNReal.ofReal_pos.mpr (by positivity)
    have hq0  := ne_of_gt hqpos
    have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
    let tail : ℕ → Set ℂ := fun n =>
      (Metric.closedBall (0 : ℂ) (n + 1 : ℕ))ᶜ
    let referenceTail : ℕ → Set ℂ := fun n => (Metric.closedBall (0 : ℂ) n)ᶜ
    let cutoffTail : ℕ → ℝ → Ω → ℝ≥0∞ := fun n r ω =>
      regularizedGMC P Xc γ r ω (tail n)
    have htailSubset n : tail n ⊆ referenceTail n := by
      intro x hx
      have hlarge : (n : ℝ) + 1 < ‖x‖ := by
        aesop
      have hlarge' : (n : ℝ) < ‖x‖ := by linarith
      aesop
    have hcutMeas n r : Measurable (cutoffTail n r) := (Measure.measurable_coe
                                                               (by measurability)).comp
                                                                 (regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ r hX hXc)
    have hcutExp n r  := regularizedGMC_lintegral_eq_reference (P := P) (X := X) (Xc := Xc) (A := tail n) γ hX hXc r ((Metric.isClosed_closedBall 
                                                                  ).measurableSet.compl)
    have hrefReference : Tendsto (fun n  => gmcReferenceMeasure (referenceTail n))
        atTop (𝓝 0) := by
      simpa [referenceTail] using gmcReferenceMeasure_compl_closedBall_tendsto_zero
    have hprobCore n : Tendsto
        (fun r  => P {ω | ε / 3 ≤ ‖
          (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
          (∫ x, cutoffTest f (n + 1) x ∂N ω)‖}) atTop (𝓝 0) := by
      let fc := cutoffTest f (n + 1)
      have hfc  := cutoffTest_hasCompactSupport (n + 1) f
      have hMlim := hM.2.2.2 fc hfc (Set.subset_univ _)
      have hcut : ∀ r : ℝ,
          (fun ω => regularizedLogChaosTestMass P Set.univ
            (fun x => normPlus x ^ (-4 : ℝ))
            (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ r ω fc) =ᵐ[P]
            fun ω => ∫ x, fc x ∂regularizedGMC P Xc γ r ω := by
        intro r
        exact Filter.Eventually.of_forall fun ω =>
          (circleCutoff_testMass_eq_regularizedGMC P X hX Xc hXc γ r ω fc)
      have hcoreM : TendstoInMeasure P
          (fun r ω => ∫ x, fc x ∂regularizedGMC P Xc γ r ω) atTop
          (fun ω => ∫ x, fc x ∂M ω) := TendstoInMeasure.congr hcut
                                   (by simp) hMlim
      have hcoreN  :=
        tendstoInMeasure_integral_after_ae_measure_change    (f := fc) _ hNM hcoreM
      simpa [fc, norm_sub_rev] using (tendstoInMeasure_iff_norm.mp hcoreN (ε / 3) (by positivity))
    have hboundError n r :
        P {ω | ε / 3 ≤ ‖
          (∫ x, f x ∂regularizedGMC P Xc γ r ω) -
          (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)‖} ≤
          gmcReferenceMeasure (referenceTail n) / q := by
      have hIncl : ∀ᵐ ω ∂P,
          ω ∈ {ω | ε / 3 ≤ ‖
              (∫ x, f x ∂regularizedGMC P Xc γ r ω) -
              (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)‖} →
          ω ∈ {ω | q ≤ cutoffTail n r ω} := by
        filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hfinite hω
        have herr := @circleIntegral_cutoff_error_le
          (regularizedGMC P Xc γ r ω) hfinite f (n + 1)
        have hreal : ε / (3 * B) ≤ (cutoffTail n r ω).toReal := by
          have hlarge : ε / 3 ≤ ‖f‖ * (cutoffTail n r ω).toReal := by
            linarith
          apply (div_le_iff₀ (by positivity)).2
          grind [ENNReal.toReal_nonneg]
        grind [ENNReal.ofReal_le_iff_le_toReal]
      calc
        P {ω | ε / 3 ≤ ‖
            (∫ x, f x ∂regularizedGMC P Xc γ r ω) -
            (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)‖} ≤ gmcReferenceMeasure (tail n) / q := (measure_mono_ae hIncl).trans ((meas_ge_le_lintegral_div (by fun_prop) hq0 hqtop).trans_eq (by rw [hcutExp]))
        _ ≤ gmcReferenceMeasure (referenceTail n) / q := by
          grind [ENNReal.div_le_div_right, measure_mono]
    have hboundLimitError n :
        P {ω | ε / 3 ≤ ‖
          (∫ x, cutoffTest f (n + 1) x ∂N ω) - (∫ x, f x ∂N ω)‖} ≤
          gmcReferenceMeasure (referenceTail n) / q := by
      have hNtail' : ∫⁻ ω, N ω (tail n) ∂P ≤
          gmcReferenceMeasure (referenceTail n) := by
        grind
      have hIncl : ∀ᵐ ω ∂P,
          ω ∈ {ω | ε / 3 ≤ ‖
              (∫ x, cutoffTest f (n + 1) x ∂N ω) - (∫ x, f x ∂N ω)‖} →
          ω ∈ {ω | q ≤ N ω (tail n)} := by
        filter_upwards [] with ω
        intro hω
        have herr := @circleIntegral_cutoff_error_le (N ω) (hNfinite ω) f (n + 1)
        have herr' : ‖(∫ x, cutoffTest f (n + 1) x ∂N ω) -
            (∫ x, f x ∂N ω)‖ ≤ ‖f‖ * (N ω (tail n)).toReal := by
          grind [norm_sub_rev]
        have hreal : ε / (3 * B) ≤ (N ω (tail n)).toReal := by
          have hlarge : ε / 3 ≤ ‖f‖ * (N ω (tail n)).toReal := by
            apply hω.trans <;> assumption
          apply (div_le_iff₀ (by positivity)).2
          grind [ENNReal.toReal_nonneg]
        grind [ENNReal.ofReal_le_iff_le_toReal]
      exact (measure_mono_ae hIncl).trans ((meas_ge_le_lintegral_div
((Measure.measurable_coe
(by measurability)).comp
hNmeas).aemeasurable hq0 hqtop).trans (by grind [ENNReal.div_le_div_right]))
    have hEventBound n r :
        P {ω | ε ≤ ‖
            (∫ x, f x ∂regularizedGMC P Xc γ r ω) - (∫ x, f x ∂N ω)‖} ≤
          gmcReferenceMeasure (referenceTail n) / q +
            P {ω | ε / 3 ≤ ‖
              (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
              (∫ x, cutoffTest f (n + 1) x ∂N ω)‖} +
            gmcReferenceMeasure (referenceTail n) / q := by
      let E₁  := {ω | ε / 3 ≤ ‖
        (∫ x, f x ∂regularizedGMC P Xc γ r ω) -
        (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)‖}
      let E₂  := {ω | ε / 3 ≤ ‖
        (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
        (∫ x, cutoffTest f (n + 1) x ∂N ω)‖}
      let E₃  := {ω | ε / 3 ≤ ‖
        (∫ x, cutoffTest f (n + 1) x ∂N ω) - (∫ x, f x ∂N ω)‖}
      have hsubset :
          {ω | ε ≤ ‖
            (∫ x, f x ∂regularizedGMC P Xc γ r ω) - (∫ x, f x ∂N ω)‖} ⊆
            E₁ ∪ (E₂ ∪ E₃) := by
        intro ω hω
        by_contra hnot
        have hnot₁ : ω ∉ E₁ := fun h => hnot (Or.inl h)
        have hnot₂ : ω ∉ E₂ := fun h => hnot (Or.inr (Or.inl h))
        have hnot₃ : ω ∉ E₃ := fun h => hnot (Or.inr (Or.inr h))
        have h₁ : ‖
            (∫ x, f x ∂regularizedGMC P Xc γ r ω) -
            (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)‖ < ε / 3 :=
          lt_of_not_ge (by simpa [E₁] using hnot₁)
        have h₂ : ‖
            (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
            (∫ x, cutoffTest f (n + 1) x ∂N ω)‖ < ε / 3 := lt_of_not_ge (by simpa [E₂] using hnot₂)
        have h₃ : ‖
            (∫ x, cutoffTest f (n + 1) x ∂N ω) - (∫ x, f x ∂N ω)‖ < ε / 3 :=
          lt_of_not_ge (by simpa [E₃] using hnot₃)
        have hsum :
            ‖(∫ x, f x ∂regularizedGMC P Xc γ r ω) -
                (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)‖ +
              ‖(∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
                (∫ x, cutoffTest f (n + 1) x ∂N ω)‖ +
              ‖(∫ x, cutoffTest f (n + 1) x ∂N ω) - (∫ x, f x ∂N ω)‖ < ε := by
          linarith only [h₁, h₂, h₃]
        have htriangle :
            ‖(∫ x, f x ∂regularizedGMC P Xc γ r ω) - (∫ x, f x ∂N ω)‖ ≤
              ‖(∫ x, f x ∂regularizedGMC P Xc γ r ω) -
                  (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)‖ +
              ‖(∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
                  (∫ x, cutoffTest f (n + 1) x ∂N ω)‖ +
              ‖(∫ x, cutoffTest f (n + 1) x ∂N ω) - (∫ x, f x ∂N ω)‖ := by
          calc
            _ = ‖((∫ x, f x ∂regularizedGMC P Xc γ r ω) -
                  (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)) +
                  ((∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
                    (∫ x, cutoffTest f (n + 1) x ∂N ω)) +
                  ((∫ x, cutoffTest f (n + 1) x ∂N ω) -
                    (∫ x, f x ∂N ω))‖ := by congr 1; ring
            _ ≤ _ := by
              grind [norm_add_le]
        grind
      have hmeasE s t : P (s ∪ t) ≤ P s + P t := measure_union_le _ _
      calc
        P {ω | ε ≤ ‖
            (∫ x, f x ∂regularizedGMC P Xc γ r ω) - (∫ x, f x ∂N ω)‖} ≤ P E₁ + P E₂ + P E₃ := ((measure_mono hsubset).trans (hmeasE _ _)).trans (by grind [add_le_add, add_assoc])
        _ ≤ gmcReferenceMeasure (referenceTail n) / q + P E₂ +
            gmcReferenceMeasure (referenceTail n) / q := by
          grw [hboundError n r, hboundLimitError n]
    have hCoreTend n  :=
      hprobCore n
    have hTailDiv : Tendsto (fun n  => gmcReferenceMeasure (referenceTail n) / q)
        atTop (𝓝 0) := by
      have ht := ENNReal.Tendsto.div_const  hrefReference (Or.inr hq0)
      simpa using ht
    have hSum n :
        Tendsto (fun r  => gmcReferenceMeasure (referenceTail n) / q +
          P {ω | ε / 3 ≤ ‖
            (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
            (∫ x, cutoffTest f (n + 1) x ∂N ω)‖} +
          gmcReferenceMeasure (referenceTail n) / q) atTop
          (𝓝 (gmcReferenceMeasure (referenceTail n) / q + 0 +
            gmcReferenceMeasure (referenceTail n) / q)) := (tendsto_const_nhds.add (hCoreTend n)).add tendsto_const_nhds
    have hSumZero : Tendsto
        (fun n  => gmcReferenceMeasure (referenceTail n) / q + 0 +
          gmcReferenceMeasure (referenceTail n) / q)
        atTop (𝓝 0) := by
      have hzero : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0) := tendsto_const_nhds
      have h := (hTailDiv.add hzero).add hTailDiv
      simpa using h
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    have hδnhds  :=
      ENNReal.nhds_zero_basis.mem_iff.mpr ⟨δ, hδ, Set.Subset.rfl⟩
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (hSumZero.eventually hδnhds)
    have hn'  := hn n (Nat.le_refl n)
    have hcoreEvent := hSum n
    filter_upwards [(hcoreEvent.eventually (Iio_mem_nhds hn'))] with r hr
    exact le_of_lt (lt_of_le_of_lt (hEventBound n r) hr)
  refine ⟨N, hNfinite, ⟨hNfinite, ⟨Xc, hXc, hGlobal⟩⟩, hNM⟩

end DOZZ.Proofs
