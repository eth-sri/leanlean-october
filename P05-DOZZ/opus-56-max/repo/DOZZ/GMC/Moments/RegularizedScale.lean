module

public import DOZZ.GMC.Assembly.CircleIntensity
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.Assembly.CutoffIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.Statements.GMC.GmcRootedMeasure
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
public import DOZZ.GMC.Assembly.KernelTail
public import DOZZ.Statements.FourPoint.FourPointT
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DOZZ.GMC.FieldChaosConstantTrick
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {R : ℝ}
  (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (γ : ℝ) (hR : 0 < R)
  (r : ℝ) {K : Set ℂ} (hK : MeasurableSet K) {f : ℂ → ℝ} (hf : Measurable f)

include hX hXc in
/-- Uniform `L¹` convergence of regularized GMC masses on compact charge intervals, uniformly
over bounded Borel tests supported in a compact set. -/
theorem equatorGFF_GMC_uniform_L1 {Mfam : ℝ → Ω → Measure ℂ} (hMfam : ∀ γ ∈ Set.Ioo (0 : ℝ) 2, IsGMCOf P X γ (Mfam γ)) (I : Set ℝ) (hI : IsCompact I) (hI2 : I ⊆ Set.Ioo 0 2) (hK : IsCompact K) (Lb : ℝ) :
    Tendsto (fun r : ℝ => ⨆ γ ∈ I, ⨆ (f : ℂ → ℝ) (_ : Measurable f)
        (_ : ∀ x, |f x| ≤ Lb) (_ : ∀ x ∉ K, f x = 0),
        ∫⁻ ω, ENNReal.ofReal
          |∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂Mfam γ ω| ∂P)
      atTop (𝓝 0) := by
  classical
  have  := hX.1
  have : IsFiniteMeasure gmcReferenceMeasure :=
    ⟨lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, K ⊆ Metric.closedBall (0 : ℂ) ρ := hK.isBounded.subset_closedBall 0
  set Lb' : ℝ := max Lb 0 with hLb'def
  set K' : Set ℂ := Metric.closedBall (0 : ℂ) (ρ + 1) with hK'def
  have hK' : IsCompact K' := isCompact_closedBall _ _
  let ι := {p : ℝ × (ℂ → ℝ) // p.1 ∈ I ∧ Continuous p.2 ∧ (∀ x, |p.2 x| ≤ Lb') ∧
    ∀ x, ρ + 1 < ‖x‖ → p.2 x = 0}
  let bcf : ι → BoundedContinuousFunction ℂ ℝ := fun i => BoundedContinuousFunction.ofNormedAddCommGroup i.1.2
    i.2.2.1 Lb' fun x => by rw [Real.norm_eq_abs]; grind
  let F : ℝ → ι → Ω → ℝ := fun r i ω => ∫ x, i.1.2 x ∂regularizedGMC P Xc i.1.1 r ω
  let G : ι → Ω → ℝ := fun i ω => ∫ x, i.1.2 x ∂Mfam i.1.1 ω
  have hS := tendsto_iSup_lintegral_abs_sub_of_uniform_l1_cauchy P F G (fun r i =>
                               Assembly.regularizedGMC_integral_measurable hX hXc _ r i.2.2.1.measurable) (fun i =>
              Assembly.isGMCOf_tendstoInMeasure hX hXc i.1.1 (hMfam _ (hI2 i.2.1)) (bcf i)) (by
      intro ε hε
      obtain ⟨R, hR⟩ := (show ∃ R : ℝ, ∀ r s : ℝ, R ≤ r → R ≤ s → ∀ γ ∈ I, ∀ f : ℂ → ℝ, Measurable f → (∀ x, |f x| ≤ Lb') → (∀ x ∉ K', f x = 0) → ∫⁻ ω, ENNReal.ofReal |∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂regularizedGMC P Xc γ s ω| ∂P < ENNReal.ofReal ε by
          have  := hX.1
          obtain ⟨R, hR⟩ := Assembly.admissibleCutoffIntegral_L1_uniform_cauchy (Assembly.circleRegularization_admissible hX hXc) K' hK' (Set.subset_univ K') Lb' hε hI hI2
          refine ⟨R, fun r s hr hs γ hγ f hf hfL hfK => ?_⟩
          grind [Assembly.integral_regularizedGMC_eq_admissibleCutoffIntegral])
      refine ⟨R, fun r hr s hs i => hR r s hr hs i.1.1 i.2.1 i.1.2 i.2.2.1.measurable i.2.2.2.1
        fun x hx => i.2.2.2.2 x ?_⟩
      simp_all)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun r => zero_le)
    fun r => ?_
  refine iSup₂_le fun γ hγ => iSup_le fun f => iSup_le fun hf => iSup_le fun hfL =>
    iSup_le fun hfK => ?_
  have hγ2 := hI2 hγ
  have hM := hMfam γ hγ2
  obtain ⟨N, hNmeas, -, hMN⟩ :=
    DOZZ.Proofs.equatorGFF_GMC_measurable_version hX hγ2.1 hγ2.2 hM
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  have hδ2 : ((δ / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    positivity
  obtain ⟨h, hcont, hhL, hhsupp, happrox⟩ := (show ∃ h : ℂ → ℝ, Continuous h ∧ (∀ x, |h x| ≤ Lb') ∧ (∀ x, ρ + 1 < ‖x‖ → h x = 0) ∧ ∫⁻ x, ENNReal.ofReal |f x - h x| ∂gmcReferenceMeasure ≤ ((↑(δ / 2)) : ℝ≥0∞) by
      have hfρ : ∀ x, ρ < ‖x‖ → f x = 0 := (fun x hx => hfK x fun hxK => by
              grind [Metric.mem_closedBall, dist_zero_right])
      have hL  := (abs_nonneg _).trans (((fun x => LE.le.trans (hfL x) (le_max_left Lb 0)) : ∀ x, |f x| ≤ Lb') 0)
      have hfint : Integrable f gmcReferenceMeasure :=
        Integrable.of_bound hf.aestronglyMeasurable Lb' (ae_of_all _ fun x => by
          simp_all)
      obtain ⟨g, -, hg, hgcont, -⟩ := hfint.exists_hasCompactSupport_lintegral_sub_le hδ2
      refine ⟨fun x => Assembly.ballCutoff ρ x * Assembly.clampAbs Lb' _,
        (show Continuous (Assembly.ballCutoff ρ) by
          unfold Assembly.ballCutoff
          fun_prop).mul ((continuous_const.max (continuous_const.min continuous_id)).comp hgcont), ?_, ?_, ?_⟩
      · intro x
        rw [abs_mul, abs_of_nonneg (Assembly.ballCutoff_nonneg ρ x)]
        exact (mul_le_mul (Assembly.ballCutoff_le_one ρ x) (by
            unfold Assembly.clampAbs
            grind) (abs_nonneg _) zero_le_one).trans_eq (one_mul Lb')
      · grind [Assembly.ballCutoff]
      · refine le_trans (lintegral_mono fun x => ?_) hg
        rw [Real.enorm_eq_ofReal_abs]
        apply ENNReal.ofReal_le_ofReal
        show |f x - Assembly.ballCutoff ρ x * Assembly.clampAbs Lb' _| ≤ |f x - g x|
        by_cases hx : ‖x‖ ≤ ρ
        · rw [show Assembly.ballCutoff ρ x = 1 by
              unfold Assembly.ballCutoff
              grind, one_mul]
          unfold Assembly.clampAbs
          grind
        · rw [hfρ x (lt_of_not_ge hx), zero_sub, abs_neg, zero_sub, abs_neg, abs_mul,
            abs_of_nonneg (Assembly.ballCutoff_nonneg ρ x)]
          exact (mul_le_mul (Assembly.ballCutoff_le_one ρ x) (by
              unfold Assembly.clampAbs
              grind) (abs_nonneg _)
                  zero_le_one).trans_eq (one_mul _))
  let i : ι := ⟨(γ, h), hγ, hcont, hhL, hhsupp⟩
  have hfh : Measurable (fun x => ENNReal.ofReal |f x - h x|) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hhf : Measurable (fun x => ENNReal.ofReal |h x - f x|) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have ha : Measurable (fun ω => ∫⁻ x, ENNReal.ofReal |f x - h x| ∂regularizedGMC P Xc γ r ω) :=
    (Measure.measurable_lintegral hfh).comp (regularizedGMC_measurable γ r hX hXc)
  have hc : Measurable (fun ω => ∫⁻ x, ENNReal.ofReal |h x - f x| ∂N ω) :=
    (Measure.measurable_lintegral hhf).comp hNmeas
  have hA : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |f x - h x| ∂regularizedGMC P Xc γ r ω ∂P ≤
      (δ / 2 : ℝ≥0) := by
    rw [regularizedGMC_lintegral_test_eq_reference γ r hX hXc hfh]
    assumption
  have hC : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |h x - f x| ∂N ω ∂P ≤ ((δ / 2 : ℝ≥0) : ℝ≥0∞) := (Eq.trans_le (by
                                                                             apply lintegral_congr_ae
                                                                             filter_upwards [hMN] with ω hω
                                                                             grind) (show ∫⁻ ω, ∫⁻ x, ((fun x => ENNReal.ofReal |h x - f x|) : ℂ → ℝ≥0∞) x ∂(Mfam γ) ω ∂P ≤ ∫⁻ x, ((fun x => ENNReal.ofReal |h x - f x|) : ℂ → ℝ≥0∞) x ∂gmcReferenceMeasure by
      have : IsFiniteMeasure gmcReferenceMeasure :=
        ⟨lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top⟩
      obtain ⟨N, hNmeas, hNfin, hMN⟩ :=
        DOZZ.Proofs.equatorGFF_GMC_measurable_version hX hγ2.1 hγ2.2 hM
      exact (Eq.trans (by
    apply lintegral_congr_ae
    filter_upwards [hMN] with ω hω
    grind) (Measure.lintegral_bind hNmeas.aemeasurable
    hhf.aemeasurable).symm).trans_le (lintegral_mono' (by
          rw [Measure.le_iff]
          intro s hs
          rw [Measure.bind_apply hs hNmeas.aemeasurable]
          exact Assembly.lintegral_measure_le_of_isOpen_bound (Assembly.lintegral_measure_isOpen_le_of_test_bound P N hNmeas gmcReferenceMeasure (by
                                                                    intro f hf
                                                                    refine le_trans (le_of_eq ?_) (by
                                                                        obtain ⟨Xc, hXc, -⟩ := hM.2
                                                                        apply lintegral_ofReal_limit_le_of_tendstoInMeasure _ (fun r => Assembly.regularizedGMC_integral_measurable hX hXc γ r f.continuous.measurable) (Assembly.isGMCOf_tendstoInMeasure hX hXc γ hM f)
                                                                        intro r
                                                                        exact LE.le.trans_eq (by
                                                                                apply lintegral_mono
                                                                                intro ω
                                                                                beta_reduce
                                                                                rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf)
                                                                                  f.continuous.measurable.aestronglyMeasurable]
                                                                                exact ENNReal.ofReal_toReal_le) (regularizedGMC_lintegral_test_eq_reference γ r hX hXc (ENNReal.measurable_ofReal.comp f.continuous.measurable)))
                                                                    apply lintegral_congr_ae
                                                                    filter_upwards [hMN] with ω hω
                                                                    rw [hω, ← ofReal_integral_eq_lintegral_ofReal
                                                                      (f.integrable _) (ae_of_all _ hf)]))) le_rfl))).trans (Eq.trans_le (by
                                                                                    simp [abs_sub_comm]) happrox)
  have hB  :=
    le_iSup (fun j => ∫⁻ ω, ENNReal.ofReal |F r j ω - G j ω| ∂P) i
  calc ∫⁻ ω, ENNReal.ofReal |∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂Mfam γ ω| ∂P
      ≤ ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |f x - h x| ∂regularizedGMC P Xc γ r ω +
        (ENNReal.ofReal |F r i ω - G i ω| + ∫⁻ x, ENNReal.ofReal |h x - f x| ∂N ω) ∂P :=
        lintegral_mono_ae (by
      filter_upwards [hMN] with ω hω
      set A := ∫ x, f x ∂regularizedGMC P Xc γ r ω
      set A' := ∫ x, h x ∂regularizedGMC P Xc γ r ω
      set B' := ∫ x, h x ∂Mfam γ ω
      set B := ∫ x, f x ∂Mfam γ ω
      have hFi : F r i ω = A' := rfl
      have hGi : G i ω = B' := rfl
      rw [hFi, hGi]
      calc ENNReal.ofReal |A - B| ≤ ENNReal.ofReal (|A - A'| + |A' - B'| + |B' - B|) := by
            apply ENNReal.ofReal_le_ofReal
            grind
        _ = ENNReal.ofReal |A - A'| + (ENNReal.ofReal |A' - B'| + ENNReal.ofReal |B' - B|) := by
            grind [ENNReal.ofReal_add, abs_nonneg, add_assoc]
        _ ≤ _ := by
            gcongr
            · exact Assembly.ofReal_abs_integral_sub_le_lintegral _ hf hcont.measurable
            · exact (Assembly.ofReal_abs_integral_sub_le_lintegral (Mfam γ ω) hcont.measurable hf).trans_eq (by grind))
    _ ≤ (⨆ j, ∫⁻ ω, ENNReal.ofReal |F r j ω - G j ω| ∂P) + δ := (Eq.trans_le (by grind [lintegral_add_left, lintegral_add_right]) (add_le_add hA (add_le_add hB hC))).trans_eq (by grind [add_comm, add_assoc, ENNReal.coe_add, add_halves])

/-- The Gaussian exponential moments of one admissible coordinate are finite. -/
theorem _root_.DOZZ.Assembly.admissible_lintegral_exp_mul_ne_top [IsProbabilityMeasure P] {U : Set ℂ} {dens : ℂ → ℝ} {ε₀ : ℝ} {Y : Ω → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) {ε : ℝ} (hε : 0 < ε) (hεcut : ε ≤ ε₀) (x : ℂ) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y ω ε x)) ∂P ≠ ⊤ := by
  rw [show (fun ω => ENNReal.ofReal _) = fun ω =>
      ENNReal.ofReal (Real.exp (t ^ 2 / 2 * gaussianVariance P fun ω => Y ω ε x)) *
        admissibleLogWickWeight P Y t ε x ω by
      funext ω
      unfold admissibleLogWickWeight
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
      simp, lintegral_const_mul _ (Assembly.admissibleLogWickWeight_measurable_sample hY ε x t),
    Assembly.lintegral_admissibleLogWickWeight hY t x hε hεcut, mul_one]
  simp

/-- The triangle inequality for expected absolute differences of almost everywhere measurable
real random variables. -/
theorem _root_.DOZZ.Assembly.lintegral_ofReal_abs_sub_le_add {U V W : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    ∫⁻ ω, ENNReal.ofReal |U ω - W ω| ∂P ≤
      ∫⁻ ω, ENNReal.ofReal |U ω - V ω| ∂P + ∫⁻ ω, ENNReal.ofReal |V ω - W ω| ∂P := by
  have hUV : AEMeasurable (fun ω => ENNReal.ofReal |_ - _|) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
      (hU.sub hV))
  rw [← lintegral_add_left' hUV]
  apply lintegral_mono
  intro ω
  beta_reduce
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  grind

/-- Normalized volume on the subtype of the closed disk of radius `R`. -/
def localBallProbability (R : ℝ) :
    Measure {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R} := by
  let S := {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R}
  letI : MeasureSpace S := Measure.Subtype.measureSpace
  exact ((volume : Measure S) Set.univ)⁻¹ • (volume : Measure S)

include hX hXc hK hf

/-- On a chart contained in the unit disk, compactly supported cutoff GMC test integrals are
exactly the corresponding Wick integrals against planar volume. -/
theorem regularizedGMC_test_integral_eq_local_wick (hK_unit : ∀ x ∈ K, ‖x‖ ≤ 1) (hf_zero : ∀ x, x ∉ K → f x = 0) (ω : Ω) :
     ∫ x, f x ∂regularizedGMC P Xc γ r ω  =
      ∫ x in K, f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
        gaussianVariance P  fun ω' => Xc ω' x r ) ∂volume := by
  let  := hX.1
  let V (x : ℂ) := ∫ ω', Xc ω' x r ^ 2 ∂P
  let D : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  have hVarEq x : gaussianVariance P (fun ω' => Xc ω' x r) = V x := by
    grind [gaussianVariance, gaussianCovariance]
  have hV : Measurable V := by
    have h := circleAverage_variance_measurable (P := P) Xc hXc.1 r
    measurability
  have hfield  := hXc.1 r
  have hnorm : Measurable  fun x : ℂ => normPlus x  := by
    unfold normPlus
    fun_prop
  have hDω : Measurable  fun x : ℂ => D (ω, x)  := (show Measurable D by fun_prop).comp
    (measurable_const.prodMk measurable_id)
  have hDtop : ∀ᵐ x ∂volume, D (ω, x) < ∞ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hfactor x : Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) *
      normPlus x ^ (-4 : ℝ)  * f x =
        f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) := by
    by_cases hx : x ∈ K
    · rw [show normPlus x = 1 by
          unfold normPlus
          grind]
      ring
    grind
  have hVarPoint x : f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) =
      f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
        gaussianVariance P fun ω' => Xc ω' x r) := by
    rw [← hVarEq x]
  rw [show  ∫ x, f x ∂regularizedGMC ..  =
      ∫ x,  Real.exp _ *
        normPlus x ^ (-4 : ℝ)  * f x ∂volume by
      rw [regularizedGMC, integral_withDensity_eq_integral_toReal_smul hDω hDtop]
      apply integral_congr_ae
      filter_upwards [] with x
      change (ENNReal.ofReal (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) *
        normPlus x ^ (-4 : ℝ))).toReal • f x = _
      have hnormpos : 0 < normPlus x := by
        unfold normPlus
        positivity
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]]
  calc
     _  =
      ∫ x, f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) ∂volume := by
        grind
    _ = _ := Eq.trans (by grind) (integral_restrict_eq_integral_of_zero_on_compl volume hK (by
        grind)).symm

/-- Compactly supported cutoff tests are measurable random variables. This is needed to pass the
finite-cutoff scaling law to limits specified by `IsGMCOf`. -/
theorem regularizedGMC_test_integral_aemeasurable (hK_unit : ∀ x ∈ K, ‖x‖ ≤ 1) (hf_zero : ∀ x, x ∉ K → f x = 0) :
    AEMeasurable (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) P := by
  classical
  let  := hX.1
  have hvar  :=
    circleAverage_variance_measurable (P := P) Xc hXc.1 r
  have hfield  := hXc.1 r
  let H : Ω × ℂ → ℝ := fun p => f p.2 * Real.exp
    (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * gaussianVariance P fun ω => Xc ω p.2 r)
  let G (p : Ω × ℂ) := if p.2 ∈ K then H p else 0
  have hG : Measurable G := Measurable.ite (hK.preimage measurable_snd) (by
      dsimp [H]
      exact (hf.comp measurable_snd).mul <| Real.measurable_exp.comp
        ((measurable_const.mul hfield).sub (measurable_const.mul (hvar.comp measurable_snd)))) measurable_const
  have hGsection ω : (fun x => G (ω, x)) =
      K.indicator  fun x => H (ω, x)  := by
    rfl
  have hEq ω :
       _  = ∫ x, G _ ∂volume := (regularizedGMC_test_integral_eq_local_wick hX hXc γ r hK hf hK_unit hf_zero ω).trans (by
                                                                         rw [hGsection ω]
                                                                         exact (integral_indicator hK).symm)
  rw [show (fun ω => ∫ x, f x ∂regularizedGMC ..) =
       fun ω => ∫ x, G (ω, x) ∂volume  by grind]
  exact hG.stronglyMeasurable.integral_prod_right'.measurable.aemeasurable

omit hK hf

include hR

omit hX hXc in
/-- A disk-normalized spatial average multiplied by the disk area is the unnormalized planar
integral. -/
theorem localBallProbability_integral_mul_area :
     ∫ x in Metric.closedBall 0 R, f x ∂volume  =
      (ENNReal.ofReal R ^ 2 * NNReal.pi).toReal *
        ∫ x , f x.1
          ∂localBallProbability R := by
  let S := {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R}
  let : MeasureSpace S := Measure.Subtype.measureSpace
  let m  := (volume : Measure S) Set.univ
  have hm : m = ENNReal.ofReal R ^ 2 * (NNReal.pi : ℝ≥0∞) := by
    dsimp [m, S]
    rw [Measure.Subtype.volume_univ
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet, Complex.volume_closedBall]
  have hcancel : m.toReal * (m⁻¹).toReal = 1 := by
    rw [← ENNReal.toReal_mul, ENNReal.mul_inv_cancel (by
        rw [hm]
        have hπ : (NNReal.pi : ℝ≥0∞) ≠ 0 := by
          grind [ENNReal.coe_ne_zero, NNReal.pi_pos]
        positivity) (by
        rw [hm]
        exact ENNReal.mul_ne_top (by simp) (by simp))]
    simp
  have hprobint :  ∫ x , f x.1 ∂localBallProbability R  =
      (m⁻¹).toReal * ∫ x , f x.1 ∂(volume : Measure S) := by
    rw [localBallProbability, integral_smul_measure, smul_eq_mul]
  have hsub :  ∫ x , _ ∂(volume : Measure S)  =
      ∫ x in Metric.closedBall _ R, f x ∂volume := integral_subtype Metric.isClosed_closedBall.measurableSet f
  grind

/-- The regularized measures `DOZZ.regularizedGMC` obey exact affine scaling on compactly supported
chart tests at matching cutoffs. The scalar is independent and has the Gaussian law dictated by the
kernel constant. -/
theorem regularizedGMC_affine_cutoff_test_vector_law {m : ℕ} {a : ℂ} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hsourceCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R},
      ‖x.1‖ + Real.exp (-r) ≤ 1) (htargetCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R},
      ‖a + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1) (hsourceUnit : ∀ x ∈ Metric.closedBall (0 : ℂ) R, ‖x‖ ≤ 1) (htargetUnit : ∀ x ∈ Metric.closedBall a (c * R), ‖x‖ ≤ 1) (f : Fin m → BoundedContinuousFunction ℂ ℝ) (hf_nonneg : ∀ j x, 0 ≤ f j x) (hf_support : ∀ j, tsupport (f j) ⊆ Metric.closedBall a (c * R)) :
    Measure.map (fun ω j => ∫ x, f j x ∂regularizedGMC P Xc γ (r - Real.log c) ω) P =
      Measure.map (fun p  => fun j => c ^ 2 *
        Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) *
          ∫ x, f j (a + c • x) ∂regularizedGMC P Xc γ r p.1)
        (P.prod (gaussianReal 0 ⟨-Real.log c,
          neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc1)⟩)) := by
  classical
  let S := {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R}
  let ν : Measure S := localBallProbability R
  have hν : IsProbabilityMeasure ν := by
    simpa [ν] using (by
        let S := {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R}
        let : MeasureSpace S := Measure.Subtype.measureSpace
        have htotal : (volume : Measure S) Set.univ = ENNReal.ofReal R ^ 2 * (NNReal.pi : ℝ≥0∞) := by
          simp [Measure.Subtype.volume_univ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
        have hne : (volume : Measure S) Set.univ ≠ 0 := by
          rw [htotal]
          have hR' : ENNReal.ofReal R ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hR
          have hπ : (NNReal.pi : ℝ≥0∞) ≠ 0 := by
            grind [ENNReal.coe_ne_zero, NNReal.pi_pos]
          apply ne_of_gt <;> positivity
        have htop : (volume : Measure S) Set.univ ≠ ∞ := by
          rw [htotal]
          exact ENNReal.mul_ne_top (by simp) (by simp)
        refine ⟨?_⟩
        change (((volume : Measure S) Set.univ)⁻¹ • (volume : Measure S)) Set.univ = 1
        rw [Measure.smul_apply]
        exact ENNReal.inv_mul_cancel hne htop)
  let  := hν
  let  := hX.1
  let σ  := -Real.log c
  let G  := gaussianReal 0 ⟨σ,
    neg_nonneg.mpr (Real.log_nonpos (le_of_lt hc) hc1)⟩
  have hG : IsProbabilityMeasure G := by
    grind [ProbabilityTheory.instIsProbabilityMeasureGaussianReal]
  let z : S → ℂ := fun x => x.1
  let weight : Fin m → S → ℝ := fun j x => f j (a + c • x.1)
  let varianceBase : S → ℝ≥0 := fun x =>
    (gaussianVariance P fun ω => Xc ω x.1 r).toNNReal
  let varianceTotal : S → ℝ≥0 := fun x =>
    (gaussianVariance P fun ω => Xc ω (a + c • x.1) (r - Real.log c)).toNNReal
  let targetWick : Ω → Fin m → ℝ := fun ω j =>
    ∫ x, weight j x * Real.exp (γ * Xc ω (a + c • x.1) (r - Real.log c) -
      γ ^ 2 / 2 * (varianceTotal x : ℝ)) ∂ν
  let baseWick : Ω → Fin m → ℝ := fun ω j =>
    ∫ x, weight j x * Real.exp (γ * Xc ω x.1 r -
      γ ^ 2 / 2 * (varianceBase x : ℝ)) ∂ν
  let factor : Ω × ℝ → ℝ := fun p => Real.exp (γ * p.2 - γ ^ 2 / 2 * σ)
  let area  := (ENNReal.ofReal R ^ 2 * (NNReal.pi : ℝ≥0∞)).toReal
  let k  := c ^ 2 * area
  let A : (Fin m → ℝ) → Fin m → ℝ := fun v j => k * v j
  let targetVector : Ω → Fin m → ℝ := fun ω j =>
    ∫ x, f j x ∂regularizedGMC P Xc γ (r - Real.log c) ω
  let baseVector : Ω → Fin m → ℝ := fun ω j =>
    ∫ x, f j (a + c • x) ∂regularizedGMC P Xc γ r ω
  have himage : (fun x : ℂ => a + c • x) '' Metric.closedBall (0 : ℂ) R =
      Metric.closedBall a (c * R) := complex_affine_image_closedBall hc
  have hmapInj : Function.Injective (fun x : ℂ => a + c • x) := by
    intro x y hxy
    have hsmul  := add_left_cancel hxy
    exact (smul_right_injective ℂ hc.ne') hsmul
  have hfzeroTarget j  :=
    boundedContinuousFunction_eq_zero_off_tsupport_subset (hf_support j)
  have hfzeroBase j : ∀ x, x ∉ Metric.closedBall (0 : ℂ) R →
      f j (a + c • x) = 0 := by
    intro x hx
    apply hfzeroTarget j
    intro hy
    have hy' : a + c • x ∈ (fun y : ℂ => a + c • y) ''
        Metric.closedBall (0 : ℂ) R := by grind
    obtain ⟨y, hyball, hyEq⟩ := hy'
    have hxy : x = y := hmapInj (by grind)
    grind
  have hweightMeas : ∀ j, Measurable (weight j) := by
    fun_prop
  have hweightNonneg : ∀ j x, 0 ≤ weight j x := by
    grind
  have hweightInt : ∀ j, Integrable (weight j) ν := by
    intro j
    have hbound : ∀ x, ‖weight j x‖ ≤ ‖f j‖ := by
      intro x
      exact (f j).norm_coe_le_norm (a + c • x.1)
    refine (integrable_const ‖f j‖).mono' (by fun_prop) ?_
    exact Filter.Eventually.of_forall hbound
  have hvarBaseMeas : Measurable varianceBase := (measurable_real_toNNReal.comp
                                             (circleAverage_variance_measurable (P := P) Xc hXc.1 r)).comp
                                               (measurable_subtype_coe)
  have hvarTotalMeas : Measurable varianceTotal := (measurable_real_toNNReal.comp
                                               (circleAverage_variance_measurable (P := P) Xc hXc.1 (r - Real.log c))).comp
                                                 (by fun_prop)
  have hfieldBase : Measurable (fun p : Ω × S => Xc p.1 p.2.1 r) :=
    (hXc.1 r).comp (by
      dsimp [S]
      fun_prop : Measurable fun p : Ω × S => (p.1, p.2.1))
  have hfieldTotal : Measurable (fun p : Ω × S =>
      Xc p.1 (a + c • p.2.1) (r - Real.log c)) :=
    (hXc.1 (r - Real.log c)).comp (by
      dsimp [S]
      fun_prop : Measurable fun p : Ω × S => (p.1, a + c • p.2.1))
  have hvarianceBaseReal : Measurable (fun p : Ω × S =>
      (varianceBase p.2 : ℝ)) :=
    measurable_coe_nnreal_real.comp (hvarBaseMeas.comp measurable_snd)
  have hvarianceTotalReal : Measurable (fun p : Ω × S =>
      (varianceTotal p.2 : ℝ)) :=
    measurable_coe_nnreal_real.comp (hvarTotalMeas.comp measurable_snd)
  have hwickBaseMeas : Measurable (fun p : Ω × S => Real.exp
      (γ * Xc p.1 p.2.1 r - γ ^ 2 / 2 * (varianceBase p.2 : ℝ))) := Real.measurable_exp.comp
                                                                ((measurable_const.mul hfieldBase).sub (measurable_const.mul hvarianceBaseReal))
  have hwickTotalMeas : Measurable (fun p : Ω × S => Real.exp
      (γ * Xc p.1 (a + c • p.2.1) (r - Real.log c) -
        γ ^ 2 / 2 * (varianceTotal p.2 : ℝ))) := Real.measurable_exp.comp
                                             ((measurable_const.mul hfieldTotal).sub (measurable_const.mul hvarianceTotalReal))
  have htargetMeas : Measurable targetWick := by
    apply measurable_pi_iff.2
    intro j
    have hIntMeas : Measurable (fun p : Ω × S => weight j p.2 * Real.exp
        (γ * Xc p.1 (a + c • p.2.1) (r - Real.log c) -
          γ ^ 2 / 2 * (varianceTotal p.2 : ℝ))) := by
      fun_prop
    exact hIntMeas.stronglyMeasurable.integral_prod_right'.measurable
  have hbaseMeas : Measurable baseWick := by
    apply measurable_pi_iff.2
    intro j
    have hIntMeas : Measurable (fun p : Ω × S => weight j p.2 * Real.exp
        (γ * Xc p.1 p.2.1 r - γ ^ 2 / 2 * (varianceBase p.2 : ℝ))) := by
      fun_prop
    exact hIntMeas.stronglyMeasurable.integral_prod_right'.measurable
  have hfactorMeas : Measurable factor := by
    fun_prop
  have hAmeas : Measurable A := by
    fun_prop
  have hshiftMeas : Measurable (fun p  => fun j => factor p * baseWick p.1 j) := by
    fun_prop
  have hbaseVar x : (varianceBase x : ℝ) =
      gaussianVariance P (fun ω => Xc ω x.1 r) := Real.coe_toNNReal _
                                              (circleAverage_gaussian_law_and_variance_nonneg r x.1 hX hXc).2
  have htotalVar x : (varianceTotal x : ℝ) =
      gaussianVariance P (fun ω => Xc ω (a + c • x.1) (r - Real.log c)) := Real.coe_toNNReal _ (circleAverage_gaussian_law_and_variance_nonneg (r - Real.log c) (a + c • x.1) hX hXc).2
  have hz : Measurable z := by
    dsimp [z, S]
    fun_prop
  have hwick := circleAverage_affine_scaled_wick_integral_law (a := a) (c := c) (r := r) (γ := γ) hX hXc ν hc hc1 z hz hsourceCut htargetCut weight hweightMeas hweightNonneg hweightInt
  have htargetPoint ω j : targetVector ω j = A (targetWick ω) j := by
    have hlocal := regularizedGMC_test_integral_eq_local_wick hX hXc γ (r - Real.log c) Metric.isClosed_closedBall.measurableSet (by fun_prop) (htargetUnit) (hfzeroTarget j) ω
    let g : ℂ → ℝ := fun y => f j y * Real.exp
      (γ * Xc ω y (r - Real.log c) - γ ^ 2 / 2 *
        gaussianVariance P fun ω' => Xc ω' y (r - Real.log c))
    have hg : Measurable g := by
      exact (f j).continuous.measurable.mul <| Real.measurable_exp.comp
        ((measurable_const.mul ((hXc.1 (r - Real.log c)).comp (measurable_const.prodMk measurable_id))).sub (measurable_const.mul (circleAverage_variance_measurable  Xc hXc.1 (r - Real.log c))))
    have hchange := complex_integral_affine_restrict (K := (Metric.closedBall (0 : ℂ) R)) hc.ne' (by rw [himage]; exact Metric.isClosed_closedBall.measurableSet) hg
    have hnormed := localBallProbability_integral_mul_area (f := fun x => f j (a + c • x) * Real.exp
       (γ * Xc ω (a + c • x) (r - Real.log c) - γ ^ 2 / 2 *
         gaussianVariance P fun ω' => Xc ω' (a + c • x) (r - Real.log c))) hR
    have hrawWickEq : (∫ x , f j (a + c • x.1) * Real.exp
        (γ * Xc ω (a + c • x.1) (r - Real.log c) - γ ^ 2 / 2 *
          gaussianVariance P fun ω' => Xc ω' (a + c • x.1) (r - Real.log c)) ∂ν) =
        targetWick ω j := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp [targetWick, weight]
        simp_all
    grind
  have hbasePoint ω j : baseVector ω j = area * baseWick ω j := by
    change (∫ x, f j (a + c • x) ∂regularizedGMC P Xc γ r ω) = area * baseWick ω j
    rw [regularizedGMC_test_integral_eq_local_wick hX hXc γ r Metric.isClosed_closedBall.measurableSet (by fun_prop) (hsourceUnit) (hfzeroBase j) ω]
    exact (calc
      (∫ x in Metric.closedBall (0 : ℂ) R, f j (a + c • x) * Real.exp
          (γ * Xc ω x r - γ ^ 2 / 2 *
            gaussianVariance P fun ω' => Xc ω' x r) ∂volume) =
        area * baseWick ω j := by rw [localBallProbability_integral_mul_area  hR, show (∫ x , f j (a + c • x.1) * Real.exp
        (γ * Xc ω x.1 r - γ ^ 2 / 2 *
          gaussianVariance P fun ω' => Xc ω' x.1 r) ∂ν) = baseWick ω j by
                                      apply integral_congr_ae
                                      exact Filter.Eventually.of_forall fun x => by
                                        simp [weight, ← hbaseVar x]]
    )
  have hshift : (fun p  => A fun j => factor p * baseWick p.1 j) =
        (fun p => fun j => c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) *
          baseVector p.1 j) := by
    funext p j
    rw [(show ∀ p : Ω × ℝ,
      A (fun j => factor p * baseWick p.1 j) =
        (fun j => c ^ 2 * factor p * baseVector p.1 j) by
        intro p
        funext j
        rw [hbasePoint p.1 j]
        ring) p]
  change Measure.map targetVector P =
    Measure.map (fun p : Ω × ℝ => fun j =>
      c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) * baseVector p.1 j)
      (P.prod G)
  rw [show targetVector = fun ω => A (targetWick ω) by
      funext ω j
      exact htargetPoint ω j]
  change Measure.map (A ∘ targetWick) P = _
  rw [← (Measure.map_map hAmeas htargetMeas), show Measure.map targetWick P = Measure.map
      (fun p  => fun j => factor p * baseWick p.1 j) (P.prod G) by assumption, (Measure.map_map hAmeas hshiftMeas)]
  change Measure.map
      (fun p : Ω × ℝ => A fun j => factor p * baseWick p.1 j) (P.prod G) = _
  grind

end DOZZ.Proofs
