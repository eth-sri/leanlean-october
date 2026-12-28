module

public import DOZZ.GMC.Construction.GMCGeneralTilt
import DOZZ.GMC.SharpMoments.PaleyZygmund
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.GiryMonad
public import DOZZ.GMC.Construction.CircleAverageL2Limit
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GFFStructure.DirichletCircleLimits
public import DOZZ.GFFStructure.DirichletCircleVersion
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.Construction.CircleAverageJointVersion
public import DOZZ.GMC.Construction.CircleAverageL2Geometry
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {Xc : Ω → ℂ → ℝ → ℝ} (γ : ℝ) (hXc : IsCircleAverage P X Xc) {M : Ω → Measure ℂ}
  (f : BoundedContinuousFunction ℂ ℝ)

include hX hXc in
/-- A bounded-continuous test integral of an `IsGMCOf` limit has a raw-measurable version when its
cutoff random measures are raw-measurable. The version is the limit of measurable proxies for a
subsequence of cutoff integrals. -/
theorem equatorGFF_GMC_testIntegral_raw_measurable_version (hconv : ∀ f : BoundedContinuousFunction ℂ ℝ,
      TendstoInMeasure P
        (fun r ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) atTop
        (fun ω => ∫ x, f x ∂M ω)) (hCut : ∀ r,
      Measurable[equatorGFFRawDistributionSigma X]
        (fun ω => regularizedGMC P Xc γ r ω)) :
    ∃ g : Ω → ℝ,
      Measurable[equatorGFFRawDistributionSigma X] g ∧
      (fun ω => ∫ x, f x ∂M ω) =ᵐ[P] g := by
  obtain ⟨ns, hns, hnsAE⟩ := ((hconv f).comp tendsto_natCast_atTop_atTop).exists_seq_tendsto_ae
  have hseq n : ∃ g ,
      Measurable[equatorGFFRawDistributionSigma X] g ∧
      (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ (ns n) ω) =ᵐ[P] g := by
    let μ  :=  regularizedGMC P Xc γ  ↑(ns n)  
    let pos (ω : Ω) := ∫⁻ x,  f.nnrealPart x  ∂μ ω
    let neg (ω : Ω) := ∫⁻ x,  (-f).nnrealPart x  ∂μ ω
    have hproxy : Measurable[equatorGFFRawDistributionSigma X]
         fun ω => (pos ω).toReal - (neg ω).toReal  := by
      fun_prop
    have heq :
        (fun ω => ∫ x, f x ∂μ ω) =ᵐ[P]
          fun ω => (pos ω).toReal - (neg ω).toReal := by
      filter_upwards [ regularizedGMC_finite_ae P X hX Xc hXc γ  ↑(ns n)  ] with ω hω
      rw [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub (μ := μ ω) f, ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral .., ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral ..]
    grind
  choose g hgmeas hgae using hseq
  let gLim (ω : Ω) := limUnder atTop fun n => g n ω
  have hgLim : Measurable[equatorGFFRawDistributionSigma X] gLim := by
    let  := equatorGFFRawDistributionSigma X
    exact (StronglyMeasurable.limUnder 
       fun n => (hgmeas n).stronglyMeasurable ).measurable
  have hEq : (fun ω => ∫ x, f x ∂M ω) =ᵐ[P] gLim := by
    filter_upwards [hnsAE,  ae_all_iff.mpr hgae ] with ω hω hωeq
    exact (hω.congr' (Filter.Eventually.of_forall hωeq)).limUnder_eq.symm
  grind

/-- A canonical circle witness with raw-joint measurability at each fixed radius. -/
theorem exists_raw_equatorGFF_circle_average_witness {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) :
    ∃ Xc , IsCircleAverage P X Xc ∧
      ∀ r, Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)]
         fun p  => Xc p.1 p.2 r  := by
  let _  := hX.1
  obtain ⟨f, W, Y, hgap, hcross, hW, hY, hproc, hmean, hcov⟩ :=
    exists_equatorGFF_circle_L2_geometry hX
  have hmeas p  := (hY p).2.1
  have hmem p  := (hY p).2.2.1
  have hmod r := exists_continuous_circleL2_modification_at_radius hmeas hmem hproc hmean hcov r
  choose Z hZmeas hZcont hZeq using hmod
  have hjoint r := exists_raw_joint_continuous_modification P
    _
    _ (ae_of_all P (hZcont r))
    fun x => ⟨Y _, (hY _).1, (hZeq ..).symm⟩
  choose G hGjoint hGae using hjoint
  let Xc : Ω → ℂ → ℝ → ℝ := fun ω x r => G r ω x
  have hm0 : equatorGFFRawDistributionSigma X ≤ mΩ := (measurable_pi_iff.mpr fun g => (hX.2 g).1).comap_le
  have hprod : (equatorGFFRawDistributionSigma X).prod (borel ℂ) ≤ mΩ.prod (borel ℂ) := by
    rw [MeasurableSpace.prod, MeasurableSpace.prod]
    gcongr
  have hmeasXc r  :=
    (hGjoint r).mono hprod le_rfl
  have hXcY x r : (fun ω => Xc ω x r) =ᵐ[P]  Y (x, r)  := by
    filter_upwards [hGae r, hZeq r x] with ω hG hZ
    grind
  refine ⟨Xc, ?_, hGjoint⟩
  refine ⟨hmeasXc, fun x r =>  MemLp.ae_eq (hXcY ..).symm (hmem _) , ?_⟩
  · intro x r g hg
    let p  := (x, r)
    exact tendsto_eLpNorm_sub_of_L2_versions (fun n => (equatorGFF_test_memLp X hX _).coeFn_toLp.symm) ((hXcY x r).trans (hY p).2.2.2.1) (equatorGFF_testL2_tendsto_to_circle_limit hX (hgap p) (hW p) hg)

include hX hXc

/-- Raw-joint measurability of a circle field makes each cutoff measure raw measurable. -/
theorem regularizedGMC_raw_measurable_of_joint {r : ℝ} (hRaw : Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)]
       fun p  => Xc p.1 p.2 r ) :
    Measurable[equatorGFFRawDistributionSigma X]
       fun ω => regularizedGMC P Xc γ r ω  := by
  classical
  let _  := hX.1
  have hVmeas : Measurable  fun x  => ∫ ω, Xc ω x r ^ 2 ∂P  := (show Measurable _ by
                                                             have hbase  :=
                                                               (hXc.1 r).comp measurable_swap
                                                             change Measurable fun p : ℂ × Ω => _ ^ 2
                                                             rw [show (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) =
                                                                 fun p => Xc p.2 p.1 r * Xc p.2 p.1 r by grind]
                                                             exact hbase.mul hbase).stronglyMeasurable.integral_prod_right.measurable
  let V (x : ℂ) := ∫ ω, Xc ω x r ^ 2 ∂P
  let density : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  refine @Measure.measurable_of_measurable_coe ℂ Ω _
    _ _ ?_
  intro A hA
  let G (p : Ω × ℂ) := if p.2 ∈ A then density p else 0
  have hG : Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)] G :=
    Measurable.ite (hA.preimage measurable_snd) (by
      have hnorm : Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)]
           fun p : _ => normPlus p.2  := (show Measurable  fun x : ℂ => normPlus x  by
          unfold normPlus
          fun_prop).comp measurable_snd
      have hvariance : Measurable[(equatorGFFRawDistributionSigma X).prod (borel ℂ)]
           fun p : _ => V p.2  := (show Measurable V by assumption).comp measurable_snd
      measurability) measurable_const
  have hsection ω :
       ∫⁻ x in A, density (ω, x) ∂volume  = ∫⁻ x, G (ω, x) ∂volume := by
    rw [← lintegral_indicator hA]
    rfl
  have hEval : (fun ω => regularizedGMC P Xc γ r ω A) =
      fun ω => ∫⁻ x, G (ω, x) ∂volume := by
    funext ω
    change  volume.withDensity (fun x => ENNReal.ofReal
      (Real.exp (_ - _ / 2 * V x) * _ ^ (-4 : ℝ))) A  = _
    rw [withDensity_apply _ hA]
    exact hsection ω
  measurability

omit hXc

/-- Every bounded-continuous test integral of an `IsGMCOf` limit has a raw-measurable proxy. -/
theorem equatorGFF_GMC_testIntegral_raw_measurable_version_of_IsGMCOf (hM : IsGMCOf P X γ M) :
    ∃ g : Ω → ℝ,
      Measurable[equatorGFFRawDistributionSigma X] g ∧
      (fun ω => ∫ x, f x ∂M ω) =ᵐ[P] g := by
  rcases hM with ⟨_, XcOld, hXcOld, hconvOld⟩
  obtain ⟨Xc, hXc, hRaw⟩ := exists_raw_equatorGFF_circle_average_witness hX
  have hCut r  :=
    regularizedGMC_raw_measurable_of_joint hX γ hXc (hRaw r)
  exact equatorGFF_GMC_testIntegral_raw_measurable_version hX γ hXc f (by
      intro f
      have hEq r :
          (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) =ᵐ[P]
            fun ω => ∫ x, f x ∂regularizedGMC P XcOld γ r ω := by
        filter_upwards [regularizedGMC_ae_eq_of_circleAverage P hX r γ hXc hXcOld] with ω hω
        grind
      exact TendstoInMeasure.congr (fun r => (hEq r).symm)
        (by simp) (hconvOld f)) hCut

end DOZZ.Proofs
