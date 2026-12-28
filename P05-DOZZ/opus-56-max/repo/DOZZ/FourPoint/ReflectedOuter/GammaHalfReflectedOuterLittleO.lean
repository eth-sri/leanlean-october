module

public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.Brownian.ReflectionJointInputLaw
import Mathlib.Tactic
public import DOZZ.FourPoint.ReflectedOuter.ZeroMassRelations
import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Brownian.Reflection.Moments
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import DOZZ.FourPoint.Dual.SourceRadialMoments
public import DOZZ.FourPoint.Reflected.SourceRadialMoments
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Dual.LeadingRadialMoment
public import DOZZ.FourPoint.Dual.SourceParetoIncrement
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Brownian.Lateral.ReflectionJointLaw
public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.FourPoint.Reflected.AnnularLower
import DOZZ.FourPoint.Dual.FullSeparatedLimit
import DOZZ.FourPoint.Dual.SourceDecouplingBound
import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.FourPoint.Reflected.CopiedRadialPlane
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
public import DOZZ.FourPoint.Reflected.SourceParetoWeights
import DOZZ.Correlations.Tails.OffCenterMultiplier
import DOZZ.Correlations.Tails.ParameterMassMeasurability
public import DOZZ.Correlations.Tails.ExponentialParameterTest
public import DOZZ.FourPoint.ReflectedOuter.DeletedDisk
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.FourPoint.ReflectedOuter.MassPerturbation
public import DOZZ.FourPoint.Reflected.ChargeShift
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.FourPoint.Reflected.SpatialBoundary
public import DOZZ.FourPoint.ReflectedOuter.ZeroMass
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.SharpMoments.SeibergMoment

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {γ : ℝ}
  {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ} (hγ : 0 < γ) (hc : IsCircleAverage P X Xc)
  (hγ₂ : γ < 2) (hX : IsEquatorGFF P X) {α₁ α₂ α₃ p : ℝ} (c : ℝ) {ξ : ℝ} (hM : IsGMCOf P X γ M)
  {h : ℝ} (c₀ : ℝ) (hreflect : Q γ-α₁ < γ/2) (hp : 0 < p) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ)
  (hh : 0 ≤ h) (hα₃ : α₃ < Q γ) (hs : 2*Q γ+2/γ < α₁+α₂+α₃) (hξ : 0 < ξ)
  (hshifted : 2*Q γ-α₁-2/γ < Q γ) (hslack : (4/γ)*(Q γ-α₁) < 2+γ*(Q γ-α₁)-γ^2/2) (hξ1 : ξ < 1)
  {B : Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ} {z : ℂ}
  (hData : IsReflectionData P γ α₁ B Z) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1)

include hγ hc hγ₂ hX hM hreflect hα₁ hα₂ hh hα₃ hξ hξ1 hData

include hp hz0 hz1 hz in
/-- All random moment and measurability hypotheses of the Pareto product estimate are proved
from the supplied field/chaos and reflection data. Its two scalar factors are the actual leading
charge-shift moment and first-order freezing moment. -/
theorem dual_source_pareto_cut_increment_error :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := dual_radial_scale γ ν h Xc z
    let S := fun ω => (twoSidedReflectionCutMass γ c B Z ω).toReal
    let E := fun v : Ω × Ω => ∫ w,
      ((A v.1+b v.1*S v.2*w)^(-p)-(A v.1)^(-p)) ∂paretoMeasure 1 a
    let L := (∫⁻ ω, ENNReal.ofReal ((b ω)^a)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
    let F := (∫⁻ ω, ENNReal.ofReal (b ω)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
    Integrable E (P.prod P) ∧
      |(∫ v, E v ∂P.prod P)-(a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        L*(∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω ^a ∂P).toReal| ≤
      (a*p/(1-a))*F*(∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω ∂P).toReal := by
  let _  := hX.1
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := dual_radial_scale γ ν h Xc z
  let S := fun ω => (twoSidedReflectionCutMass γ c B Z ω).toReal
  have hν : 0 < ν := sub_pos.mpr hα₁
  have ha : 0 < a := div_pos (mul_pos (by norm_num) hν) hγ
  have ha1 : a < 1 := by
    bound
  have h4 : 1 < 4/γ^2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith only [hγ,hγ₂]
  have hS1 := DOZZ.Proofs.reflected_reflection_cut_real_moment γ c (q := 1) hα₁ hData (by norm_num) h4
  have hSa := DOZZ.Proofs.reflected_reflection_cut_real_moment γ c (q := a) hα₁ hData ha.le (ha1.trans h4)
  have hbp ω : 0 < b ω := by
    dsimp only [b,dual_radial_scale]
    positivity
  obtain ⟨hAp,hF0,hF1⟩ := dual_source_pareto_weights_integrable γ hX hγ hγ₂ α₁ ν hp hM α₂ h α₃ z hz0 hh hξ hα₂ hα₃ hc hν hξ1 hα₁ hz1 hz
  have hhpareto := reflected_pareto_product_increment_error p a ha hp ha1 hAp (ae_of_all P hbp) ((show ∀ᵐ ω ∂P, 0 < twoSidedReflectionCutMass γ c B Z ω ∧ twoSidedReflectionCutMass γ c B Z ω < ⊤ by
      have hZ := hData.2.1
      have hBm := conditionedPair_aemeasurable hData.1
      have hZm := hZ.2.2.2.1
      have hm := twoSidedReflectionCutMass_aemeasurable B Z γ c hBm hZm hZ.2.2.2.2.1
      have hi : IndepFun (fun ω => (B ω).1) Z P :=
        hData.2.2.comp₀ hBm hZm measurable_fst.aemeasurable measurable_id.aemeasurable
      obtain ⟨C, hC, hb⟩ := initialUnitBlockMass_inverse_moment_le (Q γ-α₁) hγ hZm hZ.2.2.2.2.1 zero_lt_one
      have hbound := hb (Q γ-α₁) le_rfl (fun ω => (B ω).1) hData.1.1 hi
      have hblock : (∫⁻ ω, initialUnitBlockMass γ (B ω).1 (Z ω)^(-(1 : ℝ)) ∂P) < ⊤ :=
        hbound.trans_lt (ENNReal.mul_lt_top hC
          (lateralGMC_unit_inverse_moment_lt_top hZ 1 zero_lt_one))
      have hInv : (∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^(-(1 : ℝ)) ∂P) < ⊤ :=
        lt_of_le_of_lt (lintegral_mono fun ω => by
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
            (initialUnitBlockMass_le_cutMass B Z ω γ c) (by norm_num : (0 : ℝ) ≤ 1))) hblock
      filter_upwards [ae_lt_top' (hm.pow_const (-(1 : ℝ))) hInv.ne,
        reflected_reflection_mass_positive_finite_ae γ hγ hγ₂ hα₁ hData] with ω hInv hfull
      constructor
      · apply pos_iff_ne_zero.mpr
        intro he
        rw [he, ENNReal.zero_rpow_of_neg (by norm_num : -(1 : ℝ) < 0)] at hInv
        exact lt_irrefl _ hInv
      · exact (twoSidedReflectionCutMass_le_mass B Z ω γ c).trans_lt hfull.2).mono
                             fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne) hF0 hF1 hSa.1 (by simpa using hS1.1) ((dual_outerMass_measure_measurable γ α₁ z α₂ α₃ ξ).comp_aemeasurable
       (equatorGFF_GMC_aemeasurable hX hγ hγ₂ hM)).ennreal_toReal ((((hc.2.1 0 _).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp) (twoSidedReflectionCutMass_aemeasurable B Z γ c (conditionedPair_aemeasurable hData.1) hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1).ennreal_toReal
  rw [show  ∫ ω,  A ω ^(-p)*(b ω/A ω)^a ∂P  =
      (∫⁻ ω, ENNReal.ofReal ( b ω ^a)*
        dualOuterMass γ α₁ α₂ α₃ _ z ξ ^(-(p+a)) ∂P).toReal by
      rw [integral_congr_ae (hAp.mono fun ω hω =>
        (reflected_pareto_parameter_weights p a hω (hbp ω).le).1)]
      simpa only [show -(p+a) = -p-a by ring] using (dual_radial_scale_real_expectation ν hX hγ hγ₂ hM hc a α₁ α₂ α₃ _ hh hξ hξ1 (add_pos hp ha).le hz0 hz).2,show  ∫ ω,  A ω ^(-p)*(b ω/A ω) ∂P  =
      (∫⁻ ω, ENNReal.ofReal (b ω)*
        dualOuterMass γ α₁ α₂ α₃ _ z ξ ^(-(p+1)) ∂P).toReal by
      rw [integral_congr_ae (hAp.mono fun ω hω =>
        (reflected_pareto_parameter_weights p a hω (hbp ω).le).2)]
      simpa only [Real.rpow_one,show -(p+1) = -p-1 by ring] using (dual_radial_scale_real_expectation ν hX hγ hγ₂ hM hc 1 α₁ α₂ α₃ (p+1) hh hξ hξ1 (by positivity) hz0 hz).2,hSa.2] at hhpareto
  have hS1eq :  ∫ ω, S ω ∂P  = (∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω ∂P).toReal := by
    simpa using hS1.2
  grind

include hs hshifted hslack

/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem dual_source_pareto_cut_increment_tendsto :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let D := fun z  => ∫ v ,  ∫ w,
       ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ ν h Xc z v.1*(twoSidedReflectionCutMass γ c₀ B Z v.2).toReal*w)^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)  ∂paretoMeasure 1 a  ∂P.prod P
    Tendsto (fun z => D z/‖z‖^( 4/γ *ν)) (𝓝[≠] 0)
      (𝓝 ( a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionCutMass γ c₀ B Z ω ^a ∂P).toReal)) := by
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
  let κ :=  4/γ *ν
  let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
  let S := (∫⁻ ω, twoSidedReflectionCutMass γ c₀ B Z ω ^a ∂P).toReal
  let L z := (∫⁻ ω, ENNReal.ofReal
( dual_radial_scale γ ν h Xc z ω ^a)*
dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
  let F z := (∫⁻ ω, ENNReal.ofReal (dual_radial_scale γ ν h Xc z ω)*
dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
  have hp : 0 < p := div_pos (by linarith) hγ
  let Λ := (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal
  have hsmall : ∀ᶠ z  in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ z ≠ 1 ∧ ‖z‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, ((continuous_norm.tendsto _).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz hzn
    have hz1 : z ≠ 1 := by intro he; simp [he] at hzn
    grind
  have ht := (show Tendsto (fun z  => ((fun z  => ∫ v ,  ∫ w,
                             ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
                              dual_radial_scale γ ν h Xc z v.1*(twoSidedReflectionCutMass γ c₀ B Z v.2).toReal*w)^(-p)-
                              (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)  ∂paretoMeasure 1 a  ∂P.prod P) z-c*L z*S)/‖z‖^κ) _ (𝓝 0) by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero' (Filter.Eventually.of_forall fun z => norm_nonneg _) ?_ (by simpa using (show Tendsto (fun z  => F z/‖z‖^κ) (𝓝[≠] (0 : ℂ)) (𝓝 0) by
                                                                          apply (dual_radial_first_order_littleO γ hX hγ hγ₂ α₁ hM α₂ h α₃ hh (p+1) hξ (by positivity) hc hξ1 hslack).congr'
                                                                          filter_upwards [self_mem_nhdsWithin] with z hz
                                                                          grind [dual_radial_scale_eq_restart]).const_mul ( a*p/(1-a) *(∫⁻ ω, twoSidedReflectionCutMass γ c₀ B Z ω ∂P).toReal))
      filter_upwards [ by
          filter_upwards [hsmall] with z hz
          exact (dual_source_pareto_cut_increment_error hγ hc hγ₂ hX c₀ hM hreflect hp hα₁ hα₂ hh hα₃ hξ hξ1 hData hz.1 hz.2.1 hz.2.2).2 ] with z hz
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
      have hh := div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg z) κ)
      grind).add (((show Tendsto (fun z  => L z/‖z‖^κ) _ (𝓝 Λ) by
      simpa only [show α₁+2*ν-2/γ = 2*Q γ-α₁-2/γ by ring] using dual_leading_radial_moment_toReal_tendsto γ ν Xc h hX hγ hγ₂ hM hc α₁ hh hξ hξ1 (by positivity) (by linarith) hα₂ hα₃).const_mul c).mul_const S)
  grind

/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem dual_source_cut_maximum_increment_tendsto :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let D := fun z  => ∫ v ,
       ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ ν h Xc z v.1*(Real.exp (γ*v.2.1)*(twoSidedReflectionCutMass γ c₀ B Z v.2.2).toReal))^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p) 
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)
    Tendsto (fun z => D z/‖z‖^( 4/γ *ν)) (𝓝[≠] 0)
      (𝓝 ( a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionCutMass γ c₀ B Z ω ^a ∂P).toReal)) := by
  have hp : 0 <  (α₁+α₂+α₃-2/γ-2*Q γ)/γ  := div_pos (by linarith) hγ
  obtain ⟨A, _, hA, _, hB, _, _, _, _, _⟩ :=
    equatorGFF_lateral_GMC_decomposition hX hγ hγ₂ hM
  apply (dual_source_pareto_cut_increment_tendsto hγ hc hγ₂ hX hM c₀ hreflect hα₁ hα₂ hh hα₃ hs hξ hshifted hslack hξ1 hData).congr'
  filter_upwards [self_mem_nhdsWithin, ((continuous_norm.tendsto _).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
    with z hz0 hz
  have hz1 : z ≠ 1 := by intro he; simp [he] at hz
  have he := dual_source_fixed_maximum_increment_eq_pareto hX hγ₂ hM hc hγ hα₁ hα₂ hα₃ hh (radialPositiveHalf_map_isBrownian hA hB) hp hξ hξ1 hz0 hz1 hz.le (twoSidedReflectionCutMass_aemeasurable B Z γ c₀ (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1).ennreal_toReal (by simp) (dual_source_pareto_cut_increment_error hγ hc hγ₂ hX c₀ hM hreflect hp hα₁ hα₂ hh hα₃ hξ hξ1 hData hz0 hz1 hz.le).1
  grind

omit hreflect hh hData hs hshifted hslack

/-- The supplied chaos admits independent lateral copies whose actual signed separated-mass
error is little-o at every exponent below `ξ`. Their radial removal and independence are
proved on the same eventual family of source carriers. The joint law retains the full
radial path, including the future increment and terminal likelihood simultaneously. -/
theorem dual_full_copied_path_law_carrier (hm : Measurable  fun v : Ω ×  ℂ × ℝ  => Xc v.1 v.2.1 v.2.2 ) (hcont : ∀ᵐ ω ∂P, Continuous  fun v : ℂ × ℝ => Xc ω v.1 v.2 ) {q κ : ℝ} (hq : 0 < q) (hβ : γ*α₁ < 4) (hslack : κ < (1-ξ)*(4-γ*α₁)) (hκ : κ < ξ) :
    ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧
      (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧
      N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
      (∀ β₁ β₂ β₃ ξ' , ∀ z , ‖z‖ < ‖z‖^(1-ξ') →
        P.map (fun ω => (originRadialPath Xc ω,
          dualOuterMass γ β₁ β₂ β₃ (M ω) z ξ')) =
          (P.prod P).map  fun ω  =>
            (originRadialPath Xc ω.1,
              ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ')),
                ENNReal.ofReal (dualFusionKernel γ β₁ β₂ β₃ z x)*
                  ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x)
                    ∂N ω.2) ) ∧
      Tendsto (fun z  =>
        ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ∂P).toReal-
         (dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ q z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal)/‖z‖^κ)
        (𝓝[≠] 0) (𝓝 0) := by
  let _  := hX.1
  obtain ⟨N, hNm, hi, hfin, heq, hlaw⟩ := (show ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧ (∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N ω K < ⊤) ∧ N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) ∧ ∀ α₁ α₂ α₃ ξ : ℝ, ∀ z : ℂ, ‖z‖ < ‖z‖^(1-ξ) → P.map (fun ω => (originRadialPath Xc ω, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ)) = (P.prod P).map (fun ω : Ω × Ω => (originRadialPath Xc ω.1, ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)), ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)* ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2)) by
      let _  := hX.1
      obtain ⟨N, hNm, hi, hfin, heq, _, hwhole⟩ := reflected_copied_radial_plane_observable hX hc hm hcont hγ hγ₂ hM
      refine ⟨N, hNm, hi, hfin, heq, ?_⟩
      intro α₁ α₂ α₃ ξ z hz
      let U := reflected_outerRegion (‖z‖^(1-ξ))
      let k x := ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)
      let f := U.indicator k
      have hU : MeasurableSet U := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (by measurability)
      have hU0 : U ⊆ ({0})ᶜ := fun x hx hx0 => hx.2 (by grind)
      have hf  := (dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal.indicator hU
      have hint (μ : Measure ℂ) :  ∫⁻ x in ({0})ᶜ, f x ∂μ  = ∫⁻ x in U, k x ∂μ := by
        rw [setLIntegral_indicator hU, inter_eq_left.mpr hU0]
      have he : (fun ω => ∫⁻ x in ({0})ᶜ, f x ∂M ω) =ᵐ[P]
           fun ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ  := by
        filter_upwards [dual_source_outerMass_eq_comparison_region α₁ α₂ hγ₂ α₃ hz hX hγ hM] with ω hω
        rw [hint]
        exact hω.symm
      have hl : P.map (fun ω => (((originRadialPath Xc) : Ω → TwoSidedPath) ω, ∫⁻ x in ({0} : Set ℂ)ᶜ, f x ∂M ω)) = (P.prod P).map (fun ω : Ω × Ω => (((originRadialPath Xc) : Ω → TwoSidedPath) ω.1, ∫⁻ x in ({0} : Set ℂ)ᶜ, f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ (((originRadialPath Xc) : Ω → TwoSidedPath) ω.1) x) ∂N ω.2)) := by
          have hA := (originRadialPath_aemeasurable hc hcont)
          have hmass := (((dual_outerMass_measure_measurable γ α₁ z α₂ α₃ ξ).comp_aemeasurable (equatorGFF_GMC_aemeasurable hX hγ hγ₂ hM)).congr he.symm)
          let F := fun p : TwoSidedPath × Ω => ∫⁻ x in ({0} : Set ℂ)ᶜ,
            f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2
          have hFm : Measurable F := reflected_chart_parameter_mass_measurable isClosed_singleton.isOpen_compl hNm hfin ((hf.comp measurable_snd).mul (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)
          have hpack : AEMeasurable (fun ω : Ω × Ω => (((originRadialPath Xc) : Ω → TwoSidedPath) ω.1, F (((originRadialPath Xc) : Ω → TwoSidedPath) ω.1,ω.2))) (P.prod P) :=
            hA.comp_fst.prodMk (by fun_prop)
          apply Measure.ext
          intro S hS
          let G : TwoSidedPath × ℝ≥0∞ → ℝ≥0∞ := S.indicator fun _ => 1
          have hG : Measurable G := measurable_const.indicator hS
          have he := (hwhole f hf) G hG
          rw [← lintegral_map' hG.aemeasurable (hA.prodMk hmass), ← lintegral_map' hG.aemeasurable hpack] at he
          grind [lintegral_indicator, setLIntegral_one]
      rw [Measure.map_congr (he.mono fun ω hω => Prod.ext rfl hω : (fun ω => (originRadialPath Xc ω, ∫⁻ x in ({0} : Set ℂ)ᶜ, f x ∂M ω)) =ᵐ[P]
           fun ω => (originRadialPath Xc ω, dualOuterMass γ α₁ α₂ α₃ _ z ξ) )] at hl
      have hcopied (a : TwoSidedPath) (μ : Measure ℂ) :
           ∫⁻ x in ({0})ᶜ, f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ  =
          ∫⁻ x in U, k x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ := by
        rw [show (fun x => f x*ENNReal.ofReal _) =
            U.indicator  fun x => k x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)  by
            funext x
            by_cases hx : x ∈ U <;> simp [f, hx], setLIntegral_indicator hU, inter_eq_left.mpr hU0]
      simpa only [hcopied] using hl)
  obtain ⟨N₀, _, _, _, heq₀, ht⟩ := (show ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧ (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧ N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) ∧ Tendsto (fun z  => ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ∂P).toReal- (dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ q z (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal)/‖z‖^κ) (𝓝[≠] (0 : ℂ)) (𝓝 0) by
      let _  := hX.1
      obtain ⟨N, hNm, hi, hfin, heq, _, _⟩ := reflected_copied_radial_plane_observable hX hc hm hcont hγ hγ₂ hM
      obtain ⟨Nz, hNz, ht⟩ := (show ∃ N : ℂ → Ω → Measure ℂ, (∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), Measurable (N z) ∧ IndepFun (originRadialPath Xc) (N z) P ∧ (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N z ω K < ⊤) ∧ N z =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω)))) ∧ Tendsto (fun z  => ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ∂P).toReal- (dualCopiedSeparatedInverseMoment P Xc (N z) γ α₁ α₂ α₃ q z (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal)/‖z‖^κ) (𝓝[≠] (0 : ℂ)) (𝓝 0) by
          obtain ⟨N, hN, hcopy⟩ := (show ∃ N : ℂ → Ω → Measure ℂ, (∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), Measurable (N z) ∧ IndepFun (originRadialPath Xc) (N z) P ∧ (∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N z ω K < ⊤) ∧ N z =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω)))) ∧ Tendsto (fun z : ℂ => ((dualSeparatedInverseMoment P M γ α₁ α₂ α₃ q z (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal- (dualCopiedSeparatedInverseMoment P Xc (N z) γ α₁ α₂ α₃ q z (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal)/‖z‖^κ) (𝓝[≠] (0 : ℂ)) (𝓝 0) by
              classical
              obtain ⟨C, hC, hbound⟩ := dual_source_decoupling_bound hX hc γ hγ hγ₂ α₁ α₂ hM α₃ hq hm hcont
              let s := fun z : ℂ => Real.exp (-h)*‖z‖
              let r := fun z : ℂ => ‖z‖^(1-ξ)
              let d := 3*γ^2/2*(q^2+q)
              let valid := fun z  => ‖z‖ ≤ 1 ∧ 0 < s z ∧ 0 < r z ∧ r z ≤ 1 ∧
                s z/r z ≤ 1/2 ∧ d*(s z/r z) ≤ 1
              let PropN z (N : Ω → Measure ℂ) := Measurable N ∧
         IndepFun (originRadialPath Xc) N P ∧
         (∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N ω K < ⊤) ∧
         N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
         |(dualSeparatedInverseMoment P M γ α₁ α₂ α₃ q z (s z) (r z)).toReal-
           (dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ q z (s z) (r z)).toReal| ≤ C*(s z/r z)
              have hex (z : ℂ) : ∃ N : Ω → Measure ℂ, valid z → PropN z N := by
                by_cases hv : valid z
                · grind
                simp_all
              choose N hN using hex
              have hn : Tendsto (fun z  => ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
                simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
              have hpow (v : ℝ) (hv : 0 < v) : Tendsto (fun z  => ‖z‖^v) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
                simpa only [Function.comp_def, Real.zero_rpow hv.ne'] using
                  ((Real.continuous_rpow_const hv.le).tendsto _).comp hn
              have hratio : Tendsto (fun z  => s z/r z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
                have ht := (hpow ξ hξ).const_mul (Real.exp (-h))
                simp at ht
                apply ht.congr'
                filter_upwards [self_mem_nhdsWithin] with z hz
                exact (dual_restart_radius_ratio z hz h ξ).symm
              have hdlim := hratio.const_mul d
              simp at hdlim
              have hv : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), valid z := by
                filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds zero_lt_one),
                  (hpow (1-ξ) (sub_pos.mpr hξ1)).eventually (gt_mem_nhds zero_lt_one),
                  hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
                  hdlim.eventually (gt_mem_nhds zero_lt_one)] with z hz hz1 hr1 hsep ht1
                exact ⟨hz1.le, mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz),
                  Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _, hr1.le, hsep.le, ht1.le⟩
              refine ⟨N, ?_, ?_⟩
              · filter_upwards [hv] with z hz
                have hh := hN z hz
                exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
              let f := fun z : ℂ => (dualSeparatedInverseMoment P M γ α₁ α₂ α₃ q z (s z) (r z)).toReal-
                (dualCopiedSeparatedInverseMoment P Xc (N z) γ α₁ α₂ α₃ q z (s z) (r z)).toReal
              have hb : ∀ᶠ z  in 𝓝[≠] (0 : ℂ), ‖(f z : ℂ)‖ ≤
                  (C*Real.exp (-h))*‖z‖^ξ := by
                filter_upwards [hv, self_mem_nhdsWithin] with z hz hz0
                rw [Complex.norm_real, Real.norm_eq_abs]
                grind [dual_restart_radius_ratio, mul_assoc]
              exact (isComplexLittleOAtZero_ofReal_iff (κ := κ) f).mp
                (isComplexLittleOAtZero_of_norm_le_power hκ hb))
          refine ⟨N, hN, ?_⟩
          have ht := (dual_full_separated_inverse_littleO γ hX hγ hγ₂ hM h hq hα₁ hα₂ hα₃ hβ hξ hξ1 hslack).add hcopy
          grind)
      refine ⟨N, hNm, hi, hfin, heq, ?_⟩
      apply ht.congr'
      filter_upwards [hNz] with z hz
      have he := dual_copied_inverse_moment_congr γ α₂ z (originRadialPath_aemeasurable hc hcont) (hz.2.2.2.trans heq.symm) α₁ α₃ q (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))
      grind)
  refine ⟨N, hNm, hi, hfin, heq, hlaw, ?_⟩
  apply ht.congr
  intro z
  have he := dual_copied_inverse_moment_congr γ α₂ z (originRadialPath_aemeasurable hc hcont) (heq₀.trans heq.symm) α₁ α₃ q (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))
  grind

omit hc hα₁ hξ hξ1

include hp

omit hγ hγ₂ hX hM hα₂ hα₃ in
/-- Integrating the Williams cut sandwich preserves its signs. The bounded maximum costs
only the already controlled first-order retained moment times the full reflection moment. -/
theorem dual_williams_increment_expectation_sandwich {Λ : Type*} [MeasurableSpace Λ] {R : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] (hγ : 0 ≤ γ) {A b : Ω → ℝ} {m J Jc j : Λ → ℝ} (hA : ∀ᵐ ω ∂P, 0 < A ω) (hb : ∀ᵐ ω ∂P, 0 ≤ b ω) (hcut : ∀ᵐ v ∂R, 0 ≤ j v ∧ j v ≤ J v ∧ 0 ≤ Jc v ∧ Jc v ≤ J v ∧
      (c ≤ m v → Jc v ≤ j v)) (hAm : AEMeasurable A P) (hbm : AEMeasurable b P) (hmm : AEMeasurable m R) (hJm : AEMeasurable J R) (hJcm : AEMeasurable Jc R) (hjm : AEMeasurable j R) (hInv : Integrable (fun ω =>  A ω ^(-p)) P) (hF : Integrable (fun ω => b ω* A ω ^(-p-1)) P) (hJ : Integrable J R) :
    let E := fun S v =>
      (A v.1+b v.1*(Real.exp (γ*m v.2)*S v.2))^(-p)- A v.1 ^(-p)
     ∫ v, E J v ∂P.prod R  ≤  ∫ v, E j v ∂P.prod R  ∧
     ∫ v, E j v ∂P.prod R  ≤  ∫ v, E Jc v ∂P.prod R  +
      p*Real.exp (γ*c)*(∫ ω, b ω* A ω ^(-p-1) ∂P)* ∫ v, J v ∂R  := by
  classical
  let E (S : Λ → ℝ) (v : Ω × Λ) := (A v.1+b v.1*(Real.exp (γ*m v.2)*S v.2))^(-p)- A v.1 ^(-p)
  have hInt S (hSm : AEMeasurable S R) (hS : ∀ᵐ v ∂R, 0 ≤ S v)  := dual_negative_increment_integrable    (A := A) (b := b) (S := fun v => Real.exp (γ*m v)*S v) hp.le hA hb (hS.mono fun v => mul_nonneg (by positivity)) hAm hbm (by fun_prop) hInv
  have hji := hInt j hjm (hcut.mono fun _ hv => hv.1)
  have hJci := hInt Jc hJcm (hcut.mono fun _ hv => hv.2.2.1)
  let G := fun v : Ω × Λ =>
     p*Real.exp (γ*c) *( b v.1* A v.1 ^(-p-1) *J v.2)
  have hGi : Integrable G _ := (hF.mul_prod hJ).const_mul _
  have hbound : ∀ᵐ v  ∂P.prod R,
      E J v ≤ E j v ∧ E j v ≤ E Jc v + G v := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hA,
      measurePreserving_fst.quasiMeasurePreserving.ae hb,
      measurePreserving_snd.quasiMeasurePreserving.ae hcut] with v hAv hbv hv
    have hs := dual_negative_increment_sandwich    hAv hp hbv hγ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2
    have hg : (if m v.2 < c then
        p* A v.1 ^(-p-1)*b v.1*Real.exp (γ*c)*J v.2 else 0) ≤ G v := by
      split_ifs
      · linarith
      bound
    grind
  refine ⟨integral_mono_ae (hInt J hJm (hcut.mono fun _ hv => hv.1.trans hv.2.1)) hji (hbound.mono fun _ hv => hv.1), ?_⟩
  have hu := integral_mono_ae hji (hJci.add hGi) (hbound.mono fun _ hv => hv.2)
  change _ ≤  ∫ v, _ + G v ∂_  at hu
  rw [integral_add hJci hGi, show  ∫ v, G v ∂P.prod R  =
      p*Real.exp _*(∫ ω, b ω* A ω ^(-p-1) ∂P)* ∫ v, J v ∂R  by
      rw [integral_const_mul, integral_prod_mul (fun ω => b ω* A ω ^(-p-1)) J]
      ring] at hu
  assumption

include hc hα₁ hh hξ hξ1 hData hz0 hz1 hz in
/-- The actual source retained mass, radial likelihood and random last-cut Williams mass
have an integrable signed inverse-power increment. All inputs come from the supplied GMC
and reflection data. -/
theorem dual_source_williams_expectation_sandwich :
    let R := (brownianMaximumReferenceLaw (Q γ-α₁)).prod P
    let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := dual_radial_scale γ (Q γ-α₁) h Xc z
    let E := fun (J : ℝ × Ω → ℝ) v =>
      (A v.1+b v.1*(Real.exp (γ*v.2.1)*J v.2))^(-p)- A v.1 ^(-p)
     ∫ v, E (fun q => (twoSidedReflectionMass γ B Z q.2).toReal) v ∂P.prod R  ≤
       ∫ v, E (fun q => (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal) v ∂P.prod R  ∧
     ∫ v, E (fun q => (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal) v ∂P.prod R  ≤
       ∫ v, E (fun q => (twoSidedReflectionCutMass γ c B Z q.2).toReal) v ∂P.prod R  +
      p*Real.exp (γ*c)*(∫ ω, b ω* A ω ^(-p-1) ∂P)*
         ∫ ω, (twoSidedReflectionMass γ B Z ω).toReal ∂P  := by
  let _  := hX.1
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
  let R := (brownianMaximumReferenceLaw (Q γ-α₁)).prod P
  have hs := dual_williams_increment_expectation_sandwich  (R := R) (p := p) (γ := γ) (b := dual_radial_scale γ (Q γ-α₁) h Xc z) c hp hγ.le ((dual_source_outerMass_positive_finite_ae (P := P) (X := X) (M := M) (α₂ := α₂) (α₃ := α₃) γ α₁ z hX hγ hγ₂ hM ξ hα₁ hα₂ hα₃ hz0 hz1 hz (by
       simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg z) hz
         (sub_nonneg.mpr hξ1.le))).mono
         fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne) (ae_of_all _ fun _ => (Real.exp_pos _).le) (by
      filter_upwards [ show ∀ᵐ q  ∂(brownianMaximumReferenceLaw _).prod P, 0 ≤ (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal ∧ (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal ≤ (twoSidedReflectionMass γ B Z q.2).toReal ∧ (c ≤ q.1 → (twoSidedReflectionCutMass γ c B Z q.2).toReal ≤ (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal) by
          let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
          have hmoment := reflected_reflection_mass_moment_lt_top (P := P) (α := α₁) (B := B) (Z := Z) γ 1 hα₁ hData (by
              rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
              nlinarith only [hγ, hγ₂])
          simp only [ENNReal.rpow_one] at hmoment
          filter_upwards [ source_last_exit_mono_prod_ae (P := P) (ν := Q γ-α₁) (D := fun ω => (B ω).2) c (sub_pos.mpr hα₁) hData.1.2.1 , measurePreserving_snd.quasiMeasurePreserving.ae (ae_lt_top' (twoSidedReflectionMass_aemeasurable_of_lateral (P := P) (B := B) (Z := Z) γ (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1) hmoment.ne)] with q hq hf
          have hcut := twoSidedReflectionCutMass_le_mass B Z q.2 γ q.1
          grind [ENNReal.toReal_nonneg, ENNReal.toReal_mono, reflection_cut_mass_le_of_last_exit_le] ,
        measurePreserving_snd.quasiMeasurePreserving.ae (reflected_reflection_mass_positive_finite_ae (P := P) (α := α₁) (B := B) (Z := Z) γ hγ hγ₂ hα₁ hData)] with q hq hf
      exact ⟨hq.1, hq.2.1, ENNReal.toReal_nonneg,
        ENNReal.toReal_mono hf.2.ne (twoSidedReflectionCutMass_le_mass B Z q.2 γ c), hq.2.2⟩) ((dual_outerMass_measure_measurable ..).comp_aemeasurable
                                                          (equatorGFF_GMC_aemeasurable     hX hγ hγ₂ hM)).ennreal_toReal ((((hc.2.1 0 _).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp) measurable_fst.aemeasurable (twoSidedReflectionMass_aemeasurable_of_lateral    γ (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1).ennreal_toReal.comp_snd (twoSidedReflectionCutMass_aemeasurable  B Z γ c (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1).ennreal_toReal.comp_snd (by
      let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
      exact (actual_cut_mass_joint_aemeasurable    γ (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1).ennreal_toReal) (by
      simpa only [Real.rpow_zero, one_mul] using (dual_radial_scale_real_expectation   (γ := γ) (M := M) (Xc := Xc) (h := h) (ξ := ξ) (z := z) (Q γ-α₁) hX hγ hγ₂ hM hc 0 α₁ α₂ α₃ p hh hξ hξ1 hp.le hz0 hz).1) (by
      simpa only [Real.rpow_one, show -(p+1) = -p-1 by ring] using (dual_radial_scale_real_expectation (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (h := h) (ξ := ξ) (z := z) (Q γ-α₁) hX hγ hγ₂ hM hc 1 α₁ α₂ α₃ (p+1) hh hξ hξ1 (by positivity) hz0 hz).1) ((show Integrable _ P by simpa only [Real.rpow_one] using (reflected_reflection_real_moment     γ 1 hα₁ hData (by
                                                                                                                                                                           rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
                                                                                                                                                                           nlinarith only [hγ, hγ₂])).1).comp_snd _)
  have he :  ∫ q , (twoSidedReflectionMass γ B Z q.2).toReal ∂R  =
      ∫ ω, (twoSidedReflectionMass γ B Z ω).toReal ∂P := by
    simpa using  integral_fun_snd (μ := brownianMaximumReferenceLaw (Q γ-α₁)) (ν := P)
                  fun ω => (twoSidedReflectionMass γ B Z ω).toReal 
  grind

/-- The moving error is bounded by `‖z‖/r` times a uniform inverse moment, at the literal
outer radius `r=‖z‖^(1-ξ)`. The estimate does not impose any upper bound on `ξ`. -/
theorem reflected_outer_moving_moment_bound (hα₁ : α₁ - γ / 2 < Q γ) :
    ∃ C , 0 < C ∧ ∀ z ξ,
      0 < ‖z‖ ^ (1 - ξ) → ‖z‖ ^ (1 - ξ) ≤ 1 → ‖z‖ ≤ 1 →
      ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2 →
      |gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ -
        (∫⁻ ω,  reflectedRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) (M ω)  ^ (-p) ∂P).toReal| ≤
          C * (‖z‖ / ‖z‖ ^ (1 - ξ)) := by
  obtain ⟨Cs, hCs, hsb⟩ := reflected_retainedZero_inverse_moment_uniform γ α₁ α₂ α₃ hX hγ hγ₂ hM hp.le
  obtain ⟨Ct, _, htb⟩ := reflected_outerMass_inverse_moment_uniform hX hγ hγ₂ hM p hp.le α₁ α₂ α₃
  let A  := p * (1 / 4) ^ (-(p + 1))
  refine ⟨A * 4 * Cs, by positivity, ?_⟩
  intro z ξ hr hr₁ hz₁ hz
  let r  := ‖z‖ ^ (1 - ξ)
  let S (ω : Ω) := reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω)
  let T (ω : Ω) := gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  let R (ω : Ω) := ENNReal.ofReal (A * (4 * (‖z‖ / r))) * S ω ^ (-p)
  have hm := equatorGFF_GMC_aemeasurable hX hγ hγ₂ hM
  have hRb :  ∫⁻ ω, R ω ∂P  ≤ ENNReal.ofReal ( A * 4 * Cs  * (‖z‖ / r)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul' le_rfl (hsb r hr₁)).trans_eq (by rw [← ENNReal.ofReal_mul (by positivity)]; grind)
  have hcomp : ∀ᵐ ω ∂P,
      T ω ^ (-p) ≤ S ω ^ (-p) + R ω ∧ S ω ^ (-p) ≤ T ω ^ (-p) + R ω := by
    filter_upwards [reflected_retainedZero_ae_positive_finite γ hX hγ hγ₂ α₁ hM α₂ α₃ r hr₁ hα₂ hα₃ hα₁,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1] with ω hpf h0 h1
    obtain ⟨hl, hu, hv⟩ := reflected_outerMass_relative_comparison γ hγ α₁ hγ₂ α₂ α₃ z hr hz h0 h1
    exact reflected_ennreal_inverse_relative_comparison hp (by positivity) hpf.1.ne' (ne_top_of_le_ne_top hpf.2.ne
    (reflected_retainedZero_le_full ..)) hl hu hv
  exact (reflected_lintegral_toReal_difference_bound (((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ z ξ).comp_aemeasurable hm).pow_const _) (((reflected_retainedZero_measure_measurable γ α₁ α₂ α₃ r).comp_aemeasurable hm).pow_const _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htb z ξ hz₁ hr₁)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsb r hr₁)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRb) (hcomp.mono fun _ h => h.1) (hcomp.mono fun _ h => h.2)).trans (by
          simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤  A * 4 * Cs  * (‖z‖ / r))] using  ENNReal.toReal_mono ENNReal.ofReal_ne_top hRb )

omit hp

include hα₁ hξ

/-- The literal outer inverse moment has the reflected little-o rate. -/
theorem gammaHalf_reflected_outer_littleO (hξ₂ : ξ < 1) (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) (hreflect : Q γ - α₁ < γ / 2) (hslack : γ * (Q γ - α₁) < ξ) (hfreeze : γ * (Q γ - α₁) <
      (1 - ξ) * (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2)) :
    IsComplexLittleOAtZero (γ * (Q γ - α₁))
       fun z  =>
        (gammaHalfOuterMoment P M γ α₁ α₂ α₃
            ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ) z ξ -
          gammaHalfMoment P M γ α₁ α₂ α₃
            ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ) 0 : ℝ)  := by
  obtain ⟨Cd, εd, _, hεd, hdb⟩ :=  show ∃ C ε₀ , 0 < C ∧ 0 < ε₀ ∧ ∀ r : ℝ, 0 < r → r < ε₀ → |(∫⁻ ω,  reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω)  ^ (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ)) ∂P).toReal - gammaHalfMoment ..| ≤ C * r ^ (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2) by
      let p  := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
      let e  := γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2
      have hp : 0 < p := div_pos (by linarith) hγ
      obtain ⟨Cd, εd, hCd, hεd, hdb⟩ := reflected_deleted_disk_weight_bound     α₁ hγ α₂ hγ₂ α₃ hX hα₁ hM hreflect hs
      obtain ⟨Cs, _, hsb⟩ := reflected_retainedZero_inverse_moment_uniform    (q := p) γ α₁ α₂ α₃ hX hγ hγ₂ hM hp.le
      refine ⟨p * Cd, min εd 1, by positivity, by positivity, ?_⟩
      intro r hr hr₀
      have hr₁  := (lt_min_iff.mp hr₀).2.le
      let S (ω : Ω) := reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω)
      let F (ω : Ω) := coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃
      let I (ω : Ω) := ∫⁻ x in Metric.ball (0 : ℂ) r,
ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂M ω
      let R (ω : Ω) := ENNReal.ofReal p * (I ω * S ω ^ (-(p + 1)))
      have hSt  := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsb r hr₁)
      have hRb :  ∫⁻ ω, R ω ∂P  ≤ ENNReal.ofReal ( p * Cd  * r ^ e) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc
          _ ≤ ENNReal.ofReal p * ENNReal.ofReal (Cd * r ^ e) := mul_le_mul' le_rfl (hdb r hr (lt_min_iff.mp hr₀).1)
          _ = _ := by rw [← ENNReal.ofReal_mul hp.le]; ring_nf
      exact (reflected_lintegral_toReal_difference_bound  (F := fun ω => S ω ^ (-p)) (G := fun ω => F ω ^ (-p)) (R := R) (((reflected_retainedZero_measure_measurable ..).comp_aemeasurable (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)).pow_const _) ((gmc_coulombMass_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM ..).pow_const _) hSt (by
      apply ne_top_of_le_ne_top hSt
      exact lintegral_mono fun ω => ennreal_rpow_antitone_of_nonpos
        (reflected_retainedZero_le_full γ α₁ α₂ α₃ r _) (neg_nonpos.mpr hp.le)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRb) (by
      filter_upwards [reflected_retainedZero_ae_positive_finite (P := P) (X := X) (M := M) γ hX hγ hγ₂ α₁ hM α₂ α₃ r hr₁ hα₂ hα₃ (by linarith),
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1] with ω hpf h0 h1
      have he : F ω = S ω + I ω := reflected_retainedZero_split γ α₁ α₂ α₃ r _ h0 h1
      rw [he]
      simpa only [mul_assoc] using reflected_ennreal_inverse_add_bound (p := p) hp hpf.1.ne' (ne_top_of_le_ne_top hpf.2.ne
      (reflected_retainedZero_le_full γ α₁ α₂ α₃ r _)) (ne_top_of_le_ne_top hpf.2.ne (le_add_self.trans_eq he.symm))) (Filter.Eventually.of_forall fun ω =>
                              (ennreal_rpow_antitone_of_nonpos (reflected_retainedZero_le_full ..)
                                (neg_nonpos.mpr hp.le)).trans le_self_add)).trans (by
              simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤  p * Cd  * r ^ e)] using  ENNReal.toReal_mono ENNReal.ofReal_ne_top hRb ) 
  obtain ⟨Cm, _, hmb⟩ := reflected_outer_moving_moment_bound     (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ) hγ hγ₂ hX hM (div_pos (by linarith) hγ) hα₂ hα₃ (by linarith)
  apply reflected_outer_rate_littleO  _ Cm Cd hslack hfreeze
  filter_upwards [reflected_outer_cutoff_geometry  (ε := εd) hξ hξ₂ hεd,
    self_mem_nhdsWithin] with z hz hz0
  obtain ⟨hr, hr₁, hz₁, hsep, hrε⟩ := hz
  have hmov := hmb z ξ hr hr₁ hz₁ hsep
  rw [show ‖z‖ / ‖z‖ ^ (1 - ξ) = ‖z‖ ^ ξ by
      have hh := Real.rpow_sub (norm_pos_iff.mpr hz0) 1 (1 - ξ)
      simp_all] at hmov
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_sub_le _ _ _).trans (add_le_add hmov (hdb _ hr hrε))

end DOZZ.Proofs
