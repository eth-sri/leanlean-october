module

public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.FourPoint.Reflected.Normalization
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.FourPoint.Reflected.ParetoIncrement
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
import DOZZ.Correlations.Symmetry.SymmetricExtended
import DOZZ.FourPoint.BPZ.DegenerateFourPointBPZ
public import DOZZ.Statements.FourPoint.DualCrossingL
import DOZZ.FourPoint.BPZ.GammaHalfFullUnreflectedFormula
import DOZZ.Hypergeom.GaussConnectionMinus
public import DOZZ.FourPoint.Diagonal.Assembly
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
import DOZZ.FourPoint.ReflectedOuter.GammaHalfReflectedOuterLittleO
import DOZZ.FourPoint.Reflected.InnerLimit
public import DOZZ.Hypergeom.PhysicalRange
public import DOZZ.FourPoint.Dual.FullInverseWitness
public import DOZZ.Statements.Brownian.IsSourceLateralProjection

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ}
  (hH : IsGaussHypergeometricFamily H) {P : Measure Ω} {X : Ω → Distr} {γ : ℝ} (M : Ω → Measure ℂ)
  {μ : ℝ} (α₁ : ℝ) (hγ₂ : γ < 2) (α₂ : ℝ) (hγ : 0 < γ) (α₃ : ℝ) (hμ : 0 < μ)
  (hX : IsEquatorGFF P X) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hM : IsGMCOf P X γ M)
  (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)

/-- The four-point zero-mode order for the negative dual degenerate charge. -/
theorem fourPointSExp_dual :
    fourPointSExp γ (-2 / γ) α₁ α₂ α₃ =
      (α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ := by
  unfold fourPointSExp
  ring

include hγ

include hμ hs in
/-- The independent-maximum coefficient is exactly the inner-limit coefficient. -/
theorem dual_inner_coefficient_eq (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) :
    let p := (α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ
    let a := reflectionExponent γ α₁
    (a * Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p) *
      reflectionBarR P γ α₁ B Z *
      (∫⁻ ω, rho γ (M ω) (2 * Q γ - α₁ - 2 / γ) α₂ α₃ ^ (-(p + a)) ∂P).toReal =
    1 / 2 * μ ^ p * γ * (Real.Gamma p)⁻¹ * reflectionR P γ μ α₁ B Z *
      structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ := by
  let p := (α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ
  let a := reflectionExponent γ α₁
  change  a * Real.Gamma (-a) * Real.Gamma (p + a) / Real.Gamma p  *
    _ *
    (∫⁻ ω, _ ^ (-(p + a)) ∂P).toReal =
    _ * μ ^ p * γ * (Real.Gamma p)⁻¹ * _ *
      _
  unfold reflectionR structureConstant
  rw [show sExp γ _ α₂ α₃ = p + a by show ( 2 * Q γ - α₁ - 2 / γ  + α₂ + α₃ - 2 * Q γ) / γ = (α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ + 2 * (Q γ - α₁) / γ
                                     ring]
  have hpow : μ ^ p * μ ^ a * μ ^ (-(p + a)) = 1 := by
    simp [← Real.rpow_add hμ]
  grind

include hγ₂ hX hM in
/-- The reduced dual four-point correlation is the actual kernel inverse moment times its prefactor. -/
theorem fourPointT_eq_dualKernelMoment (z : ℂ) :
    fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
       2 * μ ^ (-((α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ)) / γ *
        Real.Gamma ((α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ)  *
      (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω) ^
        (-((α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ)) ∂P).toReal := by
  have ht := fourPointT_eq_bpzMass (χ := 2 / γ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
    P X hX hγ hγ₂ M hM μ z
  have hs : fourPointSExp γ (-(2 / γ)) α₁ α₂ α₃ =
      (α₁ + α₂ + α₃ - 2 / γ - 2 * Q γ) / γ := by
    rw [← neg_div]
    exact fourPointSExp_dual ..
  simp_all [neg_div, bpzMass, dual_kernel_eq_bpzWeight γ α₁ α₂ α₃ hγ.ne']

include hμ hs hγ₂ hH hα₂ hα₃

/-- The classification identifies any physical fusion coefficient throughout
the slit plane. The stochastic limit remains explicit; no classification hypothesis remains. -/
theorem dual_physical_fusion_coefficient {P : MeasureTheory.Measure Ω} {M : Ω → MeasureTheory.Measure ℂ} {D : ℝ} (hα₁ : α₁ < Q γ) (hκ :  4 / γ  * (Q γ - α₁) < 1) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (hfusion : Tendsto (fun t : ℝ =>
      (fourPointT P M γ μ (-(2 / γ)) α₁ α₂ α₃ t -
        structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃) /
          t ^ ( 4 / γ  * (Q γ - α₁))) (nhdsWithin 0 (Ioi 0)) (nhds D)) :
    let a := gaussParameterA γ (2 / γ) α₁ α₂ α₃
    let b := gaussParameterB γ (2 / γ) α₁ α₂ α₃
    let c := gaussParameterC γ (2 / γ) α₁
    D = structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ * gaussCoefficientRatio a b c ∧
    ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(2 / γ)) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ * ‖gaussFMinus H a b c z‖ ^ 2 +
        D * ‖gaussFPlus H a b c z‖ ^ 2 := by
  have hclassification :=  degenerateFourPoint_diagonal_classification hH hγ hγ₂ hμ (Or.inr rfl) hα₁ hα₂ hα₃ hs hX hM 
  obtain ⟨hA, hAB, hBC, hC, _, _, _, _⟩ :=
    gauss_physical_parameter_range hγ hγ₂ (Or.inr rfl) hs hα₁ hα₂ hα₃
  have he : 2 * (1 - gaussParameterC γ (2 / γ) α₁) =
       4 / γ  * (Q γ - α₁) := by unfold gaussParameterC; ring
  have hid := dual_diagonal_coefficient_identification hH _ _ _ _ D (hA.trans (hAB.trans hBC)) hC (by linarith) _ hclassification (by grind)
  grind

end DOZZ.Proofs

section

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

set_option linter.unusedVariables false in
/-- From the literal full inverse-moment limit to both dual fusion conclusions. -/
theorem dual_full_fusion_of_normalized_inverse_limit {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α₁ α₂ α₃ η ξ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hη : 0 < η) (hη₂ : η < γ / 2) (hξ : 0 < ξ) (hξ₂ : ξ < 1)
    (hαlo : Q γ - η < α₁) (hαhi : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
    (hslack₁ :  4 / γ  * (Q γ - α₁) < ξ)
    (hslack₂ :  4 / γ  * (Q γ - α₁) <
      (1 - ξ) * (4 - γ * α₁ - 2 * γ * η))
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ (B α₁) Z)
    (hLimit :
      let ν := Q γ-α₁
      let a := 2*ν/γ
      let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
      Tendsto (fun z  =>
        ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-p) ∂P).toReal-
          (∫⁻ ω, coulombMass γ (M ω) ![-2/γ,α₁,α₂] ![0,0,1] α₃^(-p) ∂P).toReal)/
            ‖z‖^( 4/γ *ν)) (𝓝[≠] 0)
        (𝓝 ( a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
          (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃^(-(p+a)) ∂P).toReal*
          (∫⁻ ω, twoSidedReflectionMass γ (B α₁) Z ω^a ∂P).toReal))) :
let a := gaussParameterA γ (2 / γ) α₁ α₂ α₃
let b := gaussParameterB γ (2 / γ) α₁ α₂ α₃
let c := gaussParameterC γ (2 / γ) α₁
let κ :=  4 / γ  * (Q γ - α₁)
(∃ r : ℂ → ℝ,
  (∀ z, fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
    structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ +
      reflectionR P γ μ α₁ (B α₁) Z *
        structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
           ‖z‖ ^ κ  + r z) ∧
    Tendsto (fun z => r z / ‖z‖ ^ κ)
      (nhdsWithin 0 {z  | z ≠ 0}) (nhds 0)) ∧
   ∀ z ∈ gaussCutPlane,
    fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
          ‖gaussFMinus H a b c z‖ ^ 2 +
        reflectionR P γ μ α₁ (B α₁) Z *
          structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
            ‖gaussFPlus H a b c z‖ ^ 2  := by
  let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
  let a := 2*(Q γ-α₁)/γ
  let κ :=  4/γ *(Q γ-α₁)
  let N := 2*μ^(-p)/γ*Real.Gamma p
  let C₀ := structureConstant P M γ μ (α₁-2/γ) α₂ α₃
  let D := reflectionR P γ μ α₁ (B α₁) Z *
    structureConstant P M γ μ (2*Q γ-α₁-2/γ) α₂ α₃
  let L :=  a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
    (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃^(-(p+a)) ∂P).toReal*
    (∫⁻ ω, twoSidedReflectionMass γ (B α₁) Z ω^a ∂P).toReal
  have hcoeff : N*L = D := by
    have hi := dual_inner_coefficient_eq (P := P) M α₁ α₂ hγ α₃ hμ hs (B α₁) Z
    rw [show L = 1/2*μ^p*γ*(Real.Gamma p)⁻¹ *
        reflectionR P γ μ α₁ (B α₁) Z *
          structureConstant P M γ μ (2*Q γ-α₁-2/γ) α₂ α₃ by
        grind [reflectionBarR, reflectionExponent, ENNReal.rpow_eq_pow]]
    exact reflected_prefactor_cancel (div_pos (by linarith) hγ) _ _ hγ hμ
  have hT z  :=
    fourPointT_eq_dualKernelMoment (μ := μ) M α₁ hγ₂ α₂ hγ α₃ hX hM z
  have hzero : N*(∫⁻ ω, coulombMass γ (M ω) ![-2/γ,α₁,α₂] ![0,0,1] α₃^(-p) ∂P).toReal = C₀ := by
    have h2 : 0 < 2/γ := by positivity
    change _ = structureConstant ..
    rw [← fourPointT_zero_eq_structureConstant γ α₁ hγ hγ₂ hμ (by linarith) hα₂ hα₃ (by linarith) hX hM]
    unfold fourPointT
    grind [fourPointSExp_dual, ENNReal.rpow_eq_pow]
  have hfull : Tendsto (fun z  =>
      (fourPointT P M γ μ (-2/γ) α₁ α₂ α₃ z-C₀)/‖z‖^κ)
      (𝓝[≠] (0 : ℂ)) (𝓝 D) := by
    have ht := hLimit.const_mul N
    grind
  dsimp only
  constructor
  · refine ⟨fun z => fourPointT P M γ μ (-2/γ) α₁ α₂ α₃ z-C₀-D*‖z‖^κ, ?_, ?_⟩
    · grind
    · have ht := hfull.sub_const D
      simp at ht
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hn : ‖z‖^κ ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _).ne'
      grind
  · have hray : Tendsto (fun t : ℝ =>
        (fourPointT P M γ μ (-(2/γ)) α₁ α₂ α₃ (t : ℂ)-C₀)/t^κ)
        (𝓝[>] (0 : ℝ)) (𝓝 D) := by
      apply (hfull.comp (by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with t ht
          simpa using ne_of_gt ht)).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [abs_of_pos ht, neg_div]
    grind [dual_physical_fusion_coefficient]

end DOZZ.Proofs

end

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ}
  (hH : IsGaussHypergeometricFamily H) {P : Measure Ω} {X : Ω → Distr} {γ : ℝ} (M : Ω → Measure ℂ)
  {μ : ℝ} (α₁ : ℝ) (hγ₂ : γ < 2) (α₂ : ℝ) (hγ : 0 < γ) (α₃ : ℝ) (hμ : 0 < μ)
  (hX : IsEquatorGFF P X) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hM : IsGMCOf P X γ M)
  (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)

include hH hγ₂ hγ hμ hX hα₂ hα₃ hM hs

/-- The actual stochastic full-kernel limit and the physical classification give the
literal dual fusion conclusions on one source reflection family. -/
theorem dual_full_fusion_and_asymptotic {η ξ : ℝ} (hη : 0 < η) (hη₂ : η < γ / 2) (hξ : 0 < ξ) (hξ₂ : ξ < 1) (hαlo : Q γ - η < α₁) (hαhi : α₁ < Q γ) (hslack₁ :  4 / γ  * (Q γ - α₁) < ξ) (hslack₂ :  4 / γ  * (Q γ - α₁) <
      (1 - ξ) * (4 - γ * α₁ - 2 * γ * η)) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ α₁ (B α₁) Z ∧
        let a := gaussParameterA γ (2 / γ) α₁ α₂ α₃
        let b := gaussParameterB γ (2 / γ) α₁ α₂ α₃
        let c := gaussParameterC γ (2 / γ) α₁
        let κ :=  4 / γ  * (Q γ - α₁)
        (∃ r : ℂ → ℝ,
          (∀ z, fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
            structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ +
              reflectionR P γ μ α₁ (B α₁) Z *
                structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                   ‖z‖ ^ κ  + r z) ∧
            Tendsto (fun z => r z / ‖z‖ ^ κ)
              (nhdsWithin 0 {z  | z ≠ 0}) (nhds 0)) ∧
           ∀ z ∈ gaussCutPlane,
            fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
              structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
                  ‖gaussFMinus H a b c z‖ ^ 2 +
                reflectionR P γ μ α₁ (B α₁) Z *
                  structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                    ‖gaussFPlus H a b c z‖ ^ 2  := by
  obtain ⟨B, Z, hSource, hData, hLimit⟩ := dual_source_full_inverse_fusion_witness γ α₁ hγ hγ₂ α₂ hX α₃ hM hα₂ hα₃ hξ hη hη₂ hξ₂ hαlo hαhi hs hslack₁ hslack₂
  exact ⟨B, Z, hSource, hData, dual_full_fusion_of_normalized_inverse_limit hH P M X γ μ α₁ α₂ α₃ η ξ
                            hγ hγ₂ hμ hη hη₂ hξ hξ₂ hαlo hαhi hα₂ hα₃ hs hslack₁ hslack₂ hX hM B Z hData hLimit⟩

end DOZZ.Proofs
