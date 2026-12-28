module

public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
import DOZZ.Correlations.Symmetry.SymmetricExtended
import DOZZ.FourPoint.BPZ.DegenerateFourPointBPZ
public import DOZZ.Statements.FourPoint.DualCrossingL
import DOZZ.FourPoint.BPZ.GammaHalfFullUnreflectedFormula
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import DOZZ.Hypergeom.GaussConnectionMinus
public import DOZZ.FourPoint.Diagonal.Assembly
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.FourPoint.ReflectedOuter.GammaHalfReflectedOuterLittleO
public import DOZZ.FourPoint.Reflected.InnerLimit
public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import Mathlib.Tactic
public import DOZZ.FourPoint.Reflected.ParetoIncrement
public import DOZZ.Hypergeom.PhysicalRange
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointT
import DOZZ.Statements.FourPoint.GammaHalfMoment
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace DOZZ.Proofs

/-- The diagonal conclusion and the reflected fusion coefficient give the full
formula on the cut plane, with precisely the same reflection witness. -/
theorem gammaHalf_reflected_formula_of_fusion_and_classification {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)
    (hnear : ∃ ξ , 0 < ξ ∧ ξ < 1 ∧ γ * (Q γ - α₁) < ξ ∧
      γ * (Q γ - α₁) < (1 - ξ) * (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2))
    (hfusion :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ α₁ (B α₁) Z ∧
        let κ := γ * (Q γ - α₁)
        ∃ r : ℂ → ℝ,
          (∀ z, fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
            structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ +
              reflectionR P γ μ α₁ (B α₁) Z *
                structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ *
                   ‖z‖ ^ κ  + r z) ∧
            Tendsto (fun z => r z / ‖z‖ ^ κ)
              (nhdsWithin 0 {z  | z ≠ 0}) (nhds 0))
    (hclassification :
    let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
    let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
    let c := gaussParameterC γ (γ / 2) α₁
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ -  γ / 2 ) α₂ α₃ *
          (‖gaussFMinus H a b c z‖ ^ 2 +
            gaussCoefficientRatio a b c *
              ‖gaussFPlus H a b c z‖ ^ 2)) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ α₁ (B α₁) Z ∧
        let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
        let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
        let c := gaussParameterC γ (γ / 2) α₁
        ∀ z ∈ gaussCutPlane,
          fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
            structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
                ‖gaussFMinus H a b c z‖ ^ 2 +
              reflectionR P γ μ α₁ (B α₁) Z *
                structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ *
                  ‖gaussFPlus H a b c z‖ ^ 2 := by
  obtain ⟨B, Z, hZ, hB, r, hr, hlim⟩ := hfusion
  obtain ⟨ξ, _, hξ₂, hslack, _⟩ := hnear
  let κ  := γ * (Q γ - α₁)
  let D  := reflectionR P γ μ α₁ (B α₁) Z *
    structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃
  let C₀  := structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃
  change  ∀ z, _ = C₀ + D * _ ^ κ + _  at hr
  change Tendsto (fun z => _ / _ ^ κ)
    _ _ at hlim
  have hκ : κ < 1 := hslack.trans hξ₂
  have hray : Tendsto (fun t : ℝ =>
      (fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ (t : ℂ) - C₀) / t ^ κ)
      (nhdsWithin 0 (Ioi 0)) (nhds D) := by
    have ht := (show Tendsto (fun t : ℝ => r (t : ℂ) / t ^ κ)
      (nhdsWithin 0 (Ioi 0)) _ by
        apply (hlim.comp (by
            apply tendsto_nhdsWithin_iff.mpr
            refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
            filter_upwards [self_mem_nhdsWithin] with t ht
            simpa using ne_of_gt ht)).congr'
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [abs_of_pos ht]).const_add D
    simp at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hr _]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hn : t ^ κ ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    grind
  obtain ⟨hA, hAB, hBC, hC, _, _, _, _⟩ := gauss_physical_parameter_range hγ hγ₂ (Or.inl rfl) hs hα₁ hα₂ hα₃
  have he : 2 * (1 - gaussParameterC γ (γ / 2) α₁) = κ := by
    unfold gaussParameterC
    ring
  have hid := dual_diagonal_coefficient_identification hH (gaussParameterA γ (γ / 2) α₁ α₂ α₃) (gaussParameterB γ (γ / 2) α₁ α₂ α₃) C₀ (gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
      (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁)) D (hA.trans (hAB.trans hBC)) hC (by linarith) (fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃) (by grind) (by grind)
  refine ⟨B, Z, hZ, hB, ?_⟩
  grind

/-- The exact reflected formula in the physical frame, with the original reflection data. -/
theorem gammaHalf_reflected_formula {Ω : Type*} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H) {P : Measure Ω} {M : Ω → Measure ℂ} {X : Ω → Distr} {γ μ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) (hreflect : Q γ - α₁ < γ / 2) (hnear : ∃ ξ , 0 < ξ ∧ ξ < 1 ∧ γ * (Q γ - α₁) < ξ ∧
      γ * (Q γ - α₁) < (1 - ξ) * (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2)) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ α₁ (B α₁) Z ∧
        let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
        let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
        let c := gaussParameterC γ (γ / 2) α₁
        ∀ z ∈ gaussCutPlane,
          fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
            structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
                ‖gaussFMinus H a b c z‖ ^ 2 +
              reflectionR P γ μ α₁ (B α₁) Z *
                structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ *
                  ‖gaussFPlus H a b c z‖ ^ 2 := by
  obtain ⟨ξ, hξ, hξ₂, hslack, hfreeze⟩ := hnear
  have hinner := gammaHalf_reflected_inner_limit         γ hγ hγ₂ hX hα₁ hα₂ hα₃ hM hξ hμ hs hξ₂ hreflect (lt_min (hslack.trans hξ₂) hslack) hfreeze
  have hclass := degenerateFourPoint_diagonal_classification          hH hγ hγ₂ hμ (Or.inl rfl) hα₁ hα₂ hα₃ hs hX hM
  exact gammaHalf_reflected_formula_of_fusion_and_classification hH
    P M X γ μ α₁ α₂ α₃ hγ hγ₂ hα₁ hα₂ hα₃ hs
    ⟨ξ, hξ, hξ₂, hslack, hfreeze⟩ (by
      obtain ⟨B, Z, hZ, hB, rI, hI, hrI⟩ := hinner
      let p  := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
      let κ  := γ * (Q γ - α₁)
      let N  := 2 * μ ^ (-p) / γ * Real.Gamma p
      let C₀  := structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃
      let r : ℂ → ℝ := fun z => fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z - C₀ -  reflectionR P γ μ α₁ (B α₁) Z *
                                                                       structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃  * ‖z‖ ^ κ
      have hT z : fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
          N * gammaHalfMoment P M γ α₁ α₂ α₃ p z := by
        grind [fourPointT, gammaHalfMoment, fourPointSExp_gammaHalf]
      have hzero : N * gammaHalfMoment P M γ α₁ α₂ α₃ p 0 = C₀ := by
        grind [fourPointT_zero_eq_structureConstant]
      have hcancel := reflected_prefactor_cancel (γ := γ) (μ := μ) (p := p) (div_pos (by linarith) hγ) (reflectionR P γ μ α₁ (B α₁) Z) (structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃) hγ hμ
      have hr z : r z = N *
          (gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ -
            gammaHalfMoment P M γ α₁ α₂ α₃ p 0 + (rI z).re) := by
        have hh := congrArg Complex.re (hI z)
        grind [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im]
      refine ⟨B, Z, hZ, hB, r, ?_, ?_⟩
      · grind
      · have ht := (((isComplexLittleOAtZero_ofReal_iff (κ := κ) _).mp (gammaHalf_reflected_outer_littleO (P := P) (X := X) (M := M) (γ := γ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (ξ := ξ) hγ hγ₂ hX hM hα₁ hα₂ hα₃ hξ hξ₂ hs hreflect hslack hfreeze)).add (by
            rw [tendsto_zero_iff_norm_tendsto_zero, show (fun z => ‖(rI z).re / ‖z‖ ^ κ‖) =
                fun z => |(rI z).re| / ‖z‖ ^ κ by
                funext z
                rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]]
            exact squeeze_zero (fun z => div_nonneg (abs_nonneg _) (by positivity))
              (fun z => div_le_div_of_nonneg_right (Complex.abs_re_le_norm _)
                (by positivity)) hrI)).const_mul N
        simp only [add_zero, mul_zero] at ht
        apply ht.congr'
        filter_upwards [] with z
        grind) hclass

end DOZZ.Proofs
