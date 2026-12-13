/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Shifts.Seeds.Continuation
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.Statements.Hypergeom.GaussGMinus
public import DOZZ.Statements.Hypergeom.GaussGPlus
public import DOZZ.ShiftEquations.Rbar.Multiplier
import DOZZ.FourPoint.Crossing.ConnectionDet
import DOZZ.FourPoint.Crossing.DiagonalUniqueness
import DOZZ.FourPoint.Dual.ConnectionAlgebra
import DOZZ.FourPoint.Dual.GammaRatios
import DOZZ.FourPoint.Dual.Domain
import DOZZ.Correlations.Residue.FullFromUnit
import DOZZ.Correlations.Symmetry.SymmetricExtended
import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
import DOZZ.Hypergeom.ClassificationDiagonalConnection
import DOZZ.Hypergeom.BasisRegularity
import DOZZ.Hypergeom.ODE.SlitPlaneGluing
import DOZZ.Hypergeom.PhysicalRange
import DOZZ.FourPoint.Diagonal.Assembly
import DOZZ.FourPoint.Dual.Parameters

/-! # The two dual channels and the second dual crossing seed -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology

universe u

namespace DOZZ.Proofs

/-- **The dual reflection identity on the whole seed domain**, for every witness of `R(α₁)`, from
the complete statement of `dual_full_fusion_and_asymptotic` at universe `u`: near `Q` by the fusion
and the classification, then continued in the first charge. -/
theorem dual_reflection_identity_of_fusion
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ)
    (γ μ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : IsReflectionData P γ α₁ B Z)
    (hFusion : ∀ {Ω : Type u} [MeasurableSpace Ω]
      {H : ℂ → ℂ → ℂ → ℂ → ℂ}
      (_hH : IsGaussHypergeometricFamily H)
      (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
      (γ μ α₁ α₂ α₃ η ξ : ℝ)
      (_hγ : 0 < γ) (_hγ₂ : γ < 2) (_hμ : 0 < μ)
      (_hη : 0 < η) (_hη₂ : η < γ / 2) (_hξ : 0 < ξ) (_hξ₂ : ξ < 1)
      (_hαlo : Q γ - η < α₁) (_hαhi : α₁ < Q γ)
      (_hα₂ : α₂ < Q γ) (_hα₃ : α₃ < Q γ)
      (_hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
      (_hslack₁ : (4 / γ) * (Q γ - α₁) < ξ)
      (_hslack₂ : (4 / γ) * (Q γ - α₁) <
        (1 - ξ) * (4 - γ * α₁ - 2 * γ * η))
      (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
        ∃ Z : Ω → Measure ℝ,
          IsSourceLateralProjection P X γ M Z ∧
          IsReflectionData P γ α₁ (B α₁) Z ∧
          let a := gaussParameterA γ (2 / γ) α₁ α₂ α₃
          let b := gaussParameterB γ (2 / γ) α₁ α₂ α₃
          let c := gaussParameterC γ (2 / γ) α₁
          let κ := (4 / γ) * (Q γ - α₁)
          (∃ r : ℂ → ℝ,
            (∀ z, fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
              structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ +
                reflectionR P γ μ α₁ (B α₁) Z *
                  structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                    (‖z‖ ^ κ : ℝ) + r z) ∧
              Tendsto (fun z => r z / ‖z‖ ^ κ)
                (nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0}) (nhds 0)) ∧
            (∀ z ∈ gaussCutPlane,
              fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
                structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
                    ‖gaussFMinus H a b c z‖ ^ 2 +
                  reflectionR P γ μ α₁ (B α₁) Z *
                    structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                      ‖gaussFPlus H a b c z‖ ^ 2)) :
    structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) α₁ α₂ α₃)
          (gaussParameterB γ (2 / γ) α₁ α₂ α₃) (gaussParameterC γ (2 / γ) α₁) =
      reflectionR P γ μ α₁ B Z * structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ :=
  dual_reflection_identity_continuation P X M γ μ α₂ α₃ hγ hγ2 hμ hα₂ hα₃ hX hM
    (fun β h1 h2 h3 B' Z' hB' => dual_reflection_identity_near_Q P X M γ μ β α₂ α₃ hγ hγ2 hμ
      h1 h2 hα₂ hα₃ h3 hX hM B' Z' hB' hFusion)
    α₁ hα₁ hs B Z hB

/-- **The second dual crossing identity on the whole seed domain**, given the dual reflection
identity at the first charges `α` and `ε`. -/
theorem dual_seed_two_identity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ α ε α' : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα : α < Q γ) (hε : ε < Q γ) (hα' : α' < Q γ)
    (hs : 2 * Q γ + 2 / γ < α + ε + α')
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (Bε Bα : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hRIα : structureConstant P M γ μ (α - 2 / γ) ε α' *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) α ε α')
          (gaussParameterB γ (2 / γ) α ε α') (gaussParameterC γ (2 / γ) α) =
      reflectionR P γ μ α Bα Z * structureConstant P M γ μ (2 * Q γ - α - 2 / γ) ε α')
    (hRIε : structureConstant P M γ μ (ε - 2 / γ) α α' *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) ε α α')
          (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε) =
      reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α') :
    reflectionR P γ μ ε Bε Z *
        structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
      dualCrossingL γ ε α α' *
        reflectionR P γ μ α Bα Z *
          structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α' := by
  let a := gaussParameterA γ (2 / γ) α ε α'
  let b := gaussParameterB γ (2 / γ) α ε α'
  let c := gaussParameterC γ (2 / γ) α
  let d₀ := structureConstant P M γ μ (α - 2 / γ) ε α'
  let d₁ := d₀ * gaussCoefficientRatio a b c
  let e₀ := structureConstant P M γ μ (ε - 2 / γ) α α'
  let e₁ := e₀ * gaussCoefficientRatio (gaussParameterA γ (2 / γ) ε α α')
    (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε)
  let u := Real.Gamma c * Real.Gamma (c - a - b) * (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
  let v := Real.Gamma c * Real.Gamma (a + b - c) * (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
  let w := Real.Gamma (2 - c) * Real.Gamma (c - a - b) * (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
  let x := Real.Gamma (2 - c) * Real.Gamma (a + b - c) * (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
  obtain ⟨H, hH⟩ := gauss_hypergeometric_exists
  obtain ⟨ha, hab, hbc, hc1, hδ, hδ1, -, hK₂⟩ :=
    gauss_physical_parameter_range γ (2 / γ) α ε α' hγ hγ2 (Or.inr rfl) hs hα hε hα'
  have hc : 0 < c := ha.trans (hab.trans hbc)
  have hcn : ∀ n : ℤ, c ≠ (n : ℝ) := fun n hn => seeds_ne_int_of_mem_Ioo hc hc1 n (by exact_mod_cast hn)
  have hδn : ∀ n : ℤ, c - a - b ≠ (n : ℝ) := fun n hn => seeds_ne_int_of_mem_Ioo hδ hδ1 n (by exact_mod_cast hn)
  have hconstraint : gaussK₁ a b c * d₀ + gaussK₂ a b c * d₁ = 0 := by
    dsimp [d₁]; linear_combination d₀ * gaussCoefficientRatio_mul_K₂_add_K₁_eq_zero a b c hK₂.ne'
  have hcross : d₀ * u * v + d₁ * w * x = 0 := by
    calc _ = Real.Gamma (c - a - b) * Real.Gamma (a + b - c) * (gaussK₁ a b c * d₀ + gaussK₂ a b c * d₁) := by
          simp only [u, v, w, x, gaussK₁, gaussK₂]; ring
      _ = 0 := by rw [hconstraint, mul_zero]
  have htransfer := gauss_diagonal_one_basis_of_constraint hH a b c d₀ d₁ hcn hδn hconstraint
  have hclass₀ := degenerateFourPoint_diagonal_classification hH P X M γ μ (2 / γ) α ε α' hγ hγ2 hμ (Or.inr rfl) hα hε hα' hs hX hM
  have hclass₁ := degenerateFourPoint_diagonal_classification hH P X M γ μ (2 / γ) ε α α' hγ hγ2 hμ (Or.inr rfl) hε hα hα' (by linarith) hX hM
  have hC := dual_seed_channel_parameter γ α ε α' hγ.ne'
  have he : ∀ z ∈ gaussCutPlane,
      (d₀ * u ^ 2 + d₁ * w ^ 2) * ‖gaussGMinus H a b c z‖ ^ 2 + (d₀ * v ^ 2 + d₁ * x ^ 2) * ‖gaussGPlus H a b c z‖ ^ 2 =
        e₀ * ‖gaussGMinus H a b c z‖ ^ 2 + e₁ * ‖gaussGPlus H a b c z‖ ^ 2 := fun z hz => by
    have hbas : gaussFMinus H (gaussParameterA γ (2 / γ) ε α α') (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε) (1 - z) =
          gaussGMinus H a b c z ∧
        gaussFPlus H (gaussParameterA γ (2 / γ) ε α α') (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε) (1 - z) =
          gaussGPlus H a b c z := by
      have hA : gaussParameterA γ (2 / γ) ε α α' = a := by unfold a gaussParameterA; ring
      have hB : gaussParameterB γ (2 / γ) ε α α' = b := by unfold b gaussParameterB; ring
      have hCC : (gaussParameterC γ (2 / γ) ε : ℂ) = 1 + (a : ℂ) + (b : ℂ) - (c : ℂ) := by rw [hC]; push_cast; ring
      unfold gaussFMinus gaussFPlus gaussGMinus gaussGPlus
      rw [hA, hB, hCC, show 1 - (1 + (a : ℂ) + (b : ℂ) - (c : ℂ)) = (c : ℂ) - (a : ℂ) - (b : ℂ) by ring,
        show (a : ℂ) - (1 + (a : ℂ) + (b : ℂ) - (c : ℂ)) + 1 = (c : ℂ) - (b : ℂ) by ring,
        show (b : ℂ) - (1 + (a : ℂ) + (b : ℂ) - (c : ℂ)) + 1 = (c : ℂ) - (a : ℂ) by ring,
        show 2 - (1 + (a : ℂ) + (b : ℂ) - (c : ℂ)) = 1 + (c : ℂ) - (a : ℂ) - (b : ℂ) by ring]
      exact ⟨rfl, rfl⟩
    calc _ = d₀ * ‖gaussFMinus H a b c z‖ ^ 2 + d₁ * ‖gaussFPlus H a b c z‖ ^ 2 := (htransfer z hz).symm
      _ = fourPointT P M γ μ (-(2 / γ)) α ε α' z := by rw [hclass₀ z hz]; dsimp [d₁, d₀]; ring
      _ = _ := by
        rw [dual_fourPoint_reflection P X M γ μ α ε α' hγ hγ2 hX hM z,
          hclass₁ (1 - z) (one_sub_gaussCutPlane_subset_gaussCutPlane hz), hbas.1, hbas.2]; dsimp [e₀, e₁]; ring
  have hE := (crossing_one_channel_coefficients_unique hH a b c _ _ e₀ e₁ hδn he).2.symm
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hGδ : Real.Gamma (c - a - b) ≠ 0 := (Real.Gamma_pos_of_pos hδ).ne'
  have hGca : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGcb : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGac : Real.Gamma (a - c + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGbc : Real.Gamma (b - c + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2c : Real.Gamma (2 - c) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hGc hGδ) (inv_ne_zero hGca)) (inv_ne_zero hGcb)
  have hL : x * (u * x - v * w) / u = dualCrossingL γ ε α α' := by
    rw [show u * x - v * w = (c - 1) / (c - a - b) from crossing_connection_det_real a b c hcn hδn]
    have hxu : x * ((c - 1) / (c - a - b)) / u =
        ((c - 1) / (c - a - b)) * (Real.Gamma (2 - c) / Real.Gamma c) *
          (Real.Gamma (-(c - a - b)) / Real.Gamma (c - a - b)) * lR (c - a) * lR (c - b) := by
      dsimp only [x, u]; unfold lR
      rw [show 1 - (c - a) = a - c + 1 by ring, show 1 - (c - b) = b - c + 1 by ring, show -(c - a - b) = a + b - c by ring]
      field_simp
    rw [hxu, dual_connection_second_multiplier a b c (c - a - b) hc hc1 hδ hδ1]
    unfold dualCrossingL; simp only [lFun_ofReal_re_eq_lR]; rw [hC]
    rw [show 1 - (c - a - b) - 1 = -(c - a - b) by ring, show 1 - (c - a - b) - a - b + 1 = 2 - c by ring,
      show 1 - (c - a - b) - a = 1 - c + b by ring, show 1 - (c - a - b) - b = 1 - c + a by ring]
  have hswap : structureConstant P M γ μ (2 * Q γ - α - 2 / γ) ε α' =
      structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α' := by
    rw [residue_structureConstant_eq_unitVolume, residue_structureConstant_eq_unitVolume,
      (unitVolumeStructureConstant_symmetric_extended P X M γ (2 * Q γ - α - 2 / γ) ε α' hγ hγ2 hX hM
        (seeds_reflected_triple hγ hγ2 hε hα' hα hs).2).1,
      show sExp γ ε (2 * Q γ - α - 2 / γ) α' = sExp γ (2 * Q γ - α - 2 / γ) ε α' by unfold sExp; ring]
  have h2 := dual_connection_diagonal_second_from_second d₀ d₁ u v w x hcross hu
  change e₁ = _
  rw [show e₁ = _ from hE.trans h2, ← hswap, mul_assoc (dualCrossingL γ ε α α'), ← hRIα, ← hL]
  dsimp [d₁, d₀]; ring

end DOZZ.Proofs

end
