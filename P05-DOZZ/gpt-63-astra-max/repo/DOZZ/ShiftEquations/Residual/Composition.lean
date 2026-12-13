/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.DualFirstCase.Assembly
public import DOZZ.ShiftEquations.Gluing.ReflectedAssembly

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# The residual factor from the first and the first-case dual structure shifts

Put `η₀ = min η (γ/4)`. For `α₂, α₃` in `(Q - η₀, Q)` the first structure shift
(`structureConstant_first_shift_strip`) and the first-case dual structure shift
(`structureConstant_dual_shift_strip_first_case`, `η₀ ≤ γ/4`) give a joint representative
(`exists_joint_representative`); the removable-periodic quotient
(`structureConstant_DOZZ_quotient_removable_periodic`) and the dense periods `γ, 4/γ` make `C = c D`
on the slice, and the zero mode `α₁ = 2Q - α₂ - α₃` (where `C̄ = 2/γ` and the normalized DOZZ
companion tends to `2/γ`) fixes `c = 1`. This is the calibrated identity on the small cube; the
continuation `roots_unitVolume_of_cube` (with
`unitVolumeStructureConstant_holomorphic_near_extended_domain` along affine charge lines) carries it
to every pole-free extended triple, in particular to the cube of size `η` (where `s > 0` since
`3η < Q`).
-/

/-- **The residual factor from the first structure shift and the first-case dual structure shift.**
`hFirstStrip` is the conclusion of `DOZZ.structureConstant_first_shift_strip` at the given field, chaos and
coupling; `hDualStripFirstCase` is the first case `η ≤ γ/4` of the dual structure shift
(`structureConstant_dual_shift_strip_first_case`), restricted to its structure-constant clauses. -/
theorem unitVolume_residual_factor_eq_one_of_shifts
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ) (U : ℂ → ℂ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hγirr : Irrational (γ ^ 2)) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ ∧ 3 * η < Q γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hU : IsUpsilon γ U)
    (hFirstStrip : ∀ η' : ℝ, (0 < η' ∧ Q γ - 2 * η' > γ) → ∀ α₂ α₃ : ℝ,
      (Q γ - η' < α₂ ∧ α₂ < Q γ) → (Q γ - η' < α₃ ∧ α₃ < Q γ) →
      ∃ h : ℝ, 0 < h ∧ ∃ C : ℂ → ℂ,
        MeromorphicOn C {z | |z.im| < h} ∧
        (∀ α : ℝ, 2 * η' < α → α < Q γ →
          C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
        ∀ᶠ z in codiscrete ℂ,
          C (z + γ / 2) =
            -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
              C (z - γ / 2))
    (hDualStripFirstCase : ∀ η' : ℝ, (0 < η' ∧ Q γ - 2 * η' > γ) → η' ≤ γ / 4 → ∀ α₂ α₃ : ℝ,
      (Q γ - η' < α₂ ∧ α₂ < Q γ) → (Q γ - η' < α₃ ∧ α₃ < Q γ) →
      ∃ h : ℝ, 0 < h ∧ ∃ C : ℂ → ℂ,
        MeromorphicOn C {z | |z.im| < h} ∧
        (∀ α : ℝ, 2 * η' < α → α < Q γ →
          C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
        ∀ᶠ z in codiscrete ℂ,
          C (z + 2 / γ) =
            -(1 / (Real.pi * dualMu γ μ)) *
              shiftCoeffA γ (2 / γ) z α₂ α₃ * C (z - 2 / γ)) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ cγ : ℂ, cγ = 1 ∧
              ∀ α₁ α₂ α₃ : ℝ,
                Q γ - η < α₁ → α₁ < Q γ →
                Q γ - η < α₂ → α₂ < Q γ →
                Q γ - η < α₃ → α₃ < Q γ →
                  (unitVolumeStructureConstant P M γ α₁ α₂ α₃ : ℂ) =
                    cγ * ((μ : ℂ) ^ ((sExp γ α₁ α₂ α₃ : ℂ)) /
                      Complex.Gamma (sExp γ α₁ α₂ α₃ : ℂ) *
                        dozzFormula γ μ U (α₁ : ℂ) (α₂ : ℂ) (α₃ : ℂ)) := by
  obtain ⟨hη0, hηγ, hη3⟩ := hη
  -- the small cube
  set η₀ : ℝ := min η (γ / 4) with hη₀
  have hη₀le : η₀ ≤ η := min_le_left _ _
  have hη₀4 : η₀ ≤ γ / 4 := min_le_right _ _
  have hη₀0 : 0 < η₀ := lt_min hη0 (by positivity)
  have hη₀γ : Q γ - 2 * η₀ > γ := by linarith
  have hη₀3 : 3 * η₀ < Q γ := by linarith
  -- the witnesses
  obtain ⟨A, hXcA, hAm, hA0, hBf, hBb, hInd, hLm, hIndL, hLat⟩ :=
    equatorGFF_lateral_GMC_decomposition P X M γ hγ hγ2 hX hM
  have hSLP : IsSourceLateralProjection P X γ M
      (fun ω => lateralProjectedGMC γ (A ω) (M ω)) :=
    ⟨hX, hM, A, hXcA, hAm, hA0, hBf, hBb, hInd, hLm, hIndL, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨B, hB⟩ := exists_reflectionData_family P X γ M _ hSLP hLat
  refine ⟨B, fun ω => lateralProjectedGMC γ (A ω) (M ω), hSLP, fun α _ hα => hB α hα, 1, rfl,
    fun α₁ α₂ α₃ h1 h2 h3 h4 h5 h6 => ?_⟩
  have hs : 0 < sExp γ α₁ α₂ α₃ := by
    exact div_pos (by linarith) hγ
  rw [one_mul]
  refine roots_unitVolume_of_cube P X M γ μ η₀ hγ hγ2 hμ hη₀0 hη₀3 U hU hX hM ?_ α₁ α₂ α₃
    (roots_extended_cube hγ hη3 h1 h2 h3 h4 h5 h6)
    (fun n hn => by
      linarith)
  intro a b c ha1 ha2 hb1 hb2 hc1 hc2
  have hjoint := exists_joint_representative P M (η := η₀) (α₂ := b) (α₃ := c)
    (by linarith) (hFirstStrip η₀ ⟨hη₀0, hη₀γ⟩ b c ⟨hb1, hb2⟩ ⟨hc1, hc2⟩)
    (hDualStripFirstCase η₀ ⟨hη₀0, hη₀γ⟩ hη₀4 b c ⟨hb1, hb2⟩ ⟨hc1, hc2⟩)
  obtain ⟨c₀, hc₀⟩ := slice_constant_of_joint P M hγ hγ2 hγirr hμ ⟨hη₀0, hη₀γ⟩
    ⟨hb1, hb2⟩ ⟨hc1, hc2⟩ hU hjoint
  exact slice_identity_calibrated P X M hγ hγ2 hμ hX hM hU ⟨hη₀0, hη₀γ⟩ ⟨hb1, hb2⟩
    ⟨hc1, hc2⟩ hc₀ a (by linarith) ha2

end DOZZ.Proofs

section

/-!
# The residual factor from the γ/2 crossing, the two dual seeds and the off-pole identification

The residual-factor statement `unitVolume_residual_factor_eq_one` (the single input of the
conditional assembly `dozz_main_of_residual_factor` of the DOZZ formula) follows from
`unitVolume_residual_factor_eq_one_of_shifts` with

* the first structure shift closed (`structureConstant_first_shift_strip_unconditional`, from the
  unreflected formula), and
* the first-case dual structure shift (`structureConstant_dual_shift_strip_first_case`) from the two
  dual crossing seeds, the reflected shift and gluing
  (`structureConstant_reflected_shift_and_gluing`) and the off-pole identification
  `reflection_Rtheor_off_poles`; the reflected shift and gluing come from the crossing alone
  (`structureConstant_reflected_shift_and_gluing_of_crossing`).

The four inputs are the statements of `gammaHalf_crossing`, `dual_crossing_seed_one`,
`dual_crossing_seed_two` and `reflection_Rtheor_off_poles`.
-/

open MeasureTheory Filter Topology _root_.Set

universe u

namespace DOZZ.Proofs

/-- **The residual factor from the γ/2 crossing, the two dual seeds and the off-pole
identification.** -/
theorem unitVolume_residual_factor_eq_one_of_crossing_seeds
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ) (U : ℂ → ℂ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hγirr : Irrational (γ ^ 2)) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ ∧ 3 * η < Q γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hU : IsUpsilon γ U)
    (hCross : ∀ {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ α' ε α : ℝ)
    (_hγ : 0 < γ) (_hγ₂ : γ < 2) (_hμ : 0 < μ)
    (_hεlo : γ / 2 < ε) (_hεhi : ε < 2 / γ)
    (_hα : α < Q γ) (_hα' : α' < Q γ)
    (_hs : 2 * Q γ < α + α' + ε - γ / 2)
    (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M),
    structureConstant P M γ μ (α' - γ / 2) ε α =
        gammaHalfCrossingMultiplier γ μ α' ε α *
          structureConstant P M γ μ α' (ε + γ / 2) α ∧
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
    (hseedOne : ∀ {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α ε α' : ℝ)
    (_hγ : 0 < γ) (_hγ₂ : γ < 2) (_hμ : 0 < μ)
    (_hα : α < Q γ) (_hε : ε < Q γ) (_hα' : α' < Q γ)
    (_hs : 2 * Q γ + 2 / γ < α + ε + α')
    (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M),
    ∃ Bε : Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ ε Bε Z ∧
        structureConstant P M γ μ (α - 2 / γ) ε α' =
          dualCrossingMultiplier γ α' α ε *
            reflectionR P γ μ ε Bε Z *
              structureConstant P M γ μ α (2 * Q γ - ε - 2 / γ) α')
    (hseedTwo : ∀ {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α ε α' : ℝ)
    (_hγ : 0 < γ) (_hγ₂ : γ < 2) (_hμ : 0 < μ)
    (_hα : α < Q γ) (_hε : ε < Q γ) (_hα' : α' < Q γ)
    (_hs : 2 * Q γ + 2 / γ < α + ε + α')
    (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M),
    ∃ Bε Bα : Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ ε Bε Z ∧
        IsReflectionData P γ α Bα Z ∧
        reflectionR P γ μ ε Bε Z *
            structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
          dualCrossingL γ ε α α' *
            reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α')
    (hOff : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (γ μ α : ℝ)
    (_hγ : 0 < γ) (_hγ2 : γ < 2) (_hμ : 0 < μ)
    (_hα : γ / 2 < α ∧ α < Q γ) (_hPole : ReflectionPoleFree γ α)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (_hData : IsReflectionData P γ α B Z),
    (reflectionR P γ μ α B Z : ℂ) = reflectionDOZZ γ μ (α : ℂ)) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ cγ : ℂ, cγ = 1 ∧
              ∀ α₁ α₂ α₃ : ℝ,
                Q γ - η < α₁ → α₁ < Q γ →
                Q γ - η < α₂ → α₂ < Q γ →
                Q γ - η < α₃ → α₃ < Q γ →
                  (unitVolumeStructureConstant P M γ α₁ α₂ α₃ : ℂ) =
                    cγ * ((μ : ℂ) ^ ((sExp γ α₁ α₂ α₃ : ℂ)) /
                      Complex.Gamma (sExp γ α₁ α₂ α₃ : ℂ) *
                        dozzFormula γ μ U (α₁ : ℂ) (α₂ : ℂ) (α₃ : ℂ)) := by
  refine unitVolume_residual_factor_eq_one_of_shifts P X M γ μ η U hγ hγ2 hγirr hμ hη hX hM hU
    (fun η' hη' α₂ α₃ hα₂ hα₃ =>
      structureConstant_first_shift_strip_unconditional P X M γ μ η' hγ hγ2 hμ hη' hX hM α₂ α₃ hα₂ hα₃)
    (fun η' hη' hsmall α₂ α₃ hα₂ hα₃ => ?_)
  obtain ⟨-, -, -, -, h, hh, C, -, hCm, -, hCv, -, -, -, hs⟩ :=
    structureConstant_dual_shift_strip_first_case P X M γ μ η' hγ hγ2 hγirr hμ hη' hX hM α₂ α₃ hα₂
      hα₃ hsmall hseedOne hseedTwo
      (fun P X M γ μ η hγ hγ2 hμ hη hX hM α₂ α₃ hα₂ hα₃ =>
        structureConstant_reflected_shift_and_gluing_of_crossing P X M γ μ η hγ hγ2 hμ hη hX hM α₂
          α₃ hα₂ hα₃ (fun μ' α' ε α hμ' h1 h2 h3 h4 h5 =>
            (hCross P X M γ μ' α' ε α hγ hγ2 hμ' h1 h2 h3 h4 h5 hX hM).2))
      hOff
  exact ⟨h, hh, C, hCm, hCv, hs⟩

end DOZZ.Proofs

end
