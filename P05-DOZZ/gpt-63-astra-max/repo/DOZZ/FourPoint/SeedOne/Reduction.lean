/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Dual.SourceCopiedInverseBound
public import DOZZ.ShiftEquations.Shifts.Seeds.Continuation

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology

/-!
# The two channels of the dual degenerate four-point function

For charges `α, ε, α' < Q` with `α + ε + α' > 2Q + 2/γ`, the reduced four-point function with
the `-2/γ` insertion is diagonal in the basis at `0` (the classification
`DOZZ.degenerateFourPoint_diagonal_classification` at `χ = 2/γ` for `(α, ε, α')`) and, through the
exchange `z ↦ 1 - z` of its first two charges (`dual_fourPoint_reflection`), diagonal in the basis
at `1` (the same classification for `(ε, α, α')`). The connection matrix between the two bases
then fixes the four coefficients against each other; in particular the first zero-channel
coefficient `C(α - 2/γ, ε, α')` is the dual crossing multiplier times the second one-channel
coefficient `C(ε - 2/γ, α, α') ρ(ε, α, α')` ([KRV, Propositions 9.9 and 9.10], which proceed
along the same lines as [KRV, Proposition 9.8]).
-/

/-- **The first zero-channel coefficient from the second one-channel coefficient**:
`C(α - 2/γ, ε, α') = dualCrossingMultiplier(α', α, ε) · C(ε - 2/γ, α, α') ρ(ε, α, α')`, on the whole
seed domain, from the classification alone. -/
theorem dual_first_coefficient_of_classification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ α ε α' : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα : α < Q γ) (hε : ε < Q γ) (hα' : α' < Q γ)
    (hs : 2 * Q γ + 2 / γ < α + ε + α')
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    structureConstant P M γ μ (α - 2 / γ) ε α' =
      dualCrossingMultiplier γ α' α ε *
        (structureConstant P M γ μ (ε - 2 / γ) α α' *
          gaussCoefficientRatio (gaussParameterA γ (2 / γ) ε α α')
            (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε)) := by
  obtain ⟨H, hH⟩ := DOZZ.gauss_hypergeometric_exists
  let a := gaussParameterA γ (2 / γ) α ε α'
  let b := gaussParameterB γ (2 / γ) α ε α'
  let c := gaussParameterC γ (2 / γ) α
  let d₀ := structureConstant P M γ μ (α - 2 / γ) ε α'
  let d₁ := d₀ * gaussCoefficientRatio a b c
  let u := Real.Gamma c * Real.Gamma (c - a - b) *
    (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
  let v := Real.Gamma c * Real.Gamma (a + b - c) * (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
  let w := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
    (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
  let x := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
  let e₀ := structureConstant P M γ μ (ε - 2 / γ) α α'
  let e₁ := e₀ * gaussCoefficientRatio (gaussParameterA γ (2 / γ) ε α α')
    (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε)
  obtain ⟨ha, hab, hbc, hc1, hδ, hδ1, _, hK₂⟩ :=
    DOZZ.gauss_physical_parameter_range γ _ α ε α' hγ hγ2 (Or.inr rfl) hs hα hε hα'
  have hb : 0 < b := lt_trans ha hab
  have hc : 0 < c := lt_trans hb hbc
  have ha1 := lt_trans (lt_trans hab hbc) hc1
  have hb1 := lt_trans hbc hc1
  have hcn : ∀ n : ℤ, c ≠ n := by
    intro n hn
    have h0 : (0 : ℝ) < n := by exact hn.symm ▸ hc
    have h1 : (n : ℝ) < 1 := by exact hn.symm ▸ hc1
    have hn0 : 0 < n := by exact_mod_cast h0
    have hn1 : n < 1 := by exact_mod_cast h1
    omega
  have hδn : ∀ n : ℤ, c - a - b ≠ n := by
    intro n hn
    have h1 : (n : ℝ) < 1 := by exact hn.symm ▸ hδ1
    have hn0 : 0 < n := by exact_mod_cast hn.symm ▸ hδ
    have hn1 : n < 1 := by exact_mod_cast h1
    omega
  have hratio := gaussCoefficientRatio_mul_K₂_add_K₁_eq_zero a b c hK₂.ne'
  have hconstraint : gaussK₁ a b c * d₀ + gaussK₂ a b c * d₁ = 0 := by
    dsimp [d₁]
    linear_combination d₀ * hratio
  have hcross : d₀ * u * v + d₁ * w * x = 0 := by
    trans Real.Gamma (c - a - b) * Real.Gamma (a + b - c) *
      (gaussK₁ a b c * d₀ + gaussK₂ a b c * d₁)
    · dsimp [u, v, w, x, gaussK₁, gaussK₂]
      ring
    rw [hconstraint, mul_zero]
  have htransfer := gauss_diagonal_one_basis_of_constraint hH a b c d₀ d₁ hcn hδn hconstraint
  have h22 := degenerateFourPoint_diagonal_classification hH P X M γ μ (2 / γ) α ε α' hγ hγ2 hμ
    (Or.inr rfl) hα hε hα' hs hX hM
  /- **The one-channel form**: the classification for `(ε, α, α')`, read through `z ↦ 1 - z`, is a
diagonal form of the four-point function of `(α, ε, α')` in the basis at `1`. -/
  have hone :
      ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(2 / γ)) α ε α' z =
        structureConstant P M γ μ (ε - 2 / γ) α α' *
            ‖gaussGMinus H (gaussParameterA γ (2 / γ) α ε α') (gaussParameterB γ (2 / γ) α ε α')
              (gaussParameterC γ (2 / γ) α) z‖ ^ 2 +
          structureConstant P M γ μ (ε - 2 / γ) α α' *
            gaussCoefficientRatio (gaussParameterA γ (2 / γ) ε α α')
              (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε) *
            ‖gaussGPlus H (gaussParameterA γ (2 / γ) α ε α') (gaussParameterB γ (2 / γ) α ε α')
              (gaussParameterC γ (2 / γ) α) z‖ ^ 2 := by
    have dual_channel_parameters :
        gaussParameterA γ (2 / γ) ε α α' = gaussParameterA γ (2 / γ) α ε α' ∧
          gaussParameterB γ (2 / γ) ε α α' = gaussParameterB γ (2 / γ) α ε α' ∧
          gaussParameterC γ (2 / γ) ε = 1 + gaussParameterA γ (2 / γ) α ε α' +
            gaussParameterB γ (2 / γ) α ε α' - gaussParameterC γ (2 / γ) α := by
      refine ⟨?_, ?_, ?_⟩
      · unfold gaussParameterA
        ring
      · unfold gaussParameterB
        ring
      · unfold gaussParameterA gaussParameterB gaussParameterC Q
        field_simp
        ring
    obtain ⟨hA, hB, hC⟩ := dual_channel_parameters
    intro z hz
    rw [dual_fourPoint_reflection P X M γ μ α ε α' hγ hγ2 hX hM z]
    rw [degenerateFourPoint_diagonal_classification hH P X M γ μ (2 / γ) ε α α' hγ hγ2 hμ
      (Or.inr rfl) hε hα hα' (by linarith) hX hM (1 - z) (one_sub_gaussCutPlane_subset_gaussCutPlane hz), hA, hB]
    unfold gaussFMinus gaussFPlus gaussGMinus gaussGPlus
    rw [show (gaussParameterC γ (2 / γ) ε : ℂ) =
      1 + gaussParameterA γ (2 / γ) α ε α' + gaussParameterB γ (2 / γ) α ε α' -
        gaussParameterC γ (2 / γ) α by
      exact_mod_cast hC]
    ring
  have he : ∀ z ∈ gaussCutPlane,
      (d₀ * u ^ 2 + d₁ * w ^ 2) * ‖gaussGMinus H a b c z‖ ^ 2 +
        (d₀ * v ^ 2 + d₁ * x ^ 2) * ‖gaussGPlus H a b c z‖ ^ 2 =
          e₀ * ‖gaussGMinus H a b c z‖ ^ 2 + e₁ * ‖gaussGPlus H a b c z‖ ^ 2 := by
    intro z hz
    refine Eq.trans (htransfer z hz).symm ?_
    rw [← hone z hz]
    grind
  have hE := (crossing_one_channel_coefficients_unique hH a b c
    _ _ e₀ e₁ hδn he).2.symm
  have hex := crossing_diagonal_coefficient_extraction a b c d₀ d₁ e₁
    ha ha1 hb hb1 hc hc1 hδ hδ1 hcn hδn hcross hE
  convert hex using 2
  symm
  unfold dualCrossingMultiplier
  simp only [lFun_ofReal_re_eq_lR]
  rfl

end DOZZ.Proofs

section

/-!
# The first dual crossing seed from the dual fusion statement

For `α, ε, α' < Q` with `α + ε + α' > 2Q + 2/γ`:

* the two-channel identity (`dual_first_coefficient_of_classification`, classification
  only) gives `C(α - 2/γ, ε, α') = M · C(ε - 2/γ, α, α') ρ(ε, α, α')`, with `M` the dual crossing
  multiplier;
* the reflection identity at `α₁ = ε` (`dual_reflection_identity_near_Q` from the dual fusion
  statement near `Q`, continued over the whole interval by
  `dual_reflection_identity_continuation`) gives
  `C(ε - 2/γ, α, α') ρ(ε, α, α') = R(ε) C(2Q - ε - 2/γ, α, α')`;
* permutation symmetry of the structure constant reorders the last factor.

This is `dual_crossing_seed_one` ([KRV, Proposition 9.9]), from the conclusion of
`dual_full_fusion_and_asymptotic` alone.
-/

open MeasureTheory Filter Topology _root_.Set

universe u

namespace DOZZ.Proofs

/-- Swapping the first two charges of a structure constant in the extended Seiberg domain. -/
theorem structureConstant_swap12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) {γ μ a b c : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (h : ExtendedSeiberg3 γ a b c) :
    structureConstant P M γ μ a b c = structureConstant P M γ μ b a c := by
  rw [residue_structureConstant_eq_unitVolume, residue_structureConstant_eq_unitVolume,
    (unitVolumeStructureConstant_symmetric_extended P X M γ a b c hγ hγ2 hX hM h).1]
  unfold sExp; ring_nf

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Proof of `dual_crossing_seed_one`: the dual-fusion reduction applied to
`dual_full_fusion_and_asymptotic`. -/

theorem dual_crossing_seed_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α ε α' : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hα : α < Q γ) (hε : ε < Q γ) (hα' : α' < Q γ)
    (hs : 2 * Q γ + 2 / γ < α + ε + α')
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ Bε : Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ ε Bε Z ∧
        structureConstant P M γ μ (α - 2 / γ) ε α' =
          dualCrossingMultiplier γ α' α ε *
            reflectionR P γ μ ε Bε Z *
              structureConstant P M γ μ α (2 * Q γ - ε - 2 / γ) α' := by
  /- **The first dual crossing seed from the dual fusion statement.** `hFusion` is the
  conclusion of `dual_full_fusion_and_asymptotic`, quantified over all probability spaces of the
  universe of `Ω`. -/
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  -- the witnesses
  obtain ⟨A, hXcA, hAm, hA0, hBf, hBb, hInd, hLm, hIndL, hLat⟩ :=
    equatorGFF_lateral_GMC_decomposition P X M γ hγ hγ₂ hX hM
  have hSLP : IsSourceLateralProjection P X γ M
      (fun ω => lateralProjectedGMC γ (A ω) (M ω)) :=
    ⟨hX, hM, A, hXcA, hAm, hA0, hBf, hBb, hInd, hLm, hIndL, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨B, hB⟩ := exists_reflectionData_family P X γ M _ hSLP hLat
  refine ⟨B ε, fun ω => lateralProjectedGMC γ (A ω) (M ω), hSLP, hB ε hε, ?_⟩
  -- the reflection identity at `ε` for the spectators `(α, α')`
  -- the two-channel identity
  -- permutation symmetry of the last factor
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  rw [dual_first_coefficient_of_classification P X M γ μ α ε α' hγ hγ₂ hμ hα hε hα' hs
    hX hM, dual_reflection_identity_continuation P X M γ μ α α' hγ hγ₂ hμ hα hα' hX hM
    (fun α₁ hα₁ hnear hs₁ B₁ Z₁ hB₁ =>
      dual_reflection_identity_near_Q P X M γ μ α₁ α α' hγ hγ₂ hμ hα₁ hnear hα hα' hs₁ hX hM B₁
        Z₁ hB₁ dual_full_fusion_and_asymptotic)
    ε hε (by linarith) (B ε) _ (hB ε hε), structureConstant_swap12 P X M hγ hγ₂ hX hM (extendedSeiberg3_of_lt hγ (by linarith) hα hα' (by linarith) (by linarith) (by linarith)
    (by linarith))]
  ring

end DOZZ.Proofs
