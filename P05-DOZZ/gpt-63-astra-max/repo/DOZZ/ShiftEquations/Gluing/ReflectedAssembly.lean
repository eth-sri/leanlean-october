/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.ReflectedEnd.Formula
public import DOZZ.ShiftEquations.FirstStrip.Strip

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# The reflected shift and gluing from the first shifts and the two γ/2 diagonal formulas

For real `α₁` with `Q - γ/16 < α₁ < Q`, the classification
(`DOZZ.degenerateFourPoint_diagonal_classification`) and the reflected formula
(`DOZZ.gammaHalf_reflected_formula`) give `R(α₁) C(2Q - α₁ - γ/2) = ρ C(α₁ - γ/2)`; with the first
reflection shift (`DOZZ.reflectionR_first_shift_meromorphic`) at `α₁ + γ/2` and the Gamma identity
`ρ D = 𝒜`, this is the reflected shift at `α₁` ([KRV, Corollary 10.2], erratum K11, see
docs/ERRATA-AND-DEVIATIONS.md). Both sides are meromorphic on a strip, so it holds near every point
of the strip. Combined with the first structure shift (`DOZZ.structureConstant_first_shift_strip`)
at `z - γ/2` it gives the gluing `C(z) = R(z) C(2Q - z)` ([KRV, Lemma 10.5]). Cutting both functions
off outside a thinner strip makes both identities hold along the codiscrete filter of `ℂ`.
-/

/-- On the near-`Q` window, the Gauss parameter `c` of the γ/2 formulas lies in `(0, 1)`. -/
theorem gaussParameterC_half_mem {γ α₁ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (h1 : Q γ - γ / 16 < α₁) (h2 : α₁ < Q γ) :
    0 < gaussParameterC γ (γ / 2) α₁ ∧ gaussParameterC γ (γ / 2) α₁ < 1 := by
  unfold gaussParameterC
  constructor <;> nlinarith

/-- **The reflected coefficient at real charges near `Q`**
(`DOZZ.degenerateFourPoint_diagonal_classification` and `DOZZ.gammaHalf_reflected_formula` at the
same charges): `R(α₁) C(2Q - α₁ - γ/2) = ρ C(α₁ - γ/2)`. -/
theorem reflected_coefficient_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) {γ μ α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hDiagonal : ∀ {H : ℂ → ℂ → ℂ → ℂ → ℂ}, IsGaussHypergeometricFamily H → ∀ α₁ : ℝ,
      α₁ < Q γ → 2 * Q γ + γ / 2 < α₁ + α₂ + α₃ →
      let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
      let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
      let c := gaussParameterC γ (γ / 2) α₁
      ∀ z ∈ gaussCutPlane,
        fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
            (‖gaussFMinus H a b c z‖ ^ 2 +
              gaussCoefficientRatio a b c * ‖gaussFPlus H a b c z‖ ^ 2))
    (hReflected : ∀ {H : ℂ → ℂ → ℂ → ℂ → ℂ}, IsGaussHypergeometricFamily H → ∀ α₁ : ℝ,
      α₁ < Q γ → 2 * Q γ + γ / 2 < α₁ + α₂ + α₃ → Q γ - α₁ < γ / 2 →
      (∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ γ * (Q γ - α₁) < ξ ∧
        γ * (Q γ - α₁) < (1 - ξ) * (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2)) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
        ∃ Z : Ω → Measure ℝ,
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
                    ‖gaussFPlus H a b c z‖ ^ 2)
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {B : ℝ → Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ}
    (hRD : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z)
    {α₁ : ℝ} (h1 : Q γ - γ / 16 < α₁) (h2 : α₁ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    reflectionR P γ μ α₁ (B α₁) Z * structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ =
      gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
          (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
        structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ := by
  have hc := gaussParameterC_half_mem hγ hγ2 h1 h2
  obtain ⟨B', Z', -, hRD', h37⟩ := hReflected hH α₁ h2 hs (by linarith)
    (by
        refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_⟩
        · nlinarith
        · nlinarith)
  have hK := second_coefficient_of_classification P M hH γ μ (γ / 2) α₁ α₂ α₃ _
    (complex_ne_int_of_mem_unit hc.1 hc.2) (hDiagonal hH α₁ h2 hs) (by
      intro z hz
      rw [← neg_div]
      exact h37 z hz)
  rw [reflectionR_eq_of_isReflectionData P P γ μ α₁ _ Z _ Z'
    (hRD α₁ (by
      have h2γ : γ / 16 < 2 / γ := by
        rw [div_lt_div_iff₀ (by norm_num) hγ]
        nlinarith
      rw [show Q γ = 2 / γ + γ / 2 from rfl] at h1
      linarith) h2) hRD', hK]

/-!
# The reflected shift and gluing from the two first shifts and the two γ/2 diagonal formulas

The reflected shift `R(z + γ/2) C(2Q - z - γ/2) = -𝒜(γ/2, z, α₂, α₃) C(z - γ/2)/(πμ)` holds at real
`z` near `Q` (`reflected_coefficient_real` with the first reflection shift and the Gamma identity),
hence near every point of the common strip. With the first structure shift
(`DOZZ.structureConstant_first_shift_strip`) at `z - γ/2` it gives the gluing
`C(z) = R(z) C(2Q - z)` near every point. Cutting `C` and `R` off outside a thinner strip makes both
identities hold along the codiscrete filter of `ℂ`.
-/

/-- **The reflected shift and gluing from its inputs.** `hFirstShift` and `hFirstStrip` are the conclusions of
`DOZZ.reflectionR_first_shift_meromorphic` and `DOZZ.structureConstant_first_shift_strip` at the
given field, chaos, coupling and charges; `hDiagonal` and `hReflected` are those of the classification
`DOZZ.degenerateFourPoint_diagonal_classification` (at `χ = γ/2`) and the reflected diagonal formula
`DOZZ.gammaHalf_reflected_formula` at the fixed `α₂, α₃`. -/
theorem structureConstant_reflected_shift_and_gluing_of_deps
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (α₂ α₃ : ℝ)
    (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ)
    (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ)
    (hFirstShift : ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
          ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
            MeromorphicOn R {z | |z.im| < h} ∧
            (∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
            ∀ᶠ z in codiscrete ℂ,
              R (z - γ / 2) =
                -(μ * Real.pi) * R z /
                  (lFun (-(γ ^ 2) / 4) *
                    lFun (γ * z / 2 - γ ^ 2 / 4) *
                    lFun (2 + γ ^ 2 / 2 - γ * z / 2)))
    (hFirstStrip : ∃ h : ℝ, 0 < h ∧ ∃ C : ℂ → ℂ,
      MeromorphicOn C {z | |z.im| < h} ∧
      (∀ α : ℝ, 2 * η < α → α < Q γ → C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
      ∀ᶠ z in codiscrete ℂ,
        C (z + γ / 2) =
          -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ * C (z - γ / 2))
    (hDiagonal : ∀ {H : ℂ → ℂ → ℂ → ℂ → ℂ}, IsGaussHypergeometricFamily H → ∀ α₁ : ℝ,
      α₁ < Q γ → 2 * Q γ + γ / 2 < α₁ + α₂ + α₃ →
      let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
      let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
      let c := gaussParameterC γ (γ / 2) α₁
      ∀ z ∈ gaussCutPlane,
        fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
            (‖gaussFMinus H a b c z‖ ^ 2 +
              gaussCoefficientRatio a b c * ‖gaussFPlus H a b c z‖ ^ 2))
    (hReflected : ∀ {H : ℂ → ℂ → ℂ → ℂ → ℂ}, IsGaussHypergeometricFamily H → ∀ α₁ : ℝ,
      α₁ < Q γ → 2 * Q γ + γ / 2 < α₁ + α₂ + α₃ → Q γ - α₁ < γ / 2 →
      (∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ γ * (Q γ - α₁) < ξ ∧
        γ * (Q γ - α₁) < (1 - ξ) * (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2)) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
        ∃ Z : Ω → Measure ℝ,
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
                    ‖gaussFPlus H a b c z‖ ^ 2) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) =
                  (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ,
                C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)) := by
  obtain ⟨hη0, hηγ⟩ := hη
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  obtain ⟨B, Z, hSLP, hRD, h₁, hh₁, R, hRm, hRval, hRshift⟩ := hFirstShift
  obtain ⟨h₂, hh₂, C, hCm, hCval, hCshift⟩ := hFirstStrip
  obtain ⟨H, hH⟩ := gauss_hypergeometric_exists
  set h := min h₁ h₂ with hhdef
  have hh : 0 < h := lt_min hh₁ hh₂
  have hRm' : MeromorphicOn R (horizontalStrip h) := fun z hz =>
    hRm z (show |z.im| < h₁ from lt_of_lt_of_le (show |z.im| < h from hz) (min_le_left _ _))
  have hCm' : MeromorphicOn C (horizontalStrip h) := fun z hz =>
    hCm z (show |z.im| < h₂ from lt_of_lt_of_le (show |z.im| < h from hz) (min_le_right _ _))
  -- the reflected shift at real charges near `Q`
  have hreal : ∀ α₁ : ℝ, Q γ - γ / 16 < α₁ → α₁ < Q γ →
      R (α₁ + γ / 2 - γ / 2) = -(μ * Real.pi) * R (α₁ + γ / 2) /
        (lFun (-(γ ^ 2) / 4) * lFun (γ * (α₁ + γ / 2) / 2 - γ ^ 2 / 4) *
          lFun (2 + γ ^ 2 / 2 - γ * (α₁ + γ / 2) / 2)) →
      R (α₁ + γ / 2) * C (2 * Q γ - α₁ - γ / 2) =
        -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) α₁ α₂ α₃ *
          C (α₁ - γ / 2) := by
    intro α₁ h1 h2 hshift
    have hD : lFun (-(γ ^ 2) / 4) *
        lFun (γ * (α₁ + γ / 2) / 2 - γ ^ 2 / 4) *
        lFun (2 + γ ^ 2 / 2 - γ * (α₁ + γ / 2) / 2) =
        lFun (-((γ / 2 : ℝ) : ℂ) ^ 2) * lFun (((γ / 2 : ℝ) : ℂ) * α₁) *
          lFun (2 + ((γ / 2 : ℝ) : ℂ) ^ 2 - ((γ / 2 : ℝ) : ℂ) * α₁) := by
      conv_lhs => lhs; lhs; rhs; equals -((γ / 2 : ℝ) : ℂ) ^ 2 => push_cast; ring
      conv_lhs => lhs; rhs; rhs; equals ((γ / 2 : ℝ) : ℂ) * α₁ => push_cast; ring
      conv_lhs => arg 2; arg 1; equals 2 + ((γ / 2 : ℝ) : ℂ) ^ 2 - ((γ / 2 : ℝ) : ℂ) * α₁ =>
        push_cast; ring
    have hγα₁ := mul_lt_mul_of_pos_left h2 hγ
    have hγα₁' := mul_lt_mul_of_pos_left h1 hγ
    have hγQ : γ * Q γ = 2 + γ ^ 2 / 2 := by rw [hQ]; field_simp
    have hγsq : γ ^ 2 < 4 := by linarith only [mul_self_lt_mul_self hγ.le hγ2]
    have hDne : lFun (-((γ / 2 : ℝ) : ℂ) ^ 2) * lFun (((γ / 2 : ℝ) : ℂ) * α₁) *
        lFun (2 + ((γ / 2 : ℝ) : ℂ) ^ 2 - ((γ / 2 : ℝ) : ℂ) * α₁) ≠ 0 := by
      conv_lhs => arg 2; arg 1; equals ((2 + (γ / 2) ^ 2 - γ / 2 * α₁ : ℝ) : ℂ) =>
        push_cast; ring
      conv_lhs => lhs; lhs; rhs; equals ((-(γ / 2) ^ 2 : ℝ) : ℂ) => push_cast; ring
      conv_lhs => lhs; rhs; rhs; equals ((γ / 2 * α₁ : ℝ) : ℂ) => push_cast; ring
      rw [lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR]
      exact_mod_cast mul_ne_zero (mul_ne_zero
        (lR_ne_zero_of_mem_neg (by linarith)
          (by linarith))
        (lR_ne_zero_of_mem_one_two (by linarith)
          (by linarith)))
        (lR_ne_zero_of_mem_one_two (by linarith)
          (by linarith))
    rw [add_sub_cancel_right, hD] at hshift
    have hcoef' : R α₁ * C (2 * Q γ - α₁ - γ / 2) =
        gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
          (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
          C (α₁ - γ / 2) := by
      rw [hRval α₁ (by rw [hQ] at h1; linarith) h2]
      conv_lhs => arg 2; equals (structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ : ℂ) =>
        conv_lhs => rhs; equals ((2 * Q γ - α₁ - γ / 2 : ℝ) : ℂ) => push_cast; ring
        exact hCval _ (by linarith) (by linarith)
      conv_rhs => rhs; equals (structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ : ℂ) =>
        conv_lhs => arg 1; equals ((α₁ - γ / 2 : ℝ) : ℂ) => push_cast; ring
        exact hCval _ (by linarith) (by linarith)
      exact_mod_cast reflected_coefficient_real P X M hγ hγ2 hDiagonal hReflected hH hRD h1 h2 (by linarith)
    have key := reflected_shift_algebra (mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ.ne') (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hDne hshift hcoef' (gaussCoefficientRatio_mul_eq_shiftCoeffA_half hγ
      (ne_of_lt (gaussParameterC_half_mem hγ hγ2 h1 h2).2))
    rw [key]
    conv_lhs => lhs; rhs; arg 2; equals (γ : ℂ) / 2 => push_cast; ring
    ring
  -- the reflected shift near every point of the strip
  set x₀ : ℝ := Q γ - γ / 32 with hx₀
  have hx₀1 : Q γ - γ / 16 < x₀ := by linarith
  have hx₀2 : x₀ < Q γ := by linarith
  have hshiftloc := (eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hRshift)
    (x₀ + γ / 2)
  set f : ℂ → ℂ := fun z => R (z + ((γ / 2 : ℝ) : ℂ)) * C (((2 * Q γ - γ / 2 : ℝ) : ℂ) - z)
    with hfdef
  set g : ℂ → ℂ := fun z => (-(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃) *
    C (z + (-(γ / 2) : ℝ)) with hgdef
  have hfg_real : ∀ᶠ t : ℝ in 𝓝[≠] x₀, f t = g t := by
    filter_upwards [((tendsto_ofReal_nhdsNE_slice x₀).eventually
      (ShiftGluing.eventually_comp_add _ hshiftloc)), eventually_nhdsWithin_of_eventually_nhds
      (eventually_of_mem (Ioo_mem_nhds hx₀1 hx₀2) fun t ht => ht)] with t ht hIt
    have := hreal t hIt.1 hIt.2 ht
    simp only [hfdef, hgdef, show t + ((γ / 2 : ℝ) : ℂ) = t + γ / 2 by push_cast; ring,
      show ((2 * Q γ - γ / 2 : ℝ) : ℂ) - t = 2 * Q γ - t - γ / 2 by push_cast; ring,
      show (t : ℂ) + ((-(γ / 2) : ℝ) : ℂ) = (t : ℂ) - γ / 2 by push_cast; ring]
    exact this
  have hfm : MeromorphicOn f (horizontalStrip h) :=
    (MeromorphicOn.comp_add_ofReal hRm' _).mul
      (MeromorphicOn.comp_ofReal_sub hCm' _)
  have hgm : MeromorphicOn g (horizontalStrip h) := fun z hz =>
    ((MeromorphicAt.const _ z).mul ((meromorphic_shiftCoeffA γ _ _ _) z)).mul
      ((MeromorphicOn.comp_add_ofReal hCm' _) z hz)
  have hx₀S : (x₀ : ℂ) ∈ horizontalStrip h := by
    change _ < h
    simpa using hh
  have hEq : ∀ w ∈ horizontalStrip h, f =ᶠ[𝓝[≠] w] g := fun w hw =>
    ShiftGluing.meromorphicOn_eventuallyEq_of_frequently hfm hgm
      (isPreconnected_horizontalStrip h) hx₀S hw
      ((tendsto_ofReal_nhdsNE_slice x₀).frequently hfg_real.frequently)
  -- the gluing near every point of the strip
  have hglue : ∀ w ∈ horizontalStrip h, ∀ᶠ z in 𝓝[≠] w, C z = R z * C (2 * Q γ - z) := by
    intro w hw
    have hw' : w - (γ / 2 : ℝ) ∈ horizontalStrip h := by
      simpa [sub_eq_add_neg] using add_ofReal_mem_horizontalStrip_glue hw (-(γ / 2))
    have h1 := ShiftGluing.eventually_comp_sub (z := w) _
      ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hCshift) (w - ((γ / 2 : ℝ) : ℂ)))
    have h2 := ShiftGluing.eventually_comp_sub _ (hEq _ hw')
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [hfdef, hgdef] at hz2
    conv at hz2 => lhs; lhs; rhs; ring
    conv at hz2 => lhs; rhs; rhs; equals 2 * Q γ - z => push_cast; ring
    conv at hz2 => rhs; rhs; rhs; equals z - γ / 2 - γ / 2 => push_cast; ring
    conv at hz2 => rhs; lhs; rhs; arg 3; equals z - γ / 2 => push_cast; ring
    conv at hz1 => lhs; rhs; equals z => push_cast; ring
    conv at hz1 => rhs; rhs; rhs; equals z - γ / 2 - γ / 2 => push_cast; ring
    conv at hz1 => rhs; lhs; rhs; arg 3; equals z - γ / 2 => push_cast; ring
    rw [hz1, hz2]
  -- packaging with cut-offs
  have himsub : ∀ (z : ℂ) (t : ℝ), |(t - z).im| = |z.im| := fun z t => by simp
  have himadd : ∀ (z : ℂ) (t : ℝ), |(z + t).im| = |z.im| := fun z t => by simp
  refine ⟨B, Z, hSLP, hRD, h / 2, half_pos hh, cutoffStrip (h / 2) C, cutoffStrip (h / 2) R,
    meromorphicOn_cutoffStrip hCm' (half_le_self hh.le),
    meromorphicOn_cutoffStrip hRm' (half_le_self hh.le), fun α h1 h2 => ?_, fun α h1 h2 => ?_,
    ?_, ?_⟩
  · rw [cutoffStrip_of_lt (by simpa using half_pos hh)]
    exact hCval α h1 h2
  · rw [cutoffStrip_of_lt (by simpa using half_pos hh)]
    exact hRval α h1 h2
  · rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
    intro x
    have hzero : ∀ z : ℂ, ¬ |z.im| < h / 2 → cutoffStrip (h / 2) C z =
        cutoffStrip (h / 2) R z * cutoffStrip (h / 2) C (2 * Q γ - z) := fun z hz => by
      rw [cutoffStrip_of_not_lt hz, cutoffStrip_of_not_lt hz, zero_mul]
    by_cases hx : |x.im| < h
    · filter_upwards [hglue x hx] with z hz
      by_cases hzk : |z.im| < h / 2
      · rw [cutoffStrip_of_lt hzk, cutoffStrip_of_lt hzk, cutoffStrip_of_lt (by
          simpa using hzk)]
        exact hz
      · exact hzero z hzk
    · have hxo : h / 2 < |x.im| := by
        have := not_lt.mp hx
        linarith
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds hxo)] with z hz
      exact hzero z (not_lt.mpr (le_of_lt hz))
  · rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
    intro x
    have hzero : ∀ z : ℂ, ¬ |z.im| < h / 2 →
        cutoffStrip (h / 2) R (z + γ / 2) * cutoffStrip (h / 2) C (2 * Q γ - z - γ / 2) =
          -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
            cutoffStrip (h / 2) C (z - γ / 2) := fun z hz => by
      have e1 : ¬ |(z + γ / 2).im| < h / 2 := by
        simpa using hz
      have e3 : ¬ |(z - γ / 2).im| < h / 2 := by
        simpa using hz
      rw [cutoffStrip_of_not_lt e1, cutoffStrip_of_not_lt e3, zero_mul, mul_zero]
    by_cases hx : |x.im| < h
    · filter_upwards [hEq x hx] with z hz
      by_cases hzk : |z.im| < h / 2
      · have e1 : |(z + γ / 2).im| < h / 2 := by
          simpa using hzk
        rw [cutoffStrip_of_lt e1, cutoffStrip_of_lt (by
          conv_lhs => arg 1; arg 1; equals (2 * Q γ - γ / 2 : ℝ) - z => push_cast; ring
          rw [himsub]
          exact hzk), cutoffStrip_of_lt (by
          simpa using hzk)]
        simp only [hfdef, hgdef] at hz
        rw [show z + (γ / 2 : ℝ) = z + γ / 2 by push_cast; ring,
          show (2 * Q γ - γ / 2 : ℝ) - z = 2 * Q γ - z - γ / 2 by push_cast; ring] at hz
        convert hz using 3
        symm
        push_cast; ring
      · exact hzero z hzk
    · have hxo : h / 2 < |x.im| := by
        have := not_lt.mp hx
        linarith
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds hxo)] with z hz
      exact hzero z (not_lt.mpr (le_of_lt hz))

/-!
# The reflected shift and gluing from the two first shifts

Applying the classification `DOZZ.degenerateFourPoint_diagonal_classification` (at `χ = γ/2`) and
the reflected diagonal formula `DOZZ.gammaHalf_reflected_formula` in
`structureConstant_reflected_shift_and_gluing_of_deps` leaves
`DOZZ.reflectionR_first_shift_meromorphic` and `DOZZ.structureConstant_first_shift_strip` as the
remaining inputs.
-/

/-- **The reflected shift and gluing from the two first shifts.** `hFirstShift`, `hFirstStrip` are the conclusions
of `reflectionR_first_shift_meromorphic` and `structureConstant_first_shift_strip` at the given
field, chaos, coupling and charges. -/
theorem structureConstant_reflected_shift_and_gluing_of_shifts
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (α₂ α₃ : ℝ)
    (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ)
    (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ)
    (hFirstShift : ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
          ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
            MeromorphicOn R {z | |z.im| < h} ∧
            (∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
            ∀ᶠ z in codiscrete ℂ,
              R (z - γ / 2) =
                -(μ * Real.pi) * R z /
                  (lFun (-(γ ^ 2) / 4) *
                    lFun (γ * z / 2 - γ ^ 2 / 4) *
                    lFun (2 + γ ^ 2 / 2 - γ * z / 2)))
    (hFirstStrip : ∃ h : ℝ, 0 < h ∧ ∃ C : ℂ → ℂ,
      MeromorphicOn C {z | |z.im| < h} ∧
      (∀ α : ℝ, 2 * η < α → α < Q γ → C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
      ∀ᶠ z in codiscrete ℂ,
        C (z + γ / 2) =
          -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ * C (z - γ / 2)) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) =
                  (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ,
                C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)) :=
  structureConstant_reflected_shift_and_gluing_of_deps P X M γ μ η hγ hγ2 hμ hη α₂ α₃ hα₂ hα₃
    hFirstShift hFirstStrip
    (fun hH α₁ hα₁ hs => degenerateFourPoint_diagonal_classification hH P X M γ μ (γ / 2) α₁ α₂ α₃
      hγ hγ2 hμ (Or.inl rfl) hα₁ hα₂.2 hα₃.2 hs hX hM)
    (fun hH α₁ hα₁ hs hreflect hnear => by
        obtain ⟨ξ, hξ, hξ₂, hslack, hfreeze⟩ := hnear
        exact gammaHalf_reflected_formula_of_inner_limit hH
          P M X γ μ α₁ α₂ α₃ ξ hγ hγ2 hμ hα₁ hα₂.2 hα₃.2 hs hreflect
          hξ hξ₂ hslack hfreeze hX hM (DOZZ.gammaHalf_reflected_inner_limit P M X γ μ α₁ α₂ α₃ ξ
            hγ hγ2 hμ hα₁ hα₂.2 hα₃.2 hs hξ hξ₂ hreflect
            (lt_min (hslack.trans hξ₂) hslack) hfreeze hX hM) (DOZZ.degenerateFourPoint_diagonal_classification hH
            P X M γ μ (γ / 2) α₁ α₂ α₃ hγ hγ2 hμ
            (Or.inl rfl) hα₁ hα₂.2 hα₃.2 hs hX hM))

/-!
# The reflected shift and gluing from the first reflection shift alone, and from the γ/2 crossing

With `DOZZ.structureConstant_first_shift_strip` proved from the unreflected formula
(`structureConstant_first_shift_strip_unconditional`),
`DOZZ.structureConstant_reflected_shift_and_gluing` needs only
`DOZZ.reflectionR_first_shift_meromorphic`, and that needs only the unit-volume conjunct of the γ/2
crossing `DOZZ.gammaHalf_crossing`.
-/

/-- **The reflected shift and gluing from the γ/2 crossing.** `hCross` is the unit-volume conjunct
of `gammaHalf_crossing`. -/
theorem structureConstant_reflected_shift_and_gluing_of_crossing
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (α₂ α₃ : ℝ)
    (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ)
    (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) =
                  (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ,
                C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)) :=
  by
  /- **The reflected shift and gluing from the first reflection shift.** -/
  exact structureConstant_reflected_shift_and_gluing_of_shifts P X M γ μ η hγ hγ2 hμ hη hX hM α₂ α₃
    hα₂ hα₃ (reflectionR_first_shift_meromorphic_of_crossing P X M γ μ hγ hγ2 hμ hX hM hCross)
    (structureConstant_first_shift_strip_unconditional P X M γ μ η hγ hγ2 hμ hη hX hM α₂ α₃ hα₂ hα₃)

end DOZZ.Proofs
