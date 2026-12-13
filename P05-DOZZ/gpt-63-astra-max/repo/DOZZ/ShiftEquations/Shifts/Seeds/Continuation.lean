/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Crossing.Assembly
public import DOZZ.ShiftEquations.DualR.ReflectedShiftFull

@[expose] public noncomputable section

section

/-!
# The dual reflection identity near `Q`

Two ingredients of the dual crossing seeds.

* **Crossing symmetry.** The reduced four-point function with the dual degenerate charge `-2/γ` is
  symmetric under `z ↦ 1 - z` with the two finite charges exchanged. This is the affine moment
  identity with a charge at infinity, exactly as for the half charge
  (`gammaHalf_fourPoint_reflection`).
* **The reflection identity near `Q`.** By the diagonal classification at `χ = 2/γ`, the four-point
  function is `C(α₁ - 2/γ, α₂, α₃) (|F₋|² + r |F₊|²)` with `r` the ratio of [KRV, (Fundrelation)].
  When `α₁` is close to `Q`, the dual fusion (`dual_full_fusion_and_asymptotic`, second conjunct)
  writes it as `C(α₁ - 2/γ, α₂, α₃) |F₋|² + R(α₁) C(2Q - α₁ - 2/γ, α₂, α₃) |F₊|²`. Uniqueness of
  diagonal coefficients in the Gauss basis at zero gives
  `C(α₁ - 2/γ, α₂, α₃) r = R(α₁) C(2Q - α₁ - 2/γ, α₂, α₃)`.

The fusion applies with `η = 2(Q - α₁)` and `ξ = 1/2` as soon as `Q - α₁ < (4 - γ²) γ / 64`
(`dualSeedWindow`).
-/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal Topology

universe u

namespace DOZZ.Proofs

/-! ### Crossing symmetry of the dual four-point function -/

/-- Swapping the last two finite roots also swaps their charges. -/
theorem seeds_mass_swap_last (γ κ a b c : ℝ) (ν : Measure ℂ) (w : ℂ) :
    coulombMass γ ν ![κ, a, b] ![w, 1, 0] c =
      coulombMass γ ν ![κ, b, a] ![w, 0, 1] c := by
  apply lintegral_congr
  intro x
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one]
  ac_rfl

/-- **Crossing symmetry at the dual charge.** The reduced four-point function with degenerate
charge `-2/γ` is symmetric under `z ↦ 1 - z` with the charges at zero and one exchanged,
throughout its carrier. -/
theorem dual_fourPoint_reflection {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ a b c : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (z : ℂ) :
    fourPointT P M γ μ (-(2 / γ)) a b c z =
      fourPointT P M γ μ (-(2 / γ)) b a c (1 - z) := by
  have he : infSExp γ ![-(2 / γ), a, b] c = fourPointSExp γ (-(2 / γ)) a b c := by
    unfold infSExp fourPointSExp
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero, add_zero]
    congr 1
    ring
  have hm := coulombMass_affine_moment_inf P X hX γ hγ hγ2 M hM
    ![-(2 / γ), a, b] ![z, 0, 1] c (-1) 1 (by norm_num)
  rw [show ((-1 : ℂ) * (![z, 0, 1] : Fin 3 → ℂ) · + 1) =
      ![1 - z, 1, 0] by
    funext k
    fin_cases k
    · change (-1) * z + 1 = 1 - z
      ring
    · simp
    · simp,
    he] at hm
  simp only [norm_neg, norm_one, Real.one_rpow, ENNReal.ofReal_one, one_mul] at hm
  simp_rw [seeds_mass_swap_last] at hm
  unfold fourPointT
  rw [show fourPointSExp γ (-(2 / γ)) b a c = fourPointSExp γ (-(2 / γ)) a b c by
    unfold fourPointSExp
    congr 1
    ring]
  congr 2
  exact hm.symm

/-! ### The near-`Q` window of the dual fusion -/

/-- The width of the near-`Q` window in which the dual fusion applies with `η = 2(Q - α₁)` and
`ξ = 1/2`. -/
def dualSeedWindow (γ : ℝ) : ℝ := (4 - γ ^ 2) * γ / 64

/-- **The window.** If `0 < Q - α₁ < (4 - γ²) γ / 64`, then `η = 2(Q - α₁)` and `ξ = 1/2` satisfy
every window hypothesis of the dual fusion. -/
theorem dual_fusion_window {γ α₁ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hα₁ : α₁ < Q γ)
    (hnear : Q γ - α₁ < dualSeedWindow γ) :
    0 < 2 * (Q γ - α₁) ∧ 2 * (Q γ - α₁) < γ / 2 ∧ Q γ - 2 * (Q γ - α₁) < α₁ ∧
      (4 / γ) * (Q γ - α₁) < 1 / 2 ∧
      (4 / γ) * (Q γ - α₁) < (1 - 1 / 2) * (4 - γ * α₁ - 2 * γ * (2 * (Q γ - α₁))) := by
  set d := Q γ - α₁ with hd_def
  have hd := sub_pos.mpr hα₁
  have hdw : d < (4 - γ ^ 2) * γ / 64 := hnear
  have hγsq : γ ^ 2 < 4 := by nlinarith
  have hd16 : d < γ / 16 := by
    have : (4 - γ ^ 2) * γ / 64 < 4 * γ / 64 := by
      have h4 : 4 - γ ^ 2 < 4 := by nlinarith
      have := mul_lt_mul_of_pos_right h4 hγ
      linarith
    linarith
  have hγQ : γ * Q γ = γ ^ 2 / 2 + 2 := by
    unfold Q
    field_simp
    ring
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hγ]
    linarith
  · have hcore : 4 * (Q γ - α₁) < (2 - γ ^ 2 / 2 - 3 * γ * (Q γ - α₁)) / 2 * γ := by
      /- The polynomial core of the second slack condition, over abstract reals. -/
      nlinarith
    conv_rhs => equals (2 - γ ^ 2 / 2 - 3 * γ * d) / 2 =>
      rw [show α₁ = Q γ - d by ring]
      linear_combination (-1 / 2) * hγQ
    rw [div_mul_eq_mul_div, div_lt_iff₀ hγ]
    linarith

/-! ### The reflection identity near `Q` -/

/-- A Gauss parameter strictly between two consecutive integers is not an integer. -/
theorem seeds_ne_int_of_mem_Ioo {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    ∀ n : ℤ, (c : ℂ) ≠ n := by
  intro n hn
  have hn' : c = n := by exact_mod_cast hn
  have hn0 : 0 < n := by exact_mod_cast (hn' ▸ h0)
  have hn1 : n < 1 := by exact_mod_cast (hn' ▸ h1)
  omega

/-- **The dual reflection identity near `Q`.** For `α₁` within `dualSeedWindow γ` of `Q`, the second
diagonal coefficient of the classified dual four-point function is the reflection coefficient times
the reflected structure constant, for every witness of `R(α₁)`. The input `hFusion` is the complete
statement of `dual_full_fusion_and_asymptotic` at universe `u`. -/
theorem dual_reflection_identity_near_Q
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ)
    (γ μ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα₁ : α₁ < Q γ) (hnear : Q γ - α₁ < dualSeedWindow γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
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
                (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0)) ∧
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
      reflectionR P γ μ α₁ B Z * structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ := by
  /- All arguments in the two crossing multipliers lie in their strict Gamma intervals. -/
  have dual_seed_parameter_intervals :
      let A := gaussParameterA γ (2 / γ) α₁ α₂ α₃
        let B := gaussParameterB γ (2 / γ) α₁ α₂ α₃
        let C₀ := gaussParameterC γ (2 / γ) α₁
        let C₁ := gaussParameterC γ (2 / γ) α₂
        0 < A ∧ A < 1 / 2 ∧
          0 < B ∧ B < 1 ∧ 0 < C₀ ∧ C₀ < 1 ∧ 0 < C₁ ∧ C₁ < 1 ∧
          -1 < A + B - C₀ ∧ A + B - C₀ < 0 ∧
          -1 < C₁ - 1 ∧ C₁ - 1 < 0 ∧
          1 < C₁ - A - B + 1 ∧ C₁ - A - B + 1 < 2 ∧
          0 < C₁ - A ∧ C₁ - A < 1 ∧ 0 < C₁ - B ∧ C₁ - B < 1 ∧
          0 < gaussK₂ A B C₀ := by
    dsimp only
    obtain ⟨hA, hAB, hBC, hC, hδ, hδ₁, _, hK₂⟩ :=
      DOZZ.gauss_physical_parameter_range γ _ α₁ α₂ α₃
        hγ hγ2 (Or.inr rfl) hs hα₁ hα₂ hα₃
    have hAhalf : gaussParameterA γ (2 / γ) α₁ α₂ α₃ < 1 / 2 := by
      rw [dual_seed_parameterA_deficits γ α₁ α₂ α₃ hγ.ne']
      linarith only [(div_pos (add_pos (add_pos (sub_pos.mpr hα₁) (sub_pos.mpr hα₂))
        (sub_pos.mpr hα₃)) hγ)]
    refine ⟨hA, hAhalf, ?_, ?_, ?_, hC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, hK₂⟩ <;>
      linarith only [hA, hAB, hBC, hC, hδ, hδ₁, (dual_seed_channel_parameter γ α₁ α₂ α₃ hγ.ne')]
  obtain ⟨H, hH⟩ := gauss_hypergeometric_exists
  obtain ⟨hη0, hη1, hηlo, hslack₁, hslack₂⟩ := dual_fusion_window hγ hγ2 hα₁ hnear
  obtain ⟨B', Z', -, hB', hrest⟩ := hFusion hH P M X γ μ α₁ α₂ α₃ _ _
    hγ hγ2 hμ hη0 hη1 (by norm_num) (by norm_num) hηlo hα₁ hα₂ hα₃ hs hslack₁ hslack₂ hX hM
  obtain ⟨-, -, -, -, hC0, hC1, -⟩ :=
    dual_seed_parameter_intervals
  have huniq := diagonal_gauss_coefficients_unique hH (seeds_ne_int_of_mem_Ioo hC0 hC1)
    (T := fun z => fourPointT P M γ μ (-(2 / γ)) α₁ α₂ α₃ z)
    (A₁ := structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃)
    (D₁ := structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
      gaussCoefficientRatio (gaussParameterA γ (2 / γ) α₁ α₂ α₃)
        (gaussParameterB γ (2 / γ) α₁ α₂ α₃) (gaussParameterC γ (2 / γ) α₁))
    (A₂ := structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃)
    (D₂ := reflectionR P γ μ α₁ (B' α₁) Z' *
      structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃)
    (fun z hz => by
      rw [degenerateFourPoint_diagonal_classification hH P X M γ μ (2 / γ) α₁ α₂ α₃
        hγ hγ2 hμ (Or.inr rfl) hα₁ hα₂ hα₃ hs hX hM z hz]
      ring)
    (fun z hz => by
      have h := hrest.2 z hz
      rw [neg_div] at h
      rw [h])
  rw [huniq.2, reflectionR_eq_of_isReflectionData P P γ μ α₁ (B' α₁) Z' B Z hB' hB]

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# Continuation of the dual reflection identity in the first charge

For fixed spectators `α₂, α₃ < Q`, the dual reflection identity
`C(α₁ - 2/γ, α₂, α₃) r(α₁) = R(α₁) C(2Q - α₁ - 2/γ, α₂, α₃)` (`r` the ratio of [KRV, (Fundrelation)]
at the dual Gauss parameters) holds on the whole interval `2Q + 2/γ - α₂ - α₃ < α₁ < Q` once it
holds near `Q`. Every factor continues meromorphically in the first charge: the two structure
constants through the holomorphic extension (`structureConstantH`, from
`unitVolumeStructureConstant_holomorphic_near_extended_domain`), the ratio through complex Gamma,
and the reflection coefficient through the representation of `R̄`, available from the γ/2 crossing
(`reflectionBarR_holomorphic_representation_of_crossing`). The shifted and reflected triples are
ordinary Seiberg on the interval, the Gauss parameters satisfy `0 < a < b < c < 1` (physical range),
and `p_α ∈ (0, 1)`, so both sides are analytic at every real point; the segment identity theorem
(`eq_at_one_of_segment`) concludes. This is the continuation step in the derivation of the dual
crossing seeds.
-/

/-! ### The Gauss coefficient ratio with complex Gamma -/

/-- The ratio `gaussCoefficientRatio` of [KRV, (Fundrelation)] with complex arguments and complex
Gamma. -/
def gaussCoefficientRatioC (a b c : ℂ) : ℂ :=
  -(Complex.Gamma c ^ 2 * Complex.Gamma (1 - a) * Complex.Gamma (1 - b) *
      Complex.Gamma (a - c + 1) * Complex.Gamma (b - c + 1)) /
    (Complex.Gamma (2 - c) ^ 2 * Complex.Gamma (c - a) * Complex.Gamma (c - b) *
      Complex.Gamma a * Complex.Gamma b)

theorem gaussCoefficientRatioC_ofReal (a b c : ℝ) :
    gaussCoefficientRatioC a b c = gaussCoefficientRatio a b c := by
  unfold gaussCoefficientRatioC gaussCoefficientRatio
  push_cast [fun x =>
    (Complex.Gamma_ofReal x).symm]
  ring

/-- The complex ratio `gaussCoefficientRatioC` is meromorphic along analytic parameter curves. -/
theorem meromorphicAt_gaussCoefficientRatioC_comp {fa fb fc : ℂ → ℂ} {t : ℂ}
    (ha : AnalyticAt ℂ fa t) (hb : AnalyticAt ℂ fb t) (hc : AnalyticAt ℂ fc t) :
    MeromorphicAt (fun t => gaussCoefficientRatioC (fa t) (fb t) (fc t)) t := by
  have hG : ∀ g : ℂ → ℂ, AnalyticAt ℂ g t → MeromorphicAt (fun t => Complex.Gamma (g t)) t :=
    fun g hg => (meromorphicAt_complexGamma (g t)).comp_analyticAt hg
  have hone : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) t := analyticAt_const
  exact ((((((hG fc hc).fun_pow 2).fun_mul (hG _ (hone.sub ha))).fun_mul (hG _ (hone.sub hb))).fun_mul (hG _ ((ha.sub hc).add hone))).fun_mul (hG _ ((hb.sub hc).add hone))).fun_neg.fun_div
    ((((((hG (fun t => 2 - fc t) (analyticAt_const.sub hc)).fun_pow 2).fun_mul (hG _ (hc.sub ha))).fun_mul (hG _ (hc.sub hb))).fun_mul (hG fa ha)).fun_mul (hG fb hb))

/-- The complex ratio `gaussCoefficientRatioC` is analytic at a parameter point
`0 < a < b < c < 1`. -/
theorem analyticAt_gaussCoefficientRatioC_comp {fa fb fc : ℂ → ℂ} {t : ℂ}
    (hfa : AnalyticAt ℂ fa t) (hfb : AnalyticAt ℂ fb t) (hfc : AnalyticAt ℂ fc t)
    {a b c : ℝ} (ha : fa t = a) (hb : fb t = b) (hc : fc t = c)
    (ha0 : 0 < a) (hab : a < b) (hbc : b < c) (hc1 : c < 1) :
    AnalyticAt ℂ (fun t => gaussCoefficientRatioC (fa t) (fb t) (fc t)) t := by
  have hΓ : ∀ (g : ℂ → ℂ) (r : ℝ), AnalyticAt ℂ g t → g t = r → 0 < r →
      AnalyticAt ℂ (fun t => Complex.Gamma (g t)) t := fun g r hg hgr hr =>
    AnalyticAt.comp_of_eq (analyticAt_Gamma_ofReal_pos hr) hg hgr
  have hΓne : ∀ (g : ℂ → ℂ) (r : ℝ), g t = r → 0 < r → Complex.Gamma (g t) ≠ 0 :=
    fun g r hgr hr => by
      exact hgr ▸ Complex.Gamma_ne_zero_of_re_pos (by assumption)
  have e2 : (1 - fa ·) t = (1 - a : ℝ) := by simp [ha]
  have e3 : (1 - fb ·) t = (1 - b : ℝ) := by simp [hb]
  have e5 : (fun t => fb t - fc t + 1) t = (b - c + 1 : ℝ) := by simp [hb, hc]
  have e6 : (2 - fc ·) t = (2 - c : ℝ) := by simp [hc]
  have e7 : (fun t => fc t - fa t) t = (c - a : ℝ) := by simp [ha, hc]
  have e8 : (fun t => fc t - fb t) t = (c - b : ℝ) := by simp [hb, hc]
  have p2 : 0 < 1 - a := by linarith
  have p3 : 0 < 1 - b := by linarith
  have p4 : 0 < a - c + 1 := by linarith
  have p5 : 0 < b - c + 1 := by linarith
  have p6 : 0 < 2 - c := by linarith
  have p7 : 0 < c - a := by linarith
  have p8 : 0 < c - b := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hone : AnalyticAt ℂ (fun _ => (1 : ℂ)) t := analyticAt_const
  have htwo : AnalyticAt ℂ (fun _ => (2 : ℂ)) t := analyticAt_const
  have a1 := hΓ fc c hfc hc hc0
  have a2 := hΓ _ _ (hone.sub hfa) e2 p2
  have a3 := hΓ _ _ (hone.sub hfb) e3 p3
  have a4 := hΓ _ _ ((hfa.sub hfc).add hone) (by simp [ha, hc]) p4
  have a5 := hΓ _ _ ((hfb.sub hfc).add hone) e5 p5
  have a6 := hΓ _ _ (htwo.sub hfc) e6 p6
  have a7 := hΓ _ _ (hfc.sub hfa) e7 p7
  have a8 := hΓ _ _ (hfc.sub hfb) e8 p8
  have a9 := hΓ fa a hfa ha ha0
  have a10 := hΓ fb b hfb hb hb0
  have hden : Complex.Gamma (2 - fc t) ^ 2 * Complex.Gamma (fc t - fa t) *
      Complex.Gamma (fc t - fb t) * Complex.Gamma (fa t) * Complex.Gamma (fb t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (hΓne (fun t => 2 - fc t) _ e6 p6))
      (hΓne (fun t => fc t - fa t) _ e7 p7)) (hΓne (fun t => fc t - fb t) _ e8 p8))
      (hΓne fa a ha ha0)) (hΓne fb b hb hb0)
  unfold gaussCoefficientRatioC
  fun_prop

/-! ### The dual Gauss parameters and the two charge lines -/

/-- The dual Gauss parameter `a` as an affine function of the complexified first charge. -/
def dualParamA (γ α₂ α₃ : ℝ) (z : ℂ) : ℂ :=
  (gaussParameterA γ (2 / γ) 0 α₂ α₃ : ℂ) + z / γ

/-- The dual Gauss parameter `b` as an affine function of the complexified first charge. -/
def dualParamB (γ α₂ α₃ : ℝ) (z : ℂ) : ℂ :=
  (gaussParameterB γ (2 / γ) 0 α₂ α₃ : ℂ) + z / γ

/-- The dual Gauss parameter `c` as an affine function of the complexified first charge. -/
def dualParamC (γ : ℝ) (z : ℂ) : ℂ :=
  (gaussParameterC γ (2 / γ) 0 : ℂ) + 2 * z / γ

theorem dualParamA_ofReal {γ : ℝ} (hγ : γ ≠ 0) (α₁ α₂ α₃ : ℝ) :
    dualParamA γ α₂ α₃ α₁ = gaussParameterA γ (2 / γ) α₁ α₂ α₃ := by
  have hγc := Complex.ofReal_ne_zero.mpr hγ
  unfold dualParamA gaussParameterA
  push_cast
  field_simp
  ring

theorem dualParamB_ofReal {γ : ℝ} (hγ : γ ≠ 0) (α₁ α₂ α₃ : ℝ) :
    dualParamB γ α₂ α₃ α₁ = gaussParameterB γ (2 / γ) α₁ α₂ α₃ := by
  have hγc := Complex.ofReal_ne_zero.mpr hγ
  unfold dualParamB gaussParameterB
  push_cast
  field_simp
  ring

theorem dualParamC_ofReal {γ : ℝ} (hγ : γ ≠ 0) (α₁ : ℝ) :
    dualParamC γ α₁ = gaussParameterC γ (2 / γ) α₁ := by
  have hγc := Complex.ofReal_ne_zero.mpr hγ
  unfold dualParamC gaussParameterC
  push_cast
  field_simp
  ring

theorem differentiable_dualParamA (γ α₂ α₃ : ℝ) : Differentiable ℂ (dualParamA γ α₂ α₃) := by
  unfold dualParamA
  fun_prop

theorem differentiable_dualParamB (γ α₂ α₃ : ℝ) : Differentiable ℂ (dualParamB γ α₂ α₃) := by
  unfold dualParamB
  fun_prop

theorem differentiable_dualParamC (γ : ℝ) : Differentiable ℂ (dualParamC γ) := by
  unfold dualParamC
  fun_prop

/-- The shifted triple `(z - 2/γ, α₂, α₃)` as a complex charge line. -/
def dualShiftedLine (γ α₂ α₃ : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![z - 2 / γ, (α₂ : ℂ), (α₃ : ℂ)]

/-- The reflected triple `(2Q - z - 2/γ, α₂, α₃)` as a complex charge line. -/
def dualReflectedLine (γ α₂ α₃ : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![2 * (Q γ : ℂ) - z - 2 / γ, (α₂ : ℂ), (α₃ : ℂ)]

theorem dualShiftedLine_ofReal (γ α₁ α₂ α₃ : ℝ) :
    dualShiftedLine γ α₂ α₃ α₁ = complexifyNCharges ![α₁ - 2 / γ, α₂, α₃] := by
  rw [← vec3_ofReal]
  unfold dualShiftedLine
  push_cast
  rfl

theorem dualReflectedLine_ofReal (γ α₁ α₂ α₃ : ℝ) :
    dualReflectedLine γ α₂ α₃ α₁ =
      complexifyNCharges ![2 * Q γ - α₁ - 2 / γ, α₂, α₃] := by
  rw [← vec3_ofReal]
  unfold dualReflectedLine
  push_cast
  rfl

theorem differentiable_dualShiftedLine (γ α₂ α₃ : ℝ) :
    Differentiable ℂ (dualShiftedLine γ α₂ α₃) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · change Differentiable ℂ fun z : ℂ => z - 2 / γ
    fun_prop
  · exact differentiable_const _
  · exact differentiable_const _

theorem differentiable_dualReflectedLine (γ α₂ α₃ : ℝ) :
    Differentiable ℂ (dualReflectedLine γ α₂ α₃) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · change Differentiable ℂ fun z : ℂ => 2 * Q γ - z - 2 / γ
    fun_prop
  · exact differentiable_const _
  · exact differentiable_const _

/-! ### The two sides of the dual reflection identity, continued in the first charge -/

/-- The left side `C(z - 2/γ, α₂, α₃) r(z)`, from an extension `f` of the unit-volume structure
constant. -/
def dualReflLeft (f : (Fin 3 → ℂ) → ℂ) (γ μ α₂ α₃ : ℝ) (z : ℂ) : ℂ :=
  structureConstantH f γ μ (dualShiftedLine γ α₂ α₃ z) *
    gaussCoefficientRatioC (dualParamA γ α₂ α₃ z) (dualParamB γ α₂ α₃ z) (dualParamC γ z)

/-- The right side `R(z) C(2Q - z - 2/γ, α₂, α₃)`, from an extension `G` of `R̄`. -/
def dualReflRight (f : (Fin 3 → ℂ) → ℂ) (G : ℂ → ℂ) (γ μ α₂ α₃ : ℝ)
    (z : ℂ) : ℂ :=
  reflectionRFromBar γ μ G z * structureConstantH f γ μ (dualReflectedLine γ α₂ α₃ z)

/-- Charges below `Q` with positive zero mode satisfy the extended Seiberg bounds. -/
theorem seeds_extendedSeiberg3_of_sExp_pos {γ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ)
    (h₁ : α₁ < Q γ) (h₂ : α₂ < Q γ) (h₃ : α₃ < Q γ) (hs : 0 < sExp γ α₁ α₂ α₃) :
    ExtendedSeiberg3 γ α₁ α₂ α₃ := by
  refine ⟨h₁, h₂, h₃, ?_⟩
  have h2γ := div_pos two_pos hγ
  have hmin := lt_min (show 0 < 4 / γ ^ 2 by positivity)
    (lt_min (mul_pos h2γ (sub_pos.mpr h₁)) (lt_min (mul_pos h2γ (sub_pos.mpr h₂))
      (mul_pos h2γ (sub_pos.mpr h₃))))
  linarith

/-- On the interval `2Q + 2/γ - α₂ - α₃ < α < Q`, the shifted triple is ordinary Seiberg. -/
theorem seeds_shifted_triple {γ α α₂ α₃ : ℝ} (hγ : 0 < γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hα : α < Q γ) (hs : 2 * Q γ + 2 / γ < α + α₂ + α₃) :
    0 < sExp γ (α - 2 / γ) α₂ α₃ ∧ ExtendedSeiberg3 γ (α - 2 / γ) α₂ α₃ := by
  have hpos : 0 < sExp γ (α - 2 / γ) α₂ α₃ := div_pos (by linarith) hγ
  have h2γ := div_pos two_pos hγ
  exact ⟨hpos, seeds_extendedSeiberg3_of_sExp_pos hγ (by linarith) hα₂ hα₃ hpos⟩

/-- On the same interval, the reflected triple is ordinary Seiberg. -/
theorem seeds_reflected_triple {γ α α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hα : α < Q γ) (hs : 2 * Q γ + 2 / γ < α + α₂ + α₃) :
    0 < sExp γ (2 * Q γ - α - 2 / γ) α₂ α₃ ∧ ExtendedSeiberg3 γ (2 * Q γ - α - 2 / γ) α₂ α₃ := by
  have hlow := (dual_seed_charge_lower γ α α₂ α₃ hα hα₂ hα₃ hs).1
  have hhalf : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ two_pos hγ]
    nlinarith
  have hQ : Q γ = γ / 2 + 2 / γ := by unfold Q; ring
  have hpos : 0 < sExp γ (2 * Q γ - α - 2 / γ) α₂ α₃ := div_pos (by linarith) hγ
  exact ⟨hpos, seeds_extendedSeiberg3_of_sExp_pos hγ (by linarith) hα₂ hα₃ hpos⟩

/-- The left side at a real charge of the interval. -/
theorem dualReflLeft_ofReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    {f : (Fin 3 → ℂ) → ℂ} {γ μ α₂ α₃ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (hfeq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {α : ℝ} (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hα : α < Q γ)
    (hs : 2 * Q γ + 2 / γ < α + α₂ + α₃) :
    dualReflLeft f γ μ α₂ α₃ (α : ℂ) =
      ((structureConstant P M γ μ (α - 2 / γ) α₂ α₃ *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) α α₂ α₃)
          (gaussParameterB γ (2 / γ) α α₂ α₃) (gaussParameterC γ (2 / γ) α) : ℝ) : ℂ) := by
  unfold dualReflLeft
  rw [dualShiftedLine_ofReal, structureConstantH_complexify P M hμ _
      (hfeq _ (seeds_shifted_triple hγ hα₂ hα₃ hα hs).2),
    dualParamA_ofReal hγ.ne', dualParamB_ofReal hγ.ne', dualParamC_ofReal hγ.ne',
    gaussCoefficientRatioC_ofReal, Complex.ofReal_mul]
  rfl

/-- The right side at a real charge of the interval, for the witness of `G`. -/
theorem dualReflRight_ofReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) {f : (Fin 3 → ℂ) → ℂ} {G : ℂ → ℂ} {γ μ α₂ α₃ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hfeq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {α : ℝ} (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hα : α < Q γ)
    (hs : 2 * Q γ + 2 / γ < α + α₂ + α₃)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hG : G α = (reflectionBarR P γ α B Z : ℂ)) :
    dualReflRight f G γ μ α₂ α₃ (α : ℂ) =
      ((reflectionR P γ μ α B Z * structureConstant P M γ μ (2 * Q γ - α - 2 / γ) α₂ α₃ :
        ℝ) : ℂ) := by
  unfold dualReflRight
  rw [reflectionRFromBar_ofReal P hμ α B Z hG, dualReflectedLine_ofReal,
    structureConstantH_complexify P M hμ _
      (hfeq _ (seeds_reflected_triple hγ hγ2 hα₂ hα₃ hα hs).2), Complex.ofReal_mul]
  rfl

/-! ### Analyticity at real charges and meromorphy along the lines -/

/-- A positive zero mode is not a pole of `Γ`. -/
theorem seeds_sExpC_ne_neg_nat {γ a b c : ℝ} (hs : 0 < sExp γ a b c) (n : ℕ) :
    sExpC γ (complexifyNCharges ![a, b, c]) ≠ -n := by
  intro hn
  rw [sExpC_complexify] at hn
  have hn' : sExp γ a b c = -n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The left side is analytic at every real charge of the interval. -/
theorem analyticAt_dualReflLeft {f : (Fin 3 → ℂ) → ℂ} {V : Set (Fin 3 → ℂ)} (hVo : IsOpen V)
    (hf : DifferentiableOn ℂ f V) {γ μ α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hVmem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V)
    {α : ℝ} (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hα : α < Q γ)
    (hs : 2 * Q γ + 2 / γ < α + α₂ + α₃) :
    AnalyticAt ℂ (dualReflLeft f γ μ α₂ α₃) α := by
  obtain ⟨hspos, hES⟩ := seeds_shifted_triple hγ hα₂ hα₃ hα hs
  have h1 :=
    analyticAt_structureConstantH_comp hVo hf hμ (differentiable_dualShiftedLine γ α₂ α₃)
      (by rw [dualShiftedLine_ofReal]; exact hVmem _ hES)
      (by rw [dualShiftedLine_ofReal]; exact seeds_sExpC_ne_neg_nat hspos)
  obtain ⟨ha0, hab, hbc, hc1, -⟩ :=
    gauss_physical_parameter_range γ _ α α₂ α₃ hγ hγ2 (Or.inr rfl) hs hα hα₂ hα₃
  have h2 := analyticAt_gaussCoefficientRatioC_comp
    ((differentiable_dualParamA γ α₂ α₃).analyticAt α)
    ((differentiable_dualParamB γ α₂ α₃).analyticAt α)
    ((differentiable_dualParamC γ).analyticAt α)
    (dualParamA_ofReal hγ.ne' α α₂ α₃) (dualParamB_ofReal hγ.ne' α α₂ α₃)
    (dualParamC_ofReal hγ.ne' α) ha0 hab hbc hc1
  show AnalyticAt ℂ (fun z => structureConstantH f γ μ (dualShiftedLine γ α₂ α₃ z) *
    gaussCoefficientRatioC (dualParamA γ α₂ α₃ z) (dualParamB γ α₂ α₃ z) (dualParamC γ z)) _
  fun_prop

/-- The right side is analytic at every real charge of the interval where `G` is analytic. -/
theorem analyticAt_dualReflRight {f : (Fin 3 → ℂ) → ℂ} {V : Set (Fin 3 → ℂ)} (hVo : IsOpen V)
    (hf : DifferentiableOn ℂ f V) {G : ℂ → ℂ} {γ μ α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hμ : 0 < μ)
    (hVmem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V)
    {α : ℝ} (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hα : α < Q γ)
    (hs : 2 * Q γ + 2 / γ < α + α₂ + α₃) (hG : AnalyticAt ℂ G α) :
    AnalyticAt ℂ (dualReflRight f G γ μ α₂ α₃) α := by
  obtain ⟨hspos, hES⟩ := seeds_reflected_triple hγ hγ2 hα₂ hα₃ hα hs
  have hlow := (dual_seed_charge_lower γ α α₂ α₃ hα hα₂ hα₃ hs).1
  have hp0 : 0 < reflectionExponent γ α := by
    exact div_pos (by linarith) hγ
  have hp1 : reflectionExponent γ α < 1 := by
    unfold reflectionExponent
    rw [div_lt_one hγ]
    have hQ : Q γ = 2 / γ + γ / 2 := by unfold Q; ring
    linarith
  have hΓ : AnalyticAt ℂ Complex.Gamma (-reflectionExponentC γ α) := by
    rw [reflectionExponentC_ofReal, ← Complex.ofReal_neg]
    exact analyticAt_Gamma_ofReal_neg_one_lt (by linarith) (by linarith)
  /- The continued reflection coefficient is analytic where `G` is and `Γ` is analytic at
`-p(z)`. -/
  have h1 : AnalyticAt ℂ (reflectionRFromBar γ μ G) (↑α) := by
    have hp : AnalyticAt ℂ (reflectionExponentC γ) (↑α) := by
      unfold reflectionExponentC
      fun_prop
    have hμs := Complex.ofReal_mem_slitPlane.mpr hμ
    show AnalyticAt ℂ (fun w => μ ^ reflectionExponentC γ w *
      Complex.Gamma (-reflectionExponentC γ w) * reflectionExponentC γ w * G w) (↑α)
    fun_prop
  have h2 : AnalyticAt ℂ (fun z => structureConstantH f γ μ (dualReflectedLine γ α₂ α₃ z))
      α :=
    analyticAt_structureConstantH_comp hVo hf hμ (differentiable_dualReflectedLine γ α₂ α₃)
      (by rw [dualReflectedLine_ofReal]; exact hVmem _ hES)
      (by rw [dualReflectedLine_ofReal]; exact seeds_sExpC_ne_neg_nat hspos)
  show AnalyticAt ℂ (fun z => reflectionRFromBar γ μ G z *
    structureConstantH f γ μ (dualReflectedLine γ α₂ α₃ z)) _
  fun_prop

/-- The left side is meromorphic on the preimage of the holomorphy domain of `f`. -/
theorem meromorphicOn_dualReflLeft {f : (Fin 3 → ℂ) → ℂ} {V : Set (Fin 3 → ℂ)}
    (hVo : IsOpen V) (hf : DifferentiableOn ℂ f V) {γ μ α₂ α₃ : ℝ} (hμ : 0 < μ) :
    MeromorphicOn (dualReflLeft f γ μ α₂ α₃) (dualShiftedLine γ α₂ α₃ ⁻¹' V) := by
  intro z hz
  show MeromorphicAt (fun z => structureConstantH f γ μ (dualShiftedLine γ α₂ α₃ z) *
    gaussCoefficientRatioC (dualParamA γ α₂ α₃ z) (dualParamB γ α₂ α₃ z) (dualParamC γ z)) z
  exact (meromorphicOn_structureConstantH_comp hVo hf hμ
    (differentiable_dualShiftedLine γ α₂ α₃) z hz).fun_mul (meromorphicAt_gaussCoefficientRatioC_comp
    ((differentiable_dualParamA γ α₂ α₃).analyticAt z)
    ((differentiable_dualParamB γ α₂ α₃).analyticAt z)
    ((differentiable_dualParamC γ).analyticAt z))

/-- The right side is meromorphic where `G` is and on the preimage of the holomorphy domain. -/
theorem meromorphicOn_dualReflRight {f : (Fin 3 → ℂ) → ℂ} {V : Set (Fin 3 → ℂ)}
    (hVo : IsOpen V) (hf : DifferentiableOn ℂ f V) {G : ℂ → ℂ} {W : Set ℂ}
    (hG : MeromorphicOn G W) {γ μ α₂ α₃ : ℝ} (hμ : 0 < μ) :
    MeromorphicOn (dualReflRight f G γ μ α₂ α₃) (dualReflectedLine γ α₂ α₃ ⁻¹' V ∩ W) := by
  intro z hz
  show MeromorphicAt (fun z => reflectionRFromBar γ μ G z *
    structureConstantH f γ μ (dualReflectedLine γ α₂ α₃ z)) z
  exact (meromorphicOn_reflectionRFromBar hμ hG z hz.2).fun_mul (meromorphicOn_structureConstantH_comp hVo hf hμ
    (differentiable_dualReflectedLine γ α₂ α₃) z hz.1)

/-! ### The continuation -/

/-- **Continuation of the dual reflection identity in the first charge.** For fixed spectators below
`Q`, the identity `C(α₁ - 2/γ, α₂, α₃) r(α₁) = R(α₁) C(2Q - α₁ - 2/γ, α₂, α₃)` near `Q` (`hnear`)
extends to every `α₁ < Q` with `α₁ + α₂ + α₃ > 2Q + 2/γ`, for every witness of `R(α₁)`. -/
theorem dual_reflection_identity_continuation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ)
    (γ μ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hnear : ∀ α₁ : ℝ, α₁ < Q γ → Q γ - α₁ < dualSeedWindow γ →
      2 * Q γ + 2 / γ < α₁ + α₂ + α₃ →
      ∀ (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ),
        IsReflectionData P γ α₁ B Z →
        structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
            gaussCoefficientRatio (gaussParameterA γ (2 / γ) α₁ α₂ α₃)
              (gaussParameterB γ (2 / γ) α₁ α₂ α₃) (gaussParameterC γ (2 / γ) α₁) =
          reflectionR P γ μ α₁ B Z *
            structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃)
    (α₁ : ℝ) (hα₁ : α₁ < Q γ) (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : IsReflectionData P γ α₁ B Z) :
    structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) α₁ α₂ α₃)
          (gaussParameterB γ (2 / γ) α₁ α₂ α₃) (gaussParameterC γ (2 / γ) α₁) =
      reflectionR P γ μ α₁ B Z * structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ := by
  set a₀ : ℝ := 2 * Q γ + 2 / γ - α₂ - α₃ with ha₀_def
  have ha₀ : a₀ < α₁ := by linarith
  have hint : ∀ y : ℝ, a₀ < y → 2 * Q γ + 2 / γ < y + α₂ + α₃ := fun y hy => by
    linarith
  have hhalf : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ two_pos hγ]
    nlinarith
  have hlowI : ∀ y ∈ Ioo a₀ (Q γ), γ / 2 < y ∧ y < Q γ := fun y hy =>
    ⟨by grind, hy.2⟩
  -- the holomorphic data: the extension of `C̄` and the `R̄` representation from the γ/2 crossing
  obtain ⟨V, hVo, hVmem, f, hf, hfeq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  obtain ⟨B', Z', -, hB', VR, hVRo, hVRmem, fR, -, -, hGd, hGval⟩ :=
    reflectionBarR_holomorphic_representation_of_crossing P X M γ hγ hγ2 hX hM
      (fun μ' α' ε α hμ' h1 h2 h3 h4 h5 =>
        (gammaHalf_crossing P X M γ μ' α' ε α hγ hγ2 hμ' h1 h2 h3 h4 h5 hX hM).2)
      _ hlowI
  -- the base point in the window
  have hw : 0 < dualSeedWindow γ := by
    unfold dualSeedWindow
    nlinarith
  set m : ℝ := max a₀ (Q γ - dualSeedWindow γ) with hm
  have hmQ : m < Q γ := max_lt (by linarith) (by linarith)
  set x₀ : ℝ := (m + Q γ) / 2 with hx₀
  have hx₀m : m < x₀ := by linarith
  have hx₀Q : x₀ < Q γ := by linarith
  have hx₀a := lt_of_le_of_lt (le_max_left _ _) hx₀m
  have hsegpt : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      a₀ < x₀ + t * (α₁ - x₀) ∧ x₀ + t * (α₁ - x₀) < Q γ := by
    intro t ht0 ht1
    refine ⟨?_, add_mul_sub_lt_of_lt hx₀Q hα₁ ht0 ht1⟩
    have h := add_mul_sub_lt_of_lt (c := -a₀) (x := -x₀) (y := -α₁) (by linarith)
      (by linarith) ht0 ht1
    linarith
  -- the two sides along the segment from `x₀` to `α₁`
  set U : Set ℂ := segC x₀ α₁ ⁻¹' (dualShiftedLine γ α₂ α₃ ⁻¹' V ∩
    (dualReflectedLine γ α₂ α₃ ⁻¹' V ∩ VR)) with hU
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U := by
    intro t ht0 ht1
    obtain ⟨h1, h2⟩ := hsegpt t ht0 ht1
    show segC x₀ α₁ t ∈ dualShiftedLine γ α₂ α₃ ⁻¹' V ∩
      (dualReflectedLine γ α₂ α₃ ⁻¹' V ∩ VR)
    rw [segC_ofReal]
    refine ⟨?_, ?_, hVRmem _ ⟨h1, h2⟩⟩
    · show dualShiftedLine γ α₂ α₃ _ ∈ V
      rw [dualShiftedLine_ofReal]
      exact hVmem _ (seeds_shifted_triple hγ hα₂ hα₃ h2 (hint _ h1)).2
    · show dualReflectedLine γ α₂ α₃ _ ∈ V
      rw [dualReflectedLine_ofReal]
      exact hVmem _ (seeds_reflected_triple hγ hγ2 hα₂ hα₃ h2 (hint _ h1)).2
  have hF₁ : MeromorphicOn (fun t => dualReflLeft f γ μ α₂ α₃ (segC x₀ α₁ t)) U :=
    fun t ht => (meromorphicOn_dualReflLeft hVo hf hμ _ ht.1).comp_analyticAt (analyticAt_segC x₀ α₁ t)
  have hF₂ : MeromorphicOn (fun t => dualReflRight f (fun z => rbarCoefficient γ z * fR z)
      γ μ α₂ α₃ (segC x₀ α₁ t)) U :=
    fun t ht => (meromorphicOn_dualReflRight hVo hf (fun z hz =>
      (hGd.analyticAt (hVRo.mem_nhds hz)).meromorphicAt) hμ _ ht.2).comp_analyticAt (analyticAt_segC x₀ α₁ t)
  -- agreement near the start, inside the window
  have hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, dualReflLeft f γ μ α₂ α₃ (segC x₀ α₁ t) =
      dualReflRight f (fun z => rbarCoefficient γ z * fR z) γ μ α₂ α₃
        (segC x₀ α₁ t) := by
    filter_upwards [eventually_segC_mem isOpen_Ioo
      (show x₀ ∈ Ioo m (Q γ) from ⟨hx₀m, hx₀Q⟩)] with t ht
    obtain ⟨hym, hyQ⟩ := ht
    have hya := lt_of_le_of_lt (le_max_left _ _) hym
    rw [segC_ofReal, dualReflLeft_ofReal P M hγ hμ hfeq hα₂ hα₃ hyQ (hint _ hya),
      dualReflRight_ofReal P M hγ hγ2 hμ hfeq hα₂ hα₃ hyQ (hint _ hya) _ Z'
        (hGval _ ⟨hya, hyQ⟩),
      hnear _ hyQ (by
        have := lt_of_le_of_lt (le_max_right _ _) hym
        linarith) (hint _ hya) (B' _) Z' (hB' _ ⟨hya, hyQ⟩)]
  -- analyticity at the target
  have hF₁1 :=
    AnalyticAt.comp_of_eq (analyticAt_dualReflLeft hVo hf hγ hγ2 hμ hVmem hα₂ hα₃ hα₁ hs)
      (analyticAt_segC x₀ α₁ 1) (segC_one x₀ α₁)
  have hF₂1 :=
    AnalyticAt.comp_of_eq (analyticAt_dualReflRight hVo hf hγ hγ2 hμ hVmem hα₂ hα₃ hα₁ hs
      (hGd.analyticAt (hVRo.mem_nhds (hVRmem _ ⟨ha₀, hα₁⟩))))
      (analyticAt_segC x₀ α₁ 1) (segC_one x₀ α₁)
  have hmain := eq_at_one_of_segment hseg hF₁ hF₂ hstart hF₁1 hF₂1
  simp only [segC_one] at hmain
  rw [dualReflLeft_ofReal P M hγ hμ hfeq hα₂ hα₃ hα₁ hs,
    dualReflRight_ofReal P M hγ hγ2 hμ hfeq hα₂ hα₃ hα₁ hs (B' α₁) Z'
      (hGval _ ⟨ha₀, hα₁⟩)] at hmain
  rw [Complex.ofReal_injective hmain, reflectionR_eq_of_isReflectionData P P γ μ α₁ (B' α₁) Z'
    B Z (hB' _ ⟨ha₀, hα₁⟩) hB]

end DOZZ.Proofs

section

/-!
# The two dual channels and the second dual crossing seed

Fix a point `(α, ε, α')` of the seed domain `α, ε, α' < Q`, `α + ε + α' > 2Q + 2/γ`, and let
`a, b, c` be the dual Gauss parameters of `(α, ε, α')`.

* **Two channels.** The diagonal classification at `χ = 2/γ` gives the four-point function of
  `(α, ε, α')` as `d₀ (|F₋|² + r |F₊|²)` with `d₀ = C(α - 2/γ, ε, α')`, and that of `(ε, α, α')` as
  `e₀ (|F'₋|² + r' |F'₊|²)` with `e₀ = C(ε - 2/γ, α, α')`. The crossing symmetry `z ↦ 1 - z` and the
  channel relation `c' = 1 + a + b - c` turn the second into the basis at one of the first. The
  single-valuedness constraint `K₁ d₀ + K₂ d₀ r = 0` transfers the first to the same basis through
  the connection matrix `(u v; w x)`, and uniqueness of coefficients gives `e₀ = d₀ u² + d₁ w²` and
  `e₁ = d₀ v² + d₁ x²` (`dual_two_channel_extraction`, shared by both seeds).
* **The reflection identity on the whole domain** (`dual_reflection_identity_of_fusion`): near `Q`
  from the dual fusion statement `dual_full_fusion_and_asymptotic`, then continued in the first
  charge.
* **The second seed.** `e₁ = d₀ v² + d₁ x² = d₁ x det / u`, the Gamma recurrences turn `x det / u`
  into `dualCrossingL`, and the reflection identity at the two first charges `ε` and `α` identifies
  `e₁ = R(ε) C(2Q - ε - 2/γ, α, α')` and `d₁ = R(α) C(2Q - α - 2/γ, ε, α')`.
-/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal Topology

universe u

namespace DOZZ.Proofs

/-! ### The connection entries -/

/-- Connection entry `u`: the coefficient of `G₋` in `F₋`. -/
def dualConnU (a b c : ℝ) : ℝ :=
  Real.Gamma c * Real.Gamma (c - a - b) * (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹

/-- Connection entry `v`: the coefficient of `G₊` in `F₋`. -/
def dualConnV (a b c : ℝ) : ℝ :=
  Real.Gamma c * Real.Gamma (a + b - c) * (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹

/-- Connection entry `w`: the coefficient of `G₋` in `F₊`. -/
def dualConnW (a b c : ℝ) : ℝ :=
  Real.Gamma (2 - c) * Real.Gamma (c - a - b) * (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹

/-- Connection entry `x`: the coefficient of `G₊` in `F₊`. -/
def dualConnX (a b c : ℝ) : ℝ :=
  Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹

/-! ### Structure-constant symmetry and the channel basis -/

/-- The full structure constant is symmetric in its first two charges on the extended Seiberg
domain. -/
theorem seeds_structureConstant_swap12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ a b c : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (h : ExtendedSeiberg3 γ a b c) :
    structureConstant P M γ μ a b c = structureConstant P M γ μ b a c := by
  rw [residue_structureConstant_eq_unitVolume, residue_structureConstant_eq_unitVolume,
    (unitVolumeStructureConstant_symmetric_extended P X M γ a b c hγ hγ2 hX hM h).1]
  unfold sExp
  ring

/-- **The channel basis.** At the exchanged charges, the Gauss basis at zero evaluated at `1 - z`
is the basis at one of the original charges: `c' = 1 + a + b - c`. -/
theorem dual_channel_basis (H : ℂ → ℂ → ℂ → ℂ → ℂ) {γ : ℝ} (hγ : γ ≠ 0) (α ε α' : ℝ)
    (z : ℂ) :
    gaussFMinus H (gaussParameterA γ (2 / γ) ε α α') (gaussParameterB γ (2 / γ) ε α α')
        (gaussParameterC γ (2 / γ) ε) (1 - z) =
      gaussGMinus H (gaussParameterA γ (2 / γ) α ε α') (gaussParameterB γ (2 / γ) α ε α')
        (gaussParameterC γ (2 / γ) α) z ∧
    gaussFPlus H (gaussParameterA γ (2 / γ) ε α α') (gaussParameterB γ (2 / γ) ε α α')
        (gaussParameterC γ (2 / γ) ε) (1 - z) =
      gaussGPlus H (gaussParameterA γ (2 / γ) α ε α') (gaussParameterB γ (2 / γ) α ε α')
        (gaussParameterC γ (2 / γ) α) z := by
  have hCC : (gaussParameterC γ (2 / γ) ε : ℂ) =
      1 + gaussParameterA γ (2 / γ) α ε α' +
        gaussParameterB γ (2 / γ) α ε α' - gaussParameterC γ (2 / γ) α := by
    rw [dual_seed_channel_parameter γ α ε α' hγ]
    push_cast
    ring
  unfold gaussFMinus gaussFPlus gaussGMinus gaussGPlus
  rw [show gaussParameterA γ (2 / γ) ε α α' = gaussParameterA γ (2 / γ) α ε α' by
    unfold gaussParameterA
    ring, show gaussParameterB γ (2 / γ) ε α α' = gaussParameterB γ (2 / γ) α ε α' by
    unfold gaussParameterB
    ring,
    hCC]
  have hpow (A B C : ℂ) : 1 - (1 + A + B - C) = C - A - B := by ring
  have hplusA (A B C : ℂ) : A - (1 + A + B - C) + 1 = C - B := by ring
  have hplusB (A B C : ℂ) : B - (1 + A + B - C) + 1 = C - A := by ring
  have hplusC (A B C : ℂ) : 2 - (1 + A + B - C) = 1 + C - A - B := by ring
  simp [hpow, hplusA, hplusB, hplusC]

/-! ### The two-channel extraction -/

/-- **The two dual channels** (shared by both seeds). At a point of the seed domain, with `a, b, c`
the dual Gauss parameters of `(α, ε, α')`, `d₀ = C(α - 2/γ, ε, α')`, `d₁ = d₀ r(a, b, c)`,
`e₀ = C(ε - 2/γ, α, α')` and `e₁ = e₀ r'` (`r'` the ratio of [KRV, (Fundrelation)] for
`(ε, α, α')`): the mixed term of the transformed diagonal form vanishes and its two diagonal entries
are `e₀` and `e₁`. -/
theorem dual_two_channel_extraction {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ α ε α' : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα : α < Q γ) (hε : ε < Q γ) (hα' : α' < Q γ)
    (hs : 2 * Q γ + 2 / γ < α + ε + α')
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    let a := gaussParameterA γ (2 / γ) α ε α'
    let b := gaussParameterB γ (2 / γ) α ε α'
    let c := gaussParameterC γ (2 / γ) α
    let d₀ := structureConstant P M γ μ (α - 2 / γ) ε α'
    let d₁ := d₀ * gaussCoefficientRatio a b c
    let e₀ := structureConstant P M γ μ (ε - 2 / γ) α α'
    let e₁ := e₀ * gaussCoefficientRatio (gaussParameterA γ (2 / γ) ε α α')
      (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε)
    d₀ * dualConnU a b c * dualConnV a b c + d₁ * dualConnW a b c * dualConnX a b c = 0 ∧
      e₀ = d₀ * dualConnU a b c ^ 2 + d₁ * dualConnW a b c ^ 2 ∧
      e₁ = d₀ * dualConnV a b c ^ 2 + d₁ * dualConnX a b c ^ 2 := by
  intro a b c d₀ d₁ e₀ e₁
  obtain ⟨H, hH⟩ := gauss_hypergeometric_exists
  obtain ⟨ha, hab, hbc, hc1, hδ, hδ1, -, hK₂⟩ :=
    gauss_physical_parameter_range γ _ α ε α' hγ hγ2 (Or.inr rfl) hs hα hε hα'
  have hδn : ∀ n : ℤ, c - a - b ≠ n := fun n hn => seeds_ne_int_of_mem_Ioo hδ hδ1 n (by exact_mod_cast hn)
  -- the single-valuedness constraint and the vanishing mixed term
  have hconstraint : gaussK₁ a b c * d₀ + gaussK₂ a b c * d₁ = 0 := by
    simp only [d₁]
    linear_combination d₀ * (gaussCoefficientRatio_mul_K₂_add_K₁_eq_zero a b c hK₂.ne')
  have hcross : d₀ * dualConnU a b c * dualConnV a b c +
      d₁ * dualConnW a b c * dualConnX a b c = 0 := by
    trans Real.Gamma (c - a - b) * Real.Gamma (a + b - c) *
      (gaussK₁ a b c * d₀ + gaussK₂ a b c * d₁)
    · simp only [dualConnU, dualConnV, dualConnW, dualConnX, gaussK₁, gaussK₂]
      ring
    rw [hconstraint, mul_zero]
  have htransfer := gauss_diagonal_one_basis_of_constraint hH a b c d₀ d₁ (fun n hn => by
    have h := seeds_ne_int_of_mem_Ioo (lt_trans (lt_trans ha hab) hbc) hc1 n
    exact h (by exact_mod_cast hn)) hδn hconstraint
  -- the classification in the two channel orders
  have hclass₀ := degenerateFourPoint_diagonal_classification hH P X M γ μ (2 / γ) α ε α'
    hγ hγ2 hμ (Or.inr rfl) hα hε hα' hs hX hM
  have hclass₁ := degenerateFourPoint_diagonal_classification hH P X M γ μ (2 / γ) ε α α'
    hγ hγ2 hμ (Or.inr rfl) hε hα hα' (by linarith) hX hM
  -- the second channel in the basis at one of the first
  have hone : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(2 / γ)) α ε α' z =
      e₀ * ‖gaussGMinus H a b c z‖ ^ 2 + e₁ * ‖gaussGPlus H a b c z‖ ^ 2 := by
    intro z hz
    obtain ⟨hm, hp⟩ := dual_channel_basis H hγ.ne' α ε α' z
    rw [dual_fourPoint_reflection P X M γ μ α ε α' hγ hγ2 hX hM z,
      hclass₁ (1 - z) (one_sub_gaussCutPlane_subset_gaussCutPlane hz), hm, hp]
    ring
  have he : ∀ z ∈ gaussCutPlane,
      (d₀ * dualConnU a b c ^ 2 + d₁ * dualConnW a b c ^ 2) * ‖gaussGMinus H a b c z‖ ^ 2 +
        (d₀ * dualConnV a b c ^ 2 + d₁ * dualConnX a b c ^ 2) * ‖gaussGPlus H a b c z‖ ^ 2 =
          e₀ * ‖gaussGMinus H a b c z‖ ^ 2 + e₁ * ‖gaussGPlus H a b c z‖ ^ 2 := by
    intro z hz
    refine Eq.trans (htransfer z hz).symm ?_
    refine Eq.trans ?_ (hone z hz)
    grind
  have huniq := crossing_one_channel_coefficients_unique hH a b c _ _ e₀ e₁ hδn he
  grind

/-! ### The reflection identity on the whole seed domain -/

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
                (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0)) ∧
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

/-! ### The second seed -/

/-- **The second dual multiplier.** On the seed domain, `x det / u` is `dualCrossingL`
(`C₁ = 1 - δ`). -/
theorem dual_seed_two_multiplier (γ α ε α' : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hα : α < Q γ) (hε : ε < Q γ) (hα' : α' < Q γ)
    (hs : 2 * Q γ + 2 / γ < α + ε + α') :
    let a := gaussParameterA γ (2 / γ) α ε α'
    let b := gaussParameterB γ (2 / γ) α ε α'
    let c := gaussParameterC γ (2 / γ) α
    dualConnX a b c * (dualConnU a b c * dualConnX a b c - dualConnV a b c * dualConnW a b c) /
        dualConnU a b c = dualCrossingL γ ε α α' := by
  intro a b c
  obtain ⟨ha, hab, hbc, hc1, hδ, hδ1, -⟩ :=
    gauss_physical_parameter_range γ _ α ε α' hγ hγ2 (Or.inr rfl) hs hα hε hα'
  have hc : 0 < c := lt_trans (lt_trans ha hab) hbc
  have hcn : ∀ n : ℤ, c ≠ n := fun n hn => by
    have h := seeds_ne_int_of_mem_Ioo hc hc1 n
    exact h (by exact_mod_cast hn)
  have hδn : ∀ n : ℤ, c - a - b ≠ n := fun n hn => by
    have h := seeds_ne_int_of_mem_Ioo hδ hδ1 n
    exact h (by exact_mod_cast hn)
  have hdet : dualConnU a b c * dualConnX a b c - dualConnV a b c * dualConnW a b c =
      (c - 1) / (c - a - b) := crossing_connection_det_real a b c hcn hδn
  -- the Gamma values in `u` and `x`
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hGδ : Real.Gamma (c - a - b) ≠ 0 := (Real.Gamma_pos_of_pos hδ).ne'
  have hGca : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGcb : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGac : Real.Gamma (a - c + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGbc : Real.Gamma (b - c + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2c : Real.Gamma (2 - c) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hu : dualConnU a b c ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hGc hGδ) (inv_ne_zero hGca)) (inv_ne_zero hGcb)
  -- `x det / u` in the form of the Gamma recurrence
  rw [hdet]
  conv_lhs => equals ((c - 1) / (c - a - b)) * (Real.Gamma (2 - c) / Real.Gamma c) *
    (Real.Gamma (-(c - a - b)) / Real.Gamma (c - a - b)) * lR (c - a) * lR (c - b) =>
    unfold dualConnX dualConnU lR
    rw [show 1 - (c - a) = a - c + 1 by ring, show 1 - (c - b) = b - c + 1 by ring,
      show -(c - a - b) = a + b - c by ring]
    field_simp
  rw [dual_connection_second_multiplier a b c (c - a - b) hc hc1 hδ hδ1]
  -- `dualCrossingL`, with `C₁ = 1 + a + b - c`
  have hC := dual_seed_channel_parameter γ α ε α' hγ.ne'
  unfold dualCrossingL
  simp only [lFun_ofReal_re_eq_lR, hC]
  have e4 : 1 - (c - a - b) - b = 1 - c + a := by ring
  conv_rhs => lhs; lhs; rhs; equals -(c - a - b) => ring
  conv_rhs => lhs; rhs; rhs; equals 2 - c => ring
  conv_rhs => rhs; lhs; rhs; equals 1 - c + b => ring
  rw [e4]

end DOZZ.Proofs

end

section

/-!
# The second dual crossing seed from the dual fusion

On the whole seed domain `α, ε, α' < Q`, `α + ε + α' > 2Q + 2/γ`, one has
`R(ε) C(2Q - ε - 2/γ, α, α') = L(ε, α, α') R(α) C(ε, 2Q - α - 2/γ, α')` with `dualCrossingL`, two
reflection witnesses `B(ε)`, `B(α)` and one lateral measure from the supplied space. The only input
is the complete statement of `dual_full_fusion_and_asymptotic`.
-/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal Topology

universe u

namespace DOZZ.Proofs

/-- **The second dual crossing seed** from the statement of the dual fusion
(`dual_full_fusion_and_asymptotic`, quantified over `Ω : Type u`). The conclusion is that of
`dual_crossing_seed_two`. -/
theorem dual_crossing_seed_two_of_fusion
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
                (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0)) ∧
            (∀ z ∈ gaussCutPlane,
              fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
                structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
                    ‖gaussFMinus H a b c z‖ ^ 2 +
                  reflectionR P γ μ α₁ (B α₁) Z *
                    structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                      ‖gaussFPlus H a b c z‖ ^ 2))
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α ε α' : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hα : α < Q γ) (hε : ε < Q γ) (hα' : α' < Q γ)
    (hs : 2 * Q γ + 2 / γ < α + ε + α')
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ Bε Bα : Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ ε Bε Z ∧
        IsReflectionData P γ α Bα Z ∧
        reflectionR P γ μ ε Bε Z *
            structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
          dualCrossingL γ ε α α' *
            reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α' := by
  obtain ⟨B, Z, hSLP, hB⟩ := exists_source_reflection_witness P X M γ hγ hγ₂ hX hM
  refine ⟨B ε, B α, Z, hSLP, hB ε hε, hB α hα, ?_⟩
  /- **The second dual crossing identity on the whole seed domain**, given the dual reflection
identity at the first charges `α` and `ε`. -/
  have hRIα : structureConstant P M γ μ (α - 2 / γ) ε α' *
      gaussCoefficientRatio (gaussParameterA γ (2 / γ) α ε α')
        (gaussParameterB γ (2 / γ) α ε α') (gaussParameterC γ (2 / γ) α) =
    reflectionR P γ μ α (B α) Z * structureConstant P M γ μ (2 * Q γ - α - 2 / γ) ε α' := dual_reflection_identity_of_fusion P X M γ μ α ε α' hγ hγ₂ hμ hα hε hα' hs hX hM
    (B α) Z (hB α hα) hFusion
  have hRIε : structureConstant P M γ μ (ε - 2 / γ) α α' *
      gaussCoefficientRatio (gaussParameterA γ (2 / γ) ε α α')
        (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε) =
    reflectionR P γ μ ε (B ε) Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' := dual_reflection_identity_of_fusion P X M γ μ ε α α' hγ hγ₂ hμ hε hα hα' (by linarith)
    hX hM (B ε) Z (hB ε hε) hFusion
  obtain ⟨hcross, -, hE⟩ := dual_two_channel_extraction P X M γ μ α ε α' hγ hγ₂ hμ hα hε hα'
    hs hX hM
  have hL :=
    dual_seed_two_multiplier γ α ε α' hγ hγ₂ hα hε hα' hs
  obtain ⟨ha, hab, hbc, hc1, hδ, -⟩ :=
    gauss_physical_parameter_range γ _ α ε α' hγ hγ₂ (Or.inr rfl) hs hα hε hα'
  have hu : dualConnU (gaussParameterA γ (2 / γ) α ε α') (gaussParameterB γ (2 / γ) α ε α')
      (gaussParameterC γ (2 / γ) α) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos (lt_trans (lt_trans ha hab) hbc)).ne'
      (Real.Gamma_pos_of_pos hδ).ne') (inv_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'))
      (inv_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne')
  -- the reflected triple is symmetric in its first two charges
  have hswap := seeds_structureConstant_swap12 P X M γ μ (2 * Q γ - α - 2 / γ) ε α' hγ hγ₂ hX hM
    (seeds_reflected_triple hγ hγ₂ hε hα' hα hs).2
  -- `e₁ = d₁ x det / u = L d₁`
  grind

end DOZZ.Proofs

end
