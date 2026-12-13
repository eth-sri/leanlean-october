/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.DualR.Tkea
public import DOZZ.ShiftEquations.Gluing.ReflectedAssembly
public import DOZZ.ShiftEquations.Inversion.Reduction

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology

/-!
# The limit of the crossed second dual seed

Multiplying the crossed seed (`tkea`) by `η` and letting `η → 0⁺`: the left side tends to
`2 R(ε) R(Q + θ)` (zero mode), and the right side to `λ ρ (-4)`, where `λ` is the limit of `L/η`,
`ρ` that of `η R(γ/2 + η)` (first reflection shift), and `-4` that of `η C(ε, Q - η, Q - ε)`
(`DOZZ.structureConstant_lastone_limit`).
-/

/-- **The product identity** `2 R(ε) R(Q + θ) = λ ρ (-4)` for `ε = γ/2 - θ`. -/
theorem dualShift_product {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hSeed : ∀ α ε α' : ℝ, α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
      ∃ Bε Bα : Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧
          IsReflectionData P γ α Bα Z ∧
          reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
            dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α')
    (hShiftGluing : ∀ η : ℝ, (0 < η ∧ Q γ - 2 * η > γ) → ∀ α₂ α₃ : ℝ,
      (Q γ - η < α₂ ∧ α₂ < Q γ) → (Q γ - η < α₃ ∧ α₃ < Q γ) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)))
    {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
    {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}
    (hBR : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR)
    (hRv : ∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (BR α) ZR : ℂ))
    (hshift : ∀ᶠ z in codiscrete ℂ,
      R (z - γ / 2) = -(μ * Real.pi) * R z /
        (lFun (-(γ ^ 2) / 4) * lFun (γ * z / 2 - γ ^ 2 / 4) *
          lFun (2 + γ ^ 2 / 2 - γ * z / 2)))
    (hRγ : AnalyticAt ℂ R γ)
    {θ : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < γ / 4)
    (hRe : AnalyticAt ℂ R (γ / 2 - θ : ℝ)) (hRx : AnalyticAt ℂ R (Q γ + θ : ℝ))
    (hg₁ : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ (γ / 2 - θ : ℝ))) :
    R ((γ / 2 - θ : ℝ) : ℂ) * R ((Q γ + θ : ℝ) : ℂ) * 2 =
      (-(1 / γ) * lFun (dualArg₁ γ (γ / 2 - θ : ℝ)) * lFun (1 + 4 / γ ^ 2) *
        (lFun (1 - 2 * θ / γ))⁻¹) *
      (2 * (μ * Real.pi) * R γ /
        (γ * (lFun (-(γ ^ 2) / 4) * lFun (γ ^ 2 / 4)))) * (-4) := by
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  -- the crossed seed for all small `η > 0`
  have hRev : ∀ᶠ η : ℝ in 𝓝[>] 0, AnalyticAt ℂ R (γ / 2 + η : ℝ) := by
    have hm : MeromorphicAt R (γ / 2 : ℝ) := hRm _ (ofReal_mem_horizontalStrip hhR _)
    filter_upwards [nhdsWithin_mono _ (fun x hx => hx.ne') (eventually_analyticAt_affine hm one_ne_zero)] with η hη
    simpa using hη
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  have hpos : 0 < min (γ / 2) (4 / γ - γ) := lt_min (by linarith) (by linarith)
  have hT : ∀ᶠ η : ℝ in 𝓝[>] 0,
      R ((γ / 2 - θ : ℝ) : ℂ) * R ((Q γ + θ : ℝ) : ℂ) *
          (structureConstant P M γ μ (Q γ - θ) (γ / 2 + η) (2 / γ + θ) : ℂ) =
        dualLC γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ) *
          R ((γ / 2 + η : ℝ) : ℂ) *
            (structureConstant P M γ μ (γ / 2 - θ) (Q γ - η) (2 / γ + θ) : ℂ) := by
    filter_upwards [hRev, Ioo_mem_nhdsGT hpos] with η hRa hη
    exact tkea P X M hγ hγ2 hμ hX hM hSeed hShiftGluing hhR hRm hBR hRv hθ₁ hθ₂ hη.1
      (lt_of_lt_of_le hη.2 (min_le_left _ _)) (lt_of_lt_of_le hη.2 (min_le_right _ _)) hRe hRx
      hRa hg₁
  -- the left side
  have hL : Tendsto (fun η : ℝ => (η : ℂ) * (R ((γ / 2 - θ : ℝ) : ℂ) * R ((Q γ + θ : ℝ) : ℂ) *
      (structureConstant P M γ μ (Q γ - θ) (γ / 2 + η) (2 / γ + θ) : ℂ))) (𝓝[>] 0)
      (𝓝 (R ((γ / 2 - θ : ℝ) : ℂ) * R ((Q γ + θ : ℝ) : ℂ) * 2)) := by
    have h := (tendsto_const_nhds (x := R ((γ / 2 - θ : ℝ) : ℂ) * R ((Q γ + θ : ℝ) : ℂ))).mul ((Complex.continuous_ofReal.tendsto _).comp (tendsto_mul_structureConstant_chargeZero P X M hγ hγ2 hμ hX hM
      (a := Q γ - θ) (b := γ / 2) (c := 2 / γ + θ) (by rw [hQ]; ring) (by linarith)
      (by linarith) (by linarith)))
    simp only [Complex.ofReal_ofNat] at h
    refine h.congr' (Eventually.of_forall fun η => ?_)
    simp only [Function.comp_apply]
    push_cast
    ring
  -- the right side
  have hRt : Tendsto (fun η : ℝ => (η : ℂ) *
      (dualLC γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ) *
        R ((γ / 2 + η : ℝ) : ℂ) *
          (structureConstant P M γ μ (γ / 2 - θ) (Q γ - η) (2 / γ + θ) : ℂ))) (𝓝[>] 0)
      (𝓝 ((-(1 / γ) * lFun (dualArg₁ γ (γ / 2 - θ : ℝ)) *
        lFun (1 + 4 / γ ^ 2) * (lFun (1 - 2 * θ / γ))⁻¹) *
        (2 * (μ * Real.pi) * R γ /
          (γ * (lFun (-(γ ^ 2) / 4) * lFun (γ ^ 2 / 4)))) * (-4))) := by
    /- The limit `-4` of [KRV, Lemma 10.6], with the target charge order and sign of erratum K7 (see
docs/ERRATA-AND-DEVIATIONS.md). -/
    have structureConstant_lastone_limit (γ μ ε : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
        (hε : 0 < ε ∧ ε < min (Q γ) (2 / γ)) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
        Tendsto (fun δ : ℝ =>
          δ * structureConstant P M γ μ ε (Q γ - δ) (Q γ - ε))
          (𝓝[>] 0) (𝓝 (-4)) := by
      apply lastone_structureConstant_limit_of_moment P M γ μ ε hγ hμ
      exact lastone_rho_smallPower_limit P X M γ ε hγ hγ2
        ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ hX hM
    have h2 := structureConstant_lastone_limit γ μ (γ / 2 - θ) hγ hγ2 hμ
      ⟨by linarith, lt_min (by linarith) (by linarith)⟩ hX hM
    have h := ((tendsto_dualLC_div hγ hθ₁).mul (tendsto_mul_reflection_pole hγ hγ2 hRγ hshift)).mul ((Complex.continuous_ofReal.tendsto _).comp (by
      rw [show Q γ - (γ / 2 - θ) = 2 / γ + θ by rw [hQ]; ring] at h2
      exact h2))
    simp only [Complex.ofReal_neg, Complex.ofReal_ofNat] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    simp only [Function.comp_apply]
    push_cast
    field_simp
  exact tendsto_nhds_unique hL (hRt.congr' (hT.mono fun η h => by simp only [h]))

/-!
# The dual shift of `R` at one point

From the product identity `2 R(ε) R(Q + θ) = λ ρ (-4)` (`dualShift_product`) and the inversion
`R(Q + θ) R(Q - θ) = 1`, the `l`-identities `l(x) l(1 - x) = 1` and `l(x) l(-x) = -1/x²` give the
dual shift `R(ε) = -c_γ R(ε + 2/γ)/(l(-4/γ²) l(2ε/γ) l(2 + 4/γ² - 2ε/γ))` at `ε = γ/2 - θ`, with
`c_γ = (γ²/4) μπ R(γ)` ([KRV, §10.5], last display).
-/

/-- `l(x) l(1 - x) = 1` off the integers. -/
theorem lFun_mul_lFun_one_sub_eq_one {x : ℂ} (h₁ : Complex.Gamma x ≠ 0)
    (h₂ : Complex.Gamma (1 - x) ≠ 0) : lFun x * lFun (1 - x) = 1 := by
  unfold lFun
  grind

/-- `4/γ²` is not an integer when `γ²` is irrational. -/
theorem four_div_sq_ne_nat {γ : ℝ} (hγ : 0 < γ) (hγirr : Irrational (γ ^ 2)) (n : ℕ) :
    (-4 / (γ : ℂ) ^ 2) ≠ -n := by
  intro hn
  have hr : ((4 / γ ^ 2 : ℝ) : ℂ) = n := by
    push_cast
    linear_combination -hn
  have hr' : 4 / γ ^ 2 = n := by exact_mod_cast hr
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by
    rw [← hr']
    positivity
  apply hγirr
  refine ⟨4 / n, ?_⟩
  push_cast
  field_simp at hr' ⊢
  linarith

/-- **The dual shift of `R` at `ε = γ/2 - θ`** from the product identity and the inversion. -/
theorem dualShift_of_product {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hγirr : Irrational (γ ^ 2))
    {R : ℂ → ℂ} {θ : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < γ / 4)
    (hprod : R ((γ / 2 - θ : ℝ) : ℂ) * R ((Q γ + θ : ℝ) : ℂ) * 2 =
      (-(1 / γ) * lFun (dualArg₁ γ (γ / 2 - θ : ℝ)) * lFun (1 + 4 / γ ^ 2) *
        (lFun (1 - 2 * θ / γ))⁻¹) *
      (2 * (μ * Real.pi) * R γ /
        (γ * (lFun (-(γ ^ 2) / 4) * lFun (γ ^ 2 / 4)))) * (-4))
    (hinv : R ((Q γ + θ : ℝ) : ℂ) * R ((Q γ - θ : ℝ) : ℂ) = 1)
    (hg₁ : ∀ n : ℕ, dualArg₁ γ (γ / 2 - θ : ℝ) ≠ -n) :
    R (γ / 2 - θ : ℝ) =
      -(γ ^ 2 / 4 * (μ * Real.pi) * R γ) * R ((γ / 2 - θ : ℝ) + 2 / γ) /
        (lFun (-4 / (γ : ℂ) ^ 2) * lFun (2 * ((γ / 2 - θ : ℝ) : ℂ) / γ) *
          lFun (2 + 4 / (γ : ℂ) ^ 2 - 2 * ((γ / 2 - θ : ℝ) : ℂ) / γ)) := by
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  set ε : ℂ := ((γ / 2 - θ : ℝ) : ℂ) with hε
  -- the shifted point
  have hshift : ε + 2 / γ = (Q γ - θ : ℝ) := by
    rw [hε, hQ]
    push_cast
    ring
  -- `l(-4/γ²) l(1 + 4/γ²) = 1`
  set X : ℂ := lFun (-4 / γ ^ 2) with hX
  have hXA : X * lFun (1 + 4 / γ ^ 2) = 1 := by
    have h := lFun_mul_lFun_one_sub_eq_one
      (Complex.Gamma_ne_zero (four_div_sq_ne_nat hγ hγirr))
      (by
        conv_lhs => arg 1; equals ((1 + 4 / γ ^ 2 : ℝ) : ℂ) => push_cast; ring
        exact Complex.Gamma_ne_zero (fun n => by
          have := analyticAt_Gamma_ofReal_pos (show 0 < 1 + 4 / γ ^ 2 by positivity)
          intro hn
          have hr : (1 + 4 / γ ^ 2) = -n := by exact_mod_cast hn
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have : 0 < 1 + 4 / γ ^ 2 := by positivity
          linarith))
    rwa [show (1 : ℂ) - -4 / (γ : ℂ) ^ 2 = 1 + 4 / (γ : ℂ) ^ 2 by ring] at h
  have hX0 : X ≠ 0 := left_ne_zero_of_mul_eq_one hXA
  -- `l(2(ε - Q)/γ) l(2 + 4/γ² - 2ε/γ) = 1`
  set Y : ℂ := lFun (2 + 4 / γ ^ 2 - 2 * ε / γ) with hY
  have hY1 : 1 - dualArg₁ γ ε = 2 + 4 / γ ^ 2 - 2 * ε / γ := by
    unfold dualArg₁
    rw [hQ]
    push_cast
    field_simp
    ring
  have hl₁Y : lFun (dualArg₁ γ ε) * Y = 1 := by
    have hpos : 0 < 1 + 4 / γ ^ 2 + 2 * θ / γ := by positivity
    have h := lFun_mul_lFun_one_sub_eq_one (Complex.Gamma_ne_zero hg₁)
      (by
        rw [hY1]
        conv_lhs => rhs; equals ((1 + 4 / γ ^ 2 + 2 * θ / γ : ℝ) : ℂ) =>
          rw [hε]; push_cast; field_simp; ring
        refine Complex.Gamma_ne_zero fun n hn => ?_
        have hr : (1 + 4 / γ ^ 2 + 2 * θ / γ) = -n := by exact_mod_cast hn
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
    rwa [hY1] at h
  have hY0 : Y ≠ 0 := right_ne_zero_of_mul_eq_one hl₁Y
  -- `l(γ²/4) l(-γ²/4) = -16/γ⁴`
  -- `l(1 - 2θ/γ) = l(2ε/γ) ≠ 0`
  have hB : lFun (1 - 2 * θ / γ) = lFun (2 * ε / γ) := by
    congr 1
    rw [hε]
    push_cast
    field_simp
  have hB0 : lFun (2 * ε / γ) ≠ 0 := by
    rw [← hB]
    conv_lhs => rhs; equals ((1 - 2 * θ / γ : ℝ) : ℂ) => push_cast; ring
    have hθγ : 2 * θ / γ < 1 / 2 := by
      rw [div_lt_iff₀ hγ]
      linarith
    have hθγ' : 0 < 2 * θ / γ := by positivity
    refine lFun_ne_zero (ofReal_ne_neg_nat_of_mem (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
      ?_
    convert ofReal_ne_neg_nat_of_mem (Or.inr (Or.inl ⟨hθγ', by linarith⟩)) using 1
    push_cast; ring
  -- assemble
  rw [show R ε = R ε * R ((Q γ + θ : ℝ) : ℂ) * R ((Q γ - θ : ℝ) : ℂ) by
    grind]
  conv_lhs => lhs; equals (R ε * R ((Q γ + θ : ℝ) : ℂ) * 2) / 2 => ring
  rw [hprod, hshift, ← hB]
  have hl₁ : lFun (dualArg₁ γ ε) = Y⁻¹ := eq_inv_of_mul_eq_one_left hl₁Y
  rw [eq_inv_of_mul_eq_one_right hXA, hl₁]
  conv_lhs => lhs; lhs; lhs; rhs; rhs; rhs; equals -16 / γ ^ 4 =>
    have hq : ((γ : ℂ) ^ 2 / 4) ≠ 0 := div_ne_zero (pow_ne_zero 2 hγc) (by norm_num)
    have hΓ1 : Complex.Gamma (γ ^ 2 / 4) ≠ 0 := by
      conv_lhs => arg 1; equals ((γ ^ 2 / 4 : ℝ) : ℂ) => push_cast; ring
      refine Complex.Gamma_ne_zero fun n hn => ?_
      have hr : (γ ^ 2 / 4) = -n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : 0 < γ ^ 2 / 4 := by positivity
      linarith
    have hΓ2 : Complex.Gamma (-(γ ^ 2 / 4)) ≠ 0 := by
      conv_lhs => arg 1; equals ((-(γ ^ 2 / 4) : ℝ) : ℂ) => push_cast; ring
      exact Complex.Gamma_ne_zero (ofReal_ne_neg_nat_of_mem (Or.inl ⟨by nlinarith, by
        nlinarith⟩))
    have h := lFun_mul_neg hq hΓ1 hΓ2
    rw [show -((γ : ℂ) ^ 2) / 4 = -(γ ^ 2 / 4) by ring, mul_comm, h]
    field_simp
    ring
  rw [hB]
  field_simp
  ring

/-!
# The reflection coefficient at `α = γ`

The constant `c_γ = (γ²/4) μπ R(γ)` of the dual shift is the value of the meromorphic representative
`R` at `γ`. The holomorphic representation of `R̄`
(`DOZZ.reflectionBarR_holomorphic_representation`) makes the physical `R(α) = μ^ν Γ(-ν) ν R̄(α)`
(`ν = 2(Q - α)/γ`) continuous at `α = γ` when `Γ` has no pole at `-ν(γ) = 1 - 4/γ²` (`γ²`
irrational); a meromorphic function with continuous real restriction is analytic, so `R` is analytic
at `γ` with value `R(γ)`. Moreover `R(γ) ≠ 0` since `R̄(γ) > 0`.
-/

/-- `Γ` has no pole at `-ν(γ) = 1 - 4/γ²` when `γ²` is irrational. -/
theorem reflectionExponent_gamma_ne {γ : ℝ} (hγ : 0 < γ) (hγirr : Irrational (γ ^ 2))
    (m : ℕ) : -reflectionExponent γ γ ≠ -m := by
  intro h
  have he : reflectionExponent γ γ = m := by linarith
  unfold reflectionExponent Q at he
  have h4 : 4 / γ ^ 2 = m + 1 := by
    rw [← he]
    field_simp
    ring
  apply hγirr
  refine ⟨4 / (m + 1), ?_⟩
  push_cast
  field_simp at h4 ⊢
  linarith

/-- **The meromorphic representative is analytic at `γ`.** -/
theorem analyticAt_reflection_gamma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hγirr : Irrational (γ ^ 2))
    (hBarRRepresentation : ∀ I : Set ℝ, IsCompact I → (∀ α ∈ I, γ / 2 < α ∧ α < Q γ) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ (∀ α ∈ I, IsReflectionData P γ α (B α) Z) ∧
          ∃ V : Set ℂ, IsOpen V ∧ (∀ α ∈ I, (α : ℂ) ∈ V) ∧
            ∃ f : ℂ → ℂ, DifferentiableOn ℂ f V ∧
              (∀ α ∈ I, f (α : ℂ) = (unitVolumeStructureConstant P M γ α γ α : ℂ)) ∧
              DifferentiableOn ℂ (fun z => rbarCoefficient γ z * f z) V ∧
              (∀ α ∈ I, rbarCoefficient γ (α : ℂ) * f (α : ℂ) =
                (reflectionBarR P γ α (B α) Z : ℂ)))
    {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
    {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}
    (hBR : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR)
    (hRv : ∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (BR α) ZR : ℂ)) :
    AnalyticAt ℂ R γ := by
  /- **The physical reflection coefficient is continuous at `α = γ`** (from
`DOZZ.reflectionBarR_holomorphic_representation`). -/
  have tendsto_reflectionR_gamma :
      Tendsto (fun α : ℝ => reflectionR P γ μ α (BR α) ZR) (𝓝 γ)
        (𝓝 (reflectionR P γ μ γ (BR γ) ZR)) := by
    have hQ : Q γ = 2 / γ + γ / 2 := rfl
    have hγh : γ / 2 < 2 / γ := by
      rw [div_lt_div_iff₀ (by norm_num) hγ]
      nlinarith
    set δ : ℝ := min (γ / 4) ((Q γ - γ) / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ γ / 4 := min_le_left _ _
    have hδ2 : δ ≤ (Q γ - γ) / 2 := min_le_right _ _
    set I : Set ℝ := Icc (γ - δ) (γ + δ) with hI
    have hIdom : ∀ α ∈ I, γ / 2 < α ∧ α < Q γ := fun α hα =>
      ⟨by linarith [hα.1], by linarith [hα.2]⟩
    obtain ⟨B, Z, -, hBd, V, hV, hIV, f, -, -, hgd, hgv⟩ := hBarRRepresentation I isCompact_Icc hIdom
    have hγI : γ ∈ I := ⟨by linarith, by linarith⟩
    have hInhds : I ∈ 𝓝 γ := Icc_mem_nhds (by linarith) (by linarith)
    -- continuity of `R̄`
    have hgc :=
      (hgd.differentiableAt (hV.mem_nhds (hIV γ hγI))).continuousAt
    -- continuity of the remaining factors
    have hp : Continuous (reflectionExponent γ) := by
      unfold reflectionExponent
      fun_prop
    have hμp :=
      continuous_const.rpow hp fun _ => Or.inl hμ.ne'
    refine ((hμp.continuousAt.tendsto.mul (ContinuousAt.comp (x := γ)
      (Real.differentiableAt_Gamma (reflectionExponent_gamma_ne hγ hγirr)).continuousAt
      hp.neg.continuousAt).tendsto).mul hp.continuousAt.tendsto).mul ?_
    have hval : ∀ α ∈ I, reflectionBarR P γ α (BR α) ZR =
        (rbarCoefficient γ (α : ℂ) * f (α : ℂ)).re := fun α hα => by
      rw [hgv α hα, Complex.ofReal_re]
      exact reflectionBarR_eq_of_isReflectionData P P γ α _ ZR _ Z
        (hBR α (hIdom α hα).1 (hIdom α hα).2) (hBd α hα)
    exact hval γ hγI ▸ ((Complex.continuous_re.continuousAt.tendsto).comp
      (hgc.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto)).congr' (Filter.eventually_of_mem hInhds fun α hα => (hval α hα).symm)
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  have hγQ : γ < Q γ := by linarith
  refine analyticAt_of_meromorphicAt_of_tendsto_ofReal (hRm _ (ofReal_mem_horizontalStrip hhR γ))
    ?_
  have htc := (Complex.continuous_ofReal.tendsto _).comp (tendsto_reflectionR_gamma)
  rw [hRv γ (by linarith) hγQ]
  refine (htc.mono_left nhdsWithin_le_nhds).congr' ?_
  have hJ : Ioo (γ / 2) (Q γ) ∈ 𝓝 γ := Ioo_mem_nhds (by linarith) hγQ
  filter_upwards [nhdsWithin_le_nhds hJ] with α hα
  exact (hRv α hα.1 hα.2).symm

/-!
# The dual shift of `R` at generic points below `γ/2`

At `ε = γ/2 - θ` with `θ = γ/8 + u`, the product identity (`dualShift_product`) and the
inversion turn into the dual shift (`dualShift_of_product`) as soon as `R` is analytic at
`ε`, `Q ± θ`, the inversion representative agrees with `R` there, and `2(ε - Q)/γ` avoids the poles
of `Γ`. All of these hold for every small `u ≠ 0`.
-/

/-- **The dual shift at generic points below `γ/2`.** -/
theorem dualShift_eventually {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hγirr : Irrational (γ ^ 2))
    (hμ : 0 < μ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hSeed : ∀ α ε α' : ℝ, α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
      ∃ Bε Bα : Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧
          IsReflectionData P γ α Bα Z ∧
          reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
            dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α')
    (hShiftGluing : ∀ η : ℝ, (0 < η ∧ Q γ - 2 * η > γ) → ∀ α₂ α₃ : ℝ,
      (Q γ - η < α₂ ∧ α₂ < Q γ) → (Q γ - η < α₃ ∧ α₃ < Q γ) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)))
    {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
    {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}
    (hBR : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR)
    (hRv : ∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (BR α) ZR : ℂ))
    (hshift : ∀ᶠ z in codiscrete ℂ,
      R (z - γ / 2) = -(μ * Real.pi) * R z /
        (lFun (-(γ ^ 2) / 4) * lFun (γ * z / 2 - γ ^ 2 / 4) *
          lFun (2 + γ ^ 2 / 2 - γ * z / 2)))
    (hRγ : AnalyticAt ℂ R γ)
    {h₅ : ℝ} (hh₅ : 0 < h₅) {R₅ : ℂ → ℂ} (hR₅m : MeromorphicOn R₅ (horizontalStrip h₅))
    {B₅ : ℝ → Ω → BrownianPath × BrownianPath} {Z₅ : Ω → Measure ℝ}
    (hB₅ : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B₅ α) Z₅)
    (hR₅v : ∀ α : ℝ, γ / 2 < α → α < Q γ → R₅ (α : ℂ) = (reflectionR P γ μ α (B₅ α) Z₅ : ℂ))
    (hinv : ∀ᶠ z in codiscrete ℂ, R₅ z * R₅ (2 * Q γ - z) = 1) :
    ∀ᶠ u : ℝ in 𝓝[≠] 0, R (γ / 2 - (γ / 8 + u) : ℝ) =
      -(γ ^ 2 / 4 * (μ * Real.pi) * R γ) *
        R ((γ / 2 - (γ / 8 + u) : ℝ) + 2 / γ) /
          (lFun (-4 / (γ : ℂ) ^ 2) * lFun (2 * ((γ / 2 - (γ / 8 + u) : ℝ) : ℂ) / γ) *
            lFun (2 + 4 / (γ : ℂ) ^ 2 - 2 * ((γ / 2 - (γ / 8 + u) : ℝ) : ℂ) / γ)) := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  -- the two representatives agree as germs on the common strip
  set h' : ℝ := min hR h₅ with hh'
  have hh'0 := lt_min hhR hh₅
  have hsub₁ : horizontalStrip h' ⊆ horizontalStrip hR := fun z hz =>
    lt_of_lt_of_le (show |z.im| < h' from hz) (min_le_left _ _)
  have hsub₂ : horizontalStrip h' ⊆ horizontalStrip h₅ := fun z hz =>
    lt_of_lt_of_le (show |z.im| < h' from hz) (min_le_right _ _)
  have hgerm : ∀ w ∈ horizontalStrip h', R =ᶠ[𝓝[≠] w] R₅ := by
    intro w hw
    set x₀ : ℝ := (γ / 2 + Q γ) / 2 with hx₀
    have hx₀1 : γ / 2 < x₀ := by linarith
    have hx₀2 : x₀ < Q γ := by linarith
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] x₀, R t = R₅ t :=
      eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem
        (Ioo_mem_nhds hx₀1 hx₀2) fun t ht => by
          rw [hRv t ht.1 ht.2, hR₅v t ht.1 ht.2, reflectionR_eq_of_isReflectionData P P γ μ t
            (BR t) ZR (B₅ t) Z₅ (hBR t ht.1 ht.2) (hB₅ t ht.1 ht.2)])
    exact ShiftGluing.meromorphicOn_eventuallyEq_of_frequently (hRm.mono_set hsub₁)
      (hR₅m.mono_set hsub₂) (isPreconnected_horizontalStrip h')
      (ofReal_mem_horizontalStrip hh'0 x₀) hw
      ((tendsto_ofReal_nhdsNE_slice x₀).frequently hev.frequently)
  -- the generic conditions
  have e1 : ∀ᶠ u : ℝ in 𝓝[≠] 0, AnalyticAt ℂ R (γ / 2 - γ / 8 + u * (-1) : ℝ) :=
    eventually_ofReal_affine (by norm_num)
      (hRm _ (ofReal_mem_horizontalStrip hhR _)).eventually_analyticAt
  have e2 : ∀ᶠ u : ℝ in 𝓝[≠] 0, AnalyticAt ℂ R (Q γ + γ / 8 + u * 1 : ℝ) :=
    eventually_ofReal_affine one_ne_zero
      (hRm _ (ofReal_mem_horizontalStrip hhR _)).eventually_analyticAt
  have e3 : ∀ᶠ u : ℝ in 𝓝[≠] 0, AnalyticAt ℂ R (Q γ - γ / 8 + u * (-1) : ℝ) :=
    eventually_ofReal_affine (by norm_num)
      (hRm _ (ofReal_mem_horizontalStrip hhR _)).eventually_analyticAt
  have e4 : ∀ᶠ u : ℝ in 𝓝[≠] 0, AnalyticAt ℂ R₅ (Q γ + γ / 8 + u * 1 : ℝ) :=
    eventually_ofReal_affine one_ne_zero
      (hR₅m _ (ofReal_mem_horizontalStrip hh₅ _)).eventually_analyticAt
  have e5 : ∀ᶠ u : ℝ in 𝓝[≠] 0, AnalyticAt ℂ R₅ (Q γ - γ / 8 + u * (-1) : ℝ) :=
    eventually_ofReal_affine (by norm_num)
      (hR₅m _ (ofReal_mem_horizontalStrip hh₅ _)).eventually_analyticAt
  have e7 : ∀ᶠ u : ℝ in 𝓝[≠] 0,
      ∀ n : ℕ, dualArg₁ γ ((γ / 2 - γ / 8 + u * (-1) : ℝ) : ℂ) ≠ -(n : ℂ) := by
    have h := eventually_ofReal_affine (x₀ := γ / 2 - γ / 8) (s := -1) (by norm_num)
      ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp (eventually_affine_ne_neg_nat (c := 2 / (γ : ℂ)) (d := -(2 * Q γ / γ))
        (div_ne_zero two_ne_zero hγc))) _)
    filter_upwards [h] with u hu n
    have e : dualArg₁ γ ((γ / 2 - γ / 8 + u * (-1) : ℝ) : ℂ) =
        2 / (γ : ℂ) * ((γ / 2 - γ / 8 + u * (-1) : ℝ) : ℂ) + -(2 * Q γ / γ) := by
      unfold dualArg₁
      ring
    exact e ▸ hu n
  have e8 : ∀ᶠ u : ℝ in 𝓝[≠] 0, u ∈ Ioo (-(γ / 16)) (γ / 16) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [e1, e2, e3, e4, e5, (eventually_ofReal_affine (p := fun z => R₅ z * R₅ (2 * Q γ - z) = 1) one_ne_zero
    ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hinv) _)), e7, e8] with u a1 a2 a3 a4 a5 a6 a7 a8
  set θ : ℝ := γ / 8 + u with hθ
  have hθ₁ : 0 < θ := by linarith [a8.1]
  have hθ₂ : θ < γ / 4 := by linarith [a8.2]
  have r1 : (γ / 2 - γ / 8 + u * (-1)) = γ / 2 - θ := by ring
  have r2 : (Q γ + γ / 8 + u * 1) = Q γ + θ := by ring
  have r3 : (Q γ - γ / 8 + u * (-1)) = Q γ - θ := by ring
  rw [r1] at a1 a7
  rw [r2] at a2 a4 a6
  rw [r3] at a3 a5
  -- the inversion for `R`
  have hxp :=
    eq_of_eventuallyEq_nhdsNE_of_continuousAt
      (hgerm _ (ofReal_mem_horizontalStrip hh'0 _)) a2.continuousAt a4.continuousAt
  have hxm :=
    eq_of_eventuallyEq_nhdsNE_of_continuousAt
      (hgerm _ (ofReal_mem_horizontalStrip hh'0 _)) a3.continuousAt a5.continuousAt
  exact dualShift_of_product hγ hγ2 hγirr hθ₁ hθ₂ (dualShift_product P X M hγ hγ2 hμ hX hM hSeed hShiftGluing hhR hRm hBR hRv hshift hRγ
    hθ₁ hθ₂ a1 a2 (analyticAt_Gamma_of_ne a7)) (by
    rw [hxp, hxm]
    conv_lhs => arg 2; arg 1; equals 2 * Q γ - ((Q γ + θ : ℝ) : ℂ) => push_cast; ring
    exact a6) a7

/-!
# The dual shift of the reflection coefficient, from its inputs

`reflectionR_dual_shift_unknown_constant_of_deps` proves the conclusion of
`DOZZ.reflectionR_dual_shift_unknown_constant` from the conclusions of
`DOZZ.reflectionR_first_shift_meromorphic`, `DOZZ.reflectionBarR_holomorphic_representation`,
`DOZZ.structureConstant_reflected_shift_and_gluing`, `DOZZ.reflectionR_inversion_meromorphic` and
`DOZZ.dual_crossing_seed_two`, at the given field, chaos, coupling and cosmological constant.

Route ([KRV, §10.5]): the dual shift holds at generic real points just below `γ/2`
(`dualShift_eventually`), hence by the identity theorem near every point of the strip of the
representative `R` from `DOZZ.reflectionR_first_shift_meromorphic`; cutting `R` off outside a
thinner strip makes it hold along the codiscrete filter of `ℂ`. The constant `c_γ = (γ²/4) μπ R(γ)`
is nonzero since `R(γ) ≠ 0`.
-/

/-- **`DOZZ.reflectionR_dual_shift_unknown_constant` from its inputs.** -/
theorem reflectionR_dual_shift_unknown_constant_of_deps
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hγirr : Irrational (γ ^ 2)) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hFirstShift : ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              ∀ᶠ z in codiscrete ℂ,
                R (z - γ / 2) =
                  -(μ * Real.pi) * R z /
                    (lFun (-(γ ^ 2) / 4) *
                      lFun (γ * z / 2 - γ ^ 2 / 4) *
                      lFun (2 + γ ^ 2 / 2 - γ * z / 2)))
    (hBarRRepresentation : ∀ I : Set ℝ, IsCompact I → (∀ α ∈ I, γ / 2 < α ∧ α < Q γ) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ (∀ α ∈ I, IsReflectionData P γ α (B α) Z) ∧
          ∃ V : Set ℂ, IsOpen V ∧ (∀ α ∈ I, (α : ℂ) ∈ V) ∧
            ∃ f : ℂ → ℂ, DifferentiableOn ℂ f V ∧
              (∀ α ∈ I, f (α : ℂ) = (unitVolumeStructureConstant P M γ α γ α : ℂ)) ∧
              DifferentiableOn ℂ (fun z => rbarCoefficient γ z * f z) V ∧
              (∀ α ∈ I, rbarCoefficient γ (α : ℂ) * f (α : ℂ) =
                (reflectionBarR P γ α (B α) Z : ℂ)))
    (hShiftGluing : ∀ η : ℝ, (0 < η ∧ Q γ - 2 * η > γ) → ∀ α₂ α₃ : ℝ,
      (Q γ - η < α₂ ∧ α₂ < Q γ) → (Q γ - η < α₃ ∧ α₃ < Q γ) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)))
    (hInversion : ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              ∀ᶠ z in codiscrete ℂ, R z * R (2 * Q γ - z) = 1)
    (hSeed : ∀ α ε α' : ℝ, α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
      ∃ Bε Bα : Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧
          IsReflectionData P γ α Bα Z ∧
          reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
            dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α') :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              ∃ cγ : ℂ, cγ ≠ 0 ∧
                cγ = (γ ^ 2 / 4) * (μ * Real.pi) * R γ ∧
                ∀ᶠ z in codiscrete ℂ,
                  R z = -cγ * R (z + 2 / γ) /
                    (lFun (-4 / γ ^ 2) * lFun (2 * z / γ) *
                      lFun (2 + 4 / γ ^ 2 - 2 * z / γ)) := by
  obtain ⟨B, Z, hproj, hBd, h, hh, R, hRm, hRv, hshift⟩ := hFirstShift
  obtain ⟨B₅, Z₅, -, hB₅, h₅, hh₅, R₅, hR₅m, hR₅v, hinv⟩ := hInversion
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  have hev := dualShift_eventually P X M hγ hγ2 hγirr hμ hX hM hSeed hShiftGluing hh hRm hBd hRv hshift
    (analyticAt_reflection_gamma P X M hγ hγ2 hμ hγirr hBarRRepresentation hh hRm hBd hRv) hh₅ hR₅m hB₅ hR₅v hinv
  set cγ : ℂ := γ ^ 2 / 4 * (μ * Real.pi) * R γ with hcγ
  set D : ℂ → ℂ := fun z => lFun (-4 / γ ^ 2) * lFun (2 * z / γ) *
    lFun (2 + 4 / γ ^ 2 - 2 * z / γ) with hD
  set G : ℂ → ℂ := fun z => -cγ * R (z + (2 / γ : ℝ)) / D z with hG
  have hGm : MeromorphicOn G (horizontalStrip h) := by
    intro z hz
    exact ((MeromorphicAt.const _ z).fun_mul (MeromorphicOn.comp_add_ofReal hRm (2 / γ) z hz)).fun_div (((meromorphicAt_lFun_comp' analyticAt_const).fun_mul
      (meromorphicAt_lFun_comp' (by fun_prop))).fun_mul
      (meromorphicAt_lFun_comp'
        (by fun_prop)))
  -- frequent agreement near `3γ/8`
  have hfreq : ∃ᶠ z in 𝓝[≠] (γ / 2 - γ / 8 : ℝ), R z = G z := by
    refine (tendsto_affine_nhdsNE (z₀ := ((γ / 2 - γ / 8 : ℝ) : ℂ)) (a := -1) (by norm_num)).frequently (Eventually.frequently ?_)
    filter_upwards [hev] with u hu
    have e : ((γ / 2 - γ / 8 : ℝ) : ℂ) + (u : ℂ) * (-1) = ((γ / 2 - (γ / 8 + u) : ℝ) : ℂ) := by
      push_cast
      ring
    simp only [e, hu, hG, hD, hcγ]
    push_cast
    ring
  have hrel : ∀ w ∈ horizontalStrip h, ∀ᶠ z in 𝓝[≠] w,
      R (z + (0 : ℝ)) = (fun z => -cγ / D z) z * R (z + ((2 / γ : ℝ) : ℂ)) := by
    intro w hw
    filter_upwards [(ShiftGluing.meromorphicOn_eventuallyEq_of_frequently hRm hGm
      (isPreconnected_horizontalStrip h) (ofReal_mem_horizontalStrip hh _) hw hfreq)] with z hz
    rw [Complex.ofReal_zero, add_zero, hz]
    ring
  have hRt : ∀ x : ℝ, cutoffStrip (h / 2) R x = R x := fun x =>
    cutoffStrip_of_lt (by simp only [Complex.ofReal_im, abs_zero]; positivity)
  refine ⟨B, Z, hproj, hBd, h / 2, half_pos hh, cutoffStrip (h / 2) R,
    meromorphicOn_cutoffStrip hRm (half_le_self hh.le), fun α h1 h2 => by rw [hRt]; exact hRv α h1 h2,
    (γ : ℂ) ^ 2 / 4 * (μ * Real.pi : ℂ) * cutoffStrip (h / 2) R γ, ?_, rfl, ?_⟩
  · have reflectionR_gamma_ne_zero : reflectionR P γ μ γ (B γ) Z ≠ 0 := by
      have hQ : Q γ = 2 / γ + γ / 2 := rfl
      have hγh : γ / 2 < 2 / γ := by
        rw [div_lt_div_iff₀ (by norm_num) hγ]
        nlinarith
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hμ _).ne' ?_) (div_pos (by linarith) hγ).ne')
        (reflectionBarR_positive_finite P γ γ hγ hγ2 ⟨by linarith, by linarith⟩ (B γ) Z (hBd γ (by linarith)
            (by linarith))).1.ne'
      exact Real.Gamma_ne_zero (reflectionExponent_gamma_ne hγ hγirr)
    rw [hRt, hRv γ (by linarith) (by linarith)]
    refine mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hγ.ne')) (by norm_num)) ?_)
      (Complex.ofReal_ne_zero.mpr (reflectionR_gamma_ne_zero))
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ.ne')
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  · filter_upwards [(cutoff_relation_codiscrete hh 0 _ hrel)] with z hz
    rw [Complex.ofReal_zero, add_zero] at hz
    simp only [hz, hRt, hD, hcγ]
    push_cast
    ring

/-!
# The dual shift of `R` from the γ/2 crossing, the gluing, the inversion and the second dual seed

The inputs `DOZZ.reflectionR_first_shift_meromorphic` and
`DOZZ.reflectionBarR_holomorphic_representation` of
`reflectionR_dual_shift_unknown_constant_of_deps` follow from the unit-volume conjunct of the γ/2
crossing `DOZZ.gammaHalf_crossing` alone (`reflectionR_first_shift_meromorphic_of_crossing`,
`reflectionBarR_holomorphic_representation_of_crossing`).
-/

/-- **The dual shift of `R` from the γ/2 crossing, the first structure shift and the second dual
seed.** The statements `DOZZ.reflectionR_first_shift_meromorphic` and
`DOZZ.reflectionBarR_holomorphic_representation` follow from the crossing `DOZZ.gammaHalf_crossing`;
`DOZZ.structureConstant_reflected_shift_and_gluing` follows from
`DOZZ.reflectionR_first_shift_meromorphic` and `DOZZ.structureConstant_first_shift_strip`
(`structureConstant_reflected_shift_and_gluing_of_shifts`, with
`DOZZ.degenerateFourPoint_diagonal_classification` and `DOZZ.gammaHalf_reflected_formula` applied
directly), and `DOZZ.reflectionR_inversion_meromorphic` follows from
`DOZZ.structureConstant_reflected_shift_and_gluing` (`reflectionR_inversion_meromorphic_of_reflected_shift_and_gluing`).
`hFirstStrip` is the conclusion of `DOZZ.structureConstant_first_shift_strip` at the given field, chaos,
coupling and cosmological constant. -/
theorem reflectionR_dual_shift_unknown_constant_of_crossing_firstShift
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hγirr : Irrational (γ ^ 2)) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
    (hFirstStrip : ∀ η : ℝ, (0 < η ∧ Q γ - 2 * η > γ) → ∀ α₂ α₃ : ℝ,
      (Q γ - η < α₂ ∧ α₂ < Q γ) → (Q γ - η < α₃ ∧ α₃ < Q γ) →
      ∃ h : ℝ, 0 < h ∧ ∃ C : ℂ → ℂ,
        MeromorphicOn C {z | |z.im| < h} ∧
        (∀ α : ℝ, 2 * η < α → α < Q γ →
          C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
        ∀ᶠ z in codiscrete ℂ,
          C (z + γ / 2) =
            -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
              C (z - γ / 2))
    (hSeed : ∀ α ε α' : ℝ, α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
      ∃ Bε Bα : Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧
          IsReflectionData P γ α Bα Z ∧
          reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
            dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α') :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              ∃ cγ : ℂ, cγ ≠ 0 ∧
                cγ = (γ ^ 2 / 4) * (μ * Real.pi) * R γ ∧
                ∀ᶠ z in codiscrete ℂ,
                  R z = -cγ * R (z + 2 / γ) /
                    (lFun (-4 / γ ^ 2) * lFun (2 * z / γ) *
                      lFun (2 + 4 / γ ^ 2 - 2 * z / γ)) := by
  have hShiftGluing := fun η hη α₂ α₃ hα₂ hα₃ =>
    structureConstant_reflected_shift_and_gluing_of_shifts P X M γ μ η hγ hγ2 hμ hη hX hM α₂ α₃
      hα₂ hα₃ (reflectionR_first_shift_meromorphic_of_crossing P X M γ μ hγ hγ2 hμ hX hM hCross) (hFirstStrip η hη α₂ α₃ hα₂ hα₃)
  /- **The dual shift of `R` from the γ/2 crossing, the gluing, the inversion and the second dual
seed.** `hCross` is the unit-volume conjunct of `DOZZ.gammaHalf_crossing`; `hShiftGluing`, `hInversion`, `hSeed`
are the conclusions of `DOZZ.structureConstant_reflected_shift_and_gluing`,
`DOZZ.reflectionR_inversion_meromorphic` and `DOZZ.dual_crossing_seed_two`, at the given field,
chaos, coupling and cosmological constant. -/
  exact reflectionR_dual_shift_unknown_constant_of_deps P X M γ μ hγ hγ2 hγirr hμ hX hM
    (reflectionR_first_shift_meromorphic_of_crossing P X M γ μ hγ hγ2 hμ hX hM hCross)
    (fun I _ hI => reflectionBarR_holomorphic_representation_of_crossing P X M γ hγ hγ2 hX hM
      hCross I hI)
    hShiftGluing (reflectionR_inversion_meromorphic_of_reflected_shift_and_gluing P X M γ μ hγ hγ2 hμ hX hM hShiftGluing) hSeed

/-- **The dual shift of `R` from the γ/2 crossing and the second dual seed**, with
`DOZZ.structureConstant_first_shift_strip` proved from the unreflected formula
(`structureConstant_first_shift_strip_unconditional`). -/
theorem reflectionR_dual_shift_unknown_constant_of_crossing_seed
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hγirr : Irrational (γ ^ 2)) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
    (hSeed : ∀ α ε α' : ℝ, α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
      ∃ Bε Bα : Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧
          IsReflectionData P γ α Bα Z ∧
          reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
            dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α') :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              ∃ cγ : ℂ, cγ ≠ 0 ∧
                cγ = (γ ^ 2 / 4) * (μ * Real.pi) * R γ ∧
                ∀ᶠ z in codiscrete ℂ,
                  R z = -cγ * R (z + 2 / γ) /
                    (lFun (-4 / γ ^ 2) * lFun (2 * z / γ) *
                      lFun (2 + 4 / γ ^ 2 - 2 * z / γ)) :=
  reflectionR_dual_shift_unknown_constant_of_crossing_firstShift P X M γ μ hγ hγ2 hγirr hμ hX hM
    hCross (fun η hη α₂ α₃ hα₂ hα₃ =>
      structureConstant_first_shift_strip_unconditional P X M γ μ η hγ hγ2 hμ hη hX hM α₂ α₃ hα₂ hα₃)
    hSeed

end DOZZ.Proofs
