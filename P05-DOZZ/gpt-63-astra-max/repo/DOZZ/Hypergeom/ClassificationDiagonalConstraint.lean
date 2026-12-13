/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.PathContinuation

public section

namespace DOZZ.Proofs

open scoped Topology

/-! Proof of `DOZZ.gauss_connection_plus`, the powered zero-basis Gauss connection formula. -/

/-- The powered Gauss connection formula follows from the real Euler coefficients by analytic continuation. -/
theorem gauss_connection_plus {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (a b c : ℂ)
    (hc : ∀ n : ℤ, c ≠ n) (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    ∀ z ∈ gaussCutPlane,
      gaussFPlus H a b c z =
        (Complex.Gamma (2 - c) * Complex.Gamma (c - a - b) *
          (Complex.Gamma (1 - a))⁻¹ * (Complex.Gamma (1 - b))⁻¹) *
            gaussGMinus H a b c z +
        (Complex.Gamma (2 - c) * Complex.Gamma (a + b - c) *
          (Complex.Gamma (a - c + 1))⁻¹ * (Complex.Gamma (b - c + 1))⁻¹) *
            gaussGPlus H a b c z := by
  have hp : (a, b, c) ∈ gaussConnectionParameterDomain := ⟨hc, hδ⟩
  have h₁ := gauss_connection_unique
    (hf := fun _ => connectionPlusFirstCramerCoefficient_differentiableAt hH)
    (hg := fun _ => gaussConnectionPlusGammaCoefficient₁_differentiableAt)
    (isOpen_Ioi (a := 0)) (1/4)
    (by norm_num) (by norm_num) (by norm_num) (fun a b c ha hb hac hbc hc =>
      connectionPlusFirstCramer_eq_gamma_of_real hH a b c (by linarith) (by linarith)) hp
  have h₂ := gauss_connection_unique
    (hf := fun _ => connectionPlusSecondCramerCoefficient_differentiableAt hH)
    (hg := fun _ => gaussConnectionPlusGammaCoefficient₂_differentiableAt)
    (isOpen_Iio (a := 0)) (-1/4)
    (by norm_num) (by norm_num) (by norm_num) (fun a b c ha hb hac hbc hc =>
      connectionPlusSecondCramer_eq_gamma_of_real hH a b c (by linarith) (by linarith) (by linarith) (by linarith)) hp
  intro z hz
  rw [gaussFPlus_eq_connectionMidpointCramer hH hp z hz, h₁, h₂]
  rfl

/-! Proof of `DOZZ.gauss_connection_minus`, the zero-basis Gauss connection formula. -/

/-- The zero-basis Gauss connection formula follows from the real Euler coefficients by analytic continuation. -/
theorem gauss_connection_minus {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (a b c : ℂ)
    (hc : ∀ n : ℤ, c ≠ n) (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    ∀ z ∈ gaussCutPlane,
      gaussFMinus H a b c z =
        (Complex.Gamma c * Complex.Gamma (c - a - b) *
          (Complex.Gamma (c - a))⁻¹ * (Complex.Gamma (c - b))⁻¹) *
            gaussGMinus H a b c z +
        (Complex.Gamma c * Complex.Gamma (a + b - c) *
          (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹) * gaussGPlus H a b c z := by
  have hp : (a, b, c) ∈ gaussConnectionParameterDomain := ⟨hc, hδ⟩
  have h₁ := gauss_connection_unique
    (hf := fun _ => connectionMinusFirstCramerCoefficient_differentiableAt hH)
    (hg := fun _ => gaussConnectionMinusGammaCoefficient₁_differentiableAt)
    (isOpen_Ioi (a := 0)) (1/4)
    (by norm_num) (by norm_num) (by norm_num) (fun a b c ha hb hac hbc hc =>
      connectionMinusFirstCramer_eq_gamma_of_real hH a b c ha hb) hp
  have h₂ := gauss_connection_unique
    (hf := fun _ => connectionMinusSecondCramerCoefficient_differentiableAt hH)
    (hg := fun _ => gaussConnectionMinusGammaCoefficient₂_differentiableAt)
    (isOpen_Iio (a := 0)) (-1/4)
    (by norm_num) (by norm_num) (by norm_num) (fun a b c ha hb hac hbc hc =>
      connectionMinusSecondCramer_eq_gamma_of_real hH a b c ha hb (by linarith) (by linarith)) hp
  intro z hz
  rw [gaussFMinus_eq_connectionMidpointCramer hH hp z hz, h₁, h₂]
  rfl

/-! Undivided coefficient transfer for the real Gauss connection matrix. -/

/-- The weighted connection cross coefficient vanishes directly from the undivided `K₁,K₂` relation.
This remains valid when either diagonal coefficient or `K₂` vanishes. -/
theorem gaussGammaConnection_weighted_cross_eq_zero_of_constraint
    (a b c α δ : ℝ) (hconstraint : gaussK₁ a b c * α + gaussK₂ a b c * δ = 0) :
    α * gaussConnectionMinusGammaCoefficient₁ (a, b, c) *
        gaussConnectionMinusGammaCoefficient₂ (a, b, c) +
      δ * gaussConnectionPlusGammaCoefficient₁ (a, b, c) *
        gaussConnectionPlusGammaCoefficient₂ (a, b, c) = 0 := by
  let u := Real.Gamma c * Real.Gamma (c - a - b) *
    (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
  let v := Real.Gamma c * Real.Gamma (a + b - c) *
    (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
  let w := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
    (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
  let x := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
  have hδcast : ((c - a - b : ℝ) : ℂ) = c - a - b := by
    push_cast
    ring
  have hnegδcast : ((a + b - c : ℝ) : ℂ) = a + b - c := by
    push_cast
    ring
  have hcbCast : ((c - b : ℝ) : ℂ) = c - b := by push_cast; ring
  have h2cCast : ((2 - c : ℝ) : ℂ) = 2 - c := by push_cast; ring
  have h1aCast : ((1 - a : ℝ) : ℂ) = 1 - a := by push_cast; ring
  have h1bCast : ((1 - b : ℝ) : ℂ) = 1 - b := by push_cast; ring
  have hac1Cast : ((a - c + 1 : ℝ) : ℂ) = a - c + 1 := by
    push_cast
    ring
  have hbc1Cast : ((b - c + 1 : ℝ) : ℂ) = b - c + 1 := by
    push_cast
    ring
  have hcross : α * u * v + δ * w * x = 0 := by
    trans Real.Gamma (c - a - b) * Real.Gamma (a + b - c) *
      (gaussK₁ a b c * α + gaussK₂ a b c * δ)
    · trans α * (u * v) + δ * (w * x)
      · ring
      rw [show u * v =
        Real.Gamma (c - a - b) * Real.Gamma (a + b - c) * gaussK₁ a b c by
        dsimp [u, v, gaussK₁]
        ring, show w * x =
          Real.Gamma (c - a - b) * Real.Gamma (a + b - c) * gaussK₂ a b c by
        dsimp [w, x, gaussK₂]
        ring]
      ring
    rw [hconstraint]; ring
  conv_lhs => lhs; lhs; rhs; equals u =>
    dsimp [gaussConnectionMinusGammaCoefficient₁, u]
    rw [← hδcast, ← show ((c - a : ℝ) : ℂ) = c - a by push_cast; ring, ← hcbCast]
    simp only [Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
  conv_lhs => lhs; rhs; equals v =>
    dsimp [gaussConnectionMinusGammaCoefficient₂, v]
    simp only [← hnegδcast, Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
  conv_lhs => rhs; lhs; rhs; equals w =>
    dsimp [gaussConnectionPlusGammaCoefficient₁, w]
    simp only [← h2cCast, ← hδcast, ← h1aCast, ← h1bCast, Complex.Gamma_ofReal,
      Complex.ofReal_inv, Complex.ofReal_mul]
  conv_lhs => rhs; rhs; equals x =>
    dsimp [gaussConnectionPlusGammaCoefficient₂, x]
    simp only [← h2cCast, ← hnegδcast, ← hac1Cast, ← hbc1Cast, Complex.Gamma_ofReal,
      Complex.ofReal_inv, Complex.ofReal_mul]
  exact_mod_cast hcross

/-- The diagonal norm-square connection identity uses only the undivided coefficient constraint, and
therefore also covers the `K₂ = 0` case. -/
theorem gauss_diagonal_one_basis_of_constraint
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (a b c α δ : ℝ)
    (hc : ∀ n : ℤ, c ≠ n)
    (hδint : ∀ n : ℤ, c - a - b ≠ (n : ℝ))
    (hconstraint : gaussK₁ a b c * α + gaussK₂ a b c * δ = 0) :
    ∀ z ∈ gaussCutPlane,
      α * ‖gaussFMinus H a b c z‖ ^ 2 + δ * ‖gaussFPlus H a b c z‖ ^ 2 =
        (α * (Real.Gamma c * Real.Gamma (c - a - b) *
            (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹) ^ 2 +
          δ * (Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
            (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹) ^ 2) *
            ‖gaussGMinus H a b c z‖ ^ 2 +
        (α * (Real.Gamma c * Real.Gamma (a + b - c) *
            (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹) ^ 2 +
          δ * (Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
            (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹) ^ 2) *
            ‖gaussGPlus H a b c z‖ ^ 2 := by
  let u := Real.Gamma c * Real.Gamma (c - a - b) *
    (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
  let v := Real.Gamma c * Real.Gamma (a + b - c) *
    (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
  let w := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
    (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
  let x := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
  have hδcast : ((c - a - b : ℝ) : ℂ) = c - a - b := by
    push_cast
    ring
  have hnegδcast : ((a + b - c : ℝ) : ℂ) = a + b - c := by
    push_cast
    ring
  have h2cCast : ((2 - c : ℝ) : ℂ) = 2 - c := by push_cast; ring
  have h1aCast : ((1 - a : ℝ) : ℂ) = 1 - a := by push_cast; ring
  have h1bCast : ((1 - b : ℝ) : ℂ) = 1 - b := by push_cast; ring
  have hac1Cast : ((a - c + 1 : ℝ) : ℂ) = a - c + 1 := by
    push_cast
    ring
  have hbc1Cast : ((b - c + 1 : ℝ) : ℂ) = b - c + 1 := by
    push_cast
    ring
  have hU : gaussConnectionMinusGammaCoefficient₁ (a, b, c) = u := by
    dsimp [gaussConnectionMinusGammaCoefficient₁, u]
    rw [← hδcast, ← show ((c - a : ℝ) : ℂ) = c - a by push_cast; ring,
      ← show ((c - b : ℝ) : ℂ) = c - b by push_cast; ring]
    simp only [Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
  have hV : gaussConnectionMinusGammaCoefficient₂ (a, b, c) = v := by
    dsimp [gaussConnectionMinusGammaCoefficient₂, v]
    simp only [← hnegδcast, Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
  have hW : gaussConnectionPlusGammaCoefficient₁ (a, b, c) = w := by
    dsimp [gaussConnectionPlusGammaCoefficient₁, w]
    simp only [← h2cCast, ← hδcast, ← h1aCast, ← h1bCast, Complex.Gamma_ofReal,
      Complex.ofReal_inv, Complex.ofReal_mul]
  have hX : gaussConnectionPlusGammaCoefficient₂ (a, b, c) = x := by
    dsimp [gaussConnectionPlusGammaCoefficient₂, x]
    simp only [← h2cCast, ← hnegδcast, ← hac1Cast, ← hbc1Cast, Complex.Gamma_ofReal,
      Complex.ofReal_inv, Complex.ofReal_mul]
  have hUGamma : Complex.Gamma c * Complex.Gamma (c - a - b) *
      (Complex.Gamma (c - a))⁻¹ *
        (Complex.Gamma (c - b))⁻¹ = u := by
    assumption
  have hVGamma : Complex.Gamma c * Complex.Gamma (a + b - c) *
      (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹ = v := by
    assumption
  have hWGamma : Complex.Gamma (2 - c) *
      Complex.Gamma (c - a - b) *
        (Complex.Gamma (1 - a))⁻¹ * (Complex.Gamma (1 - b))⁻¹ = w := by
    assumption
  have hXGamma : Complex.Gamma (2 - c) *
      Complex.Gamma (a + b - c) *
        (Complex.Gamma (a - c + 1))⁻¹ *
          (Complex.Gamma (b - c + 1))⁻¹ = x := by
    assumption
  have hcC : ∀ n : ℤ, (c : ℂ) ≠ n := by
    intro n hn
    apply hc n
    exact_mod_cast hn
  have hδC : ∀ n : ℤ, (c : ℂ) - a - b ≠ n := by
    intro n hn
    apply hδint n
    apply Complex.ofReal_injective
    exact hδcast.trans (hn.trans (by simp))
  have hminus := gauss_connection_minus hH _ _ _ hcC hδC
  have hplus := gauss_connection_plus hH _ _ _ hcC hδC
  have hcross := gaussGammaConnection_weighted_cross_eq_zero_of_constraint
    a b c α δ hconstraint
  rw [hU, hV, hW, hX] at hcross
  intro z hz
  have hnorm := real_diagonal_normSq_connection_change α δ u v w x
    (gaussGMinus H (a : ℂ) (b : ℂ) (c : ℂ) z)
    (gaussGPlus H (a : ℂ) (b : ℂ) (c : ℂ) z) (by
      apply Complex.ofReal_injective
      exact_mod_cast hcross)
  trans α * Complex.normSq (gaussFMinus H a b c z) +
    δ * Complex.normSq (gaussFPlus H a b c z)
  · simp [← Complex.normSq_eq_norm_sq]
  rw [show gaussFMinus H a b c z =
    u * gaussGMinus H a b c z +
      v * gaussGPlus H a b c z by
    rw [hUGamma, hVGamma] at hminus
    exact hminus z hz]
  conv_lhs => rhs; rhs; rhs; equals w * gaussGMinus H a b c z +
    x * gaussGPlus H a b (c : ℂ) z =>
    rw [hWGamma, hXGamma] at hplus
    exact hplus z hz
  refine Eq.trans hnorm ?_
  simp only [← Complex.normSq_eq_norm_sq]
  rfl

/-! The one-basis reflection and connection formulas force the diagonal coefficient relation. -/

/-- The product of a complex number and its conjugate is its complex norm square. -/
theorem complex_mul_star_eq_normSq (z : ℂ) :
    z * star z = Complex.normSq z := by
  rw [Complex.normSq_eq_norm_sq]
  simpa using Complex.mul_conj' z

/-- Reflection identifies the shifted zero basis with the one basis. -/
private theorem gaussFPlus_reflection_eq_gaussGPlus
    (H : ℂ → ℂ → ℂ → ℂ → ℂ) (a b c z : ℂ) :
    gaussFPlus H a b (1 + a + b - c) (1 - z) = gaussGPlus H a b c z := by
  have he : 1 - (1 + a + b - c) = c - a - b := by ring
  have hA : a - (1 + a + b - c) + 1 = c - b := by ring
  have hB : b - (1 + a + b - c) + 1 = c - a := by ring
  have hC : 2 - (1 + a + b - c) = 1 + c - a - b := by ring
  simp [gaussFPlus, gaussGPlus, he, hA, hB, hC]

/-- A reflected real solution has a diagonal Hermitian representation in the one basis, and
comparison with its zero-basis representation forces the undivided coefficient constraint. -/
theorem realGaussSolution_canonical_diagonal_constraint
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℝ) (hc : ∀ n : ℤ, c ≠ n)
    (hδ : ∀ n : ℤ, c - a - b ≠ n)
    (T : ℂ → ℝ) (hT : IsRealGaussSolution a b c T) :
    ∃ α δ : ℝ,
      (∀ z ∈ gaussCutPlane,
        T z = α * ‖gaussFMinus H a b c z‖ ^ 2 +
          δ * ‖gaussFPlus H a b c z‖ ^ 2) ∧
      gaussK₁ a b c * α + gaussK₂ a b c * δ = 0 := by
  obtain ⟨α, δ, β, hrep, hβ⟩ :=
    realGaussSolution_canonical_hermitian_offDiagonal_zero hH a b c hc T hT
  let c₁ : ℝ := 1 + a + b - c
  have hc₁ : ∀ n : ℤ, c₁ ≠ n := by
    intro n hn
    apply hδ (1 - n)
    dsimp [c₁] at hn
    push_cast at hn ⊢
    linarith
  let T₁ : ℂ → ℝ := fun z => T (1 - z)
  obtain ⟨α₁, δ₁, β₁, hrep₁, hβ₁⟩ :=
    realGaussSolution_canonical_hermitian_offDiagonal_zero hH a b c₁ hc₁ T₁ (realGaussSolution_reflection a b c T hT)
  let u := Real.Gamma c * Real.Gamma (c - a - b) *
    (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
  let v := Real.Gamma c * Real.Gamma (a + b - c) *
    (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
  let w := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
    (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
  let x := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
  let A := α * u ^ 2 + δ * w ^ 2
  let B := α * u * v + δ * w * x
  let D := α * v ^ 2 + δ * x ^ 2
  have hδcast : ((c - a - b : ℝ) : ℂ) = c - a - b := by
    push_cast
    ring
  have hnegδcast : ((a + b - c : ℝ) : ℂ) = a + b - c := by
    push_cast
    ring
  have hcbCast : ((c - b : ℝ) : ℂ) = c - b := by push_cast; ring
  have h2cCast : ((2 - c : ℝ) : ℂ) = 2 - c := by push_cast; ring
  have h1aCast : ((1 - a : ℝ) : ℂ) = 1 - a := by push_cast; ring
  have h1bCast : ((1 - b : ℝ) : ℂ) = 1 - b := by push_cast; ring
  have hac1Cast : ((a - c + 1 : ℝ) : ℂ) = a - c + 1 := by push_cast; ring
  have hbc1Cast : ((b - c + 1 : ℝ) : ℂ) = b - c + 1 := by push_cast; ring
  have hcC : ∀ n : ℤ, (c : ℂ) ≠ n := by
    intro n hn
    apply hc n
    exact_mod_cast hn
  have hδC : ∀ n : ℤ, (c : ℂ) - a - b ≠ n := by
    intro n hn
    apply hδ n
    exact_mod_cast Eq.trans hδcast hn
  have hlocal := gauss_local_basis_one hH _ _ _ hδC
  have hmid : (1 / 2) ∈ gaussCutPlane := by
    norm_num [gaussCutPlane]
  have hwr := (hlocal.2.2.1 (1 / 2) hmid).2.2
  have hδ0 : (c : ℂ) - a - b ≠ 0 := by
    intro hz
    apply hδ 0
    have hz' : ((c - a - b : ℝ) : ℂ) = 0 := by simpa using hz
    exact_mod_cast hz'
  have hmid0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hmid1 : 1 - (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hpow0 : (1 / 2 : ℂ) ^ (-(c : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hmid0)
  have hpow1 : (1 - (1 / 2 : ℂ)) ^
      ((c : ℂ) - a - b - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hmid1)
  have hEq : ∀ z ∈ gaussCutPlane,
      hermitianQuadraticTensor (gaussGMinus H a b c)
        (gaussGPlus H a b c) A B B D z =
      hermitianQuadraticTensor (gaussGMinus H a b c)
        (gaussGPlus H a b c) α₁ 0 0 δ₁ z := by
    intro z hz
    have hminus := gauss_connection_minus hH _ _ _ hcC hδC z hz
    have hplus := gauss_connection_plus hH _ _ _ hcC hδC z hz
    have hminus' : gaussFMinus H a b c z =
        u * gaussGMinus H a b c z +
          v * gaussGPlus H a b c z := by
      conv at hminus => rhs; lhs; lhs; equals u =>
        rw [← hδcast, ← show ((c - a : ℝ) : ℂ) = c - a by push_cast; ring, ← hcbCast]
        simp only [u, Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
      conv at hminus => rhs; rhs; lhs; equals v =>
        simp only [← hnegδcast, v, Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
      exact hminus
    have hplus' : gaussFPlus H a b c z =
        w * gaussGMinus H a b c z +
          x * gaussGPlus H a b c z := by
      conv at hplus => rhs; lhs; lhs; equals w =>
        simp only [← h2cCast, ← hδcast, ← h1aCast, ← h1bCast, w, Complex.Gamma_ofReal,
          Complex.ofReal_inv, Complex.ofReal_mul]
      conv at hplus => rhs; rhs; lhs; equals x =>
        simp only [← h2cCast, ← hnegδcast, ← hac1Cast, ← hbc1Cast, x, Complex.Gamma_ofReal,
          Complex.ofReal_inv, Complex.ofReal_mul]
      exact hplus
    have hOrig := hrep z hz
    rw [hβ] at hOrig
    have hOrigTensor : T z = hermitianQuadraticTensor
        (gaussFMinus H a b c)
        (gaussFPlus H a b c) α 0 0 δ z := by
      simpa [hermitianQuadraticTensor, star_mul, mul_comm, mul_left_comm, mul_assoc] using hOrig
    have hRef := hrep₁ _ (one_sub_gaussCutPlane_subset_gaussCutPlane hz)
    rw [hβ₁] at hRef
    have hRefTensor : T z = hermitianQuadraticTensor
        (gaussGMinus H a b c)
        (gaussGPlus H a b c) α₁ 0 0 δ₁ z := by
      calc
        (T z : ℂ) = T (1 - (1 - z)) := by ring
        _ = (T₁ (1 - z) : ℂ) := rfl
        _ = hermitianQuadraticTensor
            (gaussFMinus H a b c₁)
            (gaussFPlus H a b c₁)
            α₁ 0 0 δ₁ (1 - z) := by
          simpa [hermitianQuadraticTensor, star_mul, mul_comm, mul_left_comm, mul_assoc] using hRef
      have hc₁cast : (c₁ : ℂ) = 1 + a + b - c := by
        dsimp [c₁]
        push_cast
        ring
      have hfm : gaussFMinus H a b c₁ (1 - z) =
          gaussGMinus H a b c z := by
        rw [hc₁cast]
        rfl
      have hfp : gaussFPlus H a b c₁ (1 - z) =
          gaussGPlus H a b c z := by
        exact hc₁cast ▸ gaussFPlus_reflection_eq_gaussGPlus H a b c z
      simp [hermitianQuadraticTensor, hfm, hfp]
    have hchange : hermitianQuadraticTensor
        (gaussFMinus H a b c)
        (gaussFPlus H a b c) α 0 0 δ z =
      hermitianQuadraticTensor (gaussGMinus H a b c)
        (gaussGPlus H a b c) A B B D z := by
      simp only [hermitianQuadraticTensor, hminus', hplus']
      simp [A, B, D, star_add, star_mul, mul_add, add_mul]
      ring_nf
    refine Eq.trans hchange.symm ?_
    exact Eq.trans hOrigTensor.symm hRefTensor
  have hcoeff := hermitianTensor_coefficients_eq_of_eqOn gaussCutPlane_isOpen
    (hlocal.1.analyticOnNhd gaussCutPlane_isOpen) (hlocal.2.1.analyticOnNhd gaussCutPlane_isOpen) A B B D α₁ 0 0 δ₁ hmid (by
      exact hwr ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hδ0) hpow0) hpow1) hEq
  have hB := Complex.ofReal_injective hcoeff.2.1
  have hGammaDelta : Real.Gamma (c - a - b) ≠ 0 := by
    apply Real.Gamma_ne_zero
    intro n hn
    apply hδ (-n)
    push_cast at hn ⊢
    linarith
  have hGammaNegDelta : Real.Gamma (a + b - c) ≠ 0 := by
    apply Real.Gamma_ne_zero
    intro n hn
    apply hδ n
    push_cast at hn ⊢
    linarith
  have hconstraint : gaussK₁ a b c * α + gaussK₂ a b c * δ = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hGammaDelta hGammaNegDelta)
    conv_lhs => equals B =>
      symm
      dsimp [B, u, v, w, x, gaussK₁, gaussK₂]
      ring
    rw [hB]
  refine ⟨α, δ, ?_, hconstraint⟩
  intro z hz
  apply Complex.ofReal_injective
  calc
    (T z : ℂ) = gaussFMinus H a b c z *
        star (α * gaussFMinus H a b c z) +
      gaussFPlus H a b c z *
        star (δ * gaussFPlus H a b c z) := by
      simpa [hβ] using hrep z hz
    _ = α * (gaussFMinus H a b c z *
          star (gaussFMinus H a b c z)) +
        δ * (gaussFPlus H a b c z *
          star (gaussFPlus H a b c z)) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    _ = (α : ℂ) * Complex.normSq (gaussFMinus H a b c z) +
        δ * Complex.normSq (gaussFPlus H a b c z) := by
      rw [complex_mul_star_eq_normSq, complex_mul_star_eq_normSq]
    _ = (α : ℂ) * (‖gaussFMinus H a b c z‖ ^ 2 : ℝ) +
        δ * (‖gaussFPlus H a b c z‖ ^ 2 : ℝ) := by
      simp [Complex.normSq_eq_norm_sq]
  push_cast; ring

/-! Classification of the real single-valued C² solutions of the Gauss PDE, including coefficient
uniqueness. -/

private theorem hermitianQuadraticTensor_realDiagonal_eq
    {f g : ℂ → ℂ} (α δ : ℝ) (z : ℂ) :
    hermitianQuadraticTensor f g α 0 0 δ z =
      (α * Complex.normSq (f z) + δ * Complex.normSq (g z) : ℝ) := by
  simp only [hermitianQuadraticTensor, zero_mul, add_zero]
  trans α * (f z * star (f z)) +
    δ * (g z * star (g z))
  · ring
  rw [complex_mul_star_eq_normSq, complex_mul_star_eq_normSq]
  push_cast
  ring

/-! The nondegenerate scalar normalization of the real Gauss classification. -/

/-- On the nonzero `K₂` locus, the unique diagonal classification normalizes to the coefficient
ratio `gaussCoefficientRatio` of [KRV, (Fundrelation)]. -/
theorem real_gauss_solution_coefficient_ratio
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℝ) (hc : ∀ n : ℤ, c ≠ n)
    (hδ : ∀ n : ℤ, c - a - b ≠ n)
    (hK₂ : gaussK₂ a b c ≠ 0) (T : ℂ → ℝ)
    (hT : IsRealGaussSolution a b c T) :
    ∃! coeff : ℝ, ∀ z ∈ gaussCutPlane,
      T z = coeff * (‖gaussFMinus H a b c z‖ ^ 2 +
        gaussCoefficientRatio a b c * ‖gaussFPlus H a b c z‖ ^ 2) := by
  /- Every real C² solution of the Gauss PDE has the unique diagonal norm-square representation, with
its two coefficients on the undivided `K₁,K₂` line. -/
  have real_gauss_solution_classification :
      ∃! v : ℝ × ℝ,
        gaussK₁ a b c * v.1 + gaussK₂ a b c * v.2 = 0 ∧
        ∀ z ∈ gaussCutPlane,
          T z = v.1 * ‖gaussFMinus H a b c z‖ ^ 2 +
            v.2 * ‖gaussFPlus H a b c z‖ ^ 2 := by
    obtain ⟨α, δ, hrep, hconstraint⟩ :=
      realGaussSolution_canonical_diagonal_constraint hH a b c hc hδ T hT
    refine ⟨(α, δ), ⟨hconstraint, hrep⟩, ?_⟩
    intro v hv
    have hcC : ∀ n : ℤ, (c : ℂ) ≠ n := by
      intro n hn
      apply hc n
      exact_mod_cast hn
    have hzero := gauss_local_basis_zero hH a b _ hcC
    have hmid : (1 / 2) ∈ gaussCutPlane := by norm_num [gaussCutPlane]
    have h1c : (1 : ℂ) - c ≠ 0 := by
      intro he
      apply hc 1
      have hreal : c = 1 := by exact_mod_cast (sub_eq_zero.mp he).symm
      simpa using hreal
    have hmid0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
    have hmid1 : 1 - (1 / 2 : ℂ) ≠ 0 := by norm_num
    have hEq : ∀ z ∈ gaussCutPlane,
        hermitianQuadraticTensor (gaussFMinus H a b c)
          (gaussFPlus H a b c) α 0 0 δ z =
        hermitianQuadraticTensor (gaussFMinus H a b c)
          (gaussFPlus H a b c) v.1 0 0 v.2 z := by
      intro z hz
      rw [hermitianQuadraticTensor_realDiagonal_eq _ _ _, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      refine Eq.trans ?_ (hermitianQuadraticTensor_realDiagonal_eq _ _ z).symm
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      exact congrArg Complex.ofReal (by
        calc
          _ = T z := (hrep z hz).symm
          _ = _ := hv.2 z hz)
    have hcoeff := hermitianTensor_coefficients_eq_of_eqOn gaussCutPlane_isOpen
      (hzero.1.analyticOnNhd gaussCutPlane_isOpen) (hzero.2.1.analyticOnNhd gaussCutPlane_isOpen) α 0 0 δ _ 0 0 _ hmid ((hzero.2.2.1 (1 / 2) hmid).2.2 ▸ mul_ne_zero (mul_ne_zero h1c (Complex.cpow_ne_zero_iff.mpr (Or.inl hmid0))) (Complex.cpow_ne_zero_iff.mpr (Or.inl hmid1))) hEq
    apply Prod.ext
    · exact Complex.ofReal_injective hcoeff.1.symm
    · exact Complex.ofReal_injective hcoeff.2.2.2.symm
  obtain ⟨v, hv, hv_unique⟩ :=
    real_gauss_solution_classification
  have hratio' := gaussCoefficientRatio_mul_K₂_add_K₁_eq_zero a b c hK₂
  simp [add_comm] at hratio'
  refine ⟨v.1, ?_, ?_⟩
  · intro z hz
    grind
  · intro coeff hcoeff
    have hrepresentation : ∀ z ∈ gaussCutPlane,
        T z = coeff * ‖gaussFMinus H a b c z‖ ^ 2 +
          (gaussCoefficientRatio a b c * coeff) *
            ‖gaussFPlus H a b c z‖ ^ 2 := by
      intro z hz
      rw [hcoeff z hz]
      ring
    exact congrArg Prod.fst (hv_unique (coeff, gaussCoefficientRatio a b c * coeff)
      ⟨(by grind), hrepresentation⟩)

end DOZZ.Proofs

section

/-! The physical normalization from continuity at the regular puncture. -/

namespace DOZZ.Proofs

open Filter Set
open scoped Topology

private theorem real_open_unit_not_int {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∀ n : ℤ, x ≠ n := by
  intro n hn
  have hn0 : 0 ≤ n := by exact_mod_cast hn.symm ▸ hx0.le
  have hn1 : n < 1 := by exact_mod_cast hn.symm ▸ hx1
  have hnzero : n = 0 := by omega
  subst n
  grind

private theorem tendsto_real_positive_cpow_zero (c : ℝ) (hc : c < 1) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ (1 - (c : ℂ)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let F : Filter ℝ := nhdsWithin 0 (Ioi 0)
  let e : ℝ := 1 - c
  have he : 0 < e := by linarith
  have hnorm : (fun x : ℝ => ‖(x : ℂ) ^ (1 - (c : ℂ))‖) =ᶠ[F]
      (· ^ e) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hbase : (x : ℂ) = x := rfl
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp [e, Complex.sub_re]
  rw [tendsto_congr' hnorm]
  have hid : Tendsto id F (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun _ => e) F (nhds e) := tendsto_const_nhds
  have h := (Real.continuousAt_rpow _ (Or.inr he)).tendsto.comp
    (hid.prodMk_nhds hconst)
  simpa [Function.comp_def, Real.zero_rpow he.ne'] using h

/-- In the strict physical range, continuity at zero fixes the coefficient in
[KRV, (Fundrelation1)] to `T 0`. -/
theorem real_gauss_solution_physical_normalization
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (γ χ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (hχ : χ = γ / 2 ∨ χ = 2 / γ)
    (hsum : 2 * Q γ + χ < α₁ + α₂ + α₃)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (T : ℂ → ℝ)
    (hT : IsRealGaussSolution (gaussParameterA γ χ α₁ α₂ α₃)
      (gaussParameterB γ χ α₁ α₂ α₃) (gaussParameterC γ χ α₁) T)
    (hcont : ContinuousAt T 0) :
    ∀ z ∈ gaussCutPlane,
      T z = T 0 *
        (‖gaussFMinus H (gaussParameterA γ χ α₁ α₂ α₃)
          (gaussParameterB γ χ α₁ α₂ α₃) (gaussParameterC γ χ α₁) z‖ ^ 2 +
        gaussCoefficientRatio (gaussParameterA γ χ α₁ α₂ α₃)
          (gaussParameterB γ χ α₁ α₂ α₃) (gaussParameterC γ χ α₁) *
          ‖gaussFPlus H (gaussParameterA γ χ α₁ α₂ α₃)
            (gaussParameterB γ χ α₁ α₂ α₃) (gaussParameterC γ χ α₁) z‖ ^ 2) := by
  let a := gaussParameterA γ χ α₁ α₂ α₃
  let b := gaussParameterB γ χ α₁ α₂ α₃
  let c := gaussParameterC γ χ α₁
  obtain ⟨ha, hab, hbc, hc1, hδ, hδ1, _, hK₂⟩ :=
    gauss_physical_parameter_range γ χ α₁ α₂ α₃ hγ hγ₂ hχ hsum hα₁ hα₂ hα₃
  have hCpos : 0 < c := by linarith [ha, hab, hbc]
  have hcn :=
    real_open_unit_not_int hCpos hc1
  obtain ⟨coeff, hcoeff, _⟩ :=
    real_gauss_solution_coefficient_ratio hH a b c hcn (real_open_unit_not_int hδ hδ1) hK₂.ne' T hT
  let F : Filter ℝ := nhdsWithin 0 (Ioi 0)
  have hrealCast : Tendsto (fun x : ℝ => (x : ℂ)) F (nhds 0) := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hminus : Tendsto
      (fun x : ℝ => gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)) F (nhds 1) := by
    simpa [Function.comp_def, gaussFMinus] using (gaussFamily_tendsto_one_at_zero hH (a : ℂ) (b : ℂ) (c : ℂ) (by
      intro n hn
      have hreal : c = -(n : ℝ) := by exact_mod_cast hn
      have hnle : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
      linarith [hCpos, hreal, hnle])).comp hrealCast
  have hplus : Tendsto
      (fun x : ℝ => gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)) F (nhds 0) := by
    simpa [Function.comp_def, gaussFPlus] using (tendsto_real_positive_cpow_zero c hc1).mul ((gaussFamily_tendsto_one_at_zero hH _ _ _ (by
      intro n hn
      have hnRe : 2 - c = -n := by
        simpa using congrArg Complex.re hn
      have hEqR : c = 2 + n := by linarith
      linarith [hc1, hEqR])).comp hrealCast)
  have hminusNorm := continuous_norm.continuousAt.tendsto.comp hminus
  simp [Function.comp_def] at hminusNorm
  have hplusNorm := continuous_norm.continuousAt.tendsto.comp hplus
  simp [Function.comp_def] at hplusNorm
  have hplusSq := hplusNorm.pow 2
  have hbracket : Tendsto
      (fun x : ℝ => ‖gaussFMinus H a (b : ℂ) (c : ℂ) (x : ℂ)‖ ^ 2 +
        gaussCoefficientRatio a b c *
          ‖gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)‖ ^ 2) F (nhds 1) := by
    simpa using Tendsto.add (by simpa using hminusNorm.pow 2) (tendsto_const_nhds.mul hplusSq)
  have hcut : ∀ᶠ x : ℝ in F, (x : ℂ) ∈ gaussCutPlane := by
    filter_upwards [self_mem_nhdsWithin, (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_lt_nhds (show 0 < 1 by norm_num)))] with x hx hxlt
    right
    exact ⟨hx, hxlt⟩
  have hRHS' :=
    (hcont.tendsto.comp hrealCast).congr' (by
      filter_upwards [hcut] with x hx
      exact hcoeff _ hx)
  have hcoeff0 := tendsto_nhds_unique' (by
    exact isGLB_Ioi.nhdsWithin_neBot ⟨1, by norm_num⟩) (by simpa using tendsto_const_nhds.mul hbracket) hRHS'
  grind

end DOZZ.Proofs

end
