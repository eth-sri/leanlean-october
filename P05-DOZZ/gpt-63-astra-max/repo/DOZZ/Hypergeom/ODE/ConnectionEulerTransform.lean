/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ClassificationCutCrossingBranch
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.RingTheory.Binomial

@[expose] public noncomputable section

namespace DOZZ.Proofs

open scoped Topology

/-! Holomorphic midpoint Cramer coefficients for the connection expansions. -/

/-- The Wronskian of the one-end local basis, evaluated at the common midpoint. -/
def connectionMidpointOneWronskian
    (H : ℂ → ℂ → ℂ → ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  gaussGMinus H p.1 p.2.1 p.2.2 (1 / 2 : ℂ) *
      deriv (gaussGPlus H p.1 p.2.1 p.2.2) (1 / 2 : ℂ) -
    deriv (gaussGMinus H p.1 p.2.1 p.2.2) (1 / 2 : ℂ) *
      gaussGPlus H p.1 p.2.1 p.2.2 (1 / 2 : ℂ)

private theorem connectionMidpointOneWronskian_differentiableAt
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ (connectionMidpointOneWronskian H) p := by
  have hGm := gaussGMinus_midpoint_differentiableAt_params hH hp
  have hGm' := gaussGMinus_midpoint_deriv_differentiableAt_params hH hp
  have hGp := gaussGPlus_midpoint_differentiableAt_params hH hp
  have hGp' := gaussGPlus_midpoint_deriv_differentiableAt_params hH hp
  unfold connectionMidpointOneWronskian
  fun_prop

private theorem connectionMidpointOneWronskian_ne_zero
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    connectionMidpointOneWronskian H p ≠ 0 := by
  have hmid : (1 / 2) ∈ gaussCutPlane := by norm_num [gaussCutPlane]
  have hw := gaussGPlus_wronskian_identity hH _ _ _ hp.2 _ hmid
  have hδ : p.2.2 - p.1 - p.2.1 ≠ 0 := by
    have := hp.2 0
    simpa using this
  have hformula : connectionMidpointOneWronskian H p =
      -(p.2.2 - p.1 - p.2.1) * (1 / 2) ^ (-p.2.2) *
        (1 / 2) ^ (p.2.2 - p.1 - p.2.1 - 1) := by
    have hw' := hw
    norm_num at hw'
    simpa [connectionMidpointOneWronskian] using hw'
  have hfactor := neg_ne_zero.mpr hδ
  have hpow₁ : (1 / 2 : ℂ) ^ (-p.2.2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hpow₂ : (1 / 2 : ℂ) ^ (p.2.2 - p.1 - p.2.1 - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  grind

/-- The first midpoint Cramer quotient for expanding `FMinus` in the one-end basis. -/
def connectionMinusFirstCramerCoefficient
    (H : ℂ → ℂ → ℂ → ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  (gaussFMinus H p.1 p.2.1 p.2.2 (1 / 2 : ℂ) *
      deriv (gaussGPlus H p.1 p.2.1 p.2.2) (1 / 2 : ℂ) -
    deriv (gaussFMinus H p.1 p.2.1 p.2.2) (1 / 2 : ℂ) *
      gaussGPlus H p.1 p.2.1 p.2.2 (1 / 2 : ℂ)) *
    (connectionMidpointOneWronskian H p)⁻¹

/-- The second midpoint Cramer quotient for expanding `FMinus` in the one-end basis. -/
def connectionMinusSecondCramerCoefficient
    (H : ℂ → ℂ → ℂ → ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  (gaussGMinus H p.1 p.2.1 p.2.2 (1 / 2 : ℂ) *
      deriv (gaussFMinus H p.1 p.2.1 p.2.2) (1 / 2 : ℂ) -
    deriv (gaussGMinus H p.1 p.2.1 p.2.2) (1 / 2 : ℂ) *
      gaussFMinus H p.1 p.2.1 p.2.2 (1 / 2 : ℂ)) *
    (connectionMidpointOneWronskian H p)⁻¹

/-- The first Cramer coefficient in the expansion of the zero-basis solution in the one-basis
varies holomorphically on the nonresonant connection domain. -/
theorem connectionMinusFirstCramerCoefficient_differentiableAt
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ (connectionMinusFirstCramerCoefficient H) p := by
  exact (((gaussFMinus_midpoint_differentiableAt_params hH hp).mul (gaussGPlus_midpoint_deriv_differentiableAt_params hH hp)).sub ((gaussFMinus_midpoint_deriv_differentiableAt_params hH hp).mul (gaussGPlus_midpoint_differentiableAt_params hH hp))).mul ((connectionMidpointOneWronskian_differentiableAt hH hp).inv (connectionMidpointOneWronskian_ne_zero hH hp))

/-- The second Cramer coefficient in the expansion of the zero-basis solution in the one-basis
varies holomorphically on the nonresonant connection domain. -/
theorem connectionMinusSecondCramerCoefficient_differentiableAt
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ (connectionMinusSecondCramerCoefficient H) p := by
  exact (((gaussGMinus_midpoint_differentiableAt_params hH hp).mul (gaussFMinus_midpoint_deriv_differentiableAt_params hH hp)).sub ((gaussGMinus_midpoint_deriv_differentiableAt_params hH hp).mul (gaussFMinus_midpoint_differentiableAt_params hH hp))).mul ((connectionMidpointOneWronskian_differentiableAt hH hp).inv (connectionMidpointOneWronskian_ne_zero hH hp))

/-- The first midpoint Cramer quotient for expanding `FPlus` in the one-end basis. -/
def connectionPlusFirstCramerCoefficient
    (H : ℂ → ℂ → ℂ → ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  (gaussFPlus H p.1 p.2.1 p.2.2 (1 / 2 : ℂ) *
      deriv (gaussGPlus H p.1 p.2.1 p.2.2) (1 / 2 : ℂ) -
    deriv (gaussFPlus H p.1 p.2.1 p.2.2) (1 / 2 : ℂ) *
      gaussGPlus H p.1 p.2.1 p.2.2 (1 / 2 : ℂ)) *
    (connectionMidpointOneWronskian H p)⁻¹

/-- The second midpoint Cramer quotient for expanding `FPlus` in the one-end basis. -/
def connectionPlusSecondCramerCoefficient
    (H : ℂ → ℂ → ℂ → ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  (gaussGMinus H p.1 p.2.1 p.2.2 (1 / 2 : ℂ) *
      deriv (gaussFPlus H p.1 p.2.1 p.2.2) (1 / 2 : ℂ) -
    deriv (gaussGMinus H p.1 p.2.1 p.2.2) (1 / 2 : ℂ) *
      gaussFPlus H p.1 p.2.1 p.2.2 (1 / 2 : ℂ)) *
    (connectionMidpointOneWronskian H p)⁻¹

/-- The first Cramer coefficient for expanding the second zero-basis function in the one-basis
varies holomorphically on the nonresonant connection domain. -/
theorem connectionPlusFirstCramerCoefficient_differentiableAt
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ (connectionPlusFirstCramerCoefficient H) p := by
  exact (((gaussFPlus_midpoint_differentiableAt_params hH hp).mul (gaussGPlus_midpoint_deriv_differentiableAt_params hH hp)).sub ((gaussFPlus_midpoint_deriv_differentiableAt_params hH hp).mul (gaussGPlus_midpoint_differentiableAt_params hH hp))).mul ((connectionMidpointOneWronskian_differentiableAt hH hp).inv
    (connectionMidpointOneWronskian_ne_zero hH hp))

/-- The second Cramer coefficient for expanding the second zero-basis function in the one-basis
varies holomorphically on the nonresonant connection domain. -/
theorem connectionPlusSecondCramerCoefficient_differentiableAt
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ (connectionPlusSecondCramerCoefficient H) p := by
  exact (((gaussGMinus_midpoint_differentiableAt_params hH hp).mul (gaussFPlus_midpoint_deriv_differentiableAt_params hH hp)).sub ((gaussGMinus_midpoint_deriv_differentiableAt_params hH hp).mul (gaussFPlus_midpoint_differentiableAt_params hH hp))).mul ((connectionMidpointOneWronskian_differentiableAt hH hp).inv
    (connectionMidpointOneWronskian_ne_zero hH hp))

/-- On the cut plane, the zero-basis solution has its midpoint Cramer expansion in the one-basis.
This separates the ODE spanning argument from the later Gamma evaluation of the coefficients. -/
theorem gaussFMinus_eq_connectionMidpointCramer
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    ∀ z ∈ gaussCutPlane,
      gaussFMinus H p.1 p.2.1 p.2.2 z =
        connectionMinusFirstCramerCoefficient H p * gaussGMinus H p.1 p.2.1 p.2.2 z +
          connectionMinusSecondCramerCoefficient H p * gaussGPlus H p.1 p.2.1 p.2.2 z := by
  have hZero := gauss_local_basis_zero hH p.1 p.2.1 _ hp.1
  have hOne := gauss_local_basis_one hH _ _ _ hp.2
  have hspan := hOne.2.2.2 (gaussFMinus H p.1 p.2.1 p.2.2) hZero.1
    (fun z hz => (hZero.2.2.1 z hz).1)
  obtain ⟨v, hv, hvuniq⟩ := hspan
  have hmid : (1 / 2) ∈ gaussCutPlane := by norm_num [gaussCutPlane]
  have hFmid := hv _ hmid
  have hsum := (((hOne.1 (1 / 2) hmid).differentiableAt
    (gaussCutPlane_isOpen.mem_nhds hmid)).hasDerivAt.const_mul v.1).add (((hOne.2.1 (1 / 2) hmid).differentiableAt
    (gaussCutPlane_isOpen.mem_nhds hmid)).hasDerivAt.const_mul v.2)
  have hFmid' : deriv (gaussFMinus H p.1 p.2.1 p.2.2) (1 / 2) =
      v.1 * deriv (gaussGMinus H p.1 p.2.1 p.2.2) (1 / 2) +
        v.2 * deriv (gaussGPlus H p.1 p.2.1 p.2.2) (1 / 2) := by
    have hEqOn : gaussCutPlane.EqOn (gaussFMinus H p.1 p.2.1 p.2.2)
        (fun z => v.1 * gaussGMinus H p.1 p.2.1 p.2.2 z +
          v.2 * gaussGPlus H p.1 p.2.1 p.2.2 z) := hv
    exact Eq.trans (hEqOn.deriv gaussCutPlane_isOpen hmid) hsum.deriv
  have hwne :=
    connectionMidpointOneWronskian_ne_zero hH hp
  have hW : connectionMidpointOneWronskian H p =
      gaussGMinus H p.1 p.2.1 p.2.2 (1 / 2) *
          deriv (gaussGPlus H p.1 p.2.1 p.2.2) (1 / 2) -
        deriv (gaussGMinus H p.1 p.2.1 p.2.2) (1 / 2) *
          gaussGPlus H p.1 p.2.1 p.2.2 (1 / 2) := rfl
  have hWne : gaussGMinus H p.1 p.2.1 p.2.2 (1 / 2) *
        deriv (gaussGPlus H p.1 p.2.1 p.2.2) (1 / 2) -
      deriv (gaussGMinus H p.1 p.2.1 p.2.2) (1 / 2) *
        gaussGPlus H p.1 p.2.1 p.2.2 (1 / 2) ≠ 0 := by
    exact hwne
  have hWneComm : gaussGMinus H p.1 p.2.1 p.2.2 (1 / 2) *
        deriv (gaussGPlus H p.1 p.2.1 p.2.2) (1 / 2) -
      gaussGPlus H p.1 p.2.1 p.2.2 (1 / 2) *
        deriv (gaussGMinus H p.1 p.2.1 p.2.2) (1 / 2) ≠ 0 := by
    convert hWne using 1; ring
  have hcoeff₁ : connectionMinusFirstCramerCoefficient H p = v.1 := by
    unfold connectionMinusFirstCramerCoefficient
    rw [hFmid, hFmid', hW]
    field_simp [hWneComm]
    ring_nf
  intro z hz
  rw [hcoeff₁]
  convert hv z hz using 1
  unfold connectionMinusSecondCramerCoefficient
  rw [hFmid, hFmid', hW]
  field_simp [hWneComm]
  ring_nf

/-- On the cut plane, the second zero-basis solution has its midpoint Cramer expansion in the
one-basis. Gamma evaluation of these parameter-dependent coefficients is a separate step. -/
theorem gaussFPlus_eq_connectionMidpointCramer
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    ∀ z ∈ gaussCutPlane,
      gaussFPlus H p.1 p.2.1 p.2.2 z =
        connectionPlusFirstCramerCoefficient H p * gaussGMinus H p.1 p.2.1 p.2.2 z +
          connectionPlusSecondCramerCoefficient H p * gaussGPlus H p.1 p.2.1 p.2.2 z := by
  have hZero := gauss_local_basis_zero hH p.1 p.2.1 _ hp.1
  have hOne := gauss_local_basis_one hH _ _ _ hp.2
  have hspan := hOne.2.2.2 (gaussFPlus H p.1 p.2.1 p.2.2) hZero.2.1
    (fun z hz => (hZero.2.2.1 z hz).2.1)
  obtain ⟨v, hv, hvuniq⟩ := hspan
  have hmid : (1 / 2) ∈ gaussCutPlane := by norm_num [gaussCutPlane]
  have hFmid := hv _ hmid
  have hsum := (((hOne.1 (1 / 2) hmid).differentiableAt
    (gaussCutPlane_isOpen.mem_nhds hmid)).hasDerivAt.const_mul v.1).add (((hOne.2.1 (1 / 2) hmid).differentiableAt
    (gaussCutPlane_isOpen.mem_nhds hmid)).hasDerivAt.const_mul v.2)
  have hFmid' : deriv (gaussFPlus H p.1 p.2.1 p.2.2) (1 / 2) =
      v.1 * deriv (gaussGMinus H p.1 p.2.1 p.2.2) (1 / 2) +
        v.2 * deriv (gaussGPlus H p.1 p.2.1 p.2.2) (1 / 2) := by
    have hEqOn : gaussCutPlane.EqOn (gaussFPlus H p.1 p.2.1 p.2.2)
        (fun z => v.1 * gaussGMinus H p.1 p.2.1 p.2.2 z +
          v.2 * gaussGPlus H p.1 p.2.1 p.2.2 z) := hv
    exact Eq.trans (hEqOn.deriv gaussCutPlane_isOpen hmid) hsum.deriv
  have hwne :=
    connectionMidpointOneWronskian_ne_zero hH hp
  have hW : connectionMidpointOneWronskian H p =
      gaussGMinus H p.1 p.2.1 p.2.2 (1 / 2) *
          deriv (gaussGPlus H p.1 p.2.1 p.2.2) (1 / 2) -
        deriv (gaussGMinus H p.1 p.2.1 p.2.2) (1 / 2) *
          gaussGPlus H p.1 p.2.1 p.2.2 (1 / 2) := rfl
  have hWne : gaussGMinus H p.1 p.2.1 p.2.2 (1 / 2) *
        deriv (gaussGPlus H p.1 p.2.1 p.2.2) (1 / 2) -
      deriv (gaussGMinus H p.1 p.2.1 p.2.2) (1 / 2) *
        gaussGPlus H p.1 p.2.1 p.2.2 (1 / 2) ≠ 0 := by
    exact hwne
  have hWneComm : gaussGMinus H p.1 p.2.1 p.2.2 (1 / 2) *
        deriv (gaussGPlus H p.1 p.2.1 p.2.2) (1 / 2) -
      gaussGPlus H p.1 p.2.1 p.2.2 (1 / 2) *
        deriv (gaussGMinus H p.1 p.2.1 p.2.2) (1 / 2) ≠ 0 := by
    convert hWne using 1; ring
  intro z hz
  rw [show connectionPlusFirstCramerCoefficient H p = v.1 by
    unfold connectionPlusFirstCramerCoefficient
    rw [hFmid, hFmid', hW]
    field_simp [hWneComm]
    ring_nf]
  convert hv z hz using 1
  unfold connectionPlusSecondCramerCoefficient
  rw [hFmid, hFmid', hW]
  field_simp [hWneComm]
  ring_nf

/-! Parameter regularity of the four Gamma coefficients in the connection formulas. -/

/-- The first Gamma coefficient in the zero-to-one connection formula. -/
def gaussConnectionMinusGammaCoefficient₁ (p : ℂ × ℂ × ℂ) : ℂ :=
  Complex.Gamma p.2.2 * Complex.Gamma (p.2.2 - p.1 - p.2.1) *
    (Complex.Gamma (p.2.2 - p.1))⁻¹ * (Complex.Gamma (p.2.2 - p.2.1))⁻¹

/-- The second Gamma coefficient in the zero-to-one connection formula. -/
def gaussConnectionMinusGammaCoefficient₂ (p : ℂ × ℂ × ℂ) : ℂ :=
  Complex.Gamma p.2.2 * Complex.Gamma (p.1 + p.2.1 - p.2.2) *
    (Complex.Gamma p.1)⁻¹ * (Complex.Gamma p.2.1)⁻¹

/-- The first Gamma coefficient in the powered zero-to-one connection formula. -/
def gaussConnectionPlusGammaCoefficient₁ (p : ℂ × ℂ × ℂ) : ℂ :=
  Complex.Gamma (2 - p.2.2) * Complex.Gamma (p.2.2 - p.1 - p.2.1) *
    (Complex.Gamma (1 - p.1))⁻¹ * (Complex.Gamma (1 - p.2.1))⁻¹

/-- The second Gamma coefficient in the powered zero-to-one connection formula. -/
def gaussConnectionPlusGammaCoefficient₂ (p : ℂ × ℂ × ℂ) : ℂ :=
  Complex.Gamma (2 - p.2.2) * Complex.Gamma (p.1 + p.2.1 - p.2.2) *
    (Complex.Gamma (p.1 - p.2.2 + 1))⁻¹ *
      (Complex.Gamma (p.2.1 - p.2.2 + 1))⁻¹

private theorem connection_c_polefree {p : ℂ × ℂ × ℂ}
    (hp : p ∈ gaussConnectionParameterDomain) :
    ∀ n : ℕ, p.2.2 ≠ -n := by
  intro n he
  exact hp.1 (-n) (by simpa using he)

private theorem connection_delta_polefree {p : ℂ × ℂ × ℂ}
    (hp : p ∈ gaussConnectionParameterDomain) :
    ∀ n : ℕ, p.2.2 - p.1 - p.2.1 ≠ -n := by
  intro n he
  exact hp.2 (-n) (by simpa using he)

private theorem connection_neg_delta_polefree {p : ℂ × ℂ × ℂ}
    (hp : p ∈ gaussConnectionParameterDomain) :
    ∀ n : ℕ, p.1 + p.2.1 - p.2.2 ≠ -n := by
  intro n he
  apply hp.2 n
  linear_combination (congrArg (fun z => -z) he)

private theorem connection_two_sub_c_polefree {p : ℂ × ℂ × ℂ}
    (hp : p ∈ gaussConnectionParameterDomain) :
    ∀ n : ℕ, 2 - p.2.2 ≠ -n := by
  intro n he
  apply hp.1 (n + 2)
  push_cast at he ⊢
  linear_combination -he

private theorem gamma_comp_differentiableAt
    {p : ℂ × ℂ × ℂ} (f : ℂ × ℂ × ℂ → ℂ)
    (hf : DifferentiableAt ℂ f p)
    (hfree : ∀ n : ℕ, f p ≠ -n) :
    DifferentiableAt ℂ (fun q => Complex.Gamma (f q)) p := by
  fun_prop

private theorem invGamma_comp_differentiableAt
    {p : ℂ × ℂ × ℂ} (f : ℂ × ℂ × ℂ → ℂ)
    (hf : DifferentiableAt ℂ f p) :
    DifferentiableAt ℂ (fun q => (Complex.Gamma (f q))⁻¹) p := by
  exact (Complex.differentiable_one_div_Gamma (f p)).comp p hf

/-- The first unpowered Gamma coefficient is differentiable throughout the connection domain. -/
theorem gaussConnectionMinusGammaCoefficient₁_differentiableAt
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ gaussConnectionMinusGammaCoefficient₁ p := by
  have hc : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.2) p := by fun_prop
  have hGammaDelta := gamma_comp_differentiableAt
    (fun q : ℂ × ℂ × ℂ => q.2.2 - q.1 - q.2.1) (by fun_prop) (connection_delta_polefree hp)
  have hRecipCB := invGamma_comp_differentiableAt
    (fun q : ℂ × ℂ × ℂ => q.2.2 - q.2.1) (by fun_prop)
  refine (((gamma_comp_differentiableAt _ hc
    (connection_c_polefree hp)).mul hGammaDelta).mul (invGamma_comp_differentiableAt
    _ ?_)).mul hRecipCB
  fun_prop

/-- The second unpowered Gamma coefficient is differentiable throughout the connection domain. -/
theorem gaussConnectionMinusGammaCoefficient₂_differentiableAt
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ gaussConnectionMinusGammaCoefficient₂ p := by
  have hc : DifferentiableAt ℂ (·.2.2) p := by fun_prop
  have ha : DifferentiableAt ℂ Prod.fst p := by fun_prop
  have hb : DifferentiableAt ℂ (·.2.1) p := by fun_prop
  refine (((gamma_comp_differentiableAt _ hc
    (connection_c_polefree hp)).mul (gamma_comp_differentiableAt
    _ ?_
    (connection_neg_delta_polefree hp))).mul (invGamma_comp_differentiableAt Prod.fst ha)).mul (invGamma_comp_differentiableAt _ hb)
  fun_prop

/-- The first powered Gamma coefficient is differentiable throughout the connection domain. -/
theorem gaussConnectionPlusGammaCoefficient₁_differentiableAt
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ gaussConnectionPlusGammaCoefficient₁ p := by
  have hC : DifferentiableAt ℂ (2 - ·.2.2) p := by fun_prop
  have hOneA : DifferentiableAt ℂ (1 - ·.1) p := by fun_prop
  have hOneB : DifferentiableAt ℂ (1 - ·.2.1) p := by fun_prop
  refine (((gamma_comp_differentiableAt _ hC
    (connection_two_sub_c_polefree hp)).mul (gamma_comp_differentiableAt
    _ ?_
    (connection_delta_polefree hp))).mul (invGamma_comp_differentiableAt _ hOneA)).mul (invGamma_comp_differentiableAt _ hOneB)
  fun_prop

/-- The second powered Gamma coefficient is differentiable throughout the connection domain. -/
theorem gaussConnectionPlusGammaCoefficient₂_differentiableAt
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ gaussConnectionPlusGammaCoefficient₂ p := by
  have hC : DifferentiableAt ℂ (2 - ·.2.2) p := by fun_prop
  have hAC : DifferentiableAt ℂ (fun q => q.1 - q.2.2 + 1) p := by fun_prop
  have hBC : DifferentiableAt ℂ (fun q => q.2.1 - q.2.2 + 1) p := by fun_prop
  refine (((gamma_comp_differentiableAt _ hC
    (connection_two_sub_c_polefree hp)).mul (gamma_comp_differentiableAt
    _ ?_
    (connection_neg_delta_polefree hp))).mul (invGamma_comp_differentiableAt
    _ hAC)).mul (invGamma_comp_differentiableAt
    _ hBC)
  fun_prop

end DOZZ.Proofs

section

/-! Coefficient identities for matching Euler's binomial expansion with the Gauss series. -/

namespace DOZZ.Proofs

open Set MeasureTheory

/-- Evaluating the rising factorial commutes with the real-to-complex cast. -/
theorem ofReal_ascPochhammer_eval (x : ℝ) (n : ℕ) :
    Complex.ofReal ((ascPochhammer ℝ n).eval x) =
      (ascPochhammer ℂ n).eval (x : ℂ) := by
  trans ((ascPochhammer ℝ n).map Complex.ofRealHom).eval x
  · symm
    exact Polynomial.eval_map_apply
      (f := Complex.ofRealHom) x
  simp

/-- Gamma's natural shift formula, stated over positive real arguments. -/
theorem realGamma_add_nat_div_Gamma_eq (x : ℝ) (n : ℕ) (hx : 0 < x) :
    Real.Gamma (x + n) / Real.Gamma x = (ascPochhammer ℝ n).eval x := by
  have h := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (x : ℂ) (by
    intro k hk
    have hxk : x = -(k : ℝ) := by exact_mod_cast hk
    linarith)
  rw [show x + n = ((x + n : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← ofReal_ascPochhammer_eval x n] at h
  apply Complex.ofReal_injective
  simpa using h

/-- Scaling the beta moment with its Euler normalization gives the ratio of rising factorials. -/
theorem realEulerBetaMoment_scaled (b c : ℝ) (n : ℕ)
    (hb : 0 < b) (hcb : 0 < c - b) :
    (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
        (∫ t : ℝ in Ioc 0 1,
          t ^ (b + n - 1) * (1 - t) ^ (c - b - 1)) =
      (ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval c := by
  have hc : 0 < c := by linarith
  have hbn : 0 < b + n := by positivity
  have hcn : 0 < c + n := by positivity
  have hbeta := realEulerBetaIntegral_eq_gamma_ratio _ _ hbn hcb
  have hshiftB := realGamma_add_nat_div_Gamma_eq b n hb
  have hshiftC := realGamma_add_nat_div_Gamma_eq c n hc
  have hΓb := Real.Gamma_pos_of_pos hb
  have hΓq := Real.Gamma_pos_of_pos hcb
  have hΓc := Real.Gamma_pos_of_pos hc
  have hΓbn := Real.Gamma_pos_of_pos hbn
  have hΓcn := Real.Gamma_pos_of_pos hcn
  have hPochC := hshiftC.symm ▸ div_pos hΓcn hΓc
  have hGammaC : Real.Gamma (c + n) =
      (ascPochhammer ℝ n).eval c * Real.Gamma c := by
    field_simp [hΓc.ne'] at hshiftC
    nlinarith
  grind

/-- A positive argument gives positive rising factorials. -/
theorem realAscPochhammer_eval_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [ascPochhammer_succ_eval]
      positivity

/-- The real form of Mathlib's ordinary Gauss-series coefficient. -/
def realOrdinaryHypergeometricCoefficient (a b c : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ)⁻¹) * (ascPochhammer ℝ n).eval a *
    (ascPochhammer ℝ n).eval b * ((ascPochhammer ℝ n).eval c)⁻¹

/-- The binomial coefficient in `(1-x)^{-a}` is the rising-Pochhammer coefficient. -/
theorem realBinomialCoefficient_eq_ascPochhammer (a : ℝ) (n : ℕ) :
    Ring.choose (a + n - 1) n =
      (ascPochhammer ℝ n).eval a / n.factorial := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  ring

/-- The real binomial terms after multiplication by the Euler beta weight. -/
def realGaussEulerBinomialTerm (a b c x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Ring.choose (a + n - 1) n * (x * t) ^ n *
    t ^ (b - 1) * (1 - t) ^ (c - b - 1)

/-- Each integrated binomial term equals the corresponding normalized ordinary Gauss-series term. -/
theorem realGaussEulerBinomialTerm_integral (a b c x : ℝ) (n : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hcb : 0 < c - b) (hx : 0 < x) :
    (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
        (∫ t : ℝ in Ioc 0 1, realGaussEulerBinomialTerm a b c x n t) =
      realOrdinaryHypergeometricCoefficient a b c n * x ^ n := by
  let s : Set ℝ := Ioc 0 1
  let w : ℝ → ℝ := fun t => t ^ (b + n - 1) * (1 - t) ^ (c - b - 1)
  let C : ℝ := Ring.choose (a + n - 1) n * x ^ n
  have hchoose : 0 < Ring.choose (a + n - 1) n := by
    rw [realBinomialCoefficient_eq_ascPochhammer]
    exact div_pos (realAscPochhammer_eval_pos ha n) (by positivity)
  have hweight : IntegrableOn w s := by
    simpa [w, s] using
      (realEulerBetaWeight_integrable _ _ (by positivity) hcb)
  have hpowEq :
      realGaussEulerBinomialTerm a b c x n =ᵐ[volume.restrict s]
        (C * w ·) := by
    filter_upwards [ae_restrict_mem (by simp [s]),
      ae_restrict_of_ae (volume.ae_ne 0)] with t ht ht0
    have htpos : 0 < t := ht.1
    have hpow : (x * t) ^ n = x ^ n * t ^ n := mul_pow x t n
    have hrpowNat : t ^ n = t ^ (n : ℝ) := (Real.rpow_natCast t n).symm
    dsimp [realGaussEulerBinomialTerm, C, w]
    conv_rhs => rhs; lhs; equals t ^ (b - 1) * t ^ (n : ℝ) =>
      symm
      rw [← Real.rpow_add htpos]
      congr 1
      ring
    rw [hpow, hrpowNat]
    ring
  have hterm_int : IntegrableOn
      (realGaussEulerBinomialTerm a b c x n) s := by
    have hC : IntegrableOn (C * w ·) s := hweight.const_mul C
    exact hC.congr_fun_ae hpowEq.symm
  have hscaled := realEulerBetaMoment_scaled b c n hb hcb
  have hPochC : (ascPochhammer ℝ n).eval c ≠ 0 :=
    (realAscPochhammer_eval_pos (by linarith) n).ne'
  conv_lhs => rhs; equals C * (∫ t : ℝ in s, w t) =>
    exact integral_congr_ae hpowEq ▸ integral_const_mul _ _
  dsimp [C]
  trans Ring.choose (a + n - 1) n * x ^ n *
    ((ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval c)
  · rw [← hscaled]
    ring
  simp [realBinomialCoefficient_eq_ascPochhammer, realOrdinaryHypergeometricCoefficient]
  ring

/-- Every real Euler binomial term is integrable against the beta density. -/
theorem realGaussEulerBinomialTerm_integrableOn (a b c x : ℝ) (n : ℕ)
    (hb : 0 < b) (hcb : 0 < c - b) :
    IntegrableOn (realGaussEulerBinomialTerm a b c x n) (Ioc 0 1) := by
  let s : Set ℝ := Ioc 0 1
  let w : ℝ → ℝ := fun t => t ^ (b + n - 1) * (1 - t) ^ (c - b - 1)
  let C : ℝ := Ring.choose (a + n - 1) n * x ^ n
  have hweight : IntegrableOn w s := by
    simpa [w, s] using
      (realEulerBetaWeight_integrable _ _ (by positivity) hcb)
  have hpowEq :
      realGaussEulerBinomialTerm a b c x n =ᵐ[volume.restrict s]
        (C * w ·) := by
    filter_upwards [ae_restrict_mem (by simp [s]),
      ae_restrict_of_ae (volume.ae_ne 0)] with t ht ht0
    have hrpowAdd : t ^ (b - 1) * t ^ (n : ℝ) = t ^ (b + n - 1) := by
      rw [← Real.rpow_add ht.1]
      congr 1
      ring
    simp only [realGaussEulerBinomialTerm, C, w, ← hrpowAdd, mul_pow,
      (Real.rpow_natCast t n).symm]
    ring
  have hCw : IntegrableOn (C * w ·) s := hweight.const_mul C
  exact hCw.congr_fun_ae hpowEq.symm

/-- Under positive parameters, each real Euler binomial term is nonnegative on the beta interval. -/
theorem realGaussEulerBinomialTerm_nonneg (a b c x : ℝ) (n : ℕ) (t : ℝ)
    (ha : 0 < a) (hx : 0 < x) (ht : t ∈ Ioc 0 1) :
    0 ≤ realGaussEulerBinomialTerm a b c x n t := by
  have hchoose : 0 ≤ Ring.choose (a + n - 1) n := by
    rw [realBinomialCoefficient_eq_ascPochhammer]
    exact le_of_lt (div_pos (realAscPochhammer_eval_pos ha n) (by positivity))
  have hxt : 0 ≤ x * t := mul_nonneg hx.le ht.1.le
  have htPow : 0 ≤ t ^ (b - 1) := Real.rpow_nonneg ht.1.le _
  have h1t := sub_nonneg.mpr ht.2
  dsimp [realGaussEulerBinomialTerm]
  positivity

/-- Pointwise, the real Euler kernel is the integral of the binomial expansion against its beta
weight. -/
theorem realGaussEulerBinomialTerm_hasSum (a b c x t : ℝ)
    (hx : 0 < x) (hx1 : x < 1) (ht : t ∈ Ioc 0 1) :
    HasSum (realGaussEulerBinomialTerm a b c x · t)
      (t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)) := by
  have ht1 := ht.2
  have hu1 : x * t < 1 := by nlinarith
  have huNorm : ‖x * t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.le ht.1.le)]
    exact hu1
  have huBall : (x * t) ∈ Metric.eball 0 1 := by
    have hnn : ‖(x * t)‖₊ < 1 := by exact_mod_cast huNorm
    simpa [Metric.mem_eball, edist_eq_enorm_sub, enorm_eq_nnnorm, dist_zero_right] using
      (ENNReal.coe_lt_coe.mpr hnn)
  have hbin' : HasSum
      (fun n : ℕ => Ring.choose (a + n - 1) n * (x * t) ^ n)
      (1 / (1 - x * t) ^ a) := by
    convert (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum huBall using 1
    · funext (n : ℕ)
      simp [smul_eq_mul]; ring
    · simp
  let W : ℝ := t ^ (b - 1) * (1 - t) ^ (c - b - 1)
  have hterms : HasSum (realGaussEulerBinomialTerm a b c x · t)
      (W * (1 / (1 - x * t) ^ a)) := by
    apply HasSum.congr_fun (hbin'.mul_left W)
    intro n
    dsimp [realGaussEulerBinomialTerm, W]
    ring
  have hbase : 0 ≤ 1 - x * t := by linarith
  convert hterms using 1
  symm
  simp only [W, Real.rpow_neg hbase a]
  ring

/-- Casting the real coefficient gives Mathlib's complex ordinary Gauss coefficient. -/
theorem ofReal_realOrdinaryHypergeometricCoefficient (a b c : ℝ) (n : ℕ) :
    realOrdinaryHypergeometricCoefficient a b c n =
      ordinaryHypergeometricCoefficient (a : ℂ) b c n := by
  simp only [realOrdinaryHypergeometricCoefficient, ordinaryHypergeometricCoefficient]
  push_cast
  rw [ofReal_ascPochhammer_eval, ofReal_ascPochhammer_eval,
    ofReal_ascPochhammer_eval c n]

/-- The real ordinary Gauss-series terms are summable on the positive part of the unit interval. -/
theorem realOrdinaryHypergeometricTerm_summable (a b c x : ℝ)
    (hc : 0 < c) (hx : 0 < x) (hx1 : x < 1) :
    Summable (fun n : ℕ => realOrdinaryHypergeometricCoefficient a b c n * x ^ n) := by
  let P : FormalMultilinearSeries ℂ ℂ ℂ :=
    ordinaryHypergeometricSeries ℂ (a : ℂ) (b : ℂ) (c : ℂ)
  have hrad := ordinaryHypergeometricSeries_one_le_radius (a : ℂ) (b : ℂ) (c : ℂ) (by
      intro n hn
      have hreal : c = -(n : ℝ) := by exact_mod_cast hn
      linarith)
  have hxball : (x : ℂ) ∈ Metric.eball 0 1 := by
    simpa [Metric.mem_eball, edist_eq_enorm_sub, enorm_eq_nnnorm, dist_zero_right] using
      (ENNReal.coe_lt_coe.mpr (by exact_mod_cast lt_of_eq_of_lt (abs_of_pos hx) hx1))
  exact Complex.summable_ofReal.mp (HasSum.summable (by
    apply HasSum.congr_fun (P.hasSum (Metric.eball_subset_eball hrad hxball))
    intro n
    trans realOrdinaryHypergeometricCoefficient a b c n * x ^ n
    · push_cast
      rfl
    rw [ofReal_realOrdinaryHypergeometricCoefficient]
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]))

/-- Euler's real integral on `(0,1)` equals the ordinary Gauss series for `0 < x < 1` and
positive real Euler parameters. -/
theorem realGaussEulerIntegral_eq_tsum (a b c x : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hcb : 0 < c - b)
    (hx : 0 < x) (hx1 : x < 1) :
    (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
        (∫ t : ℝ in Ioc 0 1,
          t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)) =
      ∑' n : ℕ, realOrdinaryHypergeometricCoefficient a b c n * x ^ n := by
  let N := Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))
  let F : ℕ → ℝ → ℝ := fun n t => N * realGaussEulerBinomialTerm a b c x n t
  have hc : 0 < c := by linarith
  have hFval (n : ℕ) :
      (∫ t : ℝ in Ioc 0 1, F n t) =
        realOrdinaryHypergeometricCoefficient a b c n * x ^ n := by
    simpa [F, N, MeasureTheory.integral_const_mul] using
      realGaussEulerBinomialTerm_integral a b c x n ha hb hcb hx
  have hFnorm (n : ℕ) :
      (∫ t : ℝ in Ioc 0 1, ‖F n t‖) =
        realOrdinaryHypergeometricCoefficient a b c n * x ^ n := by
    have hnonneg : ∀ᵐ t ∂volume.restrict (Ioc 0 1), 0 ≤ F n t := by
      filter_upwards [ae_restrict_mem (by simp)] with t ht
      exact mul_nonneg (div_pos (Real.Gamma_pos_of_pos hc)
        (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hcb))).le
        (realGaussEulerBinomialTerm_nonneg a b c x n t ha hx ht)
    rw [integral_congr_ae (by
      filter_upwards [hnonneg] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg ht])]
    exact hFval n
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (by
      intro n
      exact (realGaussEulerBinomialTerm_integrableOn a b c x n hb hcb).const_mul N) ((realOrdinaryHypergeometricTerm_summable a b c x hc hx hx1).congr fun n => (hFnorm n).symm)
  rw [integral_congr_ae (by
    filter_upwards [ae_restrict_mem (by simp)] with t ht
    simpa [F] using ((realGaussEulerBinomialTerm_hasSum a b c x t hx hx1 ht).mul_left N).tsum_eq), MeasureTheory.integral_const_mul] at hswap
  have hfinal : HasSum
      (fun n => realOrdinaryHypergeometricCoefficient a b c n * x ^ n)
      (N * ∫ t : ℝ in Ioc 0 1,
        t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)) := by
    apply HasSum.congr_fun hswap
    intro n
    exact (hFval n).symm
  exact hfinal.tsum_eq.symm

/-- For a characterized Gauss family, the normalized real Euler integral agrees with its value
on the open unit interval. -/
theorem realGaussEulerIntegral_eq_family
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c x : ℝ) (ha : 0 < a) (hb : 0 < b) (hcb : 0 < c - b)
    (hx : 0 < x) (hx1 : x < 1) :
    ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) : ℝ) : ℂ) *
        (∫ t : ℝ in Ioc 0 1,
          t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)) =
      H a b c x := by
  let N := Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))
  have hEuler := realGaussEulerIntegral_eq_tsum a b c x ha hb hcb hx hx1
  have hseriesValue := (hH a b c (by
    intro n hn
    have hreal : c = -n := by exact_mod_cast hn
    linarith)).2 x (by
    simpa using lt_of_eq_of_lt (abs_of_pos hx) hx1)
  refine Eq.trans ?_ hseriesValue.symm
  have h := congrArg (fun y : ℝ => (y : ℂ)) hEuler
  rw [Complex.ofReal_mul, Complex.ofReal_tsum] at h
  trans ∑' n : ℕ,
    (realOrdinaryHypergeometricCoefficient a b c n * x ^ n : ℝ)
  · assumption
  rw [ordinaryHypergeometric_eq_tsum]
  apply tsum_congr
  intro n
  simp only [Complex.ofReal_mul, Complex.ofReal_pow,
    ofReal_realOrdinaryHypergeometricCoefficient, smul_eq_mul]

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open MeasureTheory Set

/-! Real-variable substitution lemmas for Euler's hypergeometric integral. -/

/-- The real Euler integrand for parameters `(a,b,c)` at a real argument `x`. -/
def realGaussEulerKernel (a b c x t : ℝ) : ℝ :=
  t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)

/-- The integrand for the Euler-transformed parameters `(c-a,c-b,c)`. -/
def realGaussEulerTransformedKernel (a b c x u : ℝ) : ℝ :=
  u ^ (c - b - 1) * (1 - u) ^ (b - 1) * (1 - x * u) ^ (-(c - a))

/-- The decreasing Mobius map used to exchange the two beta endpoints. -/
def realGaussEulerMobius (x t : ℝ) : ℝ :=
  (1 - t) / (1 - x * t)

/-- The real Euler kernel is integrable on the closed beta interval whenever its two beta
parameters are positive and `x < 1`. -/
theorem realGaussEulerKernel_integrableOn_Icc (a b c x : ℝ)
    (hb : 0 < b) (hcb : 0 < c - b) (hx : x < 1) :
    IntegrableOn (realGaussEulerKernel a b c x) (Icc 0 1) :=
  by
  have hfactor : ContinuousOn (fun t => (1 - x * t) ^ (-a)) (Icc 0 1) := by
    apply ContinuousOn.rpow_const (by fun_prop)
    intro t ht
    left
    have ht0 := ht.1
    have ht1 := ht.2
    by_cases hx0 : 0 ≤ x
    · nlinarith
    · nlinarith
  have hprod := ((integrableOn_Icc_iff_integrableOn_Ioc).2 (realEulerBetaWeight_integrable b _ hb hcb)).mul_continuousOn hfactor isCompact_Icc
  assumption

/-- The Mobius substitution used in Euler's transformation, including its Jacobian identity on
the open interval. -/
theorem realGaussEulerMobius_kernel_identity (a b c x t : ℝ)
    (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) (ht1 : t < 1) :
    realGaussEulerTransformedKernel a b c x (realGaussEulerMobius x t) *
        (-(1 - x) / (1 - x * t) ^ 2) =
      -((1 - x) ^ (-(c - a - b))) * realGaussEulerKernel a b c x t := by
  let q := 1 - x * t
  let r := 1 - x
  have hq : 0 < q := by dsimp [q]; nlinarith
  have hr : 0 < r := by linarith
  have hphi : realGaussEulerMobius x t = (1 - t) / q := rfl
  have hqpow : q ^ (-(c - b - 1)) * q ^ (-(b - 1)) * q ^ (c - a) *
      q ^ (-(2 : ℝ)) = q ^ (-a) := by
    rw [← Real.rpow_add hq, ← Real.rpow_add hq, ← Real.rpow_add hq]
    ring
  have hrpow : r ^ (b - 1) * r ^ (-(c - a)) * r = r ^ (-(c - a - b)) := by
    calc
      r ^ (b - 1) * r ^ (-(c - a)) * r = r ^ (b - 1 - (c - a) + 1) := by
        trans r ^ (b - 1) * r ^ (-(c - a)) * r ^ (1 : ℝ)
        · simp
        refine Eq.trans ?_ (Real.rpow_add hr _ 1).symm
        rw [← Real.rpow_add hr]
        rfl
      _ = r ^ (-(c - a - b)) := by
        ring
  rw [realGaussEulerTransformedKernel, realGaussEulerKernel]
  conv_lhs => lhs; lhs; lhs; rw [hphi, Real.div_rpow (le_of_lt (by linarith)) (le_of_lt hq), div_eq_mul_inv,
    ← Real.rpow_neg hq.le (c - b - 1)]
  conv_lhs => lhs; lhs; rhs; equals t ^ (b - 1) * r ^ (b - 1) * q ^ (-(b - 1)) =>
    conv_lhs => arg 1; equals t * r / q =>
      rw [hphi]
      field_simp [ne_of_gt hq]
      ring
    rw [Real.div_rpow (le_of_lt (mul_pos ht hr)) (le_of_lt hq), Real.mul_rpow ht.le hr.le,
      div_eq_mul_inv, ← Real.rpow_neg hq.le (b - 1)]
  conv_lhs => lhs; rhs; equals r ^ (-(c - a)) * q ^ (c - a) =>
    conv_lhs => arg 1; equals r / q =>
      rw [hphi]
      field_simp [ne_of_gt hq]
      ring
    rw [Real.div_rpow hr.le hq.le, div_eq_mul_inv, Real.rpow_neg hr.le, Real.rpow_neg hq.le,
      inv_inv]
  conv_lhs => rhs; equals -r * q ^ (-(2 : ℝ)) =>
    conv_rhs => arg 2; equals (q ^ 2)⁻¹ => simp
    dsimp [r, q]
    field_simp
  grind

private theorem realGaussEulerMobius_mem_Icc (x t : ℝ)
    (hx : 0 < x) (hx1 : x < 1) (ht : t ∈ Icc 0 1) :
    realGaussEulerMobius x t ∈ Icc 0 1 := by
  rcases ht with ⟨ht0, ht1⟩
  have hden : 0 < 1 - x * t := by
    have hxt := mul_le_of_le_one_right hx.le ht1
    linarith
  have hxtt := mul_le_of_le_one_left ht0 hx1.le
  constructor
  · refine div_nonneg ?_ hden.le
    linarith
  · rw [realGaussEulerMobius, div_le_one hden]
    linarith

/-- Euler's real integral transformation. The beta normalization is unchanged because its two
parameters are exchanged; the kernel identity follows from the decreasing Mobius substitution. -/
theorem realGaussEulerIntegral_eulerTransform (a b c x : ℝ)
    (hb : 0 < b) (hcb : 0 < c - b)
    (hx : 0 < x) (hx1 : x < 1) :
    (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
        realGaussEulerKernelIntegral a b c x =
      (1 - x) ^ (c - a - b) *
        ((Real.Gamma c / (Real.Gamma (c - b) * Real.Gamma b)) *
          realGaussEulerKernelIntegral (c - a) (c - b) c x) := by
  let φ := realGaussEulerMobius x
  let g := realGaussEulerTransformedKernel a b c x
  let d : ℝ → ℝ := fun t => -(1 - x) / (1 - x * t) ^ 2
  have hden (t : ℝ) (ht : t ∈ Icc 0 1) : 1 - x * t ≠ 0 := by
    have hmem := realGaussEulerMobius_mem_Icc x t hx hx1 ht
    have hxt : x * t ≤ x := by
      rcases ht with ⟨ht0, ht1⟩
      exact mul_le_of_le_one_right hx.le ht1
    exact ne_of_gt (by linarith)
  have hφcont : ContinuousOn φ (Icc 0 1) := by
    refine (continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_
    intro t ht
    exact hden t ht
  have hφderiv (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivWithinAt φ (d t) (Ioi t) t := by
    have hdenpos : 0 < 1 - x * t := by
      have := realGaussEulerMobius_mem_Icc x t hx hx1 ⟨ht.1.le, ht.2.le⟩
      have hxt := mul_le_of_le_one_right hx.le ht.2.le
      nlinarith [hx1, hxt]
    have hnum : HasDerivAt (1 - ·) (-1) t := by
      exact (hasDerivAt_id t).const_sub 1
    have hxt : HasDerivAt (x * ·) x t := by
      simpa using (hasDerivAt_id t).const_mul x
    have hden' : HasDerivAt (1 - x * ·) (-x) t := by
      change HasDerivAt (_ - (x * ·)) _ t
      simpa only [zero_sub] using (hasDerivAt_const t 1).sub hxt
    have hquot := hnum.div hden' (ne_of_gt hdenpos)
    have hquot' : HasDerivAt (fun u => (1 - u) / (1 - x * u)) (d t) t := by
      convert hquot using 1
      dsimp [d]
      field_simp
      ring
    exact hquot'.hasDerivWithinAt
  have hgcont : ContinuousOn g (Ioo 0 1) := by
    have hpow1 : ContinuousOn (fun u : ℝ => u ^ (c - b - 1)) (Ioo 0 1) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro u hu
      exact Or.inl (ne_of_gt hu.1)
    exact (hpow1.mul (by
      apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      intro u hu
      exact Or.inl (ne_of_gt (sub_pos.mpr hu.2)))).mul (by
      apply ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      intro u hu
      have hxu : x * u ≤ x := mul_le_of_le_one_right hx.le hu.2.le
      have hpos : 0 < 1 - x * u := by linarith
      exact Or.inl (ne_of_gt hpos))
  have htransIcc : IntegrableOn g (Icc 0 1) := by
    have h := realGaussEulerKernel_integrableOn_Icc (c - a) _ c x hcb (by linarith) hx1
    change IntegrableOn (realGaussEulerTransformedKernel a b c x) _
    change IntegrableOn (realGaussEulerKernel _ _ c x) _ at h
    have hk : realGaussEulerKernel (c - a) (c - b) c x =
        realGaussEulerTransformedKernel a b c x := by
      funext u
      simp only [realGaussEulerKernel, realGaussEulerTransformedKernel]
      rw [show c - (c - b) - 1 = b - 1 by ring]
    exact hk ▸ h
  have htransImage : IntegrableOn g (φ '' Icc 0 1) :=
    htransIcc.mono_set (by
      rintro u ⟨t, ht, rfl⟩
      exact realGaussEulerMobius_mem_Icc x t hx hx1 ht)
  have hgcontImage : ContinuousOn g (φ '' Ioo 0 1) :=
    hgcont.mono (by
      rintro u ⟨t, ht, rfl⟩
      change realGaussEulerMobius x t ∈ _
      rcases ht with ⟨ht0, ht1⟩
      have hden : 0 < 1 - x * t := by
        have hxt := mul_le_of_le_one_right hx.le ht1.le
        linarith
      have hxtt : x * t < t := by
        nlinarith
      constructor
      · refine div_pos ?_ hden
        linarith
      · rw [realGaussEulerMobius, div_lt_one hden]
        linarith)
  have hkernelIcc := realGaussEulerKernel_integrableOn_Icc a b c x hb hcb hx1
  have hcompIoc : IntegrableOn (fun t => g (φ t) * d t) (Ioc 0 1) := by
    have hEq : (fun t => g (φ t) * d t) =ᵐ[volume.restrict (Ioc 0 1)]
        (-((1 - x) ^ (-(c - a - b))) * realGaussEulerKernel a b c x ·) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [volume.ae_ne 1] with t ht1 hmem
      exact realGaussEulerMobius_kernel_identity a b c x t hx hx1 hmem.1
        (lt_of_le_of_ne hmem.2 ht1)
    exact ((hkernelIcc.mono_set Ioc_subset_Icc_self).const_mul (-((1 - x) ^ (-(c - a - b))))) |>.congr hEq.symm
  have hcompIcc := (integrableOn_Icc_iff_integrableOn_Ioc).2 hcompIoc
  have hsub := intervalIntegral.integral_comp_mul_deriv'''
    (a := (0 : ℝ)) (b := 1) (by simpa using hφcont) (by simpa using hφderiv) (by simpa using hgcontImage) (by simpa using htransImage) (by simpa using hcompIcc)
  have hφ0 : φ 0 = 1 := by simp [φ, realGaussEulerMobius]
  have hφ1 : φ 1 = 0 := by simp [φ, realGaussEulerMobius]
  conv_lhs => lhs; equals Real.Gamma c / (Real.Gamma (c - b) * Real.Gamma b) => ring
  conv_rhs => rhs; rhs; equals (1 - x) ^ (-(c - a - b)) * realGaussEulerKernelIntegral a b c x =>
    trans (∫ u in 0..1, g u)
    · symm
      rw [intervalIntegral.integral_of_le (by norm_num)]
      simp [realGaussEulerKernelIntegral, g, realGaussEulerTransformedKernel]
    trans -(∫ t in 0..1, g (φ t) * d t)
    · conv_rhs => arg 1; equals -(∫ u in 0..1, g u) =>
        rw [hφ0, hφ1] at hsub
        exact hsub.trans (by rw [intervalIntegral.integral_symm])
      ring
    conv_lhs => arg 1; equals -((1 - x) ^ (-(c - a - b))) * realGaussEulerKernelIntegral a b c x =>
      rw [intervalIntegral.integral_of_le (by norm_num)]
      rw [integral_congr_ae (by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [volume.ae_ne 1] with t ht1 hmem
        exact realGaussEulerMobius_kernel_identity a b c x t hx hx1 hmem.1
          (lt_of_le_of_ne hmem.2 ht1))]
      rw [integral_const_mul]
      rfl
    ring
  trans ((1 - x) ^ (c - a - b) * (1 - x) ^ (-(c - a - b))) *
    (Real.Gamma c / (Real.Gamma (c - b) * Real.Gamma b) *
      realGaussEulerKernelIntegral a b c x)
  · rw [show (1 - x) ^ (c - a - b) * (1 - x) ^ (-(c - a - b)) = 1 by
      rw [← Real.rpow_add (by linarith : 0 < 1 - x)]
      simp]; simp
  ring

/-- Euler's transformation for the characterized Gauss family on the positive real interval. The
real Euler integral represents both parameter triples, and the Mobius integral identity connects
them. -/
theorem realGaussEulerTransform_family
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c x : ℝ) (ha : 0 < a) (hb : 0 < b) (hca : 0 < c - a)
    (hcb : 0 < c - b) (hx : 0 < x) (hx1 : x < 1) :
    H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      (1 - (x : ℂ)) ^ ((c : ℂ) - (a : ℂ) - (b : ℂ)) *
        H (c - a : ℝ) (c - b : ℝ) (c : ℝ) (x : ℝ) := by
  let N := Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))
  let N' := Real.Gamma c / (Real.Gamma (c - b) * Real.Gamma b)
  have hbc : 0 < c - (c - b) := by linarith
  have hOrig := realGaussEulerIntegral_eq_family hH a b c x ha hb hcb hx hx1
  have hTrans := realGaussEulerIntegral_eq_family hH _ _ c x
    hca hcb hbc hx hx1
  have hcb' : c - (c - b) = b := by ring
  have hOrig' : N * realGaussEulerKernelIntegral a b c x =
      H a b c (x : ℂ) := hOrig
  have hraw := realGaussEulerIntegral_eulerTransform a b c x hb hcb hx hx1
  have hrawC := congrArg (fun y : ℝ => (y : ℂ)) hraw
  rw [Complex.ofReal_mul, Complex.ofReal_mul] at hrawC
  have hpowCast : ((1 - x) ^ (c - a - b) : ℝ) =
      (1 - (x : ℂ)) ^ ((c : ℂ) - (a : ℂ) - (b : ℂ)) := by
    conv_rhs => arg 2; equals ((c - a - b : ℝ) : ℂ) =>
      symm
      push_cast
      ring
    rw [show 1 - x = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by linarith : 0 ≤ 1 - x)]
  trans ((1 - x) ^ (c - a - b) : ℝ) *
    (N' * realGaussEulerKernelIntegral (c - a) (c - b) c x)
  · refine Eq.trans hOrig'.symm ?_
    simpa [N, N', Complex.ofReal_mul, hpowCast] using hrawC
  rw [hpowCast]
  conv_lhs => arg 2; equals H (c - a : ℝ) (c - b : ℝ) c x =>
    simpa [N', realGaussEulerKernelIntegral, hcb'] using hTrans

end DOZZ.Proofs
