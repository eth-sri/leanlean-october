/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ConnectionFormulaFromBox
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Real endpoint limits identify the connection Cramer coefficients. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace DOZZ.Proofs

/-- Every characterized family member tends to its normalized value `1` at the regular origin. -/
theorem gaussFamily_tendsto_one_at_zero
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) :
    Tendsto (H a b c) (𝓝 0) (𝓝 1) := by
  have hchar := hH a b c hc
  have hopen : IsOpen gaussSlitPlane :=
    (isOpen_ne.preimage Complex.continuous_im).union (isOpen_Iio.preimage Complex.continuous_re)
  have hmem : (0 : ℂ) ∈ gaussSlitPlane := by simp [gaussSlitPlane]
  have hAt : DifferentiableAt ℂ (H a b c) 0 := (hchar.1 0 hmem).differentiableAt (hopen.mem_nhds hmem)
  simpa [show H a b c 0 = 1 by simpa using hchar.2 0 (by norm_num)] using hAt.continuousAt.tendsto

private lemma tendsto_one_sub_Iio_one :
    Tendsto (fun x : ℝ => 1 - x) (𝓝[Iio 1] 1) (𝓝 0) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[Iio 1] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid

private lemma tendsto_one_sub_ofReal_cpow_zero (δ : ℂ) (hδ : 0 < δ.re) :
    Tendsto (fun x : ℝ => (1 - (x : ℂ)) ^ δ) (𝓝[Iio 1] 1) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrpow : Tendsto (fun x : ℝ => (1 - x) ^ δ.re) (𝓝[Iio 1] 1) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hδ.ne'] using
      (Real.continuousAt_rpow (0, δ.re) (Or.inr hδ)).tendsto.comp
        (tendsto_one_sub_Iio_one.prodMk_nhds tendsto_const_nhds)
  refine hrpow.congr' <| eventually_mem_nhdsWithin.mono fun x hx => ?_
  dsimp only
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.2 hx)]

private lemma endpoint_basis_limits {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    Tendsto (fun x : ℝ => gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ)) (𝓝[Iio 1] 1) (𝓝 1) ∧
    Tendsto (fun x : ℝ => H (p.2.2 - p.2.1) (p.2.2 - p.1) (1 + p.2.2 - p.1 - p.2.1) (1 - (x : ℂ)))
      (𝓝[Iio 1] 1) (𝓝 1) ∧
    (∀ᶠ x : ℝ in 𝓝[Iio 1] 1, (x : ℂ) ∈ gaussCutPlane) ∧
    NeBot (𝓝[Iio (1 : ℝ)] 1) := by
  have harg : Tendsto (fun x : ℝ => (1 - (x : ℂ))) (𝓝[Iio 1] 1) (𝓝 0) := by
    simpa [Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_sub_Iio_one
  have hcMinus : ∀ n : ℕ, (1 + p.1 + p.2.1 - p.2.2) ≠ -(n : ℂ) := fun n hn =>
    hp.2 (n + 1) (by push_cast; linear_combination -hn)
  have hcPlus : ∀ n : ℕ, (1 + p.2.2 - p.1 - p.2.1) ≠ -(n : ℂ) := fun n hn =>
    hp.2 (-(n + 1 : ℤ)) (by push_cast; linear_combination hn)
  refine ⟨by simpa [gaussGMinus, Function.comp_def] using (gaussFamily_tendsto_one_at_zero hH _ _ _ hcMinus).comp harg,
    (gaussFamily_tendsto_one_at_zero hH _ _ _ hcPlus).comp harg, ?_,
    (isLUB_Iio : IsLUB (Iio (1 : ℝ)) 1).nhdsWithin_neBot ⟨0, by norm_num⟩⟩
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x hxlt hxpos
  exact Or.inr ⟨by simpa using hxpos, by simpa using hxlt⟩

private lemma firstCramer_eq_of_endpoint_expansion
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain)
    {L C₁ C₂ : ℂ} (hδ : 0 < (p.2.2 - p.1 - p.2.1).re) {f : ℂ → ℂ}
    (hF : Tendsto (fun x : ℝ => f (x : ℂ)) (𝓝[Iio 1] 1) (𝓝 L))
    (hExp : ∀ z ∈ gaussCutPlane,
      f z = C₁ * gaussGMinus H p.1 p.2.1 p.2.2 z + C₂ * gaussGPlus H p.1 p.2.1 p.2.2 z) :
    C₁ = L := by
  obtain ⟨hGm, hsh, hcut, hne⟩ := endpoint_basis_limits hH hp
  have hGp : Tendsto (fun x : ℝ => gaussGPlus H p.1 p.2.1 p.2.2 (x : ℂ)) (𝓝[Iio 1] 1) (𝓝 0) := by
    simpa [gaussGPlus] using (tendsto_one_sub_ofReal_cpow_zero _ hδ).mul hsh
  have hRHS : Tendsto (fun x : ℝ => C₁ * gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ) +
      C₂ * gaussGPlus H p.1 p.2.1 p.2.2 (x : ℂ)) (𝓝[Iio 1] 1) (𝓝 C₁) := by
    simpa using (tendsto_const_nhds.mul hGm).add (tendsto_const_nhds.mul hGp)
  exact tendsto_nhds_unique' hne hRHS (hF.congr' (hcut.mono fun x hx => hExp x hx))

private lemma secondCramer_eq_of_scaled_endpoint_expansion
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain)
    {L C₁ C₂ : ℂ} (hδ : 0 < (p.1 + p.2.1 - p.2.2).re) {f : ℂ → ℂ}
    (hF : Tendsto (fun x : ℝ => (1 - (x : ℂ)) ^ (-(p.2.2 - p.1 - p.2.1)) * f (x : ℂ))
      (𝓝[Iio 1] 1) (𝓝 L))
    (hExp : ∀ z ∈ gaussCutPlane,
      f z = C₁ * gaussGMinus H p.1 p.2.1 p.2.2 z + C₂ * gaussGPlus H p.1 p.2.1 p.2.2 z) :
    C₂ = L := by
  obtain ⟨hGm, hsh, hcut, hne⟩ := endpoint_basis_limits hH hp
  let δ : ℂ := p.2.2 - p.1 - p.2.1
  have hδ' : 0 < (-δ).re := by
    simp only [δ, Complex.neg_re, Complex.sub_re, Complex.add_re] at hδ ⊢; linarith
  have hsm : Tendsto (fun x : ℝ => (1 - (x : ℂ)) ^ (-δ) * gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ))
      (𝓝[Iio 1] 1) (𝓝 0) := by
    simpa using (tendsto_one_sub_ofReal_cpow_zero (-δ) hδ').mul hGm
  have hsp : Tendsto (fun x : ℝ => (1 - (x : ℂ)) ^ (-δ) * gaussGPlus H p.1 p.2.1 p.2.2 (x : ℂ))
      (𝓝[Iio 1] 1) (𝓝 1) := hsh.congr' <| eventually_mem_nhdsWithin.mono fun x hx => by
    have hne0 : (1 : ℂ) - (x : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (ne_of_lt hx).symm)
    simp only [gaussGPlus]
    rw [← mul_assoc, ← Complex.cpow_add _ _ hne0, neg_add_cancel, Complex.cpow_zero, one_mul]
  have hRHS : Tendsto (fun x : ℝ => C₁ * ((1 - (x : ℂ)) ^ (-δ) * gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ)) +
      C₂ * ((1 - (x : ℂ)) ^ (-δ) * gaussGPlus H p.1 p.2.1 p.2.2 (x : ℂ))) (𝓝[Iio 1] 1) (𝓝 C₂) := by
    simpa using (tendsto_const_nhds.mul hsm).add (tendsto_const_nhds.mul hsp)
  exact tendsto_nhds_unique' hne hRHS (hF.congr' (hcut.mono fun x hx => by rw [hExp x hx]; ring))

/-- If the zero-basis solution has a finite real-axis endpoint limit and `Re(c-a-b)>0`,
the first midpoint Cramer coefficient is exactly that limit. -/
theorem connectionMinusFirstCramer_eq_of_endpoint_limit
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain)
    {L : ℂ} (hδ : 0 < (p.2.2 - p.1 - p.2.1).re)
    (hF : Tendsto (fun x : ℝ => gaussFMinus H p.1 p.2.1 p.2.2 (x : ℂ))
      (𝓝[Iio 1] 1) (𝓝 L)) :
    connectionMinusFirstCramerCoefficient H p = L :=
  firstCramer_eq_of_endpoint_expansion hH hp hδ hF (gaussFMinus_eq_connectionMidpointCramer hH hp)

/-- If the singularly rescaled zero-basis solution has a finite real-axis endpoint limit and
`Re(c-a-b)<0`, the second midpoint Cramer coefficient is that limit. -/
theorem connectionMinusSecondCramer_eq_of_scaled_endpoint_limit
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain)
    {L : ℂ} (hδ : 0 < (p.1 + p.2.1 - p.2.2).re)
    (hF : Tendsto
      (fun x : ℝ => (1 - (x : ℂ)) ^ (-(p.2.2 - p.1 - p.2.1)) *
        gaussFMinus H p.1 p.2.1 p.2.2 (x : ℂ))
      (𝓝[Iio 1] 1) (𝓝 L)) :
    connectionMinusSecondCramerCoefficient H p = L :=
  secondCramer_eq_of_scaled_endpoint_expansion hH hp hδ hF (gaussFMinus_eq_connectionMidpointCramer hH hp)

/-- The same endpoint extraction applies to the second zero-basis solution `F₊`. -/
theorem connectionPlusFirstCramer_eq_of_endpoint_limit
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain)
    {L : ℂ} (hδ : 0 < (p.2.2 - p.1 - p.2.1).re)
    (hF : Tendsto (fun x : ℝ => gaussFPlus H p.1 p.2.1 p.2.2 (x : ℂ))
      (𝓝[Iio 1] 1) (𝓝 L)) :
    connectionPlusFirstCramerCoefficient H p = L :=
  firstCramer_eq_of_endpoint_expansion hH hp hδ hF (gaussFPlus_eq_connectionMidpointCramer hH hp)

/-- The rescaled endpoint extraction also identifies the second Cramer coefficient of `F₊`. -/
theorem connectionPlusSecondCramer_eq_of_scaled_endpoint_limit
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain)
    {L : ℂ} (hδ : 0 < (p.1 + p.2.1 - p.2.2).re)
    (hF : Tendsto
      (fun x : ℝ => (1 - (x : ℂ)) ^ (-(p.2.2 - p.1 - p.2.1)) *
        gaussFPlus H p.1 p.2.1 p.2.2 (x : ℂ))
      (𝓝[Iio 1] 1) (𝓝 L)) :
    connectionPlusSecondCramerCoefficient H p = L :=
  secondCramer_eq_of_scaled_endpoint_expansion hH hp hδ hF (gaussFPlus_eq_connectionMidpointCramer hH hp)

end DOZZ.Proofs
