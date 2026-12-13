/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.PoleSubtracted.CutoffHolomorphic
import DOZZ.GMC.Annulus.BallCover

/-! # The martingale identity of the cutoff family -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem lintegral_ofReal_circleTilt (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (a : ℝ) (m : ℕ)
    {Φ : Measure ℂ → ℝ} (hΦ : Measurable Φ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2) * Φ (M ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Φ ((M ω).withDensity (circleTiltDensity γ a m))) ∂P := by
  simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact lintegral_circleTilt P X hX γ hγ hγ2 M hM Xc hXc a m _ (ENNReal.measurable_ofReal.comp hΦ)

private theorem integrable_circleTilt (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (a : ℝ) (m : ℕ)
    {Ψ : Measure ℂ → ℝ} (hΨ : Measurable Ψ)
    (hint : Integrable (fun ω => Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2) * Ψ (M ω)) P) :
    Integrable (fun ω => Ψ ((M ω).withDensity (circleTiltDensity γ a m))) P := by
  have hwd : Measurable fun μ : Measure ℂ => μ.withDensity (circleTiltDensity γ a m) :=
    Measure.measurable_of_measurable_coe _ fun s hs => by
      simp_rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      exact Measure.measurable_lintegral ((measurable_circleTiltDensity γ a m).indicator hs)
  refine ⟨(hΨ.comp_aemeasurable (hwd.comp_aemeasurable (gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, ← lintegral_ofReal_circleTilt P X hX γ hγ hγ2 M hM Xc hXc a m hΨ.norm]
  have h2 := hint.hasFiniteIntegral; rw [hasFiniteIntegral_iff_norm] at h2
  convert h2 using 2; funext ω; rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem cutoffIntegrand_ofReal_eq (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (γ η : ℝ)
    (m n : ℕ) (x : ℝ) (ω : Ω) :
    cutoffIntegrand Xc M γ η m n (x : ℂ) ω =
      ((Real.exp (x * Xc ω 0 m - m * x ^ 2 / 2) *
        ((cutoffTiltedMass γ η 0 n (M ω)).toReal ^ (1 - x / γ) -
          (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ (1 - x / γ)) : ℝ) : ℂ) := by
  have hw : (1 - (x : ℂ) / γ) = ((1 - x / γ : ℝ) : ℂ) := by push_cast; ring
  unfold cutoffIntegrand
  rw [hw, ← Complex.ofReal_cpow ENNReal.toReal_nonneg, ← Complex.ofReal_cpow ENNReal.toReal_nonneg, ← baseMassReal_eq]
  change Complex.exp _ * _ = _; push_cast; ring_nf

private theorem integrable_cutoffReal (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {m n : ℕ} (hnm : n ≤ m) {x : ℝ} (hx : -2 * η - δ < x) :
    Integrable (fun ω => Real.exp (x * Xc ω 0 m - m * x ^ 2 / 2) *
      ((cutoffTiltedMass γ η 0 n (M ω)).toReal ^ (1 - x / γ) -
        (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ (1 - x / γ))) P :=
  ((differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW hnm).2 (x : ℂ) hx).re.congr
    (Eventually.of_forall fun ω => by dsimp only; rw [cutoffIntegrand_ofReal_eq, Complex.ofReal_re])

/-- **Real values of the cutoff family**: for real `x > -2η - δ` and `n ≤ m`,
`G_{m,n}(x) = E[T_{x,n}^{1-x/γ} - R₁^{1-x/γ}]`. -/
theorem cutoffFamily_ofReal (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {m n : ℕ} (hnm : n ≤ m) {x : ℝ} (hx : -2 * η - δ < x) :
    cutoffFamily P Xc M γ η m n (x : ℂ) =
      ((∫ ω, ((cutoffTiltedMass γ η x n (M ω)).toReal ^ (1 - x / γ) -
        (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ (1 - x / γ)) ∂P : ℝ) : ℂ) := by
  let Ψ : Measure ℂ → ℝ := fun μ => (cutoffTiltedMass γ η 0 n μ).toReal ^ (1 - x / γ) -
    (poleLocalMass γ (2 / γ + η) (2 / γ - η) μ).toReal ^ (1 - x / γ)
  have hΨ : Measurable Ψ := ((measurable_cutoffTiltedMass γ η 0 n).ennreal_toReal.pow_const _).sub
    ((measurable_poleLocalMass γ η).ennreal_toReal.pow_const _)
  have hint := integrable_cutoffReal P X hX γ hγ hγ2 M hM Xc hXc hW hnm hx
  have hint' := integrable_circleTilt P X hX γ hγ hγ2 M hM Xc hXc x m hΨ hint
  have htilt : ∫ ω, Real.exp (x * Xc ω 0 m - m * x ^ 2 / 2) * Ψ (M ω) ∂P =
      ∫ ω, Ψ ((M ω).withDensity (circleTiltDensity γ x m)) ∂P := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint',
      lintegral_ofReal_circleTilt P X hX γ hγ hγ2 M hM Xc hXc x m hΨ]
    congr 2
    simpa only [mul_neg] using lintegral_ofReal_circleTilt P X hX γ hγ hγ2 M hM Xc hXc x m hΨ.neg
  unfold cutoffFamily
  simp_rw [cutoffIntegrand_ofReal_eq]
  rw [integral_complex_ofReal, htilt]
  congr 2; funext ω
  simp only [Ψ, cutoffTiltedMass_withDensity γ η x hnm, poleLocalMass_withDensity]

/-- The cutoff observable at charge `x` is integrable. -/
theorem integrable_tiltedCutoff (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) (n : ℕ) {x : ℝ} (hx : -2 * η - δ < x) :
    Integrable (fun ω => (cutoffTiltedMass γ η x n (M ω)).toReal ^ (1 - x / γ) -
      (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ (1 - x / γ)) P :=
  (integrable_circleTilt P X hX γ hγ hγ2 M hM Xc hXc x n
    (((measurable_cutoffTiltedMass γ η 0 n).ennreal_toReal.pow_const _).sub
      ((measurable_poleLocalMass γ η).ennreal_toReal.pow_const _))
    (integrable_cutoffReal P X hX γ hγ hγ2 M hM Xc hXc hW le_rfl hx)).congr
    (Eventually.of_forall fun ω => by rw [cutoffTiltedMass_withDensity γ η x le_rfl, poleLocalMass_withDensity])

/-- **The martingale identity**: `G_{n+1,n} = G_{n,n}` on the half-plane. -/
theorem cutoffFamily_succ_eqOn (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) (n : ℕ) :
    EqOn (cutoffFamily P Xc M γ η (n + 1) n) (cutoffFamily P Xc M γ η n n)
      (cutoffHalfPlane η δ) := by
  set x₀ : ℝ := -2 * η - δ + 1
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] x₀, cutoffFamily P Xc M γ η (n + 1) n (t : ℂ) = cutoffFamily P Xc M γ η n n (t : ℂ) :=
    eventually_nhdsWithin_of_eventually_nhds <| (lt_mem_nhds (by dsimp [x₀]; linarith)).mono fun t ht => by
      rw [cutoffFamily_ofReal P X hX γ hγ hγ2 M hM Xc hXc hW (Nat.le_succ n) ht,
        cutoffFamily_ofReal P X hX γ hγ hγ2 M hM Xc hXc hW le_rfl ht]
  have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x₀) (𝓝[≠] ((x₀ : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by simpa [Complex.ofReal_inj] using ht)
  exact ((differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW (Nat.le_succ n)).1.analyticOnNhd
      (isOpen_cutoffHalfPlane η δ)).eqOn_of_preconnected_of_frequently_eq
    ((differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW le_rfl).1.analyticOnNhd
      (isOpen_cutoffHalfPlane η δ))
    (isPreconnected_cutoffHalfPlane η δ) (show -2 * η - δ < ((x₀ : ℝ) : ℂ).re by rw [Complex.ofReal_re]; dsimp [x₀]; linarith)
    (htend.frequently hev.frequently)

end DOZZ.Proofs
