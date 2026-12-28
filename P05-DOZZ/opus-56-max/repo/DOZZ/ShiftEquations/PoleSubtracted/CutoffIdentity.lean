module

public import DOZZ.ShiftEquations.PoleSubtracted.CutoffHolomorphic
import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.ShiftEquations.PoleSubtracted.CutoffGood
public import DOZZ.ShiftEquations.Strip.CoulombBounds
public import DOZZ.ShiftEquations.PoleSubtracted.Masses
public import DOZZ.ShiftEquations.PoleSubtracted.Tilt
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow

@[expose] public noncomputable section

section

open MeasureTheory Filter Topology Set Metric

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The tilt identity for the `ofReal` of a real functional. -/
theorem lintegral_ofReal_circleTilt (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (a : ℝ) (m : ℕ)
    {Φ : Measure ℂ → ℝ} (hΦ : Measurable Φ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2) * Φ (M ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Φ ((M ω).withDensity (circleTiltDensity γ a m))) ∂P := by
  simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact lintegral_circleTilt m hX hγ hγ2 hM hXc a (ENNReal.measurable_ofReal.comp hΦ)

/-- The tilt preserves integrability. -/
theorem integrable_circleTilt (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (a : ℝ) (m : ℕ)
    {Ψ : Measure ℂ → ℝ} (hΨ : Measurable Ψ)
    (hint : Integrable (fun ω => Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2) * Ψ (M ω)) P) :
    Integrable (fun ω => Ψ ((M ω).withDensity (circleTiltDensity γ a m))) P := by
  refine ⟨(hΨ.comp_aemeasurable ((show Measurable fun μ : Measure ℂ => μ.withDensity (circleTiltDensity γ a m) by
      have hρ :=  measurable_circleTiltDensity (m := m) γ a 
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      simp_rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      fun_prop).comp_aemeasurable
                                   (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, ← lintegral_ofReal_circleTilt P X hX γ hγ hγ2 M hM Xc hXc a m hΨ.norm]
  have h2 := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at h2
  simp_all

/-- The cutoff integrand at a real point is real. -/
theorem cutoffIntegrand_ofReal (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (γ η : ℝ) (m n : ℕ)
    (x : ℝ) (ω : Ω) :
    cutoffIntegrand Xc M γ η m n x ω =
      (Real.exp (x * Xc ω 0 m - m * x ^ 2 / 2) *
        (baseMassReal M γ η n ω ^ (1 - x / γ) - localMassReal M γ η ω ^ (1 - x / γ)) : ℝ) := by
  have hB : 0 ≤ baseMassReal M γ η n ω := ENNReal.toReal_nonneg
  have hL : 0 ≤ localMassReal M γ η ω := ENNReal.toReal_nonneg
  unfold cutoffIntegrand
  rw [show  1 - x / γ  = ((1 - x / γ : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow hB, ← Complex.ofReal_cpow hL]
  simp

/-- The real cutoff functional `T_{0,n}^{1-x/γ} - R₁^{1-x/γ}` of a measure. -/
def realCutoffFunctional (γ η x : ℝ) (n : ℕ) (μ : Measure ℂ) : ℝ :=
  (cutoffTiltedMass γ η 0 n μ).toReal ^ (1 - x / γ) -
    (poleLocalMass γ (2 / γ + η) (2 / γ - η) μ).toReal ^ (1 - x / γ)

theorem measurable_realCutoffFunctional (γ η x : ℝ) (n : ℕ) :
    Measurable (realCutoffFunctional γ η x n) :=
  ((measurable_cutoffTiltedMass γ η 0 n).ennreal_toReal.pow_const _).sub
    ((measurable_poleLocalMass γ η).ennreal_toReal.pow_const _)

/-- The tilted real cutoff functional is the cutoff observable at charge `x`. -/
theorem realCutoffFunctional_withDensity (γ η x : ℝ) {m n : ℕ} (hnm : n ≤ m) (μ : Measure ℂ) :
    realCutoffFunctional γ η x n (μ.withDensity (circleTiltDensity γ x m)) =
      (cutoffTiltedMass γ η x n μ).toReal ^ (1 - x / γ) -
        (poleLocalMass γ (2 / γ + η) (2 / γ - η) μ).toReal ^ (1 - x / γ) := by
  grind [realCutoffFunctional, cutoffTiltedMass_withDensity, poleLocalMass_withDensity]

/-- At a real point the cutoff integrand is the tilt weight times the real functional. -/
theorem cutoffIntegrand_ofReal_eq (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (γ η : ℝ)
    (m n : ℕ) (x : ℝ) (ω : Ω) :
    cutoffIntegrand Xc M γ η m n x ω =
      (Real.exp (x * Xc ω 0 m - m * x ^ 2 / 2) * realCutoffFunctional γ η x n (M ω) : ℝ) := by
  rw [cutoffIntegrand_ofReal, realCutoffFunctional, ← baseMassReal_eq]
  rfl

/-- The real cutoff integrand is integrable at real points of the half-plane. -/
theorem integrable_cutoffReal (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {m n : ℕ} (hnm : n ≤ m) {x : ℝ} (hx : -2 * η - δ < x) :
    Integrable (fun ω => Real.exp (x * Xc ω 0 m - m * x ^ 2 / 2) *
      realCutoffFunctional γ η x n (M ω)) P := by
  have hc := (differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW hnm).2 x hx
  have hre : Integrable (fun ω => (cutoffIntegrand ..).re) P := hc.re
  refine hre.congr (Eventually.of_forall fun ω => ?_)
  grind [cutoffIntegrand_ofReal_eq, Complex.ofReal_re]

/-- **Real values of the cutoff family**: for real `x > -2η - δ` and `n ≤ m`,
`G_{m,n}(x) = E[T_{x,n}^{1-x/γ} - R₁^{1-x/γ}]`. -/
theorem cutoffFamily_ofReal (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {m n : ℕ} (hnm : n ≤ m) {x : ℝ} (hx : -2 * η - δ < x) :
    cutoffFamily P Xc M γ η m n x =
       ∫ ω,  (cutoffTiltedMass γ η x n (M ω)).toReal ^ (1 - x / γ) -
        (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ (1 - x / γ)  ∂P  := by
  unfold cutoffFamily
  simp_rw [cutoffIntegrand_ofReal_eq]
  rw [integral_complex_ofReal, show ∫ ω, Real.exp _ * (realCutoffFunctional γ η x n) _ ∂P = ∫ ω, (realCutoffFunctional γ η x n) _ ∂P by
      have hΨ := (measurable_realCutoffFunctional γ η x n)
      have hint := (integrable_cutoffReal P X hX γ hγ hγ2 M hM Xc hXc hW hnm hx)
      have htilt (Φ : _) : Measurable Φ →
∫⁻ ω, ENNReal.ofReal _ ∂P =
 ∫⁻ ω, ENNReal.ofReal _ ∂P := lintegral_ofReal_circleTilt P X hX γ hγ hγ2 M hM Xc hXc x m
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_circleTilt P X hX γ hγ hγ2 M hM Xc hXc x m hΨ hint), htilt _ hΨ]
      congr 2
      have h := htilt (fun μ => -(realCutoffFunctional γ η x n) μ) hΨ.neg
      grind]
  grind [realCutoffFunctional_withDensity]

end DOZZ.Proofs

end
