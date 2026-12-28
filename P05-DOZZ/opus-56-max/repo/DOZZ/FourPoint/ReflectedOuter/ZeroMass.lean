module

public import DOZZ.FourPoint.Reflected.SpatialBoundary
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
import DOZZ.GMC.SharpMoments.SeibergWeight
import Mathlib.Tactic
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DOZZ.Proofs

/-- The literal half-charge mass at zero, retaining points outside a supplied radius. -/
def reflectedRetainedZeroMass (γ α₁ α₂ α₃ r : ℝ) (μ : Measure ℂ) : ℝ≥0∞ :=
  coulombMass γ (μ.restrict {x : ℂ | r ≤ ‖x‖}) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃

variable (γ α₁ α₂ α₃ r : ℝ)

/-- The retained zero mass is a measurable functional of the supplied measure. -/
theorem reflected_retainedZero_measure_measurable :
    Measurable (reflectedRetainedZeroMass γ α₁ α₂ α₃ r) := by
  have hD : MeasurableSet {x : ℂ | r ≤ ‖x‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  convert Measure.measurable_lintegral ((measurable_coulombWeight ![-γ / 2, α₁, α₂] γ ![0, 0, 1] α₃).indicator hD) using 1
  funext μ
  rw [lintegral_indicator hD]
  rfl

/-- A fixed disk is retained at every radius at most one. -/
theorem reflected_retainedZero_fixed_disk_lower (μ : Measure ℂ) (hr : r ≤ 1) :
    ENNReal.ofReal (2 ^ (-∑ i : Fin 3, |γ * (![-γ / 2, α₁, α₂] : Fin 3 → ℝ) i|) *
      4 ^ (-|γ * α₃|)) * μ (Metric.ball 3 (1 / 8)) ≤
      reflectedRetainedZeroMass γ α₁ α₂ α₃ r μ := by
  have h := coulombMass_fixed_disk_lower γ (μ.restrict  {x | r ≤ ‖x‖} ) α₃  ![-γ / 2, α₁, α₂]  ![0, 0, 1] (by
      intro i
      fin_cases i <;> simp)
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr (by
      intro x hx
      have hdist : ‖x - 3‖ < 1 / 8 := by
        grind [Metric.mem_ball, dist_eq_norm]
      have hh := norm_sub_norm_le (3 : ℂ) x
      rw [show ‖(3 : ℂ)‖ = 3 by norm_num, norm_sub_rev] at hh
      grind)] at h
  assumption

/-- Uniform inverse moments of the literal retained mass, at every nonnegative inverse order. -/
theorem reflected_retainedZero_inverse_moment_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ₂ : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C , 0 < C ∧ ∀ r , r ≤ 1 →
       ∫⁻ ω, reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ∂P  ≤
        ENNReal.ofReal C := by
  let w  := (2 : ℝ) ^ (-∑ i : Fin 3, |γ *  ![-γ / 2, α₁, α₂]  i|) *
    (4 : ℝ) ^ (-|γ * α₃|)
  obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound hX hγ hγ₂ hM (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) isCompact_singleton
  refine ⟨w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ *  -q  - γ ^ 2 * (-q) ^ 2 / 2)), by positivity, ?_⟩
  intro r hr
  have hb ω : reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ≤
      ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball (3 : ℂ) (1 / 8)) ^ (-q) := by
    have hlow := reflected_retainedZero_fixed_disk_lower γ α₁ α₂ α₃ r (M ω) hr
    have hanti : reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ≤
        (ENNReal.ofReal w * M ω (Metric.ball (3 : ℂ) (1 / 8))) ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      gcongr
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
        let _ := hM.1 ω
        simp),
      ENNReal.ofReal_rpow_of_pos (by positivity)] at hanti
  exact ((lintegral_mono hb).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans ((mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2).trans_eq (ENNReal.ofReal_mul (by positivity)).symm)

end DOZZ.Proofs
