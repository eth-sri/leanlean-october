module

public import DOZZ.FourPoint.Reflected.SourceLateralWitness
public import DOZZ.FourPoint.Fusion.ScaledFactor
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.FourPoint.Fusion.DifferenceKernel
public import DOZZ.FourPoint.Fusion.ScaledLocalMixedRooting
public import DOZZ.FourPoint.Fusion.MixedSpatialSplit
public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.Hypergeom.Planar.WirtingerIntegral
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory Set

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ)
  (hlo : γ / 2 < α₁) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {p : ℝ} (hp : 0 ≤ p)

include hX hγ hγ2 hM

/-- The uniform rooted factor bounds every absolutely integrable signed planar kernel. -/
theorem fusionScaledIntegral_bound (s : ℝ) (hs : s ≤ 0) {K : ℂ → ℂ} (hK : Integrable K volume) :
    ∃ C , 0 ≤ C ∧ ∀ z , ‖z‖ ≤ 1 →
      ‖∫ y , K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y z)‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ := fusionScaledFactor_uniform_bound hX hγ hγ2 hM α₁ α₂ α₃ hs
  refine ⟨(∫ y , ‖K y‖) * B, by positivity, ?_⟩
  intro z hz
  exact LE.le.trans_eq (by
          apply norm_integral_le_of_norm_le (hK.norm.mul_const B)
          exact ae_of_all _ fun y => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            bound) (integral_mul_const ..)

include hlo hα₁ hα₂ hα₃ hp

/-- The local `r₁` spatial expectation is bounded by its scaling power. -/
theorem fusion_localR1_expectation_bound :
    ∃ C , 0 ≤ C ∧ ∀ z , z ≠ 0 → ‖z‖ ≤ 1 / 4 →
      ‖∫ ω, (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal *
         ∫ x in Metric.ball 0 (1 / 2),
           gammaHalfKernel γ α₁ α₂ α₃ z x  / (x - z) ^ 2 ∂M ω  ∂P‖ ≤
        C * ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) := by
  have hβ : γ ^ 2 / 2 < γ * α₁ := by nlinarith
  obtain ⟨C, hC, hb⟩ := fusionScaledIntegral_bound hX hγ hγ2 hM α₁ α₂ α₃ (-p - 1) (by linarith) (planar_wirtinger_integral (by positivity) hβ (by have h := (lt_div_iff₀ hγ).mp hα₁; nlinarith) 1 (by norm_num)).1
  refine ⟨C, hC, ?_⟩
  intro z hz hz4
  rw [fusion_localR1_rooting γ hX α₁ hγ hγ2 α₂ hM α₃ z hz hβ hα₁ hα₂ hα₃ (by linarith) hz4,
    fusion_localR1_reference_scaled γ hX α₁ hγ hγ2 α₂ hM α₃ z hz, norm_mul, show ‖(‖z‖ ^ (2 + γ ^ 2 / 2 - γ * α₁) : ℝ) / z ^ 2‖ =
      ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow, show 2 + γ ^ 2 / 2 - γ * α₁ =  γ ^ 2 / 2 - γ * α₁  + 2 by ring, Real.rpow_add (norm_pos_iff.mpr hz), Real.rpow_two, mul_div_cancel_right₀ _ (by positivity)]]
  exact (mul_le_mul_of_nonneg_left (hb z (by linarith)) (by positivity)).trans_eq (by ring)

/-- The local `r₂` spatial expectation is bounded by its scaling power. -/
theorem fusion_localR2_expectation_bound :
    ∃ C , 0 ≤ C ∧ ∀ z , z ≠ 0 → ‖z‖ ≤ 1 / 4 →
      ‖∫ ω, (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal *
         ∫ x in Metric.ball 0 (1 / 2),
          (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂M ω  ∂P‖ ≤
        C * ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) := by
  have hβ : γ ^ 2 / 2 < γ * α₁ := by nlinarith
  obtain ⟨C, hC, hb⟩ := fusionScaledIntegral_bound hX hγ hγ2 hM α₁ α₂ α₃ (-p - 1) (by linarith) (planar_mixed_integral (by positivity) hβ (by have h := (lt_div_iff₀ hγ).mp hα₁; nlinarith) 1 (by norm_num)).1.ofReal
  refine ⟨C, hC, ?_⟩
  intro z hz hz4
  rw [fusion_localR2_rooting hX hγ hγ2 hM hβ hα₁ hα₂ hα₃ hz hz4 (by linarith),
    fusion_localR2_reference_scaled hX hγ hγ2 hM α₁ α₂ α₃ hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hb z (by linarith)) (by positivity)).trans_eq (by ring)

end DOZZ.Proofs
