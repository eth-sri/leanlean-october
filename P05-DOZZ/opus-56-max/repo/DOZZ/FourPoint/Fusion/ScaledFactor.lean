module

public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.FourPoint.Reflected.OuterMassLimit
public import DOZZ.FourPoint.Fusion.MovingMass
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The unit-chart cutoff and the remaining insertion weight after `x = y*z`. -/
def fusionScaledFactor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ s : ℝ) (y z : ℂ) : ℝ :=
  if ‖y * z‖ < 1 / 2 then ‖y * z - 1‖ ^ (-γ * α₂) *
    (∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ y z (M ω) ^ s ∂P).toReal else 0

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M)

include hX hγ hγ2 hM

theorem fusionScaledFactor_measurable (α₁ α₂ α₃ s : ℝ) :
    Measurable  fun q : ℂ × ℂ => fusionScaledFactor P M γ α₁ α₂ α₃ s q.1 q.2  := by
  apply Measurable.ite
  · measurability
  · exact (((measurable_fst.mul measurable_snd).sub_const (1 : ℂ)).norm.pow_const _).mul
      (show Measurable  fun q : ℂ × ℂ => ∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ q.1 q.2 (M ω) ^ s ∂P  by
        let _  := hX.1
        obtain ⟨N, hN, hf, he⟩ := equatorGFF_GMC_measurable_version (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 hM
        have hmeas : Measurable  fun q : ℂ × ℂ => ∫⁻ ω,
            fusionMovingMass γ α₁ α₂ α₃ q.1 q.2 (N ω) ^ s ∂P  :=
          ((show Measurable _ by
            apply measurable_lintegral_finite_family (f := fun q : ((ℂ × ℂ) × Ω) × ℂ =>
               fusionMovingKernel γ α₁ α₂ α₃ q.1.1.1 q.1.1.2 q.2) (hN.comp measurable_snd) fun q => hf q.2
            have ht := (fusionMovingKernel_joint_measurable γ α₁ α₂ α₃).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd : Measurable fun q : ((ℂ × ℂ) × Ω) × ℂ => (q.1.1, q.2))
            assumption).pow_const s).lintegral_prod_right'
        rw [show (fun q : ℂ × ℂ => ∫⁻ ω,
            fusionMovingMass γ α₁ α₂ α₃ q.1 q.2 _ ^ s ∂P) =
             fun q : ℂ × ℂ => ∫⁻ ω,
            fusionMovingMass γ α₁ α₂ α₃ q.1 q.2 (N ω) ^ s ∂P  by
            funext q
            exact lintegral_congr_ae (he.mono fun ω h => by grind)]
        assumption).ennreal_toReal
  fun_prop

/-- A uniform inverse moment bound also controls the entire remaining scaled factor. -/
theorem fusionScaledFactor_uniform_bound (α₁ α₂ α₃ : ℝ) {s : ℝ} (hs : s ≤ 0) :
    ∃ B , 0 ≤ B ∧ ∀ y z , ‖z‖ ≤ 1 →
      |fusionScaledFactor P M γ α₁ α₂ α₃ s y z| ≤ B := by
  obtain ⟨C, hC, hbound⟩ := fusionMovingMass_inverse_moment_uniform γ hX α₁ hγ α₂ hγ2 α₃ hM s hs
  let b := max ((1 / 2 : ℝ) ^ (-γ * α₂)) ((3 / 2 : ℝ) ^ (-γ * α₂))
  have hb : 0 ≤ b := le_trans (by positivity) (le_max_left ..)
  refine ⟨b * C.toReal, by positivity, ?_⟩
  intro y z hz
  dsimp only [fusionScaledFactor]
  split_ifs with hyz
  · have hu : ‖y * z - 1‖ ≤  3 / 2  := by
      grind [norm_sub_le, norm_one]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (by
        by_cases he : 0 ≤ -γ * α₂
        · bound
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by
              have h := norm_sub_norm_le (1 : ℂ) (y * z)
              grind [norm_one, norm_sub_rev]) (le_of_not_ge he)).trans
            (le_max_left _ _)) (ENNReal.toReal_mono hC.ne (hbound y z hz))
      ENNReal.toReal_nonneg hb
  · simpa using mul_nonneg hb ENNReal.toReal_nonneg

end DOZZ.Proofs
