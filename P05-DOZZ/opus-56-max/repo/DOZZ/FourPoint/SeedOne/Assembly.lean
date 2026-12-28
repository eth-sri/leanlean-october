module

public import DOZZ.FourPoint.ReflectedOuter.ZeroMassRelations
public import DOZZ.FourPoint.Reflected.SourceLateralWitness
public import DOZZ.FourPoint.Diagonal.Assembly
public import DOZZ.ShiftEquations.Reflection.RbarContinuity
public import DOZZ.Hypergeom.ODE.CutPlanePathIndependence
public import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
public import DOZZ.Hypergeom.ODE.ConnectionAnalyticContinuation
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.Hypergeom.PhysicalRange
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import DOZZ.ShiftEquations.Strip.OriginLimit
import DOZZ.Hypergeom.GaussConnectionMinus
import Mathlib.Tactic
public import DOZZ.ShiftEquations.Shifts.Seeds.Continuation
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.FourPoint.FourPointSExp
import DOZZ.ShiftEquations.Strip.SmallPower
import DOZZ.Brownian.Lateral.ReflectionJointLaw
import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
import DOZZ.Correlations.Symmetry.SymmetricExtended
import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.FourPoint.Dual.FullFusion
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointT

public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal
universe u

namespace DOZZ.Proofs

theorem dual_crossing_seed_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : Ω → Measure ℂ) {X : Ω → Distr} {γ μ α ε α' : ℝ} (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ) (hα : α < Q γ) (hε : ε < Q γ) (hα' : α' < Q γ) (hs : 2 * Q γ + 2 / γ < α + ε + α') (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ Bε ,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ ε Bε Z ∧
        structureConstant P M γ μ (α - 2 / γ) ε α' =
          dualCrossingMultiplier γ α' α ε *
            reflectionR P γ μ ε Bε Z *
              structureConstant P M γ μ α (2 * Q γ - ε - 2 / γ) α' := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    gcongr
  -- the witnesses
  obtain ⟨A, hXcA, hAm, hA0, hBf, hBb, hInd, hLm, hIndL, hLat⟩ :=
    equatorGFF_lateral_GMC_decomposition hX hγ hγ₂ hM
  have hSLP : IsSourceLateralProjection P X γ M
      _ :=
    ⟨hX, hM, A, hXcA, hAm, hA0, hBf, hBb, hInd, hLm, hIndL, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨B, hB⟩ := exists_reflectionData_family hSLP hLat
  refine ⟨B ε, fun ω => lateralProjectedGMC γ _ _, hSLP, hB ε hε, ?_⟩
  -- the reflection identity at `ε` for the spectators `(α, α')`
  rw [show structureConstant P M γ μ _ ε α' = dualCrossingMultiplier γ α' α ε * (structureConstant P M γ μ (ε - 2 / γ) α α' * gaussCoefficientRatio (gaussParameterA γ (2 / γ) ε α α') (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε)) by
      obtain ⟨H, hH⟩ := DOZZ.Proofs.gauss_hypergeometric_exists
      let a := gaussParameterA γ (2 / γ) α ε α'
      let b := gaussParameterB γ (2 / γ) α ε α'
      let c := gaussParameterC γ (2 / γ) α
      let d₀ := structureConstant P M γ μ (α - 2 / γ) ε α'
      let d₁ := d₀ * gaussCoefficientRatio a b c
      let e₀ := structureConstant P M γ μ (ε - 2 / γ) α α'
      let e₁ := e₀ * gaussCoefficientRatio (gaussParameterA γ (2 / γ) ε α α')
        (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε)
      obtain ⟨ha, hab, hbc, hc1, hδ, hδ1, _, hK₂⟩ :=
        DOZZ.Proofs.gauss_physical_parameter_range hγ hγ₂ (Or.inr rfl) hs hα hε hα'
      have hcn (n : ℤ) : c ≠ n := by
        intro hn
        have h0 : (0 : ℝ) < n := by linarith
        have h1 : (n : ℝ) < 1 := by linarith
        have hn0 : (0 : ℤ) < n := by exact_mod_cast h0
        have hn1 : n < (1 : ℤ) := by exact_mod_cast h1
        omega
      have hδn (n : ℤ) : c - a - b ≠ n := by
        intro hn
        have h0 : (0 : ℝ) < n := by linarith
        have h1 : (n : ℝ) < 1 := by linarith
        have hn0 : (0 : ℤ) < n := by exact_mod_cast h0
        have hn1 : n < (1 : ℤ) := by exact_mod_cast h1
        omega
      have hratio := gaussCoefficientRatio_mul_K₂_add_K₁_eq_zero c hK₂.ne'
      have htransfer := gauss_diagonal_one_basis_of_constraint hH d₀ d₁ hcn hδn (by grind)
      have h22 := degenerateFourPoint_diagonal_classification hH hγ hγ₂ hμ (Or.inr rfl) hα hε hα' hs hX hM
      have hone : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(2 / γ)) α ε α' z = structureConstant P M γ μ (ε - 2 / γ) α α' * ‖gaussGMinus H (gaussParameterA γ (2 / γ) α ε α') (gaussParameterB γ (2 / γ) α ε α') (gaussParameterC γ (2 / γ) α) z‖ ^ 2 + structureConstant P M γ μ (ε - 2 / γ) α α' * gaussCoefficientRatio (gaussParameterA γ (2 / γ) ε α α') (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε) * ‖gaussGPlus H (gaussParameterA γ (2 / γ) α ε α') (gaussParameterB γ (2 / γ) α ε α') (gaussParameterC γ (2 / γ) α) z‖ ^ 2 := by
          obtain ⟨hA, hB, hC⟩ := (show gaussParameterA γ (2 / γ) ε α α' = gaussParameterA γ (2 / γ) α ε α' ∧ gaussParameterB γ (2 / γ) ε α α' = gaussParameterB γ (2 / γ) α ε α' ∧ gaussParameterC γ (2 / γ) ε = 1 + gaussParameterA γ (2 / γ) α ε α' + gaussParameterB γ (2 / γ) α ε α' - gaussParameterC γ (2 / γ) α by
              grind [gaussParameterA, gaussParameterB, gaussParameterC])
          intro z hz
          rw [dual_fourPoint_reflection   α hγ ε hγ₂ hX hM z, degenerateFourPoint_diagonal_classification hH hγ hγ₂ hμ (Or.inr rfl) hε hα hα' (by linarith) hX hM (1 - z) (one_sub_gaussCutPlane_subset_gaussCutPlane hz), hA, hB]
          have hCC :  gaussParameterC γ (2 / γ) ε  =
              1 +  gaussParameterA γ (2 / γ) α ε α'  +  gaussParameterB γ (2 / γ) α ε α'  -
                (gaussParameterC γ (2 / γ) α : ℂ) := by
            exact_mod_cast hC
          unfold gaussFMinus gaussFPlus gaussGMinus gaussGPlus
          grind
      have hex := crossing_diagonal_coefficient_extraction a b c d₀ d₁ e₁
        ha (by linarith) (lt_trans ha hab) (by linarith) (by linarith) hc1 hδ hδ1 hcn hδn (by
          grind [gaussK₁, gaussK₂]) (crossing_one_channel_coefficients_unique hH (d₀ * (Real.Gamma c * Real.Gamma (c - a - b) *
                                                                                 (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹) ^ 2 + d₁ * (Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
                                                                                              (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹) ^ 2) e₀ e₁ hδn (by grind)).2.symm
      grind [dualCrossingMultiplier, lFun_ofReal_re_eq_lR], dual_reflection_identity_continuation hγ hγ₂ hμ hα hα' hX hM (fun α₁ hα₁ hnear hs₁ B₁ Z₁ hB₁ =>
   dual_reflection_identity_near_Q P X M γ μ α₁ α α' hγ hγ₂ hμ hα₁ hnear hα hα' hs₁ hX hM B₁
     Z₁ hB₁ fun hH P M X γ μ α₁ α₂ α₃ η ξ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hX hM => dual_full_fusion_and_asymptotic hH M α₁ h2 α₂ h1 α₃ h3 hX h10 h11 hM h12 h4 h5 h6 h7 h8 h9 h13 h14) hε (by linarith) (hB ε hε), show structureConstant P M γ μ _ α α' = structureConstant P M γ μ α (2 * Q γ - ε - 2 / γ) α' by
      grind [sExp, residue_structureConstant_eq_unitVolume, unitVolumeStructureConstant_symmetric_extended, extendedSeiberg3_of_lt]]
  ring

end DOZZ.Proofs
