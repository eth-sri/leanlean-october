module

public import DOZZ.GMC.SharpMoments.CutoffUIConvergence
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.SharpMoments.CutoffConvergence
public import DOZZ.GMC.SharpMoments.SeibergMoment
import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.ComplexPolydisc

public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

/-- The three-root DKRV moment on the full extended Seiberg domain. -/
theorem equatorGFF_extendedSeiberg_rho_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {α₁ α₂ α₃ : ℝ} (hα : ExtendedSeiberg3 γ α₁ α₂ α₃) :
    0 <  ∫⁻ ω,
      ENNReal.rpow (rho γ (M ω) α₁ α₂ α₃)
        (-sExp γ α₁ α₂ α₃) ∂P  ∧
       ∫⁻ ω,
        ENNReal.rpow (rho γ (M ω) α₁ α₂ α₃)
          (-sExp γ α₁ α₂ α₃) ∂P  < ⊤ := by
  obtain ⟨hz, ha, hai, _he, hb, hi, hii⟩ :=
     show  Function.Injective (![0, 1] : Fin 2 → ℂ)  ∧ (∀ k : Fin 2, (![α₁, α₂] : Fin 2 → ℝ) k < Q γ) ∧ α₃ < Q γ ∧  (2 * Q γ - ( ∑ k : Fin 2, (![α₁, α₂] : Fin 2 → ℝ) k  + α₃)) / γ = -sExp ..  ∧  (2 * Q γ - ( ∑ k : Fin 2, (![α₁, α₂] : Fin 2 → ℝ) k  + α₃)) / γ < 4 / γ ^ 2  ∧ (∀ k : Fin 2, (2 * Q γ - ( ∑ k : Fin 2, (![α₁, α₂] : Fin 2 → ℝ) k  + α₃)) / γ < 2 / γ * (Q γ - (![α₁, α₂] : Fin 2 → ℝ) k)) ∧  (2 * Q γ - ( ∑ k : Fin 2, (![α₁, α₂] : Fin 2 → ℝ) k  + α₃)) / γ < 2 / γ * (Q γ - α₃)  by
      obtain ⟨h₁, h₂, h₃, hp⟩ := hα
      have he : (2 * Q γ - ( ∑ k : Fin 2, (![α₁, α₂] : Fin 2 → ℝ) k  + α₃)) / γ =
          -sExp γ α₁ α₂ α₃ := by
        grind [sExp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨?_, ?_, h₃, he, ?_, ?_, ?_⟩
      · simp
      · simp_all
      · grind
      · simp_all
      grind 
  rw [rho_moment_eq_coulomb_moment γ hX hγ hγ2 hM ..]
  apply equatorGFF_extendedSeiberg_moment <;> assumption

end DOZZ.Proofs
