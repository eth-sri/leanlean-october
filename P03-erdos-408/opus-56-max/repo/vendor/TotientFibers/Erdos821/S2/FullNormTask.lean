module

public import Erdos821.S2.RestorationTask
public import Erdos821.S2.TailAbsorptionTask

/-! The final tail integration preserves the transference parameter order. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable (F : FixedData) (r : MemoryParameters F)

def UniformTruncatedMemoryEstimate  :=
  ∀ E : ℝ, 0 < E → ∃ Eid : ℝ, 0 < Eid ∧
    ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ C₂ : ℝ, ∃ x₀ : ℝ,
      ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, A.patternMass ≤ L x ^ C₁ →
      0 < |A.k| → (|A.k| : ℝ) ≤ L x ^ C₂ →
      (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) (L x ^ (-Eid))) →
      ∀ theta : ℝ,
        ‖truncatedDistinctMemoryExpression A (N x) (memoryCutoff x) r.rho theta‖ ≤
          L x ^ (-E * N x)

def UniformFullMemoryEstimate  :=
  ∀ E : ℝ, 0 < E → ∃ Eid : ℝ, 0 < Eid ∧
    ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ C₂ : ℝ, ∃ x₀ : ℝ,
      ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, A.patternMass ≤ L x ^ C₁ →
      0 < |A.k| → (|A.k| : ℝ) ≤ L x ^ C₂ →
      (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) (L x ^ (-Eid))) →
      ∀ theta : ℝ,
        ‖distinctMemoryExpression A (N x) r.rho theta‖ ≤ L x ^ (-E * N x)

def FullMemoryNormTask  :=
  GhostAnalyticParametersTask F r → EmptyBoundaryMassTask → MemoryEdgeAbsoluteTask F r →
    UniformTruncatedMemoryEstimate F r → TailAbsorptionTask → UniformFullMemoryEstimate F r
