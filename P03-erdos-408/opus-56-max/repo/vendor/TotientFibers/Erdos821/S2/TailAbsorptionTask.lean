module

public import Erdos821.Blueprint.Graph

/-! The exponential memory-cutoff gain absorbs every fixed path cost. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

def TailAbsorptionTask  :=
  ∀ Ccap Cpath E : ℝ, 0 < Ccap → 0 ≤ Cpath → 0 < E →
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ cap : ℕ,
      cap ≤ Ccap * N x * T x →
      2 ^ (cap - (memoryCutoff x : ℤ)) *
          L x ^ (Cpath * (N x + 1 : ℕ)) ≤
        L x ^ (-E * N x)
