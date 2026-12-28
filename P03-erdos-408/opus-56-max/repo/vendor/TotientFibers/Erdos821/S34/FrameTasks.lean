module

public import Mathlib.Analysis.Complex.Norm

@[expose] public noncomputable section

namespace Erdos821.S34Core

def frameCellMass {α κ : Type*} [Fintype α] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (j)  :=
  ∑ x, if cell x = j then w x else 0

section
variable {α κ γ : Type*} [Fintype α] [Fintype γ] [DecidableEq κ] (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ : ℝ)

def frameCellKernel (D X)  :=
  if cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X) then
    (frameCellMass w cell (cell X) : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
  else 0

def frameCellApply
    (f : α → ℂ) (X)  :=
  ∑ D, w D * frameCellKernel w cell χ ξ D X * f D

end

def weightedFrameNorm {α } [Fintype α] (w : α → ℝ) (f : α → ℂ)  :=
  Real.sqrt (∑ x, w x * ‖f x‖ ^ 2)

/-- §3 conditional frame estimate. Weights need not have total mass one.
There is no cell-count cost: distinct cells are orthogonal blocks.
Suggested route: weighted vectors sqrt(w x) χ(c,x) / sqrt(cell mass),
then OAI.LargePrimeGaps.norm_sum_smul_sq_le_gram and gram_large_sieve
(OAI.NumberTheory.PrimeGaps.AdditiveSieve, prebuilt). -/
def CellFrameTask  :=
  ∀ (α κ γ : Type) [Fintype α] [Fintype κ] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ δ : ℝ),
    (∀ x, 0 ≤ w x) → (∀ c x, ‖χ c x‖ ≤ 1) → 0 < ξ → 0 ≤ δ →
    (∀ j : κ, ξ ≤ frameCellMass w cell j → ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then w x * star (χ c x) * χ d x else 0‖ ≤ δ) →
    ∀ f : α → ℂ,
      weightedFrameNorm w (frameCellApply w cell χ ξ f) ≤
        (1 + Fintype.card γ * δ / ξ) * weightedFrameNorm w f
