module

public import Erdos821.S2.PhysicalPathTask

/-! Finite root averaging preserves the relative CRT error term by term. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

theorem finite_average_product {α β } [Fintype α] (s)
    (d : ℝ) (c : α → ℂ) (f : β → α → ℝ) :
    (d : ℂ) * ∑ z ∈ s, ∑ a : α, c a * (f z a : ℂ) =
      ∑ a : α, c a * ((d * ∑ z ∈ s, f z a : ℝ) : ℂ) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  ring

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (n : ℕ)

def closedPathCoefficient (Q : ResiduePath A n)  :=
  if Q.Valid ∧ Q.offset (Fin.last n) = 0 then
    P.markMass (J + F.ell) * ∏ i : Fin n, Q.edgeCoefficient 0 i
  else 0

def closedResidueExpression  :=
  ∑ Q : ResiduePath A n, closedPathCoefficient A n Q *
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active

def closedAbsoluteResidueExpression  :=
  ∑ Q : ResiduePath A n, ‖closedPathCoefficient A n Q‖ *
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active

theorem closedPhysicalExpression_eq :
    ∀ z, closedPhysicalExpression A n z =
      ∑ Q : ResiduePath A n, closedPathCoefficient A n Q *
        P.pathFactor n (visitQ F.q n) Q.offset Q.active z := by
  intro z
  apply Finset.sum_congr rfl
  intro Q _
  by_cases h : Q.Valid ∧ Q.offset (Fin.last n) = 0 <;>
    simp [closedPathCoefficient, h]
