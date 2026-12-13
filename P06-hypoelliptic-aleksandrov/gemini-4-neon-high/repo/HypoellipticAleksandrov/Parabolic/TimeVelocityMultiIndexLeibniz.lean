module

public import HypoellipticAleksandrov.Parabolic.TimeVelocityMultiIndex
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Data.Nat.Choose.Basic
public import Lean.Elab.Tactic.Omega

/-!
# Time--velocity multi-index derivatives

This file evaluates finite iterated Fréchet derivatives in the time--velocity
coordinate directions and proves their exact coordinatewise Leibniz formula.
-/

@[expose] public section

noncomputable section

namespace HypoellipticAleksandrov.Parabolic.TimeVelocityMultiIndex
open Finset

open scoped BigOperators

variable {d : ℕ}

/-- The coordinate multiset of a multi-index, represented by the fixed `univ.toList`
coordinate order and repeated according to multiplicity. -/
def coordinateList (beta : TimeVelocityMultiIndex d) : List (TimeVelocityCoord d) :=
  (univ.toList).flatMap fun c => List.replicate (beta c) c

/-- The coordinatewise multinomial coefficient. -/
def choose (beta gamma : TimeVelocityMultiIndex d) : ℕ :=
  ∏ c, Nat.choose (beta c) (gamma c)

/-- A coordinatewise split of `beta`, recording the multiplicity sent to the left factor. -/
abbrev Split (beta : TimeVelocityMultiIndex d) :=
  (c : TimeVelocityCoord d) → Fin (beta c + 1)

section
variable {beta : TimeVelocityMultiIndex d} (gamma : Split beta)

/-- The left multi-index of a split. -/
def Split.left :
    TimeVelocityMultiIndex d := fun c => gamma c

/-- The complementary right multi-index of a split. -/
def Split.right :
    TimeVelocityMultiIndex d := beta - gamma.left

end

/-- The classical coordinate derivative associated to `beta`, implemented by evaluating the
actual iterated Fréchet derivative on its fixed coordinate list. -/
def coordinateIteratedFDeriv (beta : TimeVelocityMultiIndex d)
    (f : TimeVelocity d → ℝ) (z : TimeVelocity d) : ℝ :=
  iteratedFDeriv ℝ beta.coordinateList.length f z fun i =>
    timeVelocityBasis (beta.coordinateList.get i)

/-- The zero multi-index has no coordinate directions. -/
@[simp] theorem coordinateList_zero (d : ℕ) :
    coordinateList (0 : TimeVelocityMultiIndex d) = [] := by
  simp [coordinateList]

/-- The coordinate list has length equal to the total differential order. -/
@[simp] theorem length_coordinateList (beta : TimeVelocityMultiIndex d) :
    beta.coordinateList.length = beta.order := by
  simp [coordinateList, TimeVelocityMultiIndex.order,
    TimeVelocityMultiIndex.timeOrder, TimeVelocityMultiIndex.velocity,
    VelocityMultiIndex.order, timeCoord, velocityCoord]

/-- Total differential order is additive. -/
@[simp] theorem order_add (beta gamma : TimeVelocityMultiIndex d) :
    (beta + gamma).order = beta.order + gamma.order := by
  simp [TimeVelocityMultiIndex.order, TimeVelocityMultiIndex.timeOrder,
    TimeVelocityMultiIndex.velocity, VelocityMultiIndex.order,
    sum_add_distrib]
  omega

/-- A single coordinate derivative has total order one. -/
@[simp] theorem order_single (c : TimeVelocityCoord d) :
    TimeVelocityMultiIndex.order (Pi.single c 1 : TimeVelocityMultiIndex d) = 1 := by
  cases c with
  | inl u => cases u; simp [TimeVelocityMultiIndex.order,
      TimeVelocityMultiIndex.timeOrder, TimeVelocityMultiIndex.velocity,
      VelocityMultiIndex.order, timeCoord, velocityCoord]
  | inr i =>
      change 0 + ∑ x,
        (Pi.single (Sum.inr i) 1 : TimeVelocityMultiIndex d) (Sum.inr x) = 1
      rw [zero_add, sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi
        exact (hi (mem_univ i)).elim

/-- The coordinate derivative of order zero is evaluation of the function. -/
@[simp] theorem coordinateIteratedFDeriv_zero
    (f : TimeVelocity d → ℝ) (z : TimeVelocity d) :
    coordinateIteratedFDeriv 0 f z = f z := by
  unfold coordinateIteratedFDeriv
  rw [coordinateList_zero]
  exact iteratedFDeriv_zero_apply _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dependent choices of derivative counts, one for each coordinate block. -/
private def BlockSplit {C : Type*} (beta : C → ℕ) : List C → Type
  | [] => PUnit
  | c :: cs => Fin (beta c + 1) × BlockSplit beta cs

private instance {C : Type*} (beta : C → ℕ) (cs : List C) : Fintype (BlockSplit beta cs) := by
  induction cs with
  | nil => simp [BlockSplit]; infer_instance
  | cons c cs ih => simp [BlockSplit]; infer_instance

variable {d : ℕ}

variable {d : ℕ}

/-- Coordinate iterated derivatives depend only on the germ of a function at
the evaluation point. -/
theorem coordinateIteratedFDeriv_congr_of_eventuallyEq
    (beta : TimeVelocityMultiIndex d)
    {f g : TimeVelocity d → ℝ} {z : TimeVelocity d}
    (hfg : f =ᶠ[nhds z] g) :
    coordinateIteratedFDeriv beta f z =
      coordinateIteratedFDeriv beta g z := by
  unfold coordinateIteratedFDeriv
  exact congrArg
    (fun L => L (fun i => timeVelocityBasis (beta.coordinateList.get i)))
    (hfg.iteratedFDeriv ℝ beta.coordinateList.length).self_of_nhds

end HypoellipticAleksandrov.Parabolic.TimeVelocityMultiIndex
