/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.SemScheme
public import VaughtConjecture.Knight.VisibilityAlgebra

/-! # The foundational original-cap lifting calculus

One literal lifting property, its identity and composition laws, old-face transport,
and generation by finite cover relations. These results do not depend on any concrete
carrier, code table, receiver or model. Historical public names remain in the
`CoatomBoundaryExtension` namespace for compatibility.

General lifting asserts existence for each ambient and cap. It does not assert a unique
extension or simultaneous cap preservation; those require injective restriction and are
supplied separately by `CappedLiftOfExtension`.
-/

@[expose] public section

set_option autoImplicit false

namespace VaughtConjecture.Knight.CoatomBoundaryExtension

open Transform Value ExtOrd
open VaughtConjecture.AmalgamationPlan

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
variable {sem : Semantics D} {I U J K : Finset ι × ℕ}

/-- A single literal old graded-pair lifting clause, also allowing equal
indices and empty source domains. No new whole-target lift is included. -/
def CappedLift (sem : Semantics D) (h : GradedLe I U) : Prop :=
  ∀ (p q γ ),
    RespectsSemanticsBelow sem I p → RespectsSemanticsBelow sem U q →
    SelfVis U.2 γ →
    (∀ d, min (q (CellScheme.below.mono h d)) γ = min (p d) γ) →
    ∃ r , RespectsSemanticsBelow sem U r ∧
      (∀ d, min (r d) γ = min (q d) γ) ∧
      ∀ d, r (CellScheme.below.mono h d) = p d

/-- Equal indices require no appeal to strict-pair bountifulness. -/
theorem lift_refl : CappedLift sem (GradedLe.refl I) := fun p q γ hp _ _ hag => ⟨p, hp, fun d => (hag d).symm, by aesop⟩

/-- The clause is supplied by the old scheme's actual bountifulness. -/
theorem lift_of_bountiful (hb : sem.IsBountiful)
    (hI : I ∈ Plan.gradedPlan D.plan) (hU : U ∈ Plan.gradedPlan D.plan)
    (h : GradedLe I U) : CappedLift sem h := by
  by_cases I = U
  · subst U
    exact lift_refl
  aesop

theorem CappedLift.comp {hIJ : GradedLe I J} {hJK : GradedLe J K}
    (hleft : CappedLift sem hIJ) (hright : CappedLift sem hJK) :
    CappedLift sem (hIJ.trans hJK) := by
  intro p q γ hp hq hγ hag
  obtain ⟨u, hu, hucap, huread⟩ := hleft p _ γ hp
    (hq.mono hJK) (hγ.mono hJK.2) hag
  obtain := hright u q γ hu hq hγ (by grind)
  grind [CellScheme.below.mono]

end VaughtConjecture.Knight.CoatomBoundaryExtension
