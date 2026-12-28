/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.ScopeReplicationSemantics
public import VaughtConjecture.Knight.NormalForm
public import VaughtConjecture.Knight.Reduction
public import VaughtConjecture.Knight.VisibilityAlgebra
public import VaughtConjecture.Knight.Domain
public import VaughtConjecture.Knight.CappedLifting

/-! # Whole-target section equivalence and all-coordinate lift transport

On a full-scope graded domain, lawful replicated sections are exactly the
duplicates of lawful single-copy sections. This is derived from actual copy
equality. Consequently an original-face lift transfers with every occurrence's
cap retained. No mixed-prescription extension, source admission, or missing
original-face lift is assumed proved by this module.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.ScopeReplicationLifting
open AmalgamationPlan Transform Value ExtOrd ScopeReplicationCarrier
open ScopeReplicationSemantics CoatomBoundaryExtension
noncomputable section
variable {ι : Type*} [DecidableEq ι] {A : Finset ι}
  (D : CellScheme A) (B C : Finset ι)
  (hcover : ∀ c : Cell D, D.scope c ≠ A → D.scope c ⊆ B ∨ D.scope c ⊆ C)
  (sem : Semantics D)

def fullErase (j) (d : (scheme D B C).below (A, j)) : D.below (A, j) :=
  ⟨erase D B C d.1, D.isPlan.subset_of_mem (D.scope_mem_plan _),
    (erase_grade D B C d.1).le.trans d.2.2⟩

def duplicate {j} (p : D.below (A, j) → ExtOrd) : (scheme D B C).below (A, j) → ExtOrd :=
  p ∘ fullErase D B C j

theorem duplicate_lawful {j p}
    (hp : RespectsSemanticsBelow sem _ p) :
    RespectsSemanticsBelow (rows D B C hcover sem) (A, j) (duplicate D B C p) :=
  duplicateBelow_respects D B C hcover sem _ hp

/-- Every auxiliary copy is retained individually, not reconstructed from
field readouts or a selected profile. -/
theorem duplicate_restrict {j p}
    (hp : RespectsSemanticsBelow (rows D B C hcover sem) _ p) :
    duplicate D B C (p ∘ oldBelow D B C (A, j)) = p := by
  funext d
  apply (copy_eq D B C hcover sem hp d _
    ?_ ?_).symm
  · change (scheme D B C).scope d.1 ⊆ (scheme D B C).scope (old D B C (erase D B C d.1))
    grind [CellScheme.scope, old_index, scope_le_erase]
  exact (erase_old D B C _).symm

/-- A single-copy original-face lift gives a replicated full-target lift at
the same external cap, bottom and top included. -/
theorem lift_to_full {I j} (h : GradedLe I (A, j))
    (hside : I.1 ⊆ B ∨ I.1 ⊆ C) (hl : CappedLift sem h) :
    CappedLift (rows D B C hcover sem) h := by
  intro p q γ hp hq hγ hag
  let p' := p ∘ oldBelow D B C I
  let q' := q ∘ oldBelow D B C _
  obtain ⟨r, hr, hcap, hread⟩ := hl p' q' γ (by grind [restrict_respects]) (by grind [restrict_respects]) hγ fun d => hag (oldBelow D B C I d)
  refine ⟨duplicate D B C r, by grind [duplicate_lawful], ?_, ?_⟩
  · intro d
    have hc := hcap (fullErase D B C j d)
    exact hc.trans (congrArg (fun x => min x γ) (congrFun (duplicate_restrict D B C hcover sem hq) d))
  · intro d
    rcases cases D B C d.1 with ⟨c, hc⟩ | ⟨a, ha⟩
    · have hcI : GradedLe (D.cell c) I := by grind [old_index]
      have he : oldBelow D B C I ⟨c, hcI⟩ = d := Subtype.ext hc.symm
      rw [← he]
      exact (congrArg r (Subtype.ext (erase_old D B C c))).trans (hread _)
    · have hs := by
        simpa only [ha, added_index] using d.2.1
      exact (hside.elim (fun hb => a.2.2.1.1 (hs.trans hb))
        fun hc => a.2.2.1.2 (hs.trans hc)).elim

end
end VaughtConjecture.Knight.ScopeReplicationLifting
