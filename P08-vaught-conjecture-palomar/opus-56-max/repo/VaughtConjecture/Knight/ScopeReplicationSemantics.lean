/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.ScopeReplicationCarrier
public import VaughtConjecture.Knight.ExactSemanticFace

/-! # Actual rows and lawful duplication across mixed scopes

The rows are pulled back along prototype erasure. Locality reuses the same
faithful witness on the enlarged domain; availability relocates the original
witness to the actual target scope. This proves consistency without any mixed
lifting or arbitrary-section extension premise. Only original proper owners
retain an entire lower domain. Full-scope owners retain their old columns.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.ScopeReplicationSemantics
open AmalgamationPlan Transform Value ExtOrd ScopeReplicationCarrier
noncomputable section
variable {ι : Type*} [DecidableEq ι] {A : Finset ι}
  (D : CellScheme A) (B C : Finset ι)
  (hcover : ∀ c : Cell D, D.scope c ≠ A → D.scope c ⊆ B ∨ D.scope c ⊆ C)
  (sem : Semantics D)

def rows : Semantics (scheme D B C) where
  E c d := sem.E _ (belowErase D B C hcover c d)
  orderly c d := by
    change sem.E .. = extVisibilityReplace _
      ((scheme D B C).grade d.1) ((scheme D B C).grade d.1)
    rw [← erase_grade]
    exact sem.orderly ..

/-- Every old source column is literal, even when the owner's new lower domain
contains additional copies. -/
theorem inherited_row (c d) :
    (rows D B C hcover sem).E (old D B C c)
      ⟨old D B C d.1, by rw [old_index, old_index]; exact d.2⟩ = sem.E c d := sem.E_congr (by simp) (by simp)

/-- Lawful pullback to an actual lower domain. Its erased coordinates must lie
in the supplied original domain; no completeness or extension is assumed. -/
theorem duplicateBelow_respects {J K}
    (hdom : ∀ d : (scheme D B C).below J, GradedLe _ K)
    {p} (hp : RespectsSemanticsBelow sem K p) :
    RespectsSemanticsBelow (rows D B C hcover sem) J
      fun d => p ⟨erase D B C d.1, hdom d⟩ where
  orderly d := by
    change p _ = extVisibilityReplace _ ((scheme D B C).grade d.1)
      ((scheme D B C).grade d.1)
    rw [← erase_grade]
    exact hp.orderly _
  locality c := by
    exact transformsTo_congr (funext fun d => erase_grade D B C d.1) rfl rfl ((hp.locality ⟨erase D B C c.1, hdom c⟩).reindex
      (belowErase D B C hcover c.1))
  availability c t hs hg := by
    have he := erase_le D B C hcover ⟨hs, hg.le⟩
    obtain ⟨w, hw, hle⟩ := hp.availability
      ⟨erase D B C c.1, hdom c⟩ ⟨erase D B C t.1, hdom t⟩ he.1 (by
      grind [erase_grade])
    obtain ⟨z, hz, hez⟩ := exists_at_index D B C t.1 w.1 hw
    refine ⟨⟨z, by grind⟩, hz, ?_⟩
    have hsub : (⟨erase D B C z, by grind⟩ : D.below K) = w :=
      Subtype.ext hez
    grind

/-- Consistency of the installed replicated rows is constructed, independently
of any lifting theorem. -/
theorem consistent (hc : sem.IsConsistent) : (rows D B C hcover sem).IsConsistent := fun c => duplicateBelow_respects D B C hcover sem
    _ (by aesop)

/-- Restriction to the retained single-copy occurrences is lawful. Availability
witnesses at old indices cannot be newly appended copies. -/
theorem restrict_respects {J}
    {p}
    (hp : RespectsSemanticsBelow (rows D B C hcover sem) J p) :
    RespectsSemanticsBelow sem J (p ∘ oldBelow D B C J) where
  orderly d := by
    simpa only [Function.comp_apply, CellScheme.grade, oldBelow, old_index]
      using hp.orderly (oldBelow D B C J d)
  locality c := by
    exact transformsTo_congr
      (funext fun d => congrArg Prod.snd (old_index D B C d.1))
      (funext fun d => inherited_row D B C hcover sem c.1 d) rfl ((hp.locality (oldBelow D B C J c)).reindex
      (fun d : D.below (D.cell c.1) =>
        (⟨old D B C d.1, by grind [old_index]⟩ :
          (scheme D B C).below ((scheme D B C).cell (old D B C c.1)))))
  availability c t hs hg := by
    obtain ⟨w, hw, hle⟩ := hp.availability (oldBelow D B C J c) (oldBelow D B C J t)
      (by grind [CellScheme.scope, oldBelow, old_index])
      (by grind [CellScheme.grade, oldBelow, old_index])
    obtain ⟨z, hz⟩ := old_index_exhaustive D B C hcover t.1 w.1
      (hw.trans (old_index D B C t.1))
    have hzJ : GradedLe (D.cell z) J := by grind [old_index]
    exact ⟨⟨z, hzJ⟩, (old_index D B C z).symm.trans (hz ▸ hw.trans (old_index D B C t.1)), by
      have he : oldBelow D B C J ⟨z, hzJ⟩ = w := Subtype.ext hz
      aesop⟩

/-- An arbitrary lawful section assigns the same value to nested copies of
one prototype. This uses actual locality and availability, not a renderer or
any synchronization/admission hypothesis. -/
theorem copy_eq {J p}
    (hp : RespectsSemanticsBelow (rows D B C hcover sem) J p)
    (a b)
    (hs : (scheme D B C).scope a.1 ⊆ (scheme D B C).scope b.1)
    (he : erase D B C a.1 = erase D B C b.1) : p a = p b := by
  have hg : (scheme D B C).grade a.1 = (scheme D B C).grade b.1 :=
    by grind [erase_grade]
  obtain ⟨w, hi, ha, hb⟩ := show ∃ w ,
      (scheme D B C).cell w.1 = (scheme D B C).cell b.1 ∧ p a ≤ p w ∧ p b ≤ p w by
    rcases le_total (p a) (p b) with h | h
    · grind
    obtain := hp.availability a b hs hg
    grind
  let da : (scheme D B C).below ((scheme D B C).cell w.1) :=
    ⟨a.1, by simp_all [GradedLe]⟩
  let db : (scheme D B C).below ((scheme D B C).cell w.1) :=
    ⟨b.1, hi ▸ GradedLe.refl _⟩
  have hrow : (rows D B C hcover sem).E w.1 da = (rows D B C hcover sem).E w.1 db :=
    sem.E_congr rfl he
  obtain ⟨g, σ, _, _, _, _, _, hread⟩ := hp.locality w
  have hval : min (p a) (p w) = min (p b) (p w) := by
    calc
      _ = min .. := hread da
      _ = min .. := by grind
      _ = _ := (hread db).symm
  grind

/-- Any literal original face contained in either side remains occurrence-exact. -/
def face {T} {E : CellScheme T} {semE : Semantics E}
    (F : ExactSemanticFace semE sem) (hT : T ⊆ B ∨ T ⊆ C) :
    ExactSemanticFace semE (rows D B C hcover sem) where
  map := F.map.trans ⟨old D B C, (old_order D B C).injective⟩
  index d := (old_index D B C _).trans (F.index d)
  exhaustive z hz := by
    rcases cases D B C z with ⟨d, rfl⟩ | ⟨p, rfl⟩
    · obtain := F.exhaustive d (by grind [CellScheme.scope, old_index])
      aesop
    have hs : p.1.1.1 ⊆ T := by
      grind [CellScheme.scope, added_index]
    exact (hT.elim (fun h => p.2.2.1.1 (hs.trans h))
      fun h => p.2.2.1.2 (hs.trans h)).elim
  row c d := (inherited_row D B C hcover sem _
    _).trans (F.row c d)

end
end VaughtConjecture.Knight.ScopeReplicationSemantics
