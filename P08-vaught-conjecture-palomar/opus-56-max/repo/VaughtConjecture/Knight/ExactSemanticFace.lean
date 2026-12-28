/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PartialSections
public import VaughtConjecture.Knight.FiniteOffset

/-! # Transport along an occurrence-exact semantic face

An exact face copies graded indices and source rows, and exhausts all cells
inside its point scope. Arbitrary lawful local labellings and original-cap
lifts transport along its actual lower-domain equivalences.
-/

@[expose] public section

set_option autoImplicit false

namespace VaughtConjecture.Knight

open AmalgamationPlan Transform Value ExtOrd

variable {ι : Type*} [DecidableEq ι] {B A : Finset ι}
variable {D : CellScheme B} {K : CellScheme A}
variable (semD : Semantics D) (semK : Semantics K)

/-- Literal inherited semantics with no foreign cells inside the face. -/
structure ExactSemanticFace where
  map : Cell D ↪ Cell K
  index : ∀ d, K.cell (map d) = D.cell d
  exhaustive : ∀ z, K.scope z ⊆ B → ∃ d, map d = z
  row : ∀ (c d),
    semK.E (map c) ⟨map d.1, by rw [index, index]; exact d.2⟩ = semD.E c d

namespace ExactSemanticFace

variable {semD semK} (F : ExactSemanticFace semD semK)

def belowMap (c : Cell D) (d : D.below (D.cell c)) : K.below (K.cell (F.map c)) :=
  ⟨F.map d.1, by rw [F.index, F.index]; grind⟩

noncomputable def belowEquiv (BJ) (hB : BJ.1 ⊆ B) :
    D.below BJ ≃ K.below BJ :=
  Equiv.ofBijective (fun d => ⟨F.map d.1, by rw [F.index]; grind⟩) ⟨by
    intro d e h
    grind [Subtype.ext], by
    intro z
    obtain ⟨d, hd⟩ := F.exhaustive z.1 (z.2.1.trans hB)
    exact ⟨⟨d, by rw [← F.index, hd]; grind⟩, Subtype.ext hd⟩⟩

theorem respects_below_iff (BJ hB q) :
    RespectsSemanticsBelow semK BJ q ↔
      RespectsSemanticsBelow semD BJ (q ∘ F.belowEquiv BJ hB) := by
  have h := respects_iff_of_equiv (sem' := semD) (sem := semK)
    (F.belowEquiv BJ hB) (fun d => (congrArg Prod.snd (F.index d.1)).symm)
    (fun d e => ?_) (fun c d hd => ?_) (q ∘ F.belowEquiv BJ hB)
  · have he : (q ∘ F.belowEquiv BJ hB) ∘ (F.belowEquiv BJ hB).symm = q := by
      grind
    grind
  · change D.scope d.1 ⊆ D.scope e.1 ↔ (K.cell (F.map d.1)).1 ⊆ (K.cell (F.map e.1)).1
    rw [F.index, F.index]
    rfl
  exact (F.row c.1 d).symm

/-- Restriction includes arbitrary whole ambient labellings. -/
theorem restrict {q} (hq : RespectsSemantics semK q) :
    RespectsSemantics semD (q ∘ F.map) where
  orderly d := by
    change q _ = extVisibilityReplace (q _) (D.cell d).2 (D.cell d).2
    have h := hq.orderly (F.map d)
    change q _ = extVisibilityReplace _
      (K.cell _).2 (K.cell _).2 at h
    simpa only [F.index] using h
  locality c := by
    refine transformsTo_congr ?_ ?_ rfl ((hq.locality _).reindex (F.belowMap c))
    · funext d
      exact congrArg Prod.snd (F.index d.1)
    funext d
    exact F.row c d
  availability c e hs hg := by
    obtain ⟨z, hz, hle⟩ := hq.availability (F.map c) (F.map e)
      (by change (K.cell _).1 ⊆ (K.cell _).1; rwa [F.index, F.index])
      (by change (K.cell _).2 = (K.cell _).2; rwa [F.index, F.index])
    obtain ⟨d, rfl⟩ := F.exhaustive z (by
      change (K.cell z).1 ⊆ B
      rw [hz, F.index]
      exact D.isPlan.subset_of_mem (D.scope_mem_plan e))
    refine ⟨d, ?_, hle⟩
    simpa only [F.index] using hz

noncomputable def ownerEquiv (c : Cell D) :
    D.below (D.cell c) ≃ K.below (K.cell (F.map c)) :=
    Equiv.ofBijective (F.belowMap c) ⟨fun d e h => Subtype.ext (F.map.injective (congrArg Subtype.val h)), by
      intro z
      obtain ⟨d, hd⟩ := F.exhaustive z.1 (z.2.1.trans (by
        rw [F.index]
        exact D.isPlan.subset_of_mem (D.scope_mem_plan c)))
      exact ⟨⟨d, by
        have hh := z.2
        rwa [← hd, F.index, F.index] at hh⟩, Subtype.ext hd⟩⟩

/-- Old locality is also sufficient at the copied owner, on its whole
actual lower domain rather than only on named occurrences. -/
theorem locality_of_restrict {q}
    (hq : RespectsSemantics semD (q ∘ F.map)) (c) :
    TransformsTo (fun d : K.below _ => K.grade d.1)
      (semK.E (F.map c)) fun d => min (q d.1) (q (F.map c)) := TransformsTo.of_equiv (F.ownerEquiv c)
    (fun d => congrArg Prod.snd (F.index d.1))
    (F.row c) (fun _ => rfl) (hq.locality c)

/-- Consistency at an inherited owner is exactly old consistency transported
through the occurrence equivalence. -/
theorem consistent_at (hc : semD.IsConsistent) (c) :
    RespectsSemanticsBelow semK _ (semK.E (F.map c)) := by
  have h := respects_iff_of_equiv (sem' := semD) (sem := semK)
    (F.ownerEquiv c) (fun d => (congrArg Prod.snd (F.index d.1)).symm)
    (fun d e => ?_) (fun c d hd => ?_) (semD.E c)
  · rw [show semD.E c ∘ (F.ownerEquiv c).symm = semK.E _ by
      funext d
      obtain ⟨e, rfl⟩ := (F.ownerEquiv c).surjective d
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact (F.row c e).symm] at h
    exact h.mp (hc c)
  · change D.scope d.1 ⊆ D.scope e.1 ↔ (K.cell (F.map d.1)).1 ⊆ (K.cell (F.map e.1)).1
    rw [F.index, F.index]
    rfl
  exact (F.row c.1 d).symm

theorem coded_at (hc : semD.IsCoded) (c d) :
    IsCodedLabel (K.grade (F.map c)) (semK.E (F.map c) d) := by
  obtain ⟨e, rfl⟩ := (F.ownerEquiv c).surjective d
  change IsCodedLabel (K.cell _).2
    (semK.E _ (F.belowMap c e))
  have hr : semK.E _ (F.belowMap c e) = semD.E c e := F.row c e
  rw [F.index, hr]
  aesop

/-- Availability toward an inherited index is supplied inside that same
face; no witness from outside the target face is used. -/
theorem availability_at {q}
    (hq : RespectsSemantics semD (q ∘ F.map)) (z c)
    (hs : K.scope z ⊆ K.scope (F.map c)) (hg : K.grade z = K.grade (F.map c)) :
    ∃ d, K.cell d = K.cell (F.map c) ∧ q z ≤ q d := by
  obtain ⟨e, rfl⟩ := F.exhaustive z (hs.trans (by
    change (K.cell _).1 ⊆ B
    rw [F.index]
    exact D.isPlan.subset_of_mem (D.scope_mem_plan c)))
  obtain ⟨d, hd, hle⟩ := hq.availability e c (by
    change (D.cell e).1 ⊆ (D.cell c).1
    change (K.cell _).1 ⊆ (K.cell _).1 at hs
    simpa only [F.index] using hs) (by
    change (D.cell e).2 = (D.cell c).2
    change (K.cell _).2 = (K.cell _).2 at hg
    simpa only [F.index] using hg)
  exact ⟨F.map d, (F.index d).trans (hd.trans (F.index c).symm), hle⟩

include F in
/-- Every proper-target lifting clause transfers at the original cap. -/
theorem lift {CI BJ} (hB : BJ.1 ⊆ B)
    (hCI : CI ∈ Plan.gradedPlan D.plan) (hBJ : BJ ∈ Plan.gradedPlan D.plan)
    (h) (hne : CI ≠ BJ) (hb : semD.IsBountiful)
    (p q γ)
    (hp : RespectsSemanticsBelow semK CI p) (hq : RespectsSemanticsBelow semK BJ q)
    (hγ : extVisibilityReplace γ BJ.2 BJ.2 = γ)
    (hc : ∀ d, min (q (CellScheme.below.mono h d)) γ = min (p d) γ) :
    ∃ q', RespectsSemanticsBelow semK BJ q' ∧
      (∀ d, min (q' d) γ = min (q d) γ) ∧
      ∀ d, q' (CellScheme.below.mono h d) = p d := by
  let eB := F.belowEquiv BJ hB
  let eC := F.belowEquiv CI (h.1.trans hB)
  apply bountiful_of_equiv h h eB.symm eC.symm
    ?_ ?_ ?_ (hb CI BJ hCI hBJ h hne) rfl p q γ hp hq hγ hc
  · intro d
    apply eB.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (congrArg Subtype.val (eC.apply_symm_apply d)).symm
  · intro q
    exact F.respects_below_iff BJ hB q
  intro p
  exact F.respects_below_iff CI (h.1.trans hB) p

end ExactSemanticFace

end VaughtConjecture.Knight
