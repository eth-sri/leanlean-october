/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PaddedSource
public import VaughtConjecture.Knight.GrowthPreactivation
public import VaughtConjecture.Knight.GrowthFiniteReflection

/-! # The free source of a donor boundary: pairs of lawful labellings of the two faces -/

@[expose] public section

namespace VaughtConjecture.Knight
open Transform Value ExtOrd AmalgamationPlan SharpWitnessComposition
noncomputable section

namespace SemSchemeBoundaryInput
variable {m n : ℕ} (D : SemScheme n) (F : SemScheme m) (f : Fin m ↪ Fin n)
  (hv : Finset.univ.image f ∈ D.scheme.plan) (hf : D.restrictFace f hv = F)

/-- The lower sets of an installed face. -/
def faceBelow (j) :
    F.scheme.below (Finset.univ, j) ≃ D.scheme.below (Finset.univ.image f, j) := by
  subst F
  exact CellScheme.restrictFace.belowEquiv D.scheme f hv rfl

theorem faceBelow_val (j d) : (faceBelow D F f hv hf j d).1 = faceMap D F f hv hf d.1 := by
  aesop

theorem faceBelow_respects (j r) :
    RespectsSemanticsBelow D.rows _ r ↔
      RespectsSemanticsBelow F.rows _ fun d => r (faceBelow D F f hv hf j d) := by
  subst F
  exact ⟨fun h => h.restrictFace rfl, fun h => (funext fun d => congrArg r (Equiv.apply_symm_apply _ d) : _ = r) ▸ h.of_restrictFace rfl⟩

theorem faceMap_grade (d) :
    D.scheme.grade (faceMap D F f hv hf d) = F.scheme.grade d :=
  by aesop

theorem faceMap_eq (d) : faceMap D F f hv hf d =
    CellScheme.restrictFace.toCell D.scheme f hv (SemScheme.castCell hf.symm d) := by
  aesop

/-- The identification of a common face carries each occurrence to the other occurrence. -/
theorem commonFace_faceMap {l} (E) (g : Fin m ↪ Fin (l + 1))
    (hw hg) {j} (i a) (ha : a.1 = faceMap E F g hw hg i) :
    (CappedDonor.commonFace g hw hg f hv hf j a).1 = faceMap D F f hv hf i := by
  rw [CappedDonor.commonFace_val, faceMap_eq]
  exact congrArg (fun x => CellScheme.restrictFace.toCell D.scheme f hv
    _) ((congrArg _
      (CellScheme.restrictFace.toCell_injective E.scheme g hw
        ((CellScheme.restrictFace.toCell_belowEquiv_symm_val E.scheme g hw
          (BJ' := (Finset.univ, j)) rfl a).trans
            (ha.trans (faceMap_eq E F g hw hg i))))).trans rfl)

/-- A lawful labelling of a face extends over a lawful labelling of the ambient scheme that it
agrees with below a visible cap. -/
theorem extend_face {j γ} {v : Cell D.scheme → ExtOrd} {t : Cell F.scheme → ExtOrd}
    (hD : RespectsSemanticsBelow D.rows (Finset.univ, j) fun d => v d.1)
    (hF : RespectsSemanticsBelow F.rows (Finset.univ, j) fun d => t d.1) (hγ : SelfVis j γ)
    (hag : ∀ i, min (v (faceMap D F f hv hf i)) γ = min (t i) γ)
    (hfut : ∀ i, j < F.scheme.grade i → v (faceMap D F f hv hf i) = t i) :
    ∃ q : Cell D.scheme → ExtOrd, RespectsSemanticsBelow D.rows (Finset.univ, j) (fun d => q d.1) ∧
      (∀ i, q (faceMap D F f hv hf i) = t i) ∧ (∀ d, min (q d) γ = min (v d) γ) ∧
      ((∀ d, SelfVis 1 (v d)) → ∀ d, SelfVis 1 (q d)) := by
  obtain ⟨q, hq, hcap, hread⟩ := Growth.extend_cutoff D.bountiful hv
    (p := fun d => t ((faceBelow D F f hv hf j).symm d).1)
    (by grind [faceBelow_respects])
    hD hγ fun d => by
      obtain ⟨i, rfl⟩ := (faceBelow D F f hv hf j).surjective d
      rw [Equiv.symm_apply_apply, ← hag, ← faceBelow_val]; rfl
  refine ⟨Growth.complete v q, Growth.complete_lawful v hq, fun i => ?_, Growth.complete_caps v hcap,
    by grind [Growth.complete_visible]⟩
  by_cases hi : F.scheme.grade i ≤ j
  · let d : F.scheme.below (Finset.univ, j) := ⟨i, Finset.subset_univ _, hi⟩
    exact ((congrArg _ (faceBelow_val D F f hv hf j d)).symm.trans
      (Growth.complete_present v q ⟨_, Finset.subset_univ _, (faceBelow D F f hv hf j d).2.2⟩)).trans
        ((hread _).trans
        (by grind))
  grind [Growth.complete_future, faceMap_grade]

/-- Repair of one labelling of an amalgam transfers to the other through the common face. -/
theorem transfer {l} (E) (g : Fin m ↪ Fin l)
    (hw hg) {j γ u} {v : Cell D.scheme → ExtOrd}
    {p}
    (hs : ∀ i, u (faceMap E F g hw hg i) = v (faceMap D F f hv hf i))
    (hp : RespectsSemanticsBelow E.rows (Finset.univ, j) p)
    (hD : RespectsSemanticsBelow D.rows (Finset.univ, j) fun d => v d.1) (hγ : SelfVis j γ)
    (hag : ∀ d, min (p d) γ = min (u d.1) γ) :
    ∃ q : Cell D.scheme → ExtOrd, RespectsSemanticsBelow D.rows (Finset.univ, j) (fun d => q d.1) ∧
      (∀ i, q (faceMap D F f hv hf i) = Growth.complete u p (faceMap E F g hw hg i)) ∧
      (∀ d, min (q d) γ = min (v d) γ) ∧ ((∀ d, SelfVis 1 (v d)) → ∀ d, SelfVis 1 (q d)) := by
  refine extend_face D F f hv hf hD ?_ hγ
    (by grind [Growth.complete_caps])
    (by grind [Growth.complete_future, faceMap_grade])
  simp [← faceBelow_val]
  exact (faceBelow_respects E F g hw hg j fun d => Growth.complete u p d.1).mp
    ((Growth.complete_lawful u hp).mono (by grind [GradedLe]))

end SemSchemeBoundaryInput

namespace FreeSource
open Padded SemSchemeBoundaryInput
variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m n J)

/-- Pairs of lawful labellings agreeing on the common face. -/
structure Lawful (j) (S : Cell I.left.scheme ⊕ Cell I.right.scheme → ExtOrd) : Prop where
  left : RespectsSemanticsBelow I.left.rows (Finset.univ, j) fun d => S (.inl d.1)
  right : RespectsSemanticsBelow I.right.rows (Finset.univ, j) fun d => S (.inr d.1)
  shared : ∀ d, S (.inl (I.shared.f d)) = S (.inr (I.shared.g d))
  visible : ∀ f, SelfVis 1 (S f)

@[reducible] def source : Padded.Source I where
  Field := Cell I.left.scheme ⊕ Cell I.right.scheme
  field := pairField I Sum.inl Sum.inr
  Adm := Lawful I
  zero _ := ⟨respectsBelow_bot .., respectsBelow_bot .., by simp, by aesop⟩
  visible _ h := h.visible
  down {i j _} _ hij h :=
    have hle {k} : GradedLe (Finset.univ, i) (Finset.univ, j) := ⟨le_rfl, hij⟩
    ⟨h.left.mono hle, h.right.mono hle, h.shared, h.visible⟩
  map hj h hσ hb := ⟨map_respects_of_bottom_reflection h.left (fun d => d.2.2)
      (boundedMap_of_witness hσ) (by grind [hσ.bot]),
    map_respects_of_bottom_reflection h.right (fun d => d.2.2) (boundedMap_of_witness hσ)
      (by grind [hσ.bot]), fun d => congrArg _ (h.shared d),
    fun f => CappedDonor.Ref.selfVis_map hσ hj (h.visible f)⟩
  lawful h := pairField_lawful I Sum.inl Sum.inr h.shared (by omega) (by omega) h.left h.right

theorem covered (hB : B ⊂ A) (hC : C ⊂ A) : (source I).Covered := by
  rintro S (h | h)
  · refine ⟨{
      toFace := .left I hB
      cut := fun j => j
      cut_le := by omega
      le_cut := by omega
      cut_mono := fun _ _ => id
      lawful := fun h => respects_congr (Lawful.left h) fun d => pairField_left I Sum.inl Sum.inr _ d.1
      repair := ?_ }, h, .inl le_rfl⟩
    rintro j S - hS (p ) hp γ hγ hag
    have hag' (d ) := (hag d).trans (congrArg (min · γ) (pairField_left I Sum.inl Sum.inr S d.1))
    obtain ⟨v, hv, hr, hc, hvis⟩ := transfer I.right I.common I.commonRight I.visibleRight
      I.faceRight I.left I.commonLeft I.visibleLeft I.faceLeft (u := fun d => S _)
      (v := fun d => S _) hS.shared hp hS.right hγ hag'
    let u := Growth.complete (fun d => S (.inl d)) p
    exact ⟨Sum.elim u v, ⟨Growth.complete_lawful (fun d => S _) hp, hv, fun i => (hr i).symm, by
      rintro (d | d)
      exacts [Growth.complete_visible _ (fun d => hS.visible _) hp d, hvis (fun d => hS.visible _) d]⟩,
      fun d => (pairField_left I Sum.inl Sum.inr _ d.1).trans (Growth.complete_present (fun d => S _) p d), by
      rintro (d | d)
      exacts [Growth.complete_caps (fun d => S _) hag' d, hc d]⟩
  · refine ⟨{
      toFace := .right I hC
      cut := fun j => j
      cut_le := by omega
      le_cut := by omega
      cut_mono := fun _ _ => id
      lawful := fun h => respects_congr (Lawful.right h) fun d =>
        pairField_right I Sum.inl Sum.inr h.shared d.1
      repair := ?_ }, h, .inr le_rfl⟩
    rintro j S - hS (p ) hp γ hγ hag
    have hag' (d ) := (hag d).trans
      (congrArg (min · γ) (pairField_right I Sum.inl Sum.inr hS.shared d.1))
    obtain ⟨v, hv, hr, hc, hvis⟩ := transfer I.left I.common I.commonLeft I.visibleLeft
      I.faceLeft I.right I.commonRight I.visibleRight I.faceRight (u := fun d => S _)
      (v := fun d => S _) (fun i => (hS.shared i).symm) hp hS.left hγ hag'
    let u := Growth.complete (fun d => S (.inr d)) p
    exact ⟨Sum.elim v u, ⟨hv, Growth.complete_lawful (fun d => S _) hp, hr, by
      rintro (d | d)
      exacts [hvis (fun d => hS.visible _) d, Growth.complete_visible _ (fun d => hS.visible _) hp d]⟩,
      fun d => (pairField_right I Sum.inl Sum.inr hr d.1).trans
        (Growth.complete_present (fun d => S _) p d), by
      rintro (d | d)
      exacts [hc d, Growth.complete_caps (fun d => S _) hag' d]⟩

end FreeSource
end
end VaughtConjecture.Knight
