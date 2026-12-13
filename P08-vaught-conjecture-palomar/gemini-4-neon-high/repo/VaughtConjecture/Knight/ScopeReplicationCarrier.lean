/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.SourceLayerCarrier
public import VaughtConjecture.Knight.ExactSemanticFace
public import VaughtConjecture.Knight.AmbientGradeCharts
public import VaughtConjecture.Knight.CoatomBoundaryExtension

@[expose] public section

namespace VaughtConjecture.Knight

open AmalgamationPlan Transform Value ExtOrd

noncomputable section

namespace ScopeReplicationCarrier

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} (D : CellScheme A) (B C : Finset ι)

def Mixed (U : Finset ι) : Prop := ¬ U ⊆ B ∧ ¬ U ⊆ C

abbrev Copy := {p : (↑D.plan) × Cell D //
  p.1.1 ≠ A ∧ Mixed B C p.1.1 ∧ D.scope p.2 = A ∧ D.grade p.2 ≤ p.1.1.card}

instance : Fintype (Copy D B C) := Fintype.ofFinite _

def scheme : CellScheme A where
  plan := D.plan
  isPlan := D.isPlan
  card := D.card + Fintype.card (Copy D B C)
  cell := Fin.addCases D.cell fun i => let p := (Fintype.equivFin (Copy D B C)).symm i; (p.1.1.1, D.grade p.1.2)
  cell_mem c := Fin.addCases (fun d => by simpa only [Fin.addCases_left] using D.cell_mem d)
    (fun i => by simp only [Fin.addCases_right]; let p := (Fintype.equivFin (Copy D B C)).symm i
                 exact Plan.mem_gradedPlan.mpr ⟨p.1.1.2, D.grade_pos _, p.2.2.2.2⟩) c

def enumeration : (Cell D ⊕ Copy D B C) ≃ Cell (scheme D B C) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin (Copy D B C))).trans finSumFinEquiv

abbrev old (d : Cell D) : Cell (scheme D B C) := enumeration D B C (.inl d)
abbrev added (p : Copy D B C) : Cell (scheme D B C) := enumeration D B C (.inr p)

theorem old_index (d : Cell D) : (scheme D B C).cell (old D B C d) = D.cell d := by
  change (scheme D B C).cell (Fin.castAdd _ d) = _; unfold scheme; simp only [Fin.addCases_left]

theorem added_index (p : Copy D B C) : (scheme D B C).cell (added D B C p) = (p.1.1.1, D.grade p.1.2) := by
  change (scheme D B C).cell (Fin.natAdd D.card (Fintype.equivFin _ p)) = _
  unfold scheme; simp only [Fin.addCases_right, Equiv.symm_apply_apply]

theorem old_order : StrictMono (old D B C) := Fin.strictMono_castAdd _

theorem cases (d : Cell (scheme D B C)) : (∃ c, d = old D B C c) ∨ ∃ p, d = added D B C p := by
  obtain ⟨x, rfl⟩ := (enumeration D B C).surjective d; cases x with | inl c => exact .inl ⟨c, rfl⟩ | inr p => exact .inr ⟨p, rfl⟩

def erase (d : Cell (scheme D B C)) : Cell D :=
  match (enumeration D B C).symm d with | .inl c => c | .inr p => p.1.2

@[simp] theorem erase_old (d : Cell D) : erase D B C (old D B C d) = d := by simp only [erase, old, Equiv.symm_apply_apply]
@[simp] theorem erase_added (p : Copy D B C) : erase D B C (added D B C p) = p.1.2 := by simp only [erase, added, Equiv.symm_apply_apply]

theorem erase_grade (d : Cell (scheme D B C)) : D.grade (erase D B C d) = (scheme D B C).grade d := by
  rcases cases D B C d with ⟨c, rfl⟩ | ⟨p, rfl⟩
  · rw [erase_old]; exact (congrArg Prod.snd (old_index D B C c)).symm
  · rw [erase_added]; exact (congrArg Prod.snd (added_index D B C p)).symm

theorem erase_scope_of_ne (d : Cell (scheme D B C)) (h : D.scope (erase D B C d) ≠ A) :
    D.scope (erase D B C d) = (scheme D B C).scope d := by
  rcases cases D B C d with ⟨c, rfl⟩ | ⟨p, rfl⟩
  · rw [erase_old]; exact (congrArg Prod.fst (old_index D B C c)).symm
  · exact (h (by rw [erase_added]; exact p.2.2.2.1)).elim

theorem scope_le_erase (d : Cell (scheme D B C)) : (scheme D B C).scope d ⊆ D.scope (erase D B C d) := by
  rcases cases D B C d with ⟨c, rfl⟩ | ⟨p, rfl⟩
  · rw [erase_old]; exact (congrArg Prod.fst (old_index D B C c)).le
  · rw [erase_added, p.2.2.2.1]; exact (scheme D B C).isPlan.subset_of_mem ((scheme D B C).scope_mem_plan _)

theorem erase_le (hcover : ∀ c : Cell D, D.scope c ≠ A → D.scope c ⊆ B ∨ D.scope c ⊆ C)
    {d c : Cell (scheme D B C)} (h : GradedLe ((scheme D B C).cell d) ((scheme D B C).cell c)) :
    GradedLe (D.cell (erase D B C d)) (D.cell (erase D B C c)) := by
  refine ⟨?_, by change D.grade _ ≤ D.grade _; rw [erase_grade, erase_grade]; exact h.2⟩
  change D.scope _ ⊆ D.scope _
  by_cases hc : D.scope (erase D B C c) = A
  · rw [hc]; exact D.isPlan.subset_of_mem (D.scope_mem_plan _)
  · rw [erase_scope_of_ne D B C c hc]
    rcases cases D B C d with ⟨e, rfl⟩ | ⟨p, rfl⟩
    · simpa only [erase_old, CellScheme.scope, old_index] using h.1
    · have hs : p.1.1.1 ⊆ D.scope (erase D B C c) := by
        rw [erase_scope_of_ne D B C c hc]; simpa only [CellScheme.scope, added_index] using h.1
      exact (hcover _ hc).elim (fun hb => (p.2.2.1.1 (hs.trans hb)).elim) (fun hc' => (p.2.2.1.2 (hs.trans hc')).elim)

def oldBelow (J : Finset ι × ℕ) (d : D.below J) : (scheme D B C).below J :=
  ⟨old D B C d.1, by rw [old_index]; exact d.2⟩

def atScope (U : Finset ι) (hU : U ∈ D.plan) (hm : U = A ∨ Mixed B C U)
    (c : Cell D) (hc : D.scope c = A) (hg : D.grade c ≤ U.card) : Cell (scheme D B C) := by
  classical exact if h : U = A then old D B C c else added D B C ⟨(⟨U, hU⟩, c), h, hm.resolve_left h, hc, hg⟩

theorem atScope_index (U : Finset ι) (hU : U ∈ D.plan) (hm : U = A ∨ Mixed B C U)
    (c : Cell D) (hc : D.scope c = A) (hg : D.grade c ≤ U.card) :
    (scheme D B C).cell (atScope D B C U hU hm c hc hg) = (U, D.grade c) := by
  classical unfold atScope; split_ifs with h
  · exact (old_index D B C c).trans (Prod.ext (hc.trans h.symm) rfl)
  · exact added_index D B C _

theorem erase_atScope (U : Finset ι) (hU : U ∈ D.plan) (hm : U = A ∨ Mixed B C U)
    (c : Cell D) (hc : D.scope c = A) (hg : D.grade c ≤ U.card) :
    erase D B C (atScope D B C U hU hm c hc hg) = c := by
  classical unfold atScope; split_ifs <;> simp only [erase_old, erase_added]

end ScopeReplicationCarrier

namespace ScopeReplicationSemantics

open ScopeReplicationCarrier

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} (D : CellScheme A) (B C : Finset ι)
  (hcover : ∀ c : Cell D, D.scope c ≠ A → D.scope c ⊆ B ∨ D.scope c ⊆ C) (sem : Semantics D)

def rows : Semantics (scheme D B C) where
  E c d := sem.E (erase D B C c) ⟨erase D B C d.1, erase_le D B C hcover d.2⟩
  orderly c d := by
    change sem.E _ _ = extVisibilityReplace (sem.E _ _) ((scheme D B C).grade d.1) ((scheme D B C).grade d.1)
    rw [← erase_grade]; exact sem.orderly _ _

private theorem inherited_row (c : Cell D) (d : D.below (D.cell c)) :
    (rows D B C hcover sem).E (old D B C c) ⟨old D B C d.1, by rw [old_index, old_index]; exact d.2⟩ = sem.E c d :=
  sem.E_congr (erase_old D B C c) (erase_old D B C d.1)

theorem duplicateBelow_respects {J K : Finset ι × ℕ}
    (hdom : ∀ d : (scheme D B C).below J, GradedLe (D.cell (erase D B C d.1)) K)
    {p : D.below K → ExtOrd} (hp : RespectsSemanticsBelow sem K p) :
    RespectsSemanticsBelow (rows D B C hcover sem) J (fun d => p ⟨erase D B C d.1, hdom d⟩) where
  orderly d := by
    change p _ = extVisibilityReplace (p _) ((scheme D B C).grade d.1) ((scheme D B C).grade d.1)
    rw [← erase_grade]; exact hp.orderly _
  locality c := transformsTo_congr (funext fun d => erase_grade D B C d.1) rfl rfl
    ((hp.locality ⟨erase D B C c.1, hdom c⟩).reindex fun (d : (scheme D B C).below ((scheme D B C).cell c.1)) =>
      ⟨erase D B C d.1, erase_le D B C hcover d.2⟩)
  availability c t hs hg := by
    have he := erase_le D B C hcover (d := c.1) (c := t.1) ⟨hs, hg.le⟩
    obtain ⟨w, hw, hle⟩ := hp.availability ⟨erase D B C c.1, hdom c⟩ ⟨erase D B C t.1, hdom t⟩
      he.1 (by rw [erase_grade, erase_grade]; exact hg)
    obtain ⟨z, hz, hez⟩ : ∃ z, (scheme D B C).cell z = (scheme D B C).cell t.1 ∧ erase D B C z = w.1 := by
      by_cases ht : D.scope (erase D B C t.1) = A
      · have hm : (scheme D B C).scope t.1 = A ∨ Mixed B C ((scheme D B C).scope t.1) := by
          rcases cases D B C t.1 with ⟨e, he⟩ | ⟨q, hq⟩
          · exact .inl ((congrArg Prod.fst (he ▸ old_index D B C e)).trans (by rw [he, erase_old] at ht; exact ht))
          · exact .inr (by simpa only [hq, CellScheme.scope, added_index] using q.2.2.1)
        have hwg : D.grade w.1 = (scheme D B C).grade t.1 := (congrArg Prod.snd hw).trans (erase_grade D B C t.1)
        exact ⟨atScope D B C ((scheme D B C).scope t.1) ((scheme D B C).scope_mem_plan t.1) hm w.1
          ((congrArg Prod.fst hw).trans ht) (hwg ▸ (scheme D B C).grade_le_card_scope t.1),
          (atScope_index ..).trans (by rw [hwg]; rfl), erase_atScope ..⟩
      · exact ⟨old D B C w.1, (old_index D B C w.1).trans (hw.trans (Prod.ext (erase_scope_of_ne D B C t.1 ht) (erase_grade D B C t.1))),
          erase_old D B C w.1⟩
    exact ⟨⟨z, hz ▸ t.2⟩, hz, by simpa only [show (⟨erase D B C z, hdom ⟨z, hz ▸ t.2⟩⟩ : D.below K) = w from Subtype.ext hez] using hle⟩

theorem consistent (hc : sem.IsConsistent) : (rows D B C hcover sem).IsConsistent := fun c =>
  duplicateBelow_respects D B C hcover sem (fun d => erase_le D B C hcover d.2) (hc (erase D B C c))

private theorem restrict_respects {J : Finset ι × ℕ} {p : (scheme D B C).below J → ExtOrd}
    (hp : RespectsSemanticsBelow (rows D B C hcover sem) J p) :
    RespectsSemanticsBelow sem J (p ∘ oldBelow D B C J) where
  orderly d := by simpa only [Function.comp_apply, CellScheme.grade, oldBelow, old_index] using hp.orderly (oldBelow D B C J d)
  locality c := transformsTo_congr (funext fun d => congrArg Prod.snd (old_index D B C d.1))
    (funext fun d => inherited_row D B C hcover sem c.1 d) rfl
    ((hp.locality (oldBelow D B C J c)).reindex fun d : D.below (D.cell c.1) =>
      ⟨old D B C d.1, by change GradedLe ((scheme D B C).cell (old D B C d.1)) ((scheme D B C).cell (old D B C c.1)); rw [old_index, old_index]; exact d.2⟩)
  availability c t hs hg := by
    obtain ⟨w, hw, hle⟩ := hp.availability (oldBelow D B C J c) (oldBelow D B C J t)
      (by simpa only [CellScheme.scope, oldBelow, old_index] using hs)
      (by simpa only [CellScheme.grade, oldBelow, old_index] using hg)
    obtain ⟨z, hz⟩ : ∃ z, old D B C z = w.1 := by
      rcases cases D B C w.1 with ⟨z, hz⟩ | ⟨q, hq⟩
      · exact ⟨z, hz.symm⟩
      · have hs' : q.1.1.1 = D.scope t.1 := (congrArg Prod.fst (hq ▸ added_index D B C q)).symm.trans
          (congrArg Prod.fst (hw.trans (old_index D B C t.1)))
        by_cases ht : D.scope t.1 = A
        · exact (q.2.1 (hs'.trans ht)).elim
        · exact (hcover t.1 ht).elim (fun hb => (q.2.2.1.1 (hs' ▸ hb)).elim) (fun hc' => (q.2.2.1.2 (hs' ▸ hc')).elim)
    have hzJ : GradedLe (D.cell z) J := by rw [← old_index D B C z, hz]; exact w.2
    exact ⟨⟨z, hzJ⟩, (old_index D B C z).symm.trans (hz ▸ hw.trans (old_index D B C t.1)),
      by change p (oldBelow D B C J c) ≤ p (oldBelow D B C J ⟨z, hzJ⟩); rwa [show oldBelow D B C J ⟨z, hzJ⟩ = w from Subtype.ext hz]⟩

theorem copy_eq {J : Finset ι × ℕ} {p : (scheme D B C).below J → ExtOrd}
    (hp : RespectsSemanticsBelow (rows D B C hcover sem) J p) (a b : (scheme D B C).below J)
    (hs : (scheme D B C).scope a.1 ⊆ (scheme D B C).scope b.1) (he : erase D B C a.1 = erase D B C b.1) : p a = p b := by
  have hg : (scheme D B C).grade a.1 = (scheme D B C).grade b.1 :=
    (erase_grade D B C a.1).symm.trans ((congrArg D.grade he).trans (erase_grade D B C b.1))
  obtain ⟨w, hi, ha, hb⟩ : ∃ w : (scheme D B C).below J,
      (scheme D B C).cell w.1 = (scheme D B C).cell b.1 ∧ p a ≤ p w ∧ p b ≤ p w := by
    rcases le_total (p a) (p b) with h | h
    · exact ⟨b, rfl, h, le_rfl⟩
    · obtain ⟨w, hi, hv⟩ := hp.availability a b hs hg; exact ⟨w, hi, hv, h.trans hv⟩
  let da : (scheme D B C).below ((scheme D B C).cell w.1) := ⟨a.1, hi ▸ (show GradedLe _ _ from ⟨hs, hg.le⟩)⟩
  let db : (scheme D B C).below ((scheme D B C).cell w.1) := ⟨b.1, hi ▸ GradedLe.refl _⟩
  obtain ⟨g, σ, _, _, _, _, _, hread⟩ := hp.locality w
  have hrow : (rows D B C hcover sem).E w.1 da = (rows D B C hcover sem).E w.1 db := sem.E_congr rfl he
  have hval : min (p a) (p w) = min (p b) (p w) := (hread da).trans (by dsimp only; rw [hrow, hg]; exact (hread db).symm)
  simpa only [min_eq_left ha, min_eq_left hb] using hval

def face {T : Finset ι} {E : CellScheme T} {semE : Semantics E}
    (F : ExactSemanticFace semE sem) (hT : T ⊆ B ∨ T ⊆ C) : ExactSemanticFace semE (rows D B C hcover sem) where
  map := F.map.trans ⟨old D B C, (old_order D B C).injective⟩
  index d := (old_index D B C (F.map d)).trans (F.index d)
  exhaustive z hz := by
    rcases cases D B C z with ⟨d, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨e, he⟩ := F.exhaustive d (by simpa only [CellScheme.scope, old_index] using hz)
      exact ⟨e, congrArg (old D B C) he⟩
    · have hs : p.1.1.1 ⊆ T := by simpa only [CellScheme.scope, added_index] using hz
      exact (hT.elim (fun h => p.2.2.1.1 (hs.trans h)) (fun h => p.2.2.1.2 (hs.trans h))).elim
  row c d := (sem.E_congr (erase_old D B C (F.map c)) (erase_old D B C (F.map d.1))).trans (F.row c d)

end ScopeReplicationSemantics

namespace ScopeReplicationCharts
open ScopeReplicationCarrier

theorem erase_index {ι : Type*} [DecidableEq ι] {A : Finset ι} (D : CellScheme A) (B C : Finset ι)
    (hcover : ∀ c : Cell D, D.scope c ≠ A → D.scope c ⊆ B ∨ D.scope c ⊆ C)
    {U : Finset ι} {j : ℕ} (hm : U = A ∨ Mixed B C U)
    (c : Cell (scheme D B C)) (hc : (scheme D B C).cell c = (U, j)) : D.cell (erase D B C c) = (A, j) := by
  have h2 : (scheme D B C).grade c = j := congrArg Prod.snd hc
  refine Prod.ext ?_ ((erase_grade D B C c).trans h2)
  by_contra hne
  have hs : D.scope (erase D B C c) = U := (erase_scope_of_ne D B C c hne).trans (congrArg Prod.fst hc)
  rcases hm with rfl | hm
  · exact hne hs
  · exact (hcover _ hne).elim (fun hb => hm.1 (hs ▸ hb)) (fun hc' => hm.2 (hs ▸ hc'))

end ScopeReplicationCharts

namespace ScopeReplicationRestriction
open ScopeReplicationCarrier ScopeReplicationSemantics

theorem auxiliary_eq {ι : Type*} [DecidableEq ι] {A : Finset ι} (D : CellScheme A) (B C : Finset ι)
    (hcover : ∀ c : Cell D, D.scope c ≠ A → D.scope c ⊆ B ∨ D.scope c ⊆ C) (sem : Semantics D)
    {U V : Finset ι} {j : ℕ} (hU : U ∈ D.plan) (hmU : U = A ∨ Mixed B C U) (hjU : j ≤ U.card)
    (hV : V ∈ D.plan) (hmV : V = A ∨ Mixed B C V) (hjV : j ≤ V.card) (hUV : U ⊆ V)
    {p q : (scheme D B C).below (V, j) → ExtOrd}
    (hp : RespectsSemanticsBelow (rows D B C hcover sem) (V, j) p)
    (hq : RespectsSemanticsBelow (rows D B C hcover sem) (V, j) q)
    (hag : ∀ d : (scheme D B C).below (U, j),
      p (CellScheme.below.mono (show GradedLe (U, j) (V, j) from ⟨hUV, le_rfl⟩) d) =
      q (CellScheme.below.mono (show GradedLe (U, j) (V, j) from ⟨hUV, le_rfl⟩) d))
    (z : (scheme D B C).below (V, j)) (hz : D.scope (erase D B C z.1) = A) : p z = q z := by
  have hg : D.grade (erase D B C z.1) ≤ j := (erase_grade D B C z.1).le.trans z.2.2
  let u : (scheme D B C).below (U, j) := ⟨atScope D B C U hU hmU (erase D B C z.1) hz (hg.trans hjU),
    atScope_index D B C U hU hmU (erase D B C z.1) hz (hg.trans hjU) ▸ ⟨le_rfl, hg⟩⟩
  let v : (scheme D B C).below (V, j) := ⟨atScope D B C V hV hmV (erase D B C z.1) hz (hg.trans hjV),
    atScope_index D B C V hV hmV (erase D B C z.1) hz (hg.trans hjV) ▸ ⟨le_rfl, hg⟩⟩
  let u' := CellScheme.below.mono (D := scheme D B C) (show GradedLe (U, j) (V, j) from ⟨hUV, le_rfl⟩) u
  have huI : (scheme D B C).cell u'.1 = (U, D.grade (erase D B C z.1)) := atScope_index D B C U hU hmU _ hz (hg.trans hjU)
  have hvI : (scheme D B C).cell v.1 = (V, D.grade (erase D B C z.1)) := atScope_index D B C V hV hmV _ hz (hg.trans hjV)
  have hzv {r} (hr : RespectsSemanticsBelow (rows D B C hcover sem) (V, j) r) : r z = r u' :=
    (copy_eq D B C hcover sem hr z v
      (by change (scheme D B C).scope z.1 ⊆ ((scheme D B C).cell v.1).1; rw [hvI]; exact z.2.1)
      (erase_atScope D B C V hV hmV _ hz (hg.trans hjV)).symm).trans
    (copy_eq D B C hcover sem hr u' v
      (by change ((scheme D B C).cell u'.1).1 ⊆ ((scheme D B C).cell v.1).1; rw [huI, hvI]; exact hUV)
      ((erase_atScope D B C U hU hmU _ hz (hg.trans hjU)).trans (erase_atScope D B C V hV hmV _ hz (hg.trans hjV)).symm)).symm
  exact (hzv hp).trans ((hag u).trans (hzv hq).symm)

end ScopeReplicationRestriction

namespace ScopeReplicationLifting
open ScopeReplicationCarrier ScopeReplicationSemantics CoatomBoundaryExtension

theorem lift_to_full {ι : Type*} [DecidableEq ι] {A : Finset ι} (D : CellScheme A) (B C : Finset ι)
    (hcover : ∀ c : Cell D, D.scope c ≠ A → D.scope c ⊆ B ∨ D.scope c ⊆ C) (sem : Semantics D)
    {I : Finset ι × ℕ} {j : ℕ} (h : GradedLe I (A, j)) (hside : I.1 ⊆ B ∨ I.1 ⊆ C) (hl : CappedLift sem h) :
    CappedLift (rows D B C hcover sem) h := by
  intro p q γ hp hq hγ hag
  let fe (d : (scheme D B C).below (A, j)) : D.below (A, j) :=
    ⟨erase D B C d.1, D.isPlan.subset_of_mem (D.scope_mem_plan _), (erase_grade D B C d.1).le.trans d.2.2⟩
  obtain ⟨r, hr, hcap, hread⟩ := hl (p ∘ oldBelow D B C I) (q ∘ oldBelow D B C (A, j)) γ
    (ScopeReplicationSemantics.restrict_respects D B C hcover sem hp)
    (ScopeReplicationSemantics.restrict_respects D B C hcover sem hq) hγ (fun d => hag (oldBelow D B C I d))
  refine ⟨r ∘ fe, duplicateBelow_respects D B C hcover sem (fun d => (fe d).2) hr, fun d => ?_, fun d => ?_⟩
  · have hqeq : q (oldBelow D B C (A, j) (fe d)) = q d :=
      (copy_eq D B C hcover sem hq d (oldBelow D B C (A, j) (fe d))
        (by simpa only [CellScheme.scope, oldBelow, old_index] using scope_le_erase D B C d.1)
        (erase_old D B C (erase D B C d.1)).symm).symm
    exact (hcap (fe d)).trans (congrArg (fun x => min x γ) hqeq)
  · rcases cases D B C d.1 with ⟨c, hc⟩ | ⟨a, ha⟩
    · have hcI : GradedLe (D.cell c) I := by rw [← old_index D B C c, ← hc]; exact d.2
      have he : oldBelow D B C I ⟨c, hcI⟩ = d := Subtype.ext hc.symm
      rw [← he]
      exact (congrArg r (Subtype.ext (erase_old D B C c))).trans (hread ⟨c, hcI⟩)
    · have hs : a.1.1.1 ⊆ I.1 := by simpa only [ha, added_index] using d.2.1
      exact (hside.elim (fun hb => a.2.2.1.1 (hs.trans hb)) (fun hc => a.2.2.1.2 (hs.trans hc))).elim

end ScopeReplicationLifting

end
end VaughtConjecture.Knight
