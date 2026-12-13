/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GradeCutLayerRows
public import VaughtConjecture.Knight.CanonicalCoatomBountiful
public import VaughtConjecture.Knight.SourcePrefixLayer

@[expose] public section

namespace VaughtConjecture.Knight
open Transform Value ExtOrd SourcePrefixRows SourcePrefixLayer PairedSlotEncoding PairedSlotComparison
open CoatomBoundaryExtension AmalgamationPlan CanonicalCodingSupport SourceLayerCarrier
noncomputable section

namespace CanonicalPairLocalSections
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
variable (sem : Semantics D)

abbrev boundary := GradeCutBoundary.scheme D 2
abbrev boundaryRows := GradeCutBoundary.rows D 2 sem
abbrev firstProfiles := CanonicalGradeCutSections.Profiles (boundaryRows sem) 1
abbrev secondProfiles := CanonicalFieldLayer.Profile (boundaryRows sem) 2 (Cell (boundary (D := D))) id

variable (hA : 2 ≤ A.card)

abbrev one_le := (by decide : 1 ≤ 2).trans hA
abbrev lower := SourceLayerCarrier.scheme D (firstProfiles sem) 1 (by decide) (one_le hA)
abbrev carrier := SourceLayerCarrier.scheme (lower sem hA) (secondProfiles sem) 2 (by decide) hA
abbrev small := CanonicalMixedGradeLayers.scheme (boundaryRows sem) 1 (by decide) (one_le hA) 2 (by decide) hA

def occEquiv : ((Cell D ⊕ firstProfiles sem) ⊕ secondProfiles sem) ≃ Cell (carrier sem hA) :=
  (Equiv.sumCongr (enumeration D (firstProfiles sem) 1 (by decide) (one_le hA)) (Equiv.refl _)).trans
    (enumeration (lower sem hA) (secondProfiles sem) 2 (by decide) hA)

def smallOccEquiv : ((Cell (boundary (D := D)) ⊕ firstProfiles sem) ⊕ secondProfiles sem) ≃ Cell (small sem hA) :=
  (Equiv.sumCongr (enumeration (boundary (D := D)) (firstProfiles sem) 1 (by decide) (one_le hA)) (Equiv.refl _)).trans
    (enumeration _ (secondProfiles sem) 2 (by decide) hA)

abbrev cell (x : (Cell D ⊕ firstProfiles sem) ⊕ secondProfiles sem) := occEquiv sem hA x
abbrev original (d : Cell D) := cell sem hA (.inl (.inl d))

def idx : (Cell D ⊕ firstProfiles sem) ⊕ secondProfiles sem → Finset ι × ℕ
  | .inl (.inl d) => D.cell d
  | .inl (.inr _) => (A, 1)
  | .inr _ => (A, 2)

def smallIdx : (Cell (boundary (D := D)) ⊕ firstProfiles sem) ⊕ secondProfiles sem → Finset ι × ℕ
  | .inl (.inl d) => (boundary (D := D)).cell d
  | .inl (.inr _) => (A, 1)
  | .inr _ => (A, 2)

theorem cell_idx (x) : (carrier sem hA).cell (cell sem hA x) = idx sem x := by
  rcases x with (d | q) | r
  · change (carrier sem hA).cell (toCell _ _ 2 _ hA (.inl (toCell D _ 1 _ _ (.inl d)))) = D.cell d
    simp only [cell_toCell, index]
  · change (carrier sem hA).cell (toCell _ _ 2 _ hA (.inl (toCell D _ 1 _ _ (.inr q)))) = (A, 1)
    simp only [cell_toCell, index]
  · exact cell_toCell _ _ 2 _ hA (.inr r)

theorem smallCell_idx (x) : (small sem hA).cell (smallOccEquiv sem hA x) = smallIdx sem x := by
  rcases x with (d | q) | r
  · change (small sem hA).cell (toCell _ _ 2 _ hA (.inl (toCell _ _ 1 _ _ (.inl d)))) = (boundary (D := D)).cell d
    simp only [cell_toCell, index]
  · change (small sem hA).cell (toCell _ _ 2 _ hA (.inl (toCell _ _ 1 _ _ (.inr q)))) = (A, 1)
    simp only [cell_toCell, index]
  · exact cell_toCell _ _ 2 _ hA (.inr r)

def embed (d : Cell (small sem hA)) : Cell (carrier sem hA) :=
  cell sem hA (Sum.map (Sum.map (GradeCutBoundary.toCell D 2) id) id ((smallOccEquiv sem hA).symm d))

theorem embed_cell (x) : embed sem hA (smallOccEquiv sem hA x) =
    cell sem hA (Sum.map (Sum.map (GradeCutBoundary.toCell D 2) id) id x) := by
  simp only [embed, Equiv.symm_apply_apply]

theorem embed_index (d : Cell (small sem hA)) : (carrier sem hA).cell (embed sem hA d) = (small sem hA).cell d := by
  obtain ⟨x, rfl⟩ := (smallOccEquiv sem hA).surjective d
  rw [embed_cell, cell_idx, smallCell_idx]; rcases x with (d | q) | r <;> rfl

theorem embed_injective : Function.Injective (embed sem hA) := fun _ _ h =>
  (smallOccEquiv sem hA).symm.injective <|
    (Sum.map_injective.mpr ⟨Sum.map_injective.mpr ⟨(GradeCutBoundary.toCell D 2).injective, Function.injective_id⟩,
      Function.injective_id⟩) ((occEquiv sem hA).injective h)

theorem exhaustive (d : Cell (carrier sem hA)) (hd : (carrier sem hA).grade d ≤ 2) :
    ∃ c, embed sem hA c = d := by
  obtain ⟨x, rfl⟩ := (occEquiv sem hA).surjective d
  change (carrier sem hA).grade (cell sem hA x) ≤ 2 at hd
  rw [CellScheme.grade, cell_idx] at hd
  rcases x with (d | q) | r
  · obtain ⟨c, hc⟩ := GradeCutBoundary.exhaustive D 2 hd
    refine ⟨smallOccEquiv sem hA (.inl (.inl c)), ?_⟩
    rw [embed_cell]; change cell sem hA (.inl (.inl (GradeCutBoundary.toCell D 2 c))) = _; rw [hc]
  · exact ⟨smallOccEquiv sem hA (.inl (.inr q)), embed_cell sem hA _⟩
  · exact ⟨smallOccEquiv sem hA (.inr r), embed_cell sem hA _⟩

def belowEquiv (BJ : Finset ι × ℕ) (hBJ : BJ.2 ≤ 2) : (small sem hA).below BJ ≃ (carrier sem hA).below BJ :=
  Equiv.ofBijective (fun d => ⟨embed sem hA d.1, by simpa only [embed_index] using d.2⟩) ⟨
    fun _ _ h => Subtype.ext (embed_injective sem hA (congrArg Subtype.val h)),
    fun d => let ⟨c, hc⟩ := exhaustive sem hA d.1 (d.2.2.trans hBJ)
      ⟨⟨c, by simpa only [← embed_index sem hA c, hc] using d.2⟩, Subtype.ext hc⟩⟩

def properEquiv (BJ : Finset ι × ℕ) (hB : ¬ A ⊆ BJ.1) : D.below BJ ≃ (carrier sem hA).below BJ :=
  (GradeCutLayerCarrier.properEquiv D (firstProfiles sem) 1 (by decide) (one_le hA) BJ hB).trans
    (GradeCutLayerCarrier.properEquiv (lower sem hA) (secondProfiles sem) 2 (by decide) hA BJ hB)

theorem small_grade (d : Cell (small sem hA)) : (small sem hA).grade d ≤ 2 := by
  obtain ⟨x, rfl⟩ := (smallOccEquiv sem hA).surjective d
  rw [CellScheme.grade, smallCell_idx]
  rcases x with (d | _) | _
  · exact GradeCutBoundary.grade_bound D 2 d
  · exact (by decide : 1 ≤ 2)
  · exact le_rfl

variable (hp : ∀ d : Cell D, D.scope d ≠ A)

abbrev smallRows := CanonicalMixedGradeLayers.rows (boundaryRows sem) 1 (by decide) (one_le hA)
  (GradeCutBoundary.proper D 2 hp) 2 (GradeCutBoundary.grade_bound D 2) (by decide) hA (by decide)

def ownerEquiv (c : Cell D) := properEquiv sem hA (D.cell c) (GradeCutLayerRows.proper_scope D hp c)

def liftedRow (c : Cell (small sem hA)) : (carrier sem hA).below ((small sem hA).cell c) → ExtOrd :=
  (smallRows sem hA hp).E c ∘ (belowEquiv sem hA _ (small_grade sem hA c)).symm

theorem liftedRow_orderly (c : Cell (small sem hA)) (d : (carrier sem hA).below ((small sem hA).cell c)) :
    SelfVis ((carrier sem hA).grade d.1) (liftedRow sem hA hp c d) := by
  let e := belowEquiv sem hA _ (small_grade sem hA c)
  have he := congrArg Subtype.val (e.apply_symm_apply d)
  change embed sem hA (e.symm d).1 = d.1 at he
  have hg := congrArg Prod.snd (embed_index sem hA (e.symm d).1); rw [he] at hg
  change (carrier sem hA).grade d.1 = (small sem hA).grade (e.symm d).1 at hg
  rw [hg]; exact ((smallRows sem hA hp).orderly c (e.symm d)).symm

def rowAt (x : (Cell D ⊕ firstProfiles sem) ⊕ secondProfiles sem) : (carrier sem hA).below (idx sem x) → ExtOrd :=
  match x with
  | .inl (.inl c) => sem.E c ∘ (ownerEquiv sem hA hp c).symm
  | .inl (.inr q) => fun d => liftedRow sem hA hp (smallOccEquiv sem hA (.inl (.inr q)))
      ⟨d.1, by simpa only [smallCell_idx, smallIdx, idx] using d.2⟩
  | .inr r => fun d => liftedRow sem hA hp (smallOccEquiv sem hA (.inr r))
      ⟨d.1, by simpa only [smallCell_idx, smallIdx, idx] using d.2⟩

theorem rowAt_orderly (x) (d : (carrier sem hA).below (idx sem x)) :
    SelfVis ((carrier sem hA).grade d.1) (rowAt sem hA hp x d) := by
  rcases x with (c | q) | r
  · let e := ownerEquiv sem hA hp c
    have he := congrArg Subtype.val (e.apply_symm_apply d)
    change original sem hA (e.symm d).1 = d.1 at he
    have hg := congrArg Prod.snd (cell_idx sem hA (.inl (.inl (e.symm d).1)))
    change (carrier sem hA).grade (original sem hA (e.symm d).1) = D.grade (e.symm d).1 at hg
    rw [he] at hg; rw [hg]; exact (sem.orderly c (e.symm d)).symm
  · dsimp only [rowAt]; exact liftedRow_orderly sem hA hp (smallOccEquiv sem hA (.inl (.inr q))) _
  · dsimp only [rowAt]; exact liftedRow_orderly sem hA hp (smallOccEquiv sem hA (.inr r)) _

def semantics : Semantics (carrier sem hA) where
  E c d := rowAt sem hA hp ((occEquiv sem hA).symm c)
    ⟨d.1, by
      have he := cell_idx sem hA ((occEquiv sem hA).symm c)
      change (carrier sem hA).cell ((occEquiv sem hA) ((occEquiv sem hA).symm c)) = _ at he
      rw [Equiv.apply_symm_apply] at he; rw [← he]; exact d.2⟩
  orderly c d := (rowAt_orderly sem hA hp _ _).symm

private theorem rowAt_congr {x y} (hxy : x = y)
    {d : (carrier sem hA).below (idx sem x)} {e : (carrier sem hA).below (idx sem y)} (hde : d.1 = e.1) :
    rowAt sem hA hp x d = rowAt sem hA hp y e := by
  subst y; rw [Subtype.ext hde]

theorem rows_cell (x) (d : (carrier sem hA).below ((carrier sem hA).cell (cell sem hA x))) :
    (semantics sem hA hp).E (cell sem hA x) d = rowAt sem hA hp x ⟨d.1, by simpa only [cell_idx] using d.2⟩ :=
  rowAt_congr sem hA hp ((occEquiv sem hA).symm_apply_apply x) rfl

theorem old_row (c : Cell D) (d : D.below (D.cell c)) :
    (semantics sem hA hp).E (original sem hA c)
      ⟨(ownerEquiv sem hA hp c d).1, by simpa only [original, cell_idx, idx] using (ownerEquiv sem hA hp c d).2⟩ =
      sem.E c d :=
  (rows_cell sem hA hp (.inl (.inl c)) _).trans (congrArg (sem.E c) ((ownerEquiv sem hA hp c).symm_apply_apply d))

private theorem embedded_row (c : Cell (small sem hA)) (d : (small sem hA).below ((small sem hA).cell c)) :
    (semantics sem hA hp).E (embed sem hA c) ⟨embed sem hA d.1, by simpa only [embed_index] using d.2⟩ =
      (smallRows sem hA hp).E c d := by
  obtain ⟨x, rfl⟩ := (smallOccEquiv sem hA).surjective c
  have helper (a : Cell (small sem hA)) (e : (small sem hA).below ((small sem hA).cell a)) :
      liftedRow sem hA hp a ⟨embed sem hA e.1, by simpa only [embed_index] using e.2⟩ = (smallRows sem hA hp).E a e :=
    congrArg ((smallRows sem hA hp).E a) ((belowEquiv sem hA _ (small_grade sem hA a)).symm_apply_apply e)
  rcases x with (c | q) | r
  · let ep := (GradeCutLayerCarrier.properEquiv (boundary (D := D)) (firstProfiles sem) 1 (by decide) (one_le hA)
        ((boundary (D := D)).cell c) (GradeCutLayerRows.proper_scope D hp (GradeCutBoundary.toCell D 2 c))).trans
      (GradeCutLayerCarrier.properEquiv _ (secondProfiles sem) 2 (by decide) hA
        ((boundary (D := D)).cell c) (GradeCutLayerRows.proper_scope D hp (GradeCutBoundary.toCell D 2 c)))
    let d' : (small sem hA).below ((boundary (D := D)).cell c) :=
      ⟨d.1, by simpa only [smallCell_idx, smallIdx] using d.2⟩
    obtain ⟨e, he⟩ := ep.surjective d'
    have hev := congrArg Subtype.val he
    change smallOccEquiv sem hA (.inl (.inl e.1)) = d.1 at hev
    have hmatch := CanonicalMixedGradeLayers.original_row (boundaryRows sem) 1 (by decide) (one_le hA)
      (GradeCutBoundary.proper D 2 hp) 2 (GradeCutBoundary.grade_bound D 2) (by decide) hA (by decide) c e
    refine (Semantics.E_congr' _ (embed_cell sem hA (.inl (.inl c)))
      ((congrArg (embed sem hA) hev).symm.trans (embed_cell sem hA (.inl (.inl e.1))))).trans
      ((old_row sem hA hp (GradeCutBoundary.toCell D 2 c)
        (GradeCutBoundary.belowEquiv D 2 _ (GradeCutBoundary.grade_bound D 2 c) e)).trans
        (hmatch.symm.trans ((smallRows sem hA hp).E_congr' rfl hev)))
  · refine (Semantics.E_congr' _ (embed_cell sem hA (.inl (.inr q)))
      (d' := ⟨embed sem hA d.1, by rw [embed_index, cell_idx]; simpa only [smallCell_idx, smallIdx, Sum.map_inl, Sum.map_inr, id_eq, idx] using d.2⟩) rfl).trans ?_
    exact (rows_cell sem hA hp (.inl (.inr q)) _).trans (helper _ d)
  · refine (Semantics.E_congr' _ (embed_cell sem hA (.inr r))
      (d' := ⟨embed sem hA d.1, by rw [embed_index, cell_idx]; simpa only [smallCell_idx, smallIdx, Sum.map_inr, id_eq, idx] using d.2⟩) rfl).trans ?_
    exact (rows_cell sem hA hp (.inr r) _).trans (helper _ d)

theorem proper_respects_iff (BJ : Finset ι × ℕ) (hB : ¬ A ⊆ BJ.1) (p : D.below BJ → ExtOrd) :
    RespectsSemanticsBelow sem BJ p ↔
      RespectsSemanticsBelow (semantics sem hA hp) BJ (p ∘ (properEquiv sem hA BJ hB).symm) :=
  respects_iff_of_equiv (properEquiv sem hA BJ hB)
    (fun d => (congrArg Prod.snd (cell_idx sem hA (.inl (.inl d.1)))).symm)
    (fun d e => by
      change (D.cell d.1).1 ⊆ (D.cell e.1).1 ↔
        ((carrier sem hA).cell (original sem hA d.1)).1 ⊆ ((carrier sem hA).cell (original sem hA e.1)).1
      simp only [original, cell_idx, idx])
    (fun b d _ => (old_row sem hA hp b.1 d).symm) p

private theorem lower_respects_iff (BJ : Finset ι × ℕ) (hBJ : BJ.2 ≤ 2) (p : (small sem hA).below BJ → ExtOrd) :
    RespectsSemanticsBelow (smallRows sem hA hp) BJ p ↔
      RespectsSemanticsBelow (semantics sem hA hp) BJ (p ∘ (belowEquiv sem hA BJ hBJ).symm) :=
  respects_iff_of_equiv (belowEquiv sem hA BJ hBJ)
    (fun d => (congrArg Prod.snd (embed_index sem hA d.1)).symm)
    (fun d e => by
      change ((small sem hA).cell d.1).1 ⊆ ((small sem hA).cell e.1).1 ↔
        ((carrier sem hA).cell (embed sem hA d.1)).1 ⊆ ((carrier sem hA).cell (embed sem hA e.1)).1
      simp only [embed_index])
    (fun b d _ => (embedded_row sem hA hp b.1 d).symm) p

theorem consistent (hs : sem.IsConsistent) : (semantics sem hA hp).IsConsistent := by
  have hl := CanonicalMixedGradeLayers.consistent (boundaryRows sem) 1 (by decide) (one_le hA)
    (GradeCutBoundary.proper D 2 hp) 2 (GradeCutBoundary.grade_bound D 2) (by decide) hA (by decide)
    (GradeCutBoundary.consistent D 2 sem hs)
  have hlow (c : Cell (small sem hA)) :
      RespectsSemanticsBelow (semantics sem hA hp) ((carrier sem hA).cell (embed sem hA c))
        ((semantics sem hA hp).E (embed sem hA c)) := by
    have hu := GradeCutLayerRows.cast_respects _ _ (embed_index sem hA c).symm
      ((lower_respects_iff sem hA hp _ (small_grade sem hA c) _).mp (hl c))
    convert hu using 1; funext d
    let e := belowEquiv sem hA _ (small_grade sem hA c)
    let d' : (carrier sem hA).below ((small sem hA).cell c) := ⟨d.1, by simpa only [embed_index] using d.2⟩
    have he : (e (e.symm d')).1 = d.1 :=
      congrArg (fun z : (carrier sem hA).below ((small sem hA).cell c) => z.1) (e.apply_symm_apply d')
    exact (Semantics.E_congr' _ rfl he).symm.trans (embedded_row sem hA hp c (e.symm d'))
  intro c
  obtain ⟨x, rfl⟩ := (occEquiv sem hA).surjective c
  rcases x with (d | q) | r
  · have hu := GradeCutLayerRows.cast_respects _ _ (cell_idx sem hA (.inl (.inl d))).symm
      ((proper_respects_iff sem hA hp (D.cell d) (GradeCutLayerRows.proper_scope D hp d) _).mp (hs d))
    convert hu using 1; funext e'
    let e := ownerEquiv sem hA hp d
    let d' : (carrier sem hA).below (D.cell d) := ⟨e'.1, by simpa only [cell_idx, idx] using e'.2⟩
    exact (Semantics.E_congr' _ rfl (congrArg (fun z : (carrier sem hA).below (D.cell d) => z.1) (e.apply_symm_apply d'))).symm.trans
      (old_row sem hA hp d (e.symm d'))
  · exact (congrArg (fun a => RespectsSemanticsBelow (semantics sem hA hp) ((carrier sem hA).cell a) ((semantics sem hA hp).E a))
      (embed_cell sem hA (.inl (.inr q)))).mp (hlow _)
  · exact (congrArg (fun a => RespectsSemanticsBelow (semantics sem hA hp) ((carrier sem hA).cell a) ((semantics sem hA hp).E a))
      (embed_cell sem hA (.inr r))).mp (hlow _)

theorem full_short (c : Cell (carrier sem hA)) (hc : (carrier sem hA).scope c = A)
    (d : (carrier sem hA).below ((carrier sem hA).cell c)) :
    SharpWitnessComposition.Short ((carrier sem hA).grade c) ((semantics sem hA hp).E c d) := by
  have hc2 : (carrier sem hA).grade c ≤ 2 := by
    obtain ⟨x, rfl⟩ := (occEquiv sem hA).surjective c
    change ((carrier sem hA).cell (cell sem hA x)).1 = A at hc; rw [cell_idx] at hc
    change (carrier sem hA).grade (cell sem hA x) ≤ 2; rw [CellScheme.grade, cell_idx]
    rcases x with (c | _) | _
    · exact (hp c hc).elim
    · exact (by decide : 1 ≤ 2)
    · exact le_rfl
  obtain ⟨a, rfl⟩ := exhaustive sem hA c hc2
  obtain ⟨e, rfl⟩ := (belowEquiv sem hA _ hc2).surjective d
  have he := embedded_row sem hA hp a ⟨e.1, by simpa only [embed_index] using e.2⟩
  have hv := CanonicalMixedGradeLayers.full_source_short (boundaryRows sem) 1 (by decide) (one_le hA)
    (GradeCutBoundary.proper D 2 hp) 2 (GradeCutBoundary.grade_bound D 2) (by decide) hA (by decide) a
    (by simpa only [CellScheme.scope, embed_index] using hc) ⟨e.1, by simpa only [embed_index] using e.2⟩
  rw [← he] at hv
  exact (congrArg (fun i => SharpWitnessComposition.Short i _) (congrArg Prod.snd (embed_index sem hA a))).mpr hv

def glue (p : Cell D → ExtOrd) (r : Cell (small sem hA) → ExtOrd) (d : Cell (carrier sem hA)) : ExtOrd :=
  match (occEquiv sem hA).symm d with
  | .inl (.inl a) => p a
  | .inl (.inr q) => r (smallOccEquiv sem hA (.inl (.inr q)))
  | .inr q => r (smallOccEquiv sem hA (.inr q))

private theorem glue_old (p : Cell D → ExtOrd) (r : Cell (small sem hA) → ExtOrd) (d : Cell D) :
    glue sem hA p r (original sem hA d) = p d := by
  simp only [glue, original, Equiv.symm_apply_apply]

private theorem glue_embed (p : Cell D → ExtOrd) (r : Cell (small sem hA) → ExtOrd)
    (hag : ∀ c, r (smallOccEquiv sem hA (.inl (.inl c))) = p (GradeCutBoundary.toCell D 2 c))
    (d : Cell (small sem hA)) : glue sem hA p r (embed sem hA d) = r d := by
  obtain ⟨x, rfl⟩ := (smallOccEquiv sem hA).surjective d
  rw [embed_cell]
  rcases x with (d | q) | q
  · exact (glue_old sem hA p r _).trans (hag d).symm
  · simp only [Sum.map_inl, Sum.map_inr, id_eq, glue, Equiv.symm_apply_apply]
  · simp only [Sum.map_inr, id_eq, glue, Equiv.symm_apply_apply]

variable {K : ℕ} (hK : 2 ≤ K) {p : Cell D → ExtOrd}
variable (hpr : RespectsSemanticsBelow sem (A, K) (fun d => p d.1)) (ht : ∀ d, p d ≠ ⊤)

include hK hpr in
theorem cut_lawful : RespectsSemantics (boundaryRows sem) (fun d => p (GradeCutBoundary.toCell D 2 d)) :=
  (GradeCutBoundary.pullback_respects D 2 sem le_rfl
    (hpr.mono (show GradedLe (A, 2) (A, K) from ⟨Finset.Subset.refl _, hK⟩))).toRespects
    fun d => ⟨D.isPlan.subset_of_mem (D.scope_mem_plan _), GradeCutBoundary.grade_bound D 2 d⟩

def smallSection (G : Finset ExtOrd) (C : ExtOrd) : Cell (small sem hA) → ExtOrd :=
  CanonicalMixedGradeLayers.sectionOf (boundaryRows sem) 1 (by decide) (one_le hA)
    (GradeCutBoundary.proper D 2 hp) 2 (GradeCutBoundary.grade_bound D 2) (by decide) hA (by decide)
    (cut_lawful sem hK hpr) (fun d => ht (GradeCutBoundary.toCell D 2 d)) G C

def sectionOf (G : Finset ExtOrd) (C : ExtOrd) : Cell (carrier sem hA) → ExtOrd :=
  glue sem hA p (smallSection sem hA hp hK hpr ht G C)

theorem section_old {G : Finset ExtOrd} {C : ExtOrd} (d : Cell D) :
    sectionOf sem hA hp hK hpr ht G C (original sem hA d) = p d :=
  glue_old sem hA p _ d

variable {G : Finset ExtOrd} {C : ExtOrd}

theorem section_lawful (hG : ∀ z ∈ G, SelfVis 2 z) (hC : SelfVis 2 C) :
    RespectsSemanticsBelow (semantics sem hA hp) (A, K) (fun d => sectionOf sem hA hp hK hpr ht G C d.1) := by
  have hemb (d : Cell (small sem hA)) : sectionOf sem hA hp hK hpr ht G C (embed sem hA d) =
      smallSection sem hA hp hK hpr ht G C d :=
    glue_embed sem hA p _ (CanonicalMixedGradeLayers.section_boundary _ 1 (by decide) (one_le hA) _ 2 _ (by decide) hA (by decide)
      (cut_lawful sem hK hpr) _ hG hC) d
  have hlow (J : Finset ι × ℕ) (hJ : J.2 ≤ 2) :
      RespectsSemanticsBelow (semantics sem hA hp) J (fun d => sectionOf sem hA hp hK hpr ht G C d.1) := by
    have hr := CanonicalMixedGradeLayers.section_lawful (boundaryRows sem) 1 (by decide) (one_le hA)
      (GradeCutBoundary.proper D 2 hp) 2 (GradeCutBoundary.grade_bound D 2) (by decide) hA (by decide)
      (cut_lawful sem hK hpr) (fun d => ht (GradeCutBoundary.toCell D 2 d)) hG hC
    have hs := (lower_respects_iff sem hA hp J hJ _).mp (hr.toBelow J)
    let e := belowEquiv sem hA J hJ
    convert hs using 1; funext d
    exact (congrArg (sectionOf sem hA hp hK hpr ht G C) (congrArg Subtype.val (e.apply_symm_apply d))).symm.trans (hemb _)
  apply respects_below_of_lower
  intro c
  obtain ⟨x, hx⟩ := (occEquiv sem hA).surjective c.1
  have hc := c.2; rw [← hx] at hc ⊢
  change RespectsSemanticsBelow (semantics sem hA hp) ((carrier sem hA).cell (cell sem hA x)) _
  rcases x with (a | _) | _
  · have ha : GradedLe (D.cell a) (A, K) := by
      change GradedLe ((carrier sem hA).cell (cell sem hA (.inl (.inl a)))) (A, K) at hc
      simpa only [cell_idx, idx] using hc
    let e := ownerEquiv sem hA hp a
    have hr := (proper_respects_iff sem hA hp (D.cell a) (GradeCutLayerRows.proper_scope D hp a) _).mp (hpr.mono ha)
    have hs := GradeCutLayerRows.cast_respects _ _ (cell_idx sem hA (.inl (.inl a))).symm hr
    refine (congrArg (RespectsSemanticsBelow (semantics sem hA hp) _) (funext fun d => ?_)).mpr hs
    let d' : (carrier sem hA).below (D.cell a) := ⟨d.1, by simpa only [cell_idx, idx] using d.2⟩
    exact (congrArg (sectionOf sem hA hp hK hpr ht G C) (congrArg Subtype.val (e.apply_symm_apply d'))).symm.trans
      (section_old sem hA hp hK hpr ht (e.symm d').1)
  · exact hlow _ (by rw [cell_idx]; exact (by decide : 1 ≤ 2))
  · exact hlow _ (by rw [cell_idx]; exact le_rfl)

theorem section_bound (hC : SelfVis 2 C) (hb : ∀ d, p d ≤ C) (d : Cell (carrier sem hA)) :
    sectionOf sem hA hp hK hpr ht G C d ≤ C := by
  unfold sectionOf glue
  rcases (occEquiv sem hA).symm d with (a | _) | _
  · exact hb a
  all_goals
    exact CanonicalMixedGradeLayers.section_bound _ 1 (by decide) (one_le hA) _ 2 _ (by decide) hA (by decide)
      (cut_lawful sem hK hpr) _ hC (fun a => hb (GradeCutBoundary.toCell D 2 a)) _

theorem section_supported {L : ℕ} (hL : 2 ≤ L) (hCG : C ∈ G) (d : Cell (carrier sem hA)) :
    OrbitPrefixSupport.Supported L (G : Set ExtOrd) p (sectionOf sem hA hp hK hpr ht G C d) := by
  have hl (a : Cell (small sem hA)) : OrbitPrefixSupport.Supported L (G : Set ExtOrd) p (smallSection sem hA hp hK hpr ht G C a) := by
    rcases CanonicalMixedGradeLayers.section_supported _ 1 (by decide) (one_le hA) _ 2 _ (by decide) hA (by decide) hL hCG
      (cut_lawful sem hK hpr) (fun d => ht (GradeCutBoundary.toCell D 2 d)) a with hb | hm | ⟨e, i, hi, he⟩
    · exact Or.inl hb
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr ⟨GradeCutBoundary.toCell D 2 e, i, hi, he⟩)
  unfold sectionOf glue
  rcases (occEquiv sem hA).symm d with (a | _) | _
  · change OrbitPrefixSupport.Supported L (G : Set ExtOrd) p (p a)
    rcases ExtOrd.cases (p a) with hb | ht' | ⟨v, hv⟩
    · exact Or.inl hb
    · exact Or.inr (Or.inr ⟨a, L, le_rfl, by rw [ht', extVisibilityReplace_top]⟩)
    · by_cases hi : finitePart v < L
      · exact Or.inr (Or.inr ⟨a, finitePart v, hi.le, by rw [hv, extVisibilityReplace_of_finitePart_lt hi, limitPart_add_finitePart]⟩)
      · exact Or.inr (Or.inr ⟨a, L, le_rfl, by rw [hv, extVisibilityReplace_of_le_finitePart (not_lt.mp hi)]⟩)
  all_goals exact hl _

theorem section_agreement {q : Cell D → ExtOrd} (hqr : RespectsSemanticsBelow sem (A, K) (fun d => q d.1)) (htq : ∀ d, q d ≠ ⊤)
    {h : ExtOrd} (hG : ∀ z ∈ G, SelfVis 2 z) (hC : SelfVis 2 C) (hh : h ∈ G) (hhC : h ≤ C) (hag : Agree p q h) :
    Agree (sectionOf sem hA hp hK hpr ht G C) (sectionOf sem hA hp hK hqr htq G C) h := by
  have hl := CanonicalMixedGradeLayers.section_agreement (boundaryRows sem) 1 (by decide) (one_le hA)
    (GradeCutBoundary.proper D 2 hp) 2 (GradeCutBoundary.grade_bound D 2) (by decide) hA (by decide)
    (cut_lawful sem hK hpr) (cut_lawful sem hK hqr) (fun d => ht (GradeCutBoundary.toCell D 2 d))
    (fun d => htq (GradeCutBoundary.toCell D 2 d)) hG hC hh hhC (fun d => hag (GradeCutBoundary.toCell D 2 d))
  intro d; unfold sectionOf glue
  rcases (occEquiv sem hA).symm d with (a | _) | _
  · exact hag a
  all_goals exact hl _

theorem lower_lift (hold : CanonicalCoatomBountiful.OldLifts sem)
    {L R : Finset ι} (hL : L ∈ D.plan) (hR : R ∈ D.plan) (hLA : L ≠ A) (hRA : R ≠ A)
    (hLc : 2 ≤ L.card) (hRc : 2 ≤ R.card) (hO : L ∩ R ∈ D.plan)
    (hcover : ∀ C ∈ D.plan, C ≠ A → C ⊆ L ∨ C ⊆ R)
    (hcomplete : ∀ C ∈ D.plan, C ≠ A → ∀ i, 0 < i → i ≤ C.card → i ≤ 2 → ∃ d : Cell D, D.cell d = (C, i))
    {I J : Finset ι × ℕ} (hI : I ∈ Plan.gradedPlan D.plan) (hJ : J ∈ Plan.gradedPlan D.plan)
    (h : GradedLe I J) (hJ2 : J.2 ≤ 2) : CappedLift (semantics sem hA hp) h := by
  have hcut : CanonicalCoatomBountiful.OldLifts (boundaryRows sem) := fun I' J' hI' hJ' hJA h' =>
    EffectiveGradeLifting.lift (GradeCutBoundary.grade_bound D 2) h'
      (CanonicalLowerLift.cut_lift (EffectiveGradeLifting.cut_le h') (min_le_right _ _)
        (hold (EffectiveGradeLifting.cut (K := 2) I') (EffectiveGradeLifting.cut (K := 2) J')
          (let ⟨hs, hi, hc⟩ := Plan.mem_gradedPlan.mp hI'; Plan.mem_gradedPlan.mpr ⟨hs, lt_min hi (by decide), (min_le_left _ _).trans hc⟩)
          (let ⟨hs, hi, hc⟩ := Plan.mem_gradedPlan.mp hJ'; Plan.mem_gradedPlan.mpr ⟨hs, lt_min hi (by decide), (min_le_left _ _).trans hc⟩)
          hJA (EffectiveGradeLifting.cut_le h')))
  have hb := CanonicalCoatomBountiful.bountiful (boundaryRows sem) hA (GradeCutBoundary.proper D 2 hp)
    (GradeCutBoundary.grade_bound D 2) hcut hL hR hLA hRA hLc hRc hO hcover fun C hC hCA i hi hiC hi2 => by
      obtain ⟨d, hd⟩ := hcomplete C hC hCA i hi hiC hi2
      have hg : D.grade d ≤ 2 := by change (D.cell d).2 ≤ 2; rw [hd]; exact hi2
      exact ⟨GradeCutBoundary.fromCell D 2 d hg, (congrArg D.cell (GradeCutBoundary.to_from D 2 d hg)).trans hd⟩
  have hl : CappedLift (smallRows sem hA hp) h := if he : I = J then he ▸ lift_refl else hb I J hI hJ h he
  let eI := belowEquiv sem hA I (h.2.trans hJ2)
  let eJ := belowEquiv sem hA J hJ2
  have hm (d : (small sem hA).below I) : eJ (CellScheme.below.mono h d) = CellScheme.below.mono h (eI d) := rfl
  intro p q γ hpr hqr hγ hag
  obtain ⟨r, hr, hcap, hread⟩ := hl (p ∘ eI) (q ∘ eJ) γ
    ((lower_respects_iff sem hA hp I (h.2.trans hJ2) _).mpr (by simpa only [eI, Function.comp_def, Equiv.apply_symm_apply] using hpr))
    ((lower_respects_iff sem hA hp J hJ2 _).mpr (by simpa only [eJ, Function.comp_def, Equiv.apply_symm_apply] using hqr))
    hγ (fun d => hag (eI d))
  refine ⟨r ∘ eJ.symm, (lower_respects_iff sem hA hp J hJ2 r).mp hr,
    fun d => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hcap (eJ.symm d), fun d => ?_⟩
  have he : eJ.symm (CellScheme.below.mono h d) = CellScheme.below.mono h (eI.symm d) :=
    eJ.injective (by rw [Equiv.apply_symm_apply, hm, Equiv.apply_symm_apply])
  rw [Function.comp_apply, he, hread]; exact congrArg p (eI.apply_symm_apply d)

end CanonicalPairLocalSections

namespace CanonicalSeedCoding
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}

theorem fieldLayer (sem : Semantics D) (j : ℕ) (X : Type*) [Fintype X] (occ : Cell D → X)
    (hj : 0 < j) (hA : j ≤ A.card) (hp : ∀ d : Cell D, D.scope d ≠ A) (hg : ∀ d : Cell D, D.grade d ≤ j) (hc : sem.IsCoded) :
    (CanonicalFieldLayer.rows sem j X occ hj hA hp hg).IsCoded := by
  refine layer D _ j hj hA (SeparatedSourceLayerCarrier.separated_of_proper D j hp) sem _ hc
    (CanonicalFieldLayer.inherited_row sem j X occ hj hA hp hg) fun q d => ?_
  let F := CanonicalFieldLayer.data sem j X occ hj hA hp hg
  change IsCodedLabel j (F.rows.E (CanonicalFieldLayer.controller sem j X occ hj hA q).1 d)
  rw [F.row_new (CanonicalFieldLayer.controller sem j X occ hj hA q) d]
  by_cases hd : (CanonicalFieldLayer.scheme sem j X occ hj hA).cell d.1 = (A, j)
  · rw [show d.1 = (⟨d.1, hd⟩ : Controller _ j).1 from rfl, F.profile_new]; exact grid j _ (cut_mem (sourceGrid_bot _ _) _ _)
  · obtain ⟨x, hx⟩ := SourceLayerCarrier.old_occurrence D (CanonicalFieldLayer.Profile sem j X occ) j hj hA d.1 hd
    change IsCodedLabel j (CanonicalFieldLayer.source sem j X occ hj hA hp hg q d.1)
    rw [hx, CanonicalFieldLayer.source_old]; exact field sem j occ q (occ x)

theorem pair (sem : Semantics D) (hA : 2 ≤ A.card) (hp : ∀ d : Cell D, D.scope d ≠ A) (hc : sem.IsCoded) :
    (CanonicalPairLocalSections.semantics sem hA hp).IsCoded := by
  let h1 := CanonicalPairLocalSections.one_le hA
  have hcut (s : Semantics (GradeCutBoundary.scheme D 2)) (hs : s.IsCoded) (hpr : ∀ d, (GradeCutBoundary.scheme D 2).scope d ≠ A) :
      (CanonicalGradeCutSections.rows s 1 (by decide) h1 hpr).IsCoded := by
    let Q := CanonicalGradeCutSections.Profiles s 1
    have low := fieldLayer (GradeCutBoundary.rows _ 1 s) 1 (Cell (GradeCutBoundary.scheme D 2)) (GradeCutBoundary.toCell _ 1)
      (by decide) h1 (GradeCutBoundary.proper _ 1 hpr) (GradeCutBoundary.grade_bound _ 1) (gradeCut s 1 hs)
    refine layer _ Q 1 (by decide) h1 (SeparatedSourceLayerCarrier.separated_of_proper _ 1 hpr) s _ hs
      (CanonicalGradeCutSections.old_row s 1 (by decide) h1 hpr) fun q d => ?_
    rw [CanonicalGradeCutSections.rows, GradeCutLayerRows.rows_toCell]
    exact at_grade (congrArg Prod.snd (SourceLayerCarrier.cell_toCell _ _ _ _ _ (.inr q)))
      (low (SourceLayerCarrier.toCell _ Q 1 (by decide) h1 (.inr q)) _)
  have hmix : (CanonicalPairLocalSections.smallRows sem hA hp).IsCoded := by
    refine layer _ _ 2 (by decide) hA (CanonicalMixedGradeLayers.lower_separated _ 1 (by decide) h1 (GradeCutBoundary.proper D 2 hp) 2 (by decide)) _ _
      (hcut _ (gradeCut sem 2 hc) (GradeCutBoundary.proper D 2 hp))
      (CanonicalMixedGradeLayers.inherited_row _ 1 (by decide) h1 _ 2 _ (by decide) hA (by decide)) fun q d => ?_
    let F := CanonicalMixedGradeLayers.data (GradeCutBoundary.rows D 2 sem) 1 (by decide) h1
      (GradeCutBoundary.proper D 2 hp) 2 (GradeCutBoundary.grade_bound D 2) (by decide) hA (by decide)
    change IsCodedLabel 2 (F.rows.E (CanonicalMixedGradeLayers.controller _ 1 (by decide) h1 2 (by decide) hA q).1 d)
    rw [F.row_new (CanonicalMixedGradeLayers.controller _ 1 (by decide) h1 2 (by decide) hA q) d]
    exact supported (fun _ hh => grid 2 _ hh) (field _ 2 id q)
      (CanonicalMixedGradeLayers.source_supported _ 1 (by decide) h1 _ 2 _ (by decide) hA (by decide) q d.1)
  intro c d
  obtain ⟨x, rfl⟩ := (CanonicalPairLocalSections.occEquiv sem hA).surjective c
  refine at_grade (congrArg Prod.snd (CanonicalPairLocalSections.cell_idx sem hA x)).symm ?_
  rw [CanonicalPairLocalSections.rows_cell sem hA hp x d]
  rcases x with (c | q) | r
  · exact hc c _
  · exact at_grade (congrArg Prod.snd (CanonicalPairLocalSections.smallCell_idx sem hA (.inl (.inr q))))
      (hmix (CanonicalPairLocalSections.smallOccEquiv sem hA (.inl (.inr q))) _)
  · exact at_grade (congrArg Prod.snd (CanonicalPairLocalSections.smallCell_idx sem hA (.inr r)))
      (hmix (CanonicalPairLocalSections.smallOccEquiv sem hA (.inr r)) _)

end CanonicalSeedCoding

namespace CanonicalOneCoatom
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
variable (sem : Semantics D) (hA : 1 ≤ A.card) (hp : ∀ d : Cell D, D.scope d ≠ A) (hg : ∀ d : Cell D, D.grade d ≤ 1)

abbrev scheme := CanonicalFieldLayer.scheme sem 1 (Cell D) id (by decide) hA
abbrev rows := CanonicalFieldLayer.rows sem 1 (Cell D) id (by decide) hA hp hg
abbrev old := CanonicalFieldLayer.old sem 1 (Cell D) id (by decide) hA

private abbrev equiv (J : Finset ι × ℕ) (hJ : ¬ A ⊆ J.1) :=
  GradeCutLayerCarrier.properEquiv D (CanonicalFieldLayer.Profile sem 1 (Cell D) id) 1 (by decide) hA J hJ

private theorem respects_iff (J : Finset ι × ℕ) (hJ : ¬ A ⊆ J.1) (p : D.below J → ExtOrd) :
    RespectsSemanticsBelow sem J p ↔ RespectsSemanticsBelow (rows sem hA hp hg) J (p ∘ (equiv sem hA J hJ).symm) :=
  respects_iff_of_equiv (equiv sem hA J hJ)
    (fun d => (congrArg Prod.snd (SourceLayerCarrier.cell_toCell D _ 1 (by decide) hA (.inl d.1))).symm)
    (fun d e => by
      change (D.cell d.1).1 ⊆ (D.cell e.1).1 ↔ ((scheme sem hA).cell (old sem hA d.1)).1 ⊆ ((scheme sem hA).cell (old sem hA e.1)).1
      simp only [old, CanonicalFieldLayer.old, SourceLayerCarrier.cell_toCell, SourceLayerCarrier.index])
    (fun c d _ => (CanonicalFieldLayer.inherited_row sem 1 (Cell D) id (by decide) hA hp hg c.1 d).symm) p

theorem exists_whole {p : Cell D → ExtOrd} (hpr : RespectsSemantics sem p) :
    ∃ r : Cell (scheme sem hA) → ExtOrd, RespectsSemantics (rows sem hA hp hg) r ∧ ∀ d, r (old sem hA d) = p d := by
  let all (d : Cell D) : D.below (A, 1) := ⟨d, D.isPlan.subset_of_mem (D.scope_mem_plan d), hg d⟩
  obtain ⟨S, u, hu, _, hcode, hdecode⟩ := (hpr.toBelow (A, 1)).exists_coded_representative (fun d => hg d.1) le_rfl
  let v : Cell D → ExtOrd := fun d => u (all d)
  have hv : RespectsSemantics sem (v ∘ id) := hu.toRespects fun d => (all d).2
  have ht (d : Cell D) : v d ≠ ⊤ := by
    rcases mem_codedAlphabet_iff.mp (hcode (all d)) with hb | ⟨_, _, _, _, he⟩
    · exact hb.trans_ne bot_ne_top
    · exact he.trans_ne (ofOrd_ne_top _)
  let s := CanonicalFieldLayer.sectionOf sem 1 (Cell D) id (by decide) hA hp hg hv ht ∅ ⊤
  have hs := CanonicalFieldLayer.section_lawful sem 1 (Cell D) id (by decide) hA hp hg hv ht (G := ∅) (by simp) (extVisibilityReplace_top 1 1)
  exact ⟨fun d => canonicalDecoder S 1 (s d),
    ((hs.toBelow (A, 1)).decoded S fun d => d.2.2).toRespects fun d =>
      ⟨(scheme sem hA).isPlan.subset_of_mem ((scheme sem hA).scope_mem_plan d), CanonicalFieldLayer.max_grade sem 1 (Cell D) id (by decide) hA hg d⟩,
    fun d => (congrArg (canonicalDecoder S 1)
      (CanonicalFieldLayer.section_old sem 1 (Cell D) id (by decide) hA hp hg hv ht (G := ∅) (by simp) (extVisibilityReplace_top 1 1) d)).trans (hdecode (all d))⟩

theorem bountiful (hold : CanonicalCoatomBountiful.OldLifts sem) {L R : Finset ι}
    (hL : L ∈ D.plan) (hR : R ∈ D.plan) (hLA : L ≠ A) (hRA : R ≠ A) (hLc : 1 ≤ L.card) (hRc : 1 ≤ R.card)
    (hO : L ∩ R ∈ D.plan) (hcover : ∀ C ∈ D.plan, C ≠ A → C ⊆ L ∨ C ⊆ R)
    (hcomplete : ∀ C ∈ D.plan, C ≠ A → 1 ≤ C.card → ∃ d, D.cell d = (C, 1)) :
    (rows sem hA hp hg).IsBountiful := by
  have fullLeft {L' R' C : Finset ι} (hL' : L' ∈ D.plan) (hR' : R' ∈ D.plan) (hLA' : L' ≠ A) (hRA' : R' ≠ A)
      (hLc' : 1 ≤ L'.card) (hRc' : 1 ≤ R'.card) (hO' : L' ∩ R' ∈ D.plan)
      (hcov' : ∀ C ∈ D.plan, C ≠ A → C ⊆ L' ∨ C ⊆ R') (hC : C ∈ D.plan) (hCA : C ≠ A) (hCc : 1 ≤ C.card) (hCL : C ⊆ L') :
      CappedLift (rows sem hA hp hg) (⟨D.isPlan.subset_of_mem hC, le_rfl⟩ : GradedLe (C, 1) (A, 1)) := by
    let h : GradedLe (C, 1) (A, 1) := ⟨D.isPlan.subset_of_mem hC, le_rfl⟩
    have hn : ¬ A ⊆ C := fun hh => hCA (Finset.Subset.antisymm h.1 hh)
    have cover (d : Cell D) : GradedLe (D.cell d) (L', 1) ∨ GradedLe (D.cell d) (R', 1) :=
      (hcov' _ (D.scope_mem_plan d) (hp d)).imp (fun hh => ⟨hh, hg d⟩) (fun hh => ⟨hh, hg d⟩)
    have hl : CappedLift sem (⟨hCL, le_rfl⟩ : GradedLe (C, 1) (L', 1)) :=
      hold (C, 1) (L', 1) (Plan.mem_gradedPlan.mpr ⟨hC, (by decide : 0 < 1), hCc⟩)
        (Plan.mem_gradedPlan.mpr ⟨hL', (by decide : 0 < 1), hLc'⟩) hLA' ⟨hCL, le_rfl⟩
    have hr : CappedLift sem (target_le_right (U := (L', 1)) (V := (R', 1))) := by
      by_cases hne : (L' ∩ R').Nonempty
      · exact hold _ _ (target_mem_gradedPlan hO' (by decide : 0 < 1) (by decide : 0 < 1) hne)
          (Plan.mem_gradedPlan.mpr ⟨hR', (by decide : 0 < 1), hRc'⟩) hRA' target_le_right
      · let := target_empty (D := D) (U := (L', 1)) (V := (R', 1)) (Finset.not_nonempty_iff_eq_empty.mp hne)
        exact lift_empty target_le_right
    intro p q γ hpr hqr hγ hag
    let e := equiv sem hA (C, 1) hn
    have hpr' : RespectsSemanticsBelow sem (C, 1) (p ∘ e) :=
      (respects_iff sem hA hp hg (C, 1) hn _).mpr (by simpa only [e, Function.comp_def, Equiv.apply_symm_apply] using hpr)
    have inter (d : Cell D) (hl : GradedLe (D.cell d) (L', 1)) (hr : GradedLe (D.cell d) (R', 1)) := (below_target_iff d).mpr ⟨hl, hr⟩
    by_cases hb : γ = ⊥
    · obtain ⟨b, hread⟩ := section_left (⟨hCL, le_rfl⟩ : GradedLe (C, 1) (L', 1)) target_le_left target_le_right inter hl hr (p ∘ e) hpr'
      obtain ⟨r, hrr, he⟩ := exists_whole sem hA hp hg (b.whole_respects cover)
      exact ⟨fun d => r d.1, hrr.toBelow (A, 1), fun _ => by simp only [hb, min_bot_right],
        fun d => let ⟨a, ha⟩ := e.surjective d; ha ▸ (he a.1).trans (hread a)⟩
    · obtain ⟨c, hc⟩ := hcomplete C hC hCA hCc
      obtain ⟨r, hrr, he, hcap⟩ := CanonicalGradeOneLift.exists_positive_lift sem (Cell D) id hA hp hg Function.injective_id
        ⟨⟨c, by rw [hc]; exact GradedLe.refl _⟩, hc⟩ hpr' hqr hγ hb (fun d => (hag (e d)).symm)
        cover ⟨hCL, le_rfl⟩ target_le_left target_le_right inter hl hr le_rfl le_rfl
      exact ⟨r, hrr, hcap, fun d => let ⟨a, ha⟩ := e.surjective d; ha ▸ he a⟩
  refine EffectiveGradeLifting.bountiful_of_bounded_same_grade (CanonicalFieldLayer.max_grade sem 1 (Cell D) id (by decide) hA hg)
    (by decide : 0 < 1) fun C B j hC hB hj hCB => ?_
  have hj1 : j = 1 := by have := (Plan.mem_gradedPlan.mp hC).2.1; omega
  subst j
  by_cases hBA : B = A
  · subst B
    by_cases hCA : C = A
    · subst C; exact lift_refl
    have hc := Plan.mem_gradedPlan.mp hC
    rcases hcover C hc.1 hCA with hl | hr
    · exact fullLeft hL hR hLA hRA hLc hRc hO hcover hc.1 hCA hc.2.2 hl
    · exact fullLeft hR hL hRA hLA hRc hLc (Finset.inter_comm L R ▸ hO) (fun C hC hCA => (hcover C hC hCA).symm) hc.1 hCA hc.2.2 hr
  · have hJ : ¬ A ⊆ B := fun hh => hBA (Finset.Subset.antisymm (D.isPlan.subset_of_mem (Plan.mem_gradedPlan.mp hB).1) hh)
    have hI : ¬ A ⊆ C := fun hi => hJ (hi.trans hCB)
    let hle : GradedLe (C, 1) (B, 1) := ⟨hCB, le_rfl⟩
    let eI := equiv sem hA (C, 1) hI
    let eJ := equiv sem hA (B, 1) hJ
    have hm (d : D.below (C, 1)) : eJ (CellScheme.below.mono hle d) = CellScheme.below.mono hle (eI d) := rfl
    intro p q γ hpr hqr hγ hag
    obtain ⟨r, hr, hc, he⟩ := hold (C, 1) (B, 1) hC hB hBA hle (p ∘ eI) (q ∘ eJ) γ
      ((respects_iff sem hA hp hg (C, 1) hI _).mpr (by simpa only [eI, Function.comp_def, Equiv.apply_symm_apply] using hpr))
      ((respects_iff sem hA hp hg (B, 1) hJ _).mpr (by simpa only [eJ, Function.comp_def, Equiv.apply_symm_apply] using hqr))
      hγ (fun d => hag (eI d))
    refine ⟨r ∘ eJ.symm, (respects_iff sem hA hp hg (B, 1) hJ r).mp hr,
      fun d => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hc (eJ.symm d), fun d => ?_⟩
    have hd : eJ.symm (CellScheme.below.mono hle d) = CellScheme.below.mono hle (eI.symm d) :=
      eJ.injective (by rw [Equiv.apply_symm_apply, hm, Equiv.apply_symm_apply])
    rw [Function.comp_apply, hd, he]; exact congrArg p (eI.apply_symm_apply d)

end CanonicalOneCoatom
end
end VaughtConjecture.Knight
