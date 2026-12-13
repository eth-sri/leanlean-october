/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CanonicalFieldLayer
public import VaughtConjecture.Knight.SourceCode
public import VaughtConjecture.Knight.HighLayerBountiful

/-! # A coded, active maximal full-scope apex -/

@[expose] public section

namespace VaughtConjecture.Knight.MaximalFullLayer
open Transform Value ExtOrd AmalgamationPlan SourceLayerCarrier
noncomputable section
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} (D : CellScheme A)
  (sem : Semantics D) (K l : ℕ) (hK : ∀ d : Cell D, D.grade d ≤ K)
  (hKl : K < l) (hlA : l ≤ A.card)

abbrev positive : 0 < l := (Nat.zero_le K).trans_lt hKl
abbrev separated := HighLayerBountiful.separated D l K hK hKl
abbrev scheme := SourceLayerCarrier.scheme D Unit l (positive K l hKl) hlA
abbrev old (d : Cell D) := toCell D Unit l (positive K l hKl) hlA (.inl d)
abbrev apex : Cell (scheme D K l hKl hlA) :=
  toCell D Unit l (positive K l hKl) hlA (.inr ())
abbrev ownerEquiv := SeparatedSourceLayerCarrier.ownerEquiv D Unit l
  (positive K l hKl) hlA (separated D K l hK hKl)
abbrev base := SeparatedSourceLayerCarrier.base D Unit l
  (positive K l hKl) hlA (separated D K l hK hKl) sem

theorem old_index (d : Cell D) : (scheme D K l hKl hlA).cell (old D K l hKl hlA d) =
    D.cell d := cell_toCell _ _ _ _ _ _
theorem apex_index : (scheme D K l hKl hlA).cell (apex D K l hKl hlA) = (A, l) :=
  cell_toCell _ _ _ _ _ _

theorem inherited_row (c : Cell D) (d : D.below (D.cell c)) :
    (base D sem K l hK hKl hlA).E (old D K l hKl hlA c)
      (ownerEquiv D K l hK hKl hlA c d) = sem.E c d :=
  SeparatedSourceLayerCarrier.base_old _ _ _ _ _ _ _ c d

theorem consistent (hs : sem.IsConsistent) : (base D sem K l hK hKl hlA).IsConsistent := by
  intro c
  obtain ⟨x, rfl⟩ : ∃ x, c = toCell D Unit l (positive K l hKl) hlA x :=
    ⟨_, (toCell_toOcc _ _ _ _ _ c).symm⟩
  change RespectsSemanticsBelow (base D sem K l hK hKl hlA) _ _
  cases x with
  | inl c =>
    apply (SeparatedSourceLayerCarrier.base_respects_iff D Unit l
      (positive K l hKl) hlA (separated D K l hK hKl) sem c _).mpr
    simpa only [show (base D sem K l hK hKl hlA).E (old D K l hKl hlA c) ∘
        ownerEquiv D K l hK hKl hlA c = sem.E c from funext (inherited_row D sem K l hK hKl hlA c)]
      using hs c
  | inr u =>
    have he : (base D sem K l hK hKl hlA).E
        (toCell D Unit l (positive K l hKl) hlA (.inr u)) = fun _ => ⊥ := by
      funext d
      simp only [base, SeparatedSourceLayerCarrier.base, toOcc_toCell,
        SeparatedSourceLayerCarrier.oldTable]
    rw [he]
    refine ⟨fun _ => (extVisibilityReplace_bot _ _).symm, ?_,
      fun _ b _ _ => ⟨b, rfl, le_rfl⟩⟩
    intro b
    simpa only [min_self] using TransformsTo.to_bot ((base D sem K l hK hKl hlA).E b.1)

theorem bountiful (hpos : 0 < K) (hb : sem.IsBountiful) :
    (base D sem K l hK hKl hlA).IsBountiful :=
  HighLayerBountiful.bountiful D Unit l (positive K l hKl) hlA K hK hKl sem
    (base D sem K l hK hKl hlA) (inherited_row D sem K l hK hKl hlA) hpos hb

theorem coded (hc : sem.IsCoded) : (base D sem K l hK hKl hlA).IsCoded := by
  apply CanonicalCodingSupport.layer D Unit l (positive K l hKl) hlA
    (separated D K l hK hKl) sem _ hc (inherited_row D sem K l hK hKl hlA)
  intro u d
  apply Or.inl
  simp only [base, SeparatedSourceLayerCarrier.base, toOcc_toCell,
    SeparatedSourceLayerCarrier.oldTable]

theorem complete (hc : ∀ J ∈ Plan.gradedPlan D.plan, J ≠ (A, l) → ∃ d, D.cell d = J) :
    (scheme D K l hKl hlA).IsComplete := by
  intro J hJ
  by_cases he : J = (A, l)
  · exact ⟨apex D K l hKl hlA, (apex_index D K l hKl hlA).trans he.symm⟩
  · obtain ⟨d, hd⟩ := hc J hJ he
    exact ⟨old D K l hKl hlA d, (old_index D K l hKl hlA d).trans hd⟩

/-- All old labels, not just either face separately, remain literal. -/
theorem exists_active (hk : 1 ≤ K) (hc : sem.IsConsistent) (hb : sem.IsBountiful)
    (hcode : sem.IsCoded) {p : Cell D → ExtOrd} (hp : RespectsSemantics sem p) :
    ∃ (out : Semantics (scheme D K l hKl hlA)) (q : Cell (scheme D K l hKl hlA) → ExtOrd),
      out.IsConsistent ∧ out.IsBountiful ∧ out.IsCoded ∧ RespectsSemantics out q ∧
      (∀ c d, out.E (old D K l hKl hlA c) (ownerEquiv D K l hK hKl hlA c d) = sem.E c d) ∧
      (∀ d, q (old D K l hKl hlA d) = p d) ∧ q (apex D K l hKl hlA) = ⊤ := by
  let _ : Fintype (Cell D) := Fintype.ofFinite _
  let S := scheme D K l hKl hlA
  let V : Finset Ordinal := primRange p
  let q : Cell S → ExtOrd := fun c => match toOcc D Unit l (positive K l hKl) hlA c with
    | .inl d => p d | .inr _ => ⊤
  have hq_old (d : Cell D) : q (old D K l hKl hlA d) = p d := by simp only [q, old, toOcc_toCell]
  have hq_apex : q (apex D K l hKl hlA) = ⊤ := by simp only [q, apex, toOcc_toCell]
  have hq_vis (c : Cell S) : SelfVis (S.grade c) (q c) := by
    obtain ⟨x, rfl⟩ : ∃ x, c = toCell D Unit l (positive K l hKl) hlA x :=
      ⟨_, (toCell_toOcc _ _ _ _ _ c).symm⟩
    cases x with
    | inl d => simpa only [hq_old, old, S, CellScheme.grade, cell_toCell, index] using (hp.orderly d).symm
    | inr u => cases u; simpa only [hq_apex, apex] using extVisibilityReplace_top (S.grade _) (S.grade _)
  have hq_supp (c : Cell S) : SourceCode.Supported V (q c) := by
    obtain ⟨x, rfl⟩ : ∃ x, c = toCell D Unit l (positive K l hKl) hlA x :=
      ⟨_, (toCell_toOcc _ _ _ _ _ c).symm⟩
    cases x with
    | inl d => intro v hv; exact mem_primRange_of_eq (by rwa [show q (toCell _ _ _ _ _ (.inl d)) = p d from hq_old d] at hv)
    | inr u => cases u; intro v hv; rw [show q (toCell _ _ _ _ _ (.inr ())) = ⊤ from hq_apex] at hv; exact absurd hv (by simp [ofOrd])
  let out : Semantics S := {
    E := fun c d => match toOcc D Unit l (positive K l hKl) hlA c with
      | .inl _ => (base D sem K l hK hKl hlA).E c d
      | .inr _ => SourceCode.encode l V (q d.1)
    orderly := fun c d => by
      cases ho : toOcc D Unit l (positive K l hKl) hlA c with
      | inl c₀ => exact (base D sem K l hK hKl hlA).orderly c d
      | inr u =>
        have hgd : S.grade d.1 ≤ l := by
          have hc : S.grade c = l := by simp only [S, CellScheme.grade, cell_eq, ho, index]
          exact hc ▸ d.2.2
        exact (SourceCode.encode_selfVis l V hgd (hq_vis d.1)).symm
  }
  have hrow (c : Cell D) (d : D.below (D.cell c)) :
      out.E (old D K l hKl hlA c) (ownerEquiv D K l hK hKl hlA c d) = sem.E c d := by
    simp only [out, old, toOcc_toCell]
    exact inherited_row D sem K l hK hKl hlA c d
  have hout_apex (d : S.below (S.cell (apex D K l hKl hlA))) :
      out.E (apex D K l hKl hlA) d = SourceCode.encode l V (q d.1) := by
    simp only [out, apex, toOcc_toCell]
  have hsep : ¬ GradedLe (A, l) (A, K) := fun h => not_le_of_gt hKl h.2
  have hlow : RespectsSemanticsBelow out (A, K)
      (fun d => p ((HighLayerBountiful.equiv D Unit l (positive K l hKl) hlA (A, K) hsep).symm d).1) :=
    (HighLayerBountiful.respects_iff D Unit l (positive K l hKl) hlA K hK hKl sem out hrow
      (A, K) hsep (fun d => p d.1)).mp (hp.toBelow _)
  have hread (y : S.below (A, K)) :
      p ((HighLayerBountiful.equiv D Unit l (positive K l hKl) hlA (A, K) hsep).symm y).1 =
        q y.1 := by
    obtain ⟨z, rfl⟩ :=
      (HighLayerBountiful.equiv D Unit l (positive K l hKl) hlA (A, K) hsep).surjective y
    rw [Equiv.symm_apply_apply]
    exact (hq_old z.1).symm
  have hq_resp : RespectsSemantics out q := by
    refine ⟨fun c => (hq_vis c).symm, ?_, ?_⟩
    · intro c
      obtain ⟨x, rfl⟩ : ∃ x, c = toCell D Unit l (positive K l hKl) hlA x :=
        ⟨_, (toCell_toOcc _ _ _ _ _ c).symm⟩
      cases x with
      | inl c₀ =>
        have hc₀ : GradedLe (S.cell (old D K l hKl hlA c₀)) (A, K) :=
          ⟨S.isPlan.subset_of_mem (S.scope_mem_plan _), by
            simpa only [S, CellScheme.grade, old, cell_toCell, index] using hK c₀⟩
        have ht := hlow.locality ⟨old D K l hKl hlA c₀, hc₀⟩
        convert ht using 1
        funext d
        rw [hread (CellScheme.below.incl ⟨old D K l hKl hlA c₀, hc₀⟩ d),
          hread ⟨old D K l hKl hlA c₀, hc₀⟩]; rfl
      | inr u =>
        cases u
        have hgd (d : S.below (S.cell (apex D K l hKl hlA))) : S.grade d.1 ≤ l := by
          have := d.2.2; rwa [show (S.cell (apex D K l hKl hlA)).2 = l from
            congrArg Prod.snd (apex_index D K l hKl hlA)] at this
        have ht := SourceCode.outgoing (fun d : S.below (S.cell (apex D K l hKl hlA)) => S.grade d.1)
          (fun d => q d.1) l V hgd (fun d => hq_supp d.1) (ρ := ⊤)
          (extVisibilityReplace_top l l)
        simpa only [apex, show out.E (apex D K l hKl hlA) = fun d => SourceCode.encode l V (q d.1) from
          funext hout_apex, hq_apex] using ht
    · intro d e hs hg
      obtain ⟨x, rfl⟩ : ∃ x, d = toCell D Unit l (positive K l hKl) hlA x :=
        ⟨_, (toCell_toOcc _ _ _ _ _ d).symm⟩
      cases x with
      | inl d₀ =>
        obtain ⟨y, rfl⟩ : ∃ y, e = toCell D Unit l (positive K l hKl) hlA y :=
          ⟨_, (toCell_toOcc _ _ _ _ _ e).symm⟩
        cases y with
        | inl e₀ =>
          simp only [S, CellScheme.scope, CellScheme.grade, cell_toCell, index] at hs hg
          obtain ⟨f₀, hf₀, hle⟩ := hp.availability d₀ e₀ hs hg
          exact ⟨old D K l hKl hlA f₀, by simp only [S, old, cell_toCell, index, hf₀], by
            simpa only [old, hq_old] using hle⟩
        | inr u =>
          simp only [S, CellScheme.grade, cell_toCell, index] at hg
          exact absurd (hg ▸ hK d₀) (not_le_of_gt hKl)
      | inr u =>
        cases u
        refine ⟨apex D K l hKl hlA, Prod.ext (Finset.Subset.antisymm hs ?_) hg, le_rfl⟩
        rw [show (S.cell (apex D K l hKl hlA)).1 = A from congrArg Prod.fst (apex_index D K l hKl hlA)]
        exact S.isPlan.subset_of_mem (S.scope_mem_plan e)
  refine ⟨out, q, ?_,
    HighLayerBountiful.bountiful D Unit l (positive K l hKl) hlA K hK hKl sem out hrow
      (Nat.zero_lt_of_lt hk) hb,
    CanonicalCodingSupport.layer D Unit l (positive K l hKl) hlA (separated D K l hK hKl)
      sem out hcode hrow (fun u d => by
        cases u; rw [hout_apex]; exact SourceCode.encode_coded l V _),
    hq_resp, hrow, hq_old, hq_apex⟩
  intro c
  obtain ⟨x, rfl⟩ : ∃ x, c = toCell D Unit l (positive K l hKl) hlA x :=
    ⟨_, (toCell_toOcc _ _ _ _ _ c).symm⟩
  cases x with
  | inl c₀ =>
    have heq : out.E (old D K l hKl hlA c₀) = sem.E c₀ ∘ (ownerEquiv D K l hK hKl hlA c₀).symm := by
      funext d
      obtain ⟨e, rfl⟩ := (ownerEquiv D K l hK hKl hlA c₀).surjective d
      rw [hrow c₀ e, Function.comp_apply, Equiv.symm_apply_apply]
    change RespectsSemanticsBelow out (S.cell (old D K l hKl hlA c₀)) (out.E (old D K l hKl hlA c₀))
    rw [heq]
    exact (respects_iff_of_equiv (ownerEquiv D K l hK hKl hlA c₀)
      (fun d => (congrArg Prod.snd (old_index D K l hKl hlA d.1)).symm)
      (fun x y => by
        change (D.cell x.1).1 ⊆ (D.cell y.1).1 ↔
          ((scheme D K l hKl hlA).cell (old D K l hKl hlA x.1)).1 ⊆
            ((scheme D K l hKl hlA).cell (old D K l hKl hlA y.1)).1
        rw [old_index, old_index])
      (fun b d _ => (hrow b.1 d).symm) (sem.E c₀)).mp (hc c₀)
  | inr u =>
    cases u
    change RespectsSemanticsBelow out (S.cell (apex D K l hKl hlA)) (out.E (apex D K l hKl hlA))
    rw [funext hout_apex]
    exact SourceCode.respectsBelow l V (le_of_eq (congrArg Prod.snd (apex_index D K l hKl hlA)))
      (hq_resp.toBelow _) (fun d => hq_supp d.1)

end
end VaughtConjecture.Knight.MaximalFullLayer
