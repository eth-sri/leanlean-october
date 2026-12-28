/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.RelativeLadderLayer
public import VaughtConjecture.Knight.AmbientGradeCharts

/-! # Actual serving leaves for arbitrary padded-ladder ambients

Availability first supplies a maximal owner. Its actual row identifies its
diagonal with the same-source ceiling leaf, so locality promotes that leaf to
the maximum. Its bounded witness reads every actual grade-one coordinate. This
does not assume synchronization, a selected ambient, or bountifulness.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.RelativeLadderLayer
open Transform Value ExtOrd
noncomputable section
variable {ι X Q : Type*} [DecidableEq ι] [Fintype X] [Fintype Q] {A : Finset ι}
variable (D : CellScheme A) (sem : Semantics D) (hA : 0 < A.card)
  (field : Cell D → X) (fields : Q → X → ExtOrd) (hp : ∀ d, D.scope d ≠ A)

def leafOccurrence (a : Q) : (carrier D hA (X := X) (Q := Q)).below (A, 1) :=
  ⟨added D hA (SupportLadderRows.leaf (Nat.succ_pos _) a), by
    grind [added_index, GradedLe.refl]⟩

/-- The maximizer can be chosen to be an actual ceiling leaf, including when
the original maximizing owner was a zero-rank shadow. -/
theorem exists_maximal_leaf (seed : Q)
    {q}
    (hq : RespectsSemanticsBelow (rows D sem hA field fields hp) _ q) :
    ∃ a : Q, ∀ d, q d ≤ q (leafOccurrence D hA a) := by
  obtain ⟨chart⟩ := AmbientGradeCharts.exists_chart hq
    ⟨leafOccurrence D hA seed, added_index D hA _⟩
  have hg (d : (carrier D hA (X := X) (Q := Q)).below (A, 1)) :=
    le_antisymm d.2.2 ((carrier D hA).grade_pos d.1)
  obtain ⟨v, hv⟩ : ∃ v, chart.owner.1 = added D hA v := by
    rcases cell_cases D hA chart.owner.1 with ⟨c, hc⟩ | hv
    · have he := chart.index
      rw [hc, old_index] at he
      simp_all
    assumption
  have hr (d ) :
      chart.shift (ladderRow D hA field fields v d.1) = q d := by
    have hh := chart.read_grade d (hg d)
    simp_all [rows, AmbientGradeCharts.Chart.occurrence]
  let a := SupportLadderRows.parent v
  have he : ladderRow D hA field fields v (leafOccurrence D hA a).1 =
      ladderRow D hA field fields v chart.owner.1 := by
    rw [hv]
    change ladderRow D hA field fields v
      (added D hA _) = _
    simp [ladderRow, image, rankIndex_added]
    exact SupportLadderRows.row_parent (fun a x => (rank_bound fields a x).le)
      _ v
  exact ⟨a, fun d => (chart.dominates d (hg d)).trans_eq (by grind)⟩

/-- The actual leaf's witness reads the entire ambient exactly, not only its
original fields. Higher inherited cells are outside this grade-one domain. -/
theorem exists_leaf_chart (seed : Q)
    {q}
    (hq : RespectsSemanticsBelow (rows D sem hA field fields hp) _ q) :
    ∃ a : Q, ∃ τ : ExtOrd → ExtOrd, Witness (gTop 1) τ ∧
      (∀ x, τ x ≤ q (leafOccurrence D hA a)) ∧
      ∀ d, τ (ladderRow D hA field fields
        (SupportLadderRows.leaf (Nat.succ_pos _) a) d.1) = q d := by
  obtain ⟨a, hmax⟩ := exists_maximal_leaf D sem hA field fields hp seed hq
  let c := leafOccurrence (X := X) D hA a
  let self : (carrier D hA).below
      _ := ⟨c.1, GradedLe.refl _⟩
  have hg : (carrier D hA).grade c.1 = 1 :=
    congrArg Prod.snd (added_index D hA _)
  obtain ⟨τ, hτ, hb, hr⟩ := exists_bounded_exact_capped_witness
    (c := self) (fun d => d.2.2) (hq.orderly c).symm (hq.locality c)
  refine ⟨a, τ, by aesop, hb, ?_⟩
  intro d
  let e : (carrier D hA).below
      ((carrier D hA).cell c.1) := ⟨d.1, by
        grind [leafOccurrence, added_index]⟩
  have hh := hr e
  have he := row_added D sem hA field fields hp
    _ e
  change (rows D sem hA field fields hp).E c.1 e =
    ladderRow D hA field fields _ d.1 at he
  rw [he] at hh
  exact hh.trans (min_eq_left (hmax d))

/-- Cap first, then extract the serving leaf. The witness is globally bounded by
the original cap, and reads every capped physical coordinate. -/
theorem exists_capped_leaf_chart (seed : Q)
    {q}
    (hq : RespectsSemanticsBelow (rows D sem hA field fields hp) (A, 1) q)
    {γ} (hγ : SelfVis 1 γ) :
    ∃ a : Q, ∃ τ : ExtOrd → ExtOrd, Witness (gTop 1) τ ∧
      (∀ x, τ x ≤ γ) ∧ ∀ d,
        τ (ladderRow D hA field fields (SupportLadderRows.leaf (Nat.succ_pos _) a) d.1) =
          min (q d) γ := by
  obtain ⟨a, τ, hw, hb, hr⟩ := exists_leaf_chart D sem hA field fields hp seed (hq.cap hγ)
  exact ⟨a, τ, hw, by grind, hr⟩

end
end VaughtConjecture.Knight.RelativeLadderLayer
