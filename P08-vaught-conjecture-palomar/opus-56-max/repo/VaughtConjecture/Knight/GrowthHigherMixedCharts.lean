/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthHigherMixedRows

/-! # Actual higher-owner charts and decreasing grade maxima

The row identities are consumed on an arbitrary lawful mixed prescription.
Each owner's own locality reads the complete shadow vector capped at that
owner. Its actual lower ceiling occurrences force the bounds needed for a
grade-dependent original projection. No cross-grade rendering equality occurs.
-/

@[expose] public section

namespace VaughtConjecture.Knight.GrowthHigherMixed
open AmalgamationPlan Transform Value ExtOrd Padded
open SupportLadderRows Padded
noncomputable section
variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι}
  {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} (F : Source I) (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)
  (t : ℕ) (ht : t + 2 ≤ A.card)
local notation "P" => tower F hA hB hC t ht
local notation "D" => carrier F hA hB hC t ht
local notation "Rows" => rows F hA hB hC t ht
local notation "Fld" => F.Field

variable (U : Finset ι) (hU : U ∈ R)
  (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U)
  (j : ℕ) (hj : j ≤ U.card) (hj0 : 1 ≤ j)
  {p : CellScheme.below (carrier F hA hB hC t ht) (U, j) → ExtOrd}

def nativeArgument (c) (hc : (P).carrier.scope c = A)
    (z : (D).below (U, j)) (hz : (D).grade z.1 ≤ (P).carrier.grade c) :
    (P).carrier.below ((P).carrier.cell c) :=
  ⟨erase F hA hB hC t ht z.1,
    ((P).carrier.isPlan.subset_of_mem ((P).carrier.scope_mem_plan _)).trans hc.symm.le,
    by simp_all [ScopeReplicationCarrier.erase_grade]⟩

theorem exists_owner_chart (hp : RespectsSemanticsBelow Rows _ p)
    (c hc hg) :
    ∃ τ : ExtOrd → ExtOrd, Witness (gTop ((P).carrier.grade c)) τ ∧
      ∀ (z hz),
        τ ((P).rows.E c (nativeArgument F hA hB hC t ht U j c hc z hz)) =
          min (p z) (p (place F hA hB hC t ht U hU hm j hj c hc hg)) := by
  let q := place F hA hB hC t ht U hU hm j hj c hc hg
  let self : (D).below _ := ⟨q.1, GradedLe.refl _⟩
  obtain ⟨τ, hτ, -, hr⟩ := exists_bounded_exact_capped_witness
    (c := self) (fun d => d.2.2) (hp.orderly q).symm (hp.locality q)
  have hgrade := congrArg Prod.snd (place_index F hA hB hC t ht U hU hm j hj c hc hg)
  change (D).grade q.1 = (P).carrier.grade c at hgrade
  change Witness (gTop ((D).grade q.1)) τ at hτ
  rw [hgrade] at hτ
  refine ⟨τ, hτ, ?_⟩
  intro z hz
  let d : (D).below ((D).cell q.1) :=
    ⟨z.1, by rw [place_index]; exact ⟨z.2.1, hz⟩⟩
  exact (congrArg τ ((P).rows.E_congr (erase_place F hA hB hC t ht U hU hm j hj c hc hg) rfl).symm).trans (hr d)

section Owner
variable (c : Cell (tower F hA hB hC t ht).carrier)
  (hc : (tower F hA hB hC t ht).carrier.scope c = A)
  (hg : (tower F hA hB hC t ht).carrier.grade c ≤ j)
  (O : Padded.Origin F hA hB hC t ht c)
  {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop ((tower F hA hB hC t ht).carrier.grade c)) τ)
  (hread : ∀ (z : CellScheme.below (carrier F hA hB hC t ht) (U, j))
      (hz : (carrier F hA hB hC t ht).grade z.1 ≤
        (tower F hA hB hC t ht).carrier.grade c),
    τ ((tower F hA hB hC t ht).rows.E c
      (nativeArgument F hA hB hC t ht U j c hc z hz)) =
        min (p z) (p (place F hA hB hC t ht U hU hm j hj c hc hg)))

include hτ hread in
theorem owner_recognition (f) :
    τ (O.member.1 f) =
      min (shadowSup F hA hB hC t ht U hU hm j hj hj0 p f)
        (p (place F hA hB hC t ht U hU hm j hj c hc hg)) := by
  rw [← O.row_shadow_sup, Finset.apply_sup_eq_sup_comp_of_linearOrder τ hτ.mono hτ.bot,
    shadowSup, GrowthLeafRecognition.cap_sup]
  apply Finset.sup_congr rfl
  intro a _
  exact (congrArg τ ((P).rows.E_congr rfl
    (by simp [erase_ladderAt])).symm).trans
      (hread _ ((congrArg Prod.snd (ladderAt_index F hA hB hC t ht U hU hm j hj hj0 _)).le.trans
      ((P).carrier.grade_pos c)))

include hread in
theorem owner_ceiling : τ (Padded.ceiling F O.birth) =
    p (place F hA hB hC t ht U hU hm j hj c hc hg) := by
  have he : (P).rows.E c (nativeArgument F hA hB hC t ht U j c hc
      _ (congrArg Prod.snd (place_index F hA hB hC t ht U hU hm j hj c hc hg)).le) =
        Padded.ceiling F O.birth :=
    ((P).rows.E_congr rfl (by simp [erase_place])).trans
      O.row_diagonal
  grind

include O hread in
/-- An actual earlier-grade occurrence, not just a numerical height bound. -/
theorem exists_lower_dominator (i) (hi : 1 ≤ i) (hic : i ≤ (P).carrier.grade c) :
    ∃ d : (D).below _, (D).cell d.1 = (U, i) ∧
      p (place F hA hB hC t ht U hU hm j hj c hc hg) ≤ p d := by
  obtain ⟨d, hd, hv⟩ := O.row_ceiling_at i hi (hic.trans_eq (congrArg Prod.snd O.owner_index))
  have hdg : (P).carrier.grade d.1 = i := by simp_all
  let z := place F hA hB hC t ht U hU hm j hj d.1 (by simp_all) (by omega)
  have hzi : (D).cell z.1 = (U, i) :=
    by grind [place_index]
  have hzg := (congrArg Prod.snd hzi).le.trans hic
  have he : (P).rows.E c (nativeArgument F hA hB hC t ht U j c hc z hzg) =
      Padded.ceiling F O.birth :=
    ((P).rows.E_congr rfl (erase_place F hA hB hC t ht U hU hm j hj ..)).trans hv
  have hr := hread z hzg
  rw [he, owner_ceiling F hA hB hC t ht U hU hm j hj c hc hg O hread] at hr
  grind

include O hτ hread in
theorem owner_original_readback (z d)
    (hz : erase F hA hB hC t ht z.1 = original F hA hB hC t ht d)
    (hzc : (D).grade z.1 ≤ (P).carrier.grade c) :
    min (p z) (p (place F hA hB hC t ht U hU hm j hj c hc hg)) =
      min (shadowSup F hA hB hC t ht U hU hm j hj hj0 p (F.field d))
        (p (place F hA hB hC t ht U hU hm j hj c hc hg)) := by
  have he : (P).rows.E c (nativeArgument F hA hB hC t ht U j c hc z hzc) =
      O.member.1 _ :=
    ((P).rows.E_congr rfl hz).trans (O.row_original d ⟨I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan d), by
    have he := ScopeReplicationCarrier.erase_grade _ B C z.1
    have hi := congrArg Prod.snd (original_index F hA hB hC t ht d)
    have hb := congrArg Prod.snd O.owner_index
    simp_all⟩)
  grind [owner_recognition]

end Owner

/-- Maximum over every actual occurrence of this grade, not just selected leaves. -/
def gradeMax (p : (D).below (U, j) → ExtOrd) (i : ℕ) : ExtOrd := by
  classical
  letI := Fintype.ofFinite ((D).below (U, j))
  exact Finset.univ.sup fun z =>
    if (D).grade z.1 = i then p z else ⊥

theorem le_gradeMax (p i z) (hz : (D).grade z.1 = i) :
    p z ≤ gradeMax F hA hB hC t ht U j p i := by
  classical
  let _ := Fintype.ofFinite ((D).below (U, j))
  have h := Finset.le_sup
    (f := fun w => if (D).grade w.1 = i then p w else ⊥) (Finset.mem_univ z)
  aesop

theorem chart_gradeMax {i} (Ch : AmbientGradeCharts.Chart Rows _ p i) :
    p Ch.owner = gradeMax F hA hB hC t ht U j p i := by
  classical
  refine le_antisymm (by simp [le_gradeMax, Ch.grade]) ?_
  apply Finset.sup_le
  intro z _
  split_ifs with hz
  · exact Ch.dominates z hz
  simp

include hU hj in
theorem exists_grade_chart (hp : RespectsSemanticsBelow Rows _ p)
    (i) (hi : 1 ≤ i) (hij : i ≤ j) (hit : i ≤ t + 2) :
    Nonempty (AmbientGradeCharts.Chart Rows _ p i) := by
  obtain ⟨c, hc⟩ := GrowthReplicatedRows.complete_through F hA hB hC t ht
    (V := (U, i)) (Plan.mem_gradedPlan.mpr ⟨hU, hi, hij.trans hj⟩) hit
  exact AmbientGradeCharts.exists_chart hp
    ⟨⟨c, by rw [hc]; exact ⟨le_rfl, hij⟩⟩, hc⟩

theorem exists_maximal_owner (hp : RespectsSemanticsBelow Rows _ p)
    (i) (hi : 1 ≤ i) (hij : i ≤ j) (hit : i ≤ t + 2) :
    ∃ (c : Cell _) (hc : (P).carrier.scope c = A)
      (hg : (P).carrier.grade c = i),
      p (place F hA hB hC t ht U hU hm j hj c hc (hg.le.trans hij)) =
        gradeMax F hA hB hC t ht U j p i := by
  obtain ⟨Ch⟩ := exists_grade_chart F hA hB hC t ht U hU j hj hp i hi hij hit
  have he := ScopeReplicationCharts.erase_index _ B C
    (GrowthReplicatedRows.proper_covered P) hm Ch.owner.1 Ch.index
  let c := erase F hA hB hC t ht Ch.owner.1
  have hc : (P).carrier.scope c = A := by aesop
  have hg : (P).carrier.grade c = i := by aesop
  refine ⟨c, hc, hg, ?_⟩
  have hv := GrowthReplicatedRows.copy_eq P hp Ch.owner
    (place F hA hB hC t ht U hU hm j hj c hc (hg.le.trans hij))
    (by change ((D).cell Ch.owner.1).1 ⊆ ((D).cell _).1
        rw [Ch.index, place_index])
    (by grind [erase_place])
  grind [chart_gradeMax]

include hU hm hj in
/-- Native lower ceilings force decreasing maxima, including comparison to
grade one. Nothing is inferred from independent selected renderings. -/
theorem gradeMax_antitone (hp : RespectsSemanticsBelow Rows _ p)
    (i k) (hi : 1 ≤ i) (hk : 2 ≤ k) (hik : i ≤ k)
    (hkj : k ≤ j) (hkt : k ≤ t + 2) :
    gradeMax F hA hB hC t ht U j p k ≤ gradeMax F hA hB hC t ht U j p i := by
  obtain ⟨c, hc, hg, hmax⟩ := exists_maximal_owner F hA hB hC t ht U hU hm j hj hp
    k (by omega) hkj hkt
  let O := Padded.origin F hA hB hC t ht c hc (hk.trans_eq hg.symm)
  obtain ⟨τ, hτ, hr⟩ := exists_owner_chart F hA hB hC t ht U hU hm j hj hp
    c hc _
  obtain ⟨d, hd, hle⟩ := exists_lower_dominator F hA hB hC t ht U hU hm j hj
    c hc _ O hr i hi (hik.trans_eq hg.symm)
  exact hmax.symm.le.trans (hle.trans (by simp_all [le_gradeMax]))

/-- Exact present-original readback at every grade at least two on the fixed
final carrier. Lower values are not clipped to a higher owner's maximum. -/
theorem original_readback (hp : RespectsSemanticsBelow Rows _ p)
    (z d)
    (hz : erase F hA hB hC t ht z.1 = original F hA hB hC t ht d)
    (hg2 : 2 ≤ (D).grade z.1) (hgt : (D).grade z.1 ≤ t + 2) :
    p z = min (shadowSup F hA hB hC t ht U hU hm j hj hj0 p (F.field d))
      (gradeMax F hA hB hC t ht U j p ((D).grade z.1)) := by
  obtain ⟨c, hc, hg, hmax⟩ := exists_maximal_owner F hA hB hC t ht U hU hm j hj hp
    ((D).grade z.1) (by omega) z.2.2 hgt
  let O := Padded.origin F hA hB hC t ht c hc (hg2.trans_eq hg.symm)
  obtain ⟨τ, hτ, hr⟩ := exists_owner_chart F hA hB hC t ht U hU hm j hj hp
    c hc _
  have he := owner_original_readback F hA hB hC t ht U hU hm j hj hj0
    c hc (hg.le.trans z.2.2) O hτ hr z d hz hg.symm.le
  grind [le_gradeMax]

end
end VaughtConjecture.Knight.GrowthHigherMixed
