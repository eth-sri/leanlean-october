/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CoatomBoundaryExtension
public import VaughtConjecture.Knight.SeparatedSourceLayerCarrier

/-! # Exact ordered grade cuts of the retained boundary and lifting transport -/

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd CoatomBoundaryExtension

namespace GradeCutBoundary
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} (D : CellScheme A) (j : ℕ)

def inventory : Finset (Cell D) := Finset.univ.filter (fun d => D.grade d ≤ j)

def scheme : CellScheme A where
  plan := D.plan
  isPlan := D.isPlan
  card := (inventory D j).card
  cell c := D.cell ((inventory D j).orderEmbOfFin rfl c)
  cell_mem _ := D.cell_mem _

def toCell : Cell (scheme D j) ↪o Cell D := (inventory D j).orderEmbOfFin rfl

theorem grade_bound (d : Cell (scheme D j)) : D.grade (toCell D j d) ≤ j :=
  (Finset.mem_filter.mp ((inventory D j).orderEmbOfFin_mem rfl d)).2

theorem exhaustive {d : Cell D} (hd : D.grade d ≤ j) : ∃ c, toCell D j c = d := by
  have hm : d ∈ Set.range ((inventory D j).orderEmbOfFin (k := (inventory D j).card) rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
  exact hm

def fromCell (d : Cell D) (hd : D.grade d ≤ j) : Cell (scheme D j) := (exhaustive D j hd).choose

theorem to_from (d : Cell D) (hd : D.grade d ≤ j) : toCell D j (fromCell D j d hd) = d :=
  (exhaustive D j hd).choose_spec

def belowEquiv (BJ : Finset ι × ℕ) (hBJ : BJ.2 ≤ j) : (scheme D j).below BJ ≃ D.below BJ :=
  Equiv.ofBijective (fun d => ⟨toCell D j d.1, d.2⟩) ⟨
    fun _ _ hab => Subtype.ext ((toCell D j).injective (congrArg (fun z : D.below BJ => z.1) hab)),
    fun d => let ⟨c, hc⟩ := exhaustive D j (d.2.2.trans hBJ)
      ⟨⟨c, by show GradedLe (D.cell (toCell D j c)) BJ; rw [hc]; exact d.2⟩, Subtype.ext hc⟩⟩

variable (sem : Semantics D)

def rows : Semantics (scheme D j) where
  E c d := sem.E (toCell D j c) (belowEquiv D j ((scheme D j).cell c) (grade_bound D j c) d)
  orderly c _ := sem.orderly (toCell D j c) _

theorem respects_iff (BJ : Finset ι × ℕ) (hBJ : BJ.2 ≤ j) (p : (scheme D j).below BJ → ExtOrd) :
    RespectsSemanticsBelow (rows D j sem) BJ p ↔
      RespectsSemanticsBelow sem BJ (p ∘ (belowEquiv D j BJ hBJ).symm) :=
  respects_iff_of_equiv (belowEquiv D j BJ hBJ) (fun _ => rfl) (fun _ _ => Iff.rfl)
    (fun _ _ _ => rfl) p

theorem pullback_respects {BJ : Finset ι × ℕ} (hBJ : BJ.2 ≤ j)
    {p : D.below BJ → ExtOrd} (hp : RespectsSemanticsBelow sem BJ p) :
    RespectsSemanticsBelow (rows D j sem) BJ (p ∘ belowEquiv D j BJ hBJ) :=
  (respects_iff D j sem BJ hBJ _).mpr (by simpa only [Function.comp_def, Equiv.apply_symm_apply] using hp)

theorem restrict_respects {p : Cell D → ExtOrd} (hp : RespectsSemantics sem p) :
    RespectsSemantics (rows D j sem) (fun d => p (toCell D j d)) :=
  (pullback_respects D j sem le_rfl (hp.toBelow (A, j))).toRespects
    fun d => ⟨D.isPlan.subset_of_mem (D.scope_mem_plan _), grade_bound D j d⟩

theorem consistent (hs : sem.IsConsistent) : (rows D j sem).IsConsistent :=
  fun c => pullback_respects D j sem (grade_bound D j c) (hs (toCell D j c))

theorem proper (hp : ∀ d : Cell D, D.scope d ≠ A) (d : Cell (scheme D j)) :
    (scheme D j).scope d ≠ A := hp (toCell D j d)

end
end GradeCutBoundary

namespace GradeCutLifting
open GradeCutBoundary

theorem lift_iff {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
    (sem : Semantics D) (k : ℕ) {I J : Finset ι × ℕ} (h : GradedLe I J) (hJ : J.2 ≤ k) :
    CappedLift (rows D k sem) h ↔ CappedLift sem h := by
  let eI := belowEquiv D k I (h.2.trans hJ)
  let eJ := belowEquiv D k J hJ
  have hm (d : (scheme D k).below I) : eJ (CellScheme.below.mono h d) = CellScheme.below.mono h (eI d) := rfl
  have hi (d : D.below I) : eJ.symm (CellScheme.below.mono h d) = CellScheme.below.mono h (eI.symm d) :=
    eJ.injective (by rw [Equiv.apply_symm_apply, hm, Equiv.apply_symm_apply])
  refine ⟨fun hl p q γ hp hq hγ hag => ?_, fun hl p q γ hp hq hγ hag => ?_⟩
  · obtain ⟨r, hr, hc, hread⟩ := hl (p ∘ eI) (q ∘ eJ) γ
      (pullback_respects D k sem (h.2.trans hJ) hp) (pullback_respects D k sem hJ hq) hγ
      (fun d => hag (eI d))
    exact ⟨r ∘ eJ.symm, (respects_iff D k sem J hJ r).mp hr,
      fun d => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hc (eJ.symm d),
      fun d => by rw [Function.comp_apply, hi, hread]; exact congrArg p (eI.apply_symm_apply d)⟩
  · obtain ⟨r, hr, hc, hread⟩ := hl (p ∘ eI.symm) (q ∘ eJ.symm) γ
      ((respects_iff D k sem I (h.2.trans hJ) p).mp hp) ((respects_iff D k sem J hJ q).mp hq) hγ
      (fun d => by simpa only [Function.comp_apply, hi] using hag (eI.symm d))
    exact ⟨r ∘ eJ, pullback_respects D k sem hJ hr,
      fun d => by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hc (eJ d),
      fun d => by rw [Function.comp_apply, hm, hread]; exact congrArg p (eI.symm_apply_apply d)⟩

end GradeCutLifting

end VaughtConjecture.Knight
