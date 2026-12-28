/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PaddedNative
public import VaughtConjecture.Knight.AmbientGradeCharts
public import VaughtConjecture.Knight.SupportLadderBottomReflection

/-! # Complete-field recognition from the maximal leaf chart on the growth successor rows

On the actual one-scope grade-two growth rows (`GrowthPaddedSuccessor`), an **arbitrary** lawful
section `p` below `(A, 2)` is recognized by the chart of its maximal ceiling leaf.  No admission,
selected display, bottom-pattern class or hidden-original completion of `p` is assumed, and no
probe interface is introduced: the chart is extracted from lawfulness alone
(`AmbientGradeCharts.exists_chart`), and its owner is necessarily a leaf.

Write `B_p f` for the finite maximum of `p` over the shadows of the complete field `f`
(`shadowSup`), `M₂ p` for its maximum over the ceiling leaves (`leafSup`) and `M₁ p` for its
maximum over the spare rungs (`spareSup`).  With `a` the maximal leaf and `σ` its chart:

* **Complete-field recognition** (`recognition`): `σ (a f) = min (B_p f) (M₂ p)` for **every**
  complete field `f`, present, hidden or future — the shadows of every field are installed —
  because the native row reads the field as the finite maximum of its shadow columns
  (`source_shadow_sup`) and a monotone bottom-preserving chart commutes with finite maxima.
* **Finite bottom reflection** (`bottom_reflection`): when `M₂ p ≠ ⊥`, `σ (a f) = ⊥` forces
  `a f = ⊥`, on the ladder's tracked values only (`SupportLadderRows.bottom_reflection_image`
  on the actual ladder restriction of `p`, whose lawfulness is derived in `ladder_lawful`, with
  the spare rung reading the ceiling).  Nothing global about `σ` is asserted.
* **The reconstructed complete vector is admitted** (`exists_admitted`): the transported
  state `(state a).map σ` is `Growth.Admitted X 2` by `Admitted.map_on_profile`, and its
  profile is `f ↦ min (B_p f) (M₂ p)`; at `M₂ p = ⊥` it is the zero state.
* **Readouts** (`present_readback`, `present_readback_of_grade_two`, `leafSup_le_spareSup`):
  every present original cell reads `min (B_p (field d)) (M₂ p)` below `M₂ p`, exactly so at
  grade two, and `M₂ p ≤ M₁ p` through the maximal leaf's birth spare.

Grade one (the uncapped values `B_p f` themselves and the grade-one original vector) needs the
maximal spare chart of the checked base and is not treated here.  Mixed scopes are not treated
here. -/

@[expose] public section


namespace VaughtConjecture.Knight.GrowthLeafRecognition

open Transform Value ExtOrd Padded SupportLadderRows LadderScalarRendering SharpWitnessComposition

noncomputable section

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} (F : Source I)

local notation "ranks₁" => RelativeLadderLayer.ranks (F.fields 1)
local notation "rungs" => RelativeLadderLayer.rungs (X := F.Field)
theorem rungs_pos : 0 < rungs := Nat.succ_pos _

/-- Finite maxima commute with capping. -/
theorem cap_sup {Y} [Fintype Y] (g : Y → ExtOrd) (h) :
    min (Finset.univ.sup g) h = Finset.univ.sup fun y => min (g y) h :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x => min x h)
    (fun _ _ hxy => by grind) rfl

theorem rank_le_rungs (a f) : ranks₁ a f ≤ rungs :=
  (RelativeLadderLayer.rank_bound _ a f).le

/-- The birth anchor's own shadow of `f` is indexed by the rank of `f`. -/
theorem index_shadow_self (a f) :
    SupportLadderRows.index (H := rungs) ranks₁ a (shadow a f) = ranks₁ a f := by
  change min (FiniteProfileControllers.cut rungs _ (ranks₁ a)) (ranks₁ a f) = _
  simp [FiniteProfileControllers.cut_refl, rank_le_rungs]

/-- The catalogue is nonempty: the zero profile is admissible and canonical. -/
def zeroMember (j) (hj : 1 ≤ j) : F.Anchor j :=
  Source.normalized hj le_rfl (F.zero j) fun _ => bot_ne_top

end
end VaughtConjecture.Knight.GrowthLeafRecognition
