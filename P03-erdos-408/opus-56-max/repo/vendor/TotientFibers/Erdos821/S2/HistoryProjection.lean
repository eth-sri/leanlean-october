module

public import Erdos821.S2.LiveGrowth
public import Erdos821.S2.ResiduePaths

/-! Forgetting a distinct memory history gives a compatible physical label path. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem smallPhysical_act_iff {M : ℕ} (y : P.SmallResidues) (π : P.Permutations M) (a) :
    P.smallPhysical y (P.act π a) ↔ P.smallPhysical y a := by
  constructor
  · intro hs g
    constructor
    · intro i j he
      exact (π g.val).symm.injective ((hs g).1 (by simpa only [PrimeGroups.act, Equiv.apply_symm_apply] using he))
    · intro i
      exact Eq.mp (congrArg (fun p => y g p = 0) (by simp [PrimeGroups.act]))
        ((hs g).2 ((π g.val).symm i))
  · intro hs g
    exact ⟨(hs g).1.comp (π g.val).injective, fun i => (hs g).2 (π g.val i)⟩

theorem translateSmallResidues_zero (y : P.SmallResidues) : translateSmallResidues 0 y = y := by
  funext g p
  simp [translateSmallResidues]

theorem translateSmallResidues_add (delta epsilon : ℤ) (y : P.SmallResidues) :
    translateSmallResidues (delta + epsilon) y =
      translateSmallResidues epsilon (translateSmallResidues delta y) := by
  funext g p
  simp only [translateSmallResidues, Int.cast_add, add_assoc]

theorem residuePath_offset_succ {A : Model F P J m} {n } (Q : ResiduePath A n) (i : Fin n) :
    Q.offset i.succ = Q.offset i.castSucc + Q.step i := by
  simpa only [ResiduePath.offset, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff] using
    sum_fin_through n Q.step i

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

def toResiduePath : ResiduePath A n where
  labels := fun i => (H.before i).2.1
  sourcePerm := fun i => (H.edge i).1
  targetPerm := fun i => (H.edge i).2.1
  pattern := fun i => (H.edge i).2.2.1
  free := fun i => (H.edge i).2.2.2.1

theorem smallPhysical_before (hn : 0 < n) (hH : H.Valid) (i) :
    P.smallPhysical (H.before i).1 (H.before i).2.1 := by
  refine Fin.cases ?_ (fun j => ((smallPhysical_act_iff _ _ _).mp ((hH.2.2.2 j).1.2.1))) i
  · let e : Fin n := ⟨0, hn⟩
    rw [(hH.2.2.1 0).1, (hH.2.2.1 0).2.1]
    exact (smallPhysical_act_iff _ _ _).mp ((hH.2.2.2 e).1.1)

theorem toResiduePath_valid (hTask : EdgeLiveConservationTask) (hn : 0 < n)
    (hH : H.Valid) (hd : H.DistinctBirths) : H.toResiduePath.Valid := by
  constructor
  · intro i g
    by_cases hg : P.big g = true
    · exact (H.big_active_injective hTask hH hd i ⟨g, hg⟩).1
    · exact (H.smallPhysical_before hn hH i ⟨g, by grind⟩).1
  · intro i
    dsimp only [toResiduePath, ResiduePath.source, ResiduePath.target]
    rw [(hH.2.2.1 i.castSucc).2.1]
    exact ⟨(hH.2.2.2 i).1.2.2.1, (hH.2.2.2 i).1.2.2.2.1⟩

theorem toResiduePath_valid_of_distinct (hn : 0 < n) (hH : H.Valid) (hd : H.DistinctBirths) :
    H.toResiduePath.Valid := H.toResiduePath_valid EdgeLiveConservationTask_proof hn hH hd

variable (hH : H.Valid)
include hH

theorem small_residue_step (i) :
    (H.before i.succ).1 = translateSmallResidues (H.toResiduePath.step i) (H.before i.castSucc).1 := by
  have he := (hH.2.2.2 i).1.2.2.2.2.1
  dsimp only [permuteActive] at he
  rwa [← (hH.2.2.1 i.castSucc).1, ← (hH.2.2.1 i.castSucc).2.1] at he

theorem small_residue_translation (i) :
    (H.before i).1 = translateSmallResidues (H.toResiduePath.offset i) (H.before 0).1 := by
  induction i using Fin.induction with
  | zero => rw [ResiduePath.offset_zero, translateSmallResidues_zero]
  | succ i ih =>
      calc
        _ = _ := H.small_residue_step hH i
        _ = _ :=
          congrArg (translateSmallResidues (H.toResiduePath.step i)) ih
        _ = _ :=
          (translateSmallResidues_add _ _ _).symm
        _ = _ := by rw [residuePath_offset_succ]
