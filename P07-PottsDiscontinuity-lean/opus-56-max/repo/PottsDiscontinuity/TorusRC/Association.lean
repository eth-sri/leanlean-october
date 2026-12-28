module

public import PottsDiscontinuity.TorusRC.IndexedFK
public import PottsDiscontinuity.TorusRC.LiftedPaths
public import PottsDiscontinuity.TorusRC.Measure
public import PottsDiscontinuity.TorusRC.MeasureFacts

/-! # FKG association for the critical indexed torus law -/

@[expose] public section

open Finset
open scoped BigOperators

namespace PottsDiscontinuity.TorusRC

open Torus

variable {N M : ℕ}

def openIndexSet (A : RCConfig N M) : Finset (Fin N × Fin M) :=
  univ.filter fun v => A v = true

private theorem openIndexSet_inf (A B : RCConfig N M) :
    openIndexSet (A ⊓ B) = openIndexSet A ∩ openIndexSet B := by
  ext v
  simp only [openIndexSet, mem_filter, mem_univ, true_and, mem_inter]
  change (A v ⊓ B v = true) ↔ (A v = true ∧ B v = true)
  cases A v <;> cases B v <;> decide

private theorem openIndexSet_sup (A B : RCConfig N M) :
    openIndexSet (A ⊔ B) = openIndexSet A ∪ openIndexSet B := by
  ext v
  simp only [openIndexSet, mem_filter, mem_univ, true_and, mem_union]
  change (A v ⊔ B v = true) ↔ (A v = true ∨ B v = true)
  cases A v <;> cases B v <;> decide

private theorem openCount_lattice (A B : RCConfig N M) :
    openCount (A ⊓ B) + openCount (A ⊔ B) = openCount A + openCount B := by
  unfold openCount
  change (openIndexSet (A ⊓ B)).card + (openIndexSet (A ⊔ B)).card =
    (openIndexSet A).card + (openIndexSet B).card
  rw [openIndexSet_inf, openIndexSet_sup, card_inter_add_card_union]

private theorem closedCount_lattice (A B : RCConfig N M) :
    closedCount (A ⊓ B) + closedCount (A ⊔ B) = closedCount A + closedCount B := by
  have hA := openCount_add_closedCount A
  have hB := openCount_add_closedCount B
  have hi := openCount_add_closedCount (A ⊓ B)
  have hu := openCount_add_closedCount (A ⊔ B)
  have ho := openCount_lattice A B
  omega

theorem torusRCWeight_lattice_condition (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (A B : RCConfig N M) :
    torusRCWeight hN hM q A * torusRCWeight hN hM q B ≤
      torusRCWeight hN hM q (A ⊓ B) * torusRCWeight hN hM q (A ⊔ B) := by
  let p : ℝ := (rcCriticalParameter q).val
  have hprod (C D : RCConfig N M) :
      torusRCWeight hN hM q C * torusRCWeight hN hM q D =
        (p ^ (openCount C + openCount D) *
          (1 - p) ^ (closedCount C + closedCount D)) *
            q.val ^ (clusterCount hN hM true C + clusterCount hN hM true D) := by
    have hp : (rcCriticalParameter q).val = p := rfl
    simp only [torusRCWeight, hp, pow_add]
    ring
  rw [hprod A B, hprod (A ⊓ B) (A ⊔ B), ← openCount_lattice A B,
    ← closedCount_lattice A B]
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_right₀ q.property (clusterCount_supermodular hN hM A B)
  · exact mul_nonneg (pow_nonneg (criticalParameter_pos q).le _)
      (pow_nonneg (sub_nonneg.mpr (criticalParameter_lt_one q).le) _)

theorem torusRCMass_lattice_condition (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (A B : RCConfig N M) :
    torusRCMass hN hM q A * torusRCMass hN hM q B ≤
      torusRCMass hN hM q (A ⊓ B) * torusRCMass hN hM q (A ⊔ B) := by
  simp only [torusRCMass]
  rw [div_mul_div_comm, div_mul_div_comm]
  exact (div_le_div_iff_of_pos_right
    (mul_pos (torusRCPartition_pos hN hM q) (torusRCPartition_pos hN hM q))).2
      (torusRCWeight_lattice_condition hN hM q A B)

end PottsDiscontinuity.TorusRC
