module

public import Erdos821.S2High.PivotAddresses

@[expose] public noncomputable section

namespace Erdos821.S2High

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m n B : ℕ} {A : Model F P J m}

abbrev BirthAddressFin (P) (M n B) :=
  Fin (Fintype.card (Erdos821.S2Core.BirthAddress P M n B))

def blockPivotIndex (pi : Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi}) :
    BirthAddressFin P (J + F.ell) n B :=
  birthBlockPivot C.val (Finset.card_pos.mp (by
    have hcard := hpi.1 C.val C.property
    omega))

def blockPivotGroup (pi : Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi})  :=
  birthAddressGroup ((Fintype.equivFin
    (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm (blockPivotIndex pi hpi C))

def PivotAssignment (pi : Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) :=
  (C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi}) →
    P.Prime (blockPivotGroup pi hpi C)

variable (H : Erdos821.S2Core.MemoryHistory A n) (pi : Finset (Finset (BirthAddressFin P (J + F.ell) n B))) (hpi : BirthCollection pi)

def PivotCompatible (values : PivotAssignment pi hpi)  :=
  ∀ C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi},
    ∀ j ∈ C.val,
      H.addressPerformed B ((Fintype.equivFin
        (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j) ∧
      H.addressValue B ((Fintype.equivFin
        (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j) = (values C).val

theorem birthEvent_iff_exists_pivotAssignment :
    birthEvent (H.performedFin B) (H.valueFin B) pi ↔
      ∃ values, PivotCompatible H pi hpi values := by
  classical
  constructor
  · intro he
    let values : PivotAssignment pi hpi := fun C =>
      ⟨H.valueFin B (blockPivotIndex pi hpi C), by
        exact addressValue_mem_group H _ (by simpa [Erdos821.S2Core.MemoryHistory.performedFin] using (he C.val C.property).1 (by exact birthBlockPivot_mem _ _))⟩
    refine ⟨values, ?_⟩
    intro C j hj
    refine ⟨by simpa [Erdos821.S2Core.MemoryHistory.performedFin] using (he C.val C.property).1 hj, ?_⟩
    exact (he C.val C.property).2 j hj (blockPivotIndex pi hpi C) (birthBlockPivot_mem _ _)
  · rintro ⟨values, hv⟩
    intro C hC
    constructor
    · intro j hj
      simpa [Erdos821.S2Core.MemoryHistory.performedFin] using (hv ⟨C, hC⟩ j hj).1
    · intro i hi j hj
      exact (show H.valueFin B i = (values ⟨C, hC⟩).val by simpa [Erdos821.S2Core.MemoryHistory.valueFin] using (hv ⟨C, hC⟩ i hi).2).trans (show H.valueFin B j = (values ⟨C, hC⟩).val by simpa [Erdos821.S2Core.MemoryHistory.valueFin] using (hv ⟨C, hC⟩ j hj).2).symm
