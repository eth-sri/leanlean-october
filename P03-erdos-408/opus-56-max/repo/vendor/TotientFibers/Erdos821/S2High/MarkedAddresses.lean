module

public import Erdos821.S2High.PivotAssignments

@[expose] public noncomputable section

namespace Erdos821.S2High

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J n B : ℕ}

local notation "PivotAddrFin" => BirthAddressFin P (J + F.ell) n B

abbrev PivotBlocks (pi : Finset (Finset PivotAddrFin)) := {C : Finset PivotAddrFin // C ∈ pi}

def performedAddressSet (pi : Finset (Finset PivotAddrFin))  :=
  pi.biUnion id

def blockContaining (pi : Finset (Finset PivotAddrFin))
    (j : PivotAddrFin) (hj : j ∈ performedAddressSet pi) : PivotBlocks pi := by
  classical
  let h := Finset.mem_biUnion.mp hj
  exact ⟨Classical.choose h, (Classical.choose_spec h).1⟩

theorem blockContaining_mem (pi : Finset (Finset PivotAddrFin))
    (j : PivotAddrFin) (hj : j ∈ performedAddressSet pi) :
    j ∈ (blockContaining pi j hj).val := by
  classical
  exact (Classical.choose_spec (Finset.mem_biUnion.mp hj)).2
