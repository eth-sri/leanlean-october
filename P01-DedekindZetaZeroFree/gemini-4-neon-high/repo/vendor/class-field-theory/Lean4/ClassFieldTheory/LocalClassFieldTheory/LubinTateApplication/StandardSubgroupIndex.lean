module

public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
public import ValuedFieldTheory.LocalField.DiscreteValuationField.Basic
public import ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.ResidueQuotient
public import ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.TeichmullerDecomposition
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.IdealQuotients
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ValuationExactSequence
public import ClassFieldTheory.LubinTate.FiniteLevel.FiniteParameters
public import ClassFieldTheory.LubinTate.FiniteLevel.NormSubgroup

@[expose] public section

namespace LubinTate

theorem subgroup_eq_of_le_of_index_eq_of_ne_zero
    {G : Type*} [Group G] {H N : Subgroup G}
    (hHN : H ≤ N) (hindex : H.index = N.index) (hindex_ne : H.index ≠ 0) : H = N := by
  let _ : H.FiniteIndex := ⟨hindex_ne⟩
  refine le_antisymm hHN (by_contra fun hNH => ?_)
  have hi := Subgroup.index_strictAnti (lt_of_le_of_ne hHN fun h => hNH h.symm.le)
  exact Nat.lt_irrefl _ (hindex ▸ hi)

end LubinTate
