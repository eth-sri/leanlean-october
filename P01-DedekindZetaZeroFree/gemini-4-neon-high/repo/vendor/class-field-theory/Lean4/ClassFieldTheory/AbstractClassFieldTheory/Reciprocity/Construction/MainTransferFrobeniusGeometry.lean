module

public import ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainNaturality
public import GaloisCohomology.ProfiniteIntegers.TopologicalGeneration
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure

@[expose] public section

universe u

namespace ClassFormation

open KummerTheory CyclicCohomology CategoryTheory

theorem transferNormNaturality_intermediateExtension_normal
    {G : Type u} [Group G] [TopologicalSpace G]
    (K K' L : ClosedSubgroup G)
    (hLK' : L.toSubgroup ≤ K'.toSubgroup) (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [hLnormal : (extensionSubgroup (G := G) K L (hLK'.trans hK'K)).Normal] :
    (extensionSubgroup (G := G) K' L hLK').Normal := by
  have hcomap : extensionSubgroup (G := G) K' L hLK' =
      (extensionSubgroup (G := G) K L (hLK'.trans hK'K)).comap (Subgroup.inclusion hK'K) := rfl
  exact hcomap ▸ hLnormal.comap (Subgroup.inclusion hK'K)

end ClassFormation
