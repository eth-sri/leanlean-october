module

public import Erdos821.S2Empty.EmptyBoundaryMass

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Empty

open Erdos821.Blueprint.Graph

abbrev SmallLabels (P : PrimeGroups) (M) :=
  (g : P.SmallGroup) → Fin M → P.Prime g.val

abbrev SmallLocalResidues (P : PrimeGroups) (g : P.SmallGroup) :=
  (p : P.Prime g.val) → ZMod p.val

def smallLocalGood {P } {M } (g)
    (y : SmallLocalResidues P g) (a : Fin M → P.Prime g.val)  :=
  Function.Injective a ∧ ∀ i, y (a i) = 0

def piProductEquiv {G : Type*} {A B : G → Type*} :
    ((∀ g : G, A g) × (∀ g : G, B g)) ≃ (∀ g : G, A g × B g) where
  toFun z g := (z.1 g, z.2 g)
  invFun z := (fun g => (z g).1, fun g => (z g).2)
  left_inv z := by simp
  right_inv z := by simp

