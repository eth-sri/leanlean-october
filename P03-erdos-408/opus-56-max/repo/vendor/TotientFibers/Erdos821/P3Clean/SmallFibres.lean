module

public import Erdos821.P3Clean.Damping
public import Mathlib.Data.Fintype.CardEmbedding

/-! Counting the ell-slot extensions of a fixed ordered small prefix. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups} {g : P.Group}

def smallPrefixFibre (J ell) (y : (p : P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g)  :=
  Finset.univ.filter (fun a => Function.Injective a ∧ (∀ i, y (a i) = 0) ∧
    ∀ j, a (Fin.castAdd ell j) = d j)
