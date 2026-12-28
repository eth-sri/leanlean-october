module

public import Erdos821.P3Edge.RowSupport

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def mkTarget (A : Model F P J m) {n } (i : Fin n)
    (s) :
    EdgeChoice A s × P.Labels (J + F.ell) → P.MemoryState (J + F.ell) :=
  fun p => (targetSmall A i s p.1, p.2, fun g => targetMem A i s p.1 g)
