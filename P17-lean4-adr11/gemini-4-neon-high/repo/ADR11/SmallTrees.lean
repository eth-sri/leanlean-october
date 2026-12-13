module

public import ADR11.Basic

@[expose] public section

namespace ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

def hierarchyOf (C : Finset (Finset X)) : Finset (Finset X) :=
  insert univ (C ∪ univ.image fun x => {x})

def treeOfClusters (C : Finset (Finset X)) : Finset (Finset X) :=
  unroot (hierarchyOf C)

def balanced4 : Finset (Finset (Fin 4)) := hierarchyOf {{0, 1}, {2, 3}}
def caterpillar4 : Finset (Finset (Fin 4)) := hierarchyOf {{0, 1}, {0, 1, 2}}
def balanced5 : Finset (Finset (Fin 5)) := hierarchyOf {{0, 1}, {0, 1, 2}, {3, 4}}
def caterpillar5 : Finset (Finset (Fin 5)) := hierarchyOf {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}}
def pseudocaterpillar5 : Finset (Finset (Fin 5)) := hierarchyOf {{0, 1}, {3, 4}, {0, 1, 3, 4}}

def t5List : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,1),(0,2,3),(0,2,4),(0,3,1),(0,3,2),(0,3,4),(0,4,1),(0,4,2),(0,4,3),(1,2,0),(1,3,0),(1,4,0)]

def T5 : ℕ → Finset (Finset (Fin 5))
  | 0 => ∅
  | i + 1 => match t5List[i]? with
    | some (a, b, c) => treeOfClusters {{a, b}, {a, b, c}}
    | none => ∅

noncomputable def u (σ : SpeciesTree (Fin 5)) (i : ℕ) : ℝ :=
  σ.unrootedDist id (T5 i)

end ADR11
