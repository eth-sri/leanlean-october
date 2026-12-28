module

public import Erdos821.S2.MemoryEdge
public import Erdos821.S2.EdgeTasks

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def targetSmall (A : Model F P J m) {n : ℕ} (i : Fin n)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) : P.SmallResidues :=
  translateSmallResidues
    (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
    (permuteActive c.1 s).1

def targetMem (A : Model F P J m) {n : ℕ} (i : Fin n)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (g : P.BigGroup) : P.Memory (g : P.Group) :=
  translateMemory
    (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (permuteActive c.1 s).2.1 c.2.2.2.1)
    (deleteMemoryIndices ((permuteActive c.1 s).2.2 g) (retrievedIndices c.2.2.2.2 g) +
      storedMemory ((permuteActive c.1 s).2.1 (g : P.Group)) (c.2.2.2.2.1 g))

variable (A : Model F P J m) {n : ℕ} (i : Fin n) (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) (h : edgeChoiceValid A .all i s t c)
include h

lemma valid_target_small :
    t.1 = targetSmall A i s c := by
  have h3 := (show rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1 (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 by simpa [edgeChoiceValid] using h.1).2.2.2.2.1
  rw [show (permuteActive c.2.1 t).1 = t.1 from rfl] at h3
  unfold targetSmall
  exact h3

lemma valid_target_mem (g) :
    t.2.2 g = targetMem A i s c g := by
  have hmem := (((show rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1 (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 by simpa [edgeChoiceValid] using h.1).2.2.2.2.2 g).2.2.2.2)
  rw [show (permuteActive c.2.1 t).2.2 g = t.2.2 g from rfl] at hmem
  unfold targetMem
  exact hmem
