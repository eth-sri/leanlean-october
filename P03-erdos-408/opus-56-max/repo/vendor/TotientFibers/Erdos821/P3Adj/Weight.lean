module

public import Erdos821.P3Adj.Factor
public import Erdos821.P3Adj.Basic
public import Erdos821.Blueprint.Graph

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Adj

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {n : ℕ} {i : Fin (n + 1)}

/-- eta is positive since visitQ < 1. -/
lemma eta_pos (F) (n) (i) : 0 < eta F n i := by
  unfold eta
  have hq : visitQ F.q n i < 1 := by
    unfold visitQ
    by_cases h : i.val = 0 ∨ i.val = n
    · rw [ite_eq_left h]
      have h := Real.sqrt_lt_sqrt F.q_pos.le F.q_lt
      grind
    · rw [ite_eq_right h]
      exact F.q_lt
  linarith
