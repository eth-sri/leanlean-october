module

public import Erdos821.S2.MemoryGhost
public import Erdos821.Blueprint.Graph

@[expose] public section

noncomputable section
open Erdos821.Blueprint.Graph Erdos821.S2Core

namespace Erdos821.P3Adj

lemma eta_pos (F : FixedData) (n : ℕ) (i : Fin (n + 1)) : 0 < eta F n i := by
  have hq : visitQ F.q n i < 1 := by
    unfold visitQ; split_ifs
    · simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt F.q_pos.le F.q_lt
    · exact F.q_lt
  unfold eta; linarith

end Erdos821.P3Adj
