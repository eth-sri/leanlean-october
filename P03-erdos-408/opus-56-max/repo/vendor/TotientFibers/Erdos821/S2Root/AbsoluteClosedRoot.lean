module

public import Erdos821.S2.AbsoluteRootTask
public import Erdos821.P3Tail.MemoryTail

/-! Absolute bounds for the closed residue paths. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Root

open Erdos821.Blueprint.Graph

theorem visitQ_nonneg (F : FixedData) (n) (i) :
    0 ≤ visitQ F.q n i := by
  unfold visitQ
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact F.q_pos.le
