/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Programs.LightModel
public import ThreeSumApsp.Programs.Sec3.Theorem21a.Convolution.Host

/-!
# Convolution-3SUM from Exact Triangle: the claim

Theorem 21(a), after [VW13, Theorem 4.3].  The arithmetic that turns the
host `isHost_c3` into the transfer of running times: if Exact Triangle is solved in time T, then
Convolution-3SUM on N numbers of absolute value at most u is solved in time
O(N^{3/2}) (1 + log u) + 2 (⌊√N⌋ + 1) T(⌊√N⌋ + 1, 3u) (`c3_solvedIn_explicit`,
`claim_VW13_Theorem_4_3`).

The host's own work is a cubic polynomial in ⌊√N⌋ (`exists_c3Own_le`), and the instances have
⌊√N⌋ + 1 ≤ 2 √N vertices per part (`natSqrt_succ_le`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp

/-- The host's own work: its time over a solver that takes no time. -/
def c3Own N := c3Time (fun _ _ => 0) N 0

/-- The time of the host is its own work and 2 (⌊√N⌋ + 1) runs of the solver. -/
theorem c3Time_eq T N U :
    c3Time T N U = c3Own N + 2 * (Nat.sqrt N + 1) * T (Nat.sqrt N + 1) (2 * U + 1) := by
  unfold c3Own c3Time c3RoundTime
  ring

end Light.Sec3
