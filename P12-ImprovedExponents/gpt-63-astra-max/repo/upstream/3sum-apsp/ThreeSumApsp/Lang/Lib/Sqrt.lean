/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Lang.Tactics
public import Mathlib.Tactic.Positivity

/-!
# The integer square root by counting up

sqrt(K) returns ⌊√K⌋ within `sqrtTime K` steps (`sqrt_meets`), by running through the squares 1, 4,
9, …: after (k + 1)² comes (k + 1)² + 2k + 3.  It does not touch the memory.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Sqrt

/- The local variables of sqrt: the argument K, which the result replaces, the candidate k, and the
square (k + 1)². -/
numbered_from 0 Arg Cand Square

end Sqrt

open Sqrt in
/-- sqrt(K). -/
def sqrtBody :=
  Cand ≔ 0 ;;
  Square ≔ 1 ;;
  .while (Square ≤' Arg) (
    Square ≔ Square +' 2 *' Cand +' 3 ;;
    Cand ≔ Cand +' 1) ;;
  Arg ≔ Cand

/-- The time of sqrt. -/
@[simp] def sqrtTime K := 18 * Nat.sqrt K + 12

/-- **sqrt(K)** returns ⌊√K⌋ and leaves the memory as it is. -/
theorem sqrt_meets {p K : ℕ} (hp : P[p]? = some sqrtBody) μ
    (hword : ↑(3 * K + 4) ≤ lim.word) :
    Meets lim P p d [K] μ (sqrtTime K) fun r μ' => r = (Nat.sqrt K) ∧ μ' = μ := by
  have hle := Nat.sqrt_le K
  have hlt := Nat.lt_succ_sqrt K
  have hself := Nat.sqrt_le_self K
  refine .of_body hp ?_
  -- k := 0; sq := 1
  light_set 0
  light_set 1
  -- while sq ≤ K.  Before round i, k = i and sq = (i + 1)².
  refine Ends.next _ (Ends.whileBlock
    (fun i σ => σ = ⟨frame [K, i, ((i + 1) * (i + 1) : ℕ)], μ⟩) (Nat.sqrt K) (by simp) ?round ?done
    le_rfl)
  case round =>
    rintro i _ hi rfl
    have hsq : (i + 1) * (i + 1) ≤ Nat.sqrt K * Nat.sqrt K := by nlinarith
    rw [show (i + 1 + 1) * (i + 1 + 1) = (i + 1) * (i + 1) + 2 * i + 3 by ring]
    generalize (i + 1) * (i + 1) = q at hsq
    -- The test is safe and holds.  sq := sq + 2 k + 3; k := k + 1 is safe and leads to the next
    -- state.
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    generalize (Nat.sqrt K + 1) * (Nat.sqrt K + 1) = q at hlt
    refine ⟨by light_side, by light_side, ?_⟩
    -- the result is k
    light_set (Nat.sqrt K)
    simp

end Light
