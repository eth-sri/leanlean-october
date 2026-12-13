/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Util.Index

@[expose] public section

namespace ThreeSumApsp.Spec

structure Ctr where
  band : ℕ
  block : ℕ
  off : ℕ

def ctrAt (k₀ n₀ I : ℕ) : Ctr := ⟨I / (k₀ * n₀), I / n₀ % k₀, I % n₀⟩

def stepCtr (k₀ n₀ : ℕ) (s : Ctr) : Ctr :=
  if s.off + 1 < n₀ then { s with off := s.off + 1 }
  else if s.block + 1 < k₀ then { s with block := s.block + 1, off := 0 }
  else ⟨s.band + 1, 0, 0⟩

theorem ctrAt_succ {k₀ n₀ : ℕ} (hk : 0 < k₀) (hn : 0 < n₀) (I : ℕ) :
    ctrAt k₀ n₀ (I + 1) = stepCtr k₀ n₀ (ctrAt k₀ n₀ I) := by
  have := Nat.mod_lt I hn; have := Nat.mod_lt (I / n₀) hk
  simp only [ctrAt, stepCtr, Nat.mul_comm k₀ n₀, ← Nat.div_div_eq_div_mul]
  split_ifs with hoff hlt
  · obtain ⟨h1, h2⟩ := Nat.succ_div_mod_of_lt hoff; rw [h1, h2]
  · obtain ⟨h1, h2⟩ := Nat.succ_div_mod_of_eq (show I % n₀ + 1 = n₀ by omega)
    obtain ⟨h3, h4⟩ := Nat.succ_div_mod_of_lt hlt; rw [h1, h2, h3, h4]
  · obtain ⟨h1, h2⟩ := Nat.succ_div_mod_of_eq (show I % n₀ + 1 = n₀ by omega)
    obtain ⟨h3, h4⟩ := Nat.succ_div_mod_of_eq (show I / n₀ % k₀ + 1 = k₀ by omega); rw [h1, h2, h3, h4]

end ThreeSumApsp.Spec
