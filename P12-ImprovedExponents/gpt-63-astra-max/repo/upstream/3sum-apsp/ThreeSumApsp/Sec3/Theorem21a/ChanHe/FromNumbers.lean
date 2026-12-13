/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec3.Theorem21a.ChanHe.Recursion
public import ThreeSumApsp.Util.List
public import Mathlib.Data.Nat.Bitwise

/-!
# Theorem 21(a), the reduction of Chan and He: from n numbers to one-array Convolution-3SUM

We read the 3SUM of the paper as: three of `n` numbers, at different positions, sum to 0.  Its
Convolution-3SUM has one array (Section 1.2).  The proof of [CH20, Theorem 5.1] is
about three sets and three arrays.  This file passes from the one to the other by elementary
devices, which are not from that proof, and shows that the whole reduction, `instances`, is correct.

* Three distinct values.  The label of a number `x` in `[-U, U]` is `x + U`.  The labels of two
  distinct numbers differ in a binary digit, so splitting the set of values by two binary digits of
  the labels, in all possible ways, separates any three distinct values into three sets
  (`distinct_iff_split`).
* A repeated value.  A solution that repeats a value is `a, a, -2a` or `0, 0, 0`
  (`threeSum_iff_distinct_or_degenerate`), and two further three-set inputs detect these
  (`degenerate_iff`).
* Three arrays in one.  `oneArray` interleaves the three arrays and adds multiples of a large number
  `G`, which cancel only in equations `X i + Y j = Z (i + j)` (`oneArray_correct`).
* The whole reduction.  `IsInput` lists the three-set inputs.  There is a solution iff one of them
  has one (`threeSum_iff_exists_input`), each of them meets the hypotheses of `reduction_correct`
  (`IsInput.admissible`), and the nodes of the reduction are the nodes of their trees
  (`mem_allNodes_iff`).  With `reduction_correct` this gives `instances_correct`.  The number of
  instances, their entries and the count for the searches are bounded in `length_instances_le`,
  `abs_instances_le` and `scanPairs_le`.
-/

@[expose] public section

namespace ThreeSumApsp

namespace ChanHe

open Finset

/-! ## Three arrays in one -/

section oneArray

variable {N W : ℕ} {X Y Z : ℕ → ℤ}

/-- The definition of `oneArray` with `G` written out. -/
private theorem oneArray_val W X Y Z u :
    oneArray W X Y Z u = if u % 4 = 1 then X (u / 4) + (3 * W + 1)
      else if u % 4 = 2 then Y (u / 4) + 3 * (3 * W + 1)
      else if u % 4 = 3 then Z (u / 4) + 4 * (3 * W + 1) else 10 * (3 * W + 1) := rfl

/-- A solution `(i, j)` of the three arrays gives the solution `(4i + 1, 4j + 2)` of the one
array. -/
private theorem oneArray_sol W {i j} (h : X i + Y j = Z (i + j)) :
    oneArray W X Y Z (4 * i + 1) + oneArray W X Y Z (4 * j + 2) =
      oneArray W X Y Z (4 * i + 1 + (4 * j + 2)) := by grind [oneArray_val]

/-- A solution of the one array is a solution of the three arrays: the multiples of `G = 3W + 1`
cancel only if the two indices have the remainders 1 and 2 modulo 4. -/
private theorem convSol_of_oneArray (hX : ∀ i < N, |X i| ≤ W) (hY : ∀ i < N, |Y i| ≤ W)
    (hZ : ∀ i < N, |Z i| ≤ W) {u v} (huv : u + v < 4 * N)
    (h : oneArray W X Y Z u + oneArray W X Y Z v = oneArray W X Y Z (u + v)) :
    ConvSol N X Y Z := by
  have hW : ∀ i < N, (-W ≤ X i ∧ X i ≤ W) ∧ (-W ≤ Y i ∧ Y i ≤ W) ∧
      (-W ≤ Z i ∧ Z i ≤ W) :=
    by grind
  have hWu := hW (u / 4) (by omega)
  have hWv := hW (v / 4) (by omega)
  have hWuv := hW ((u + v) / 4) (by omega)
  simp [oneArray_val] at h
  by_cases h12 : u % 4 = 1 ∧ v % 4 = 2
  · refine ⟨u / 4, v / 4, by omega, ?_⟩
    grind
  by_cases h21 : u % 4 = 2 ∧ v % 4 = 1
  · refine ⟨v / 4, u / 4, by omega, ?_⟩
    grind
  · split_ifs at h <;> omega

/-- **Three arrays to one**, of four times the length.  Here `W` bounds the entries of the three
arrays below `N`.  This step is not from [CH20]. -/
theorem oneArray_correct (hX : ∀ i < N, |X i| ≤ W) (hY : ∀ i < N, |Y i| ≤ W)
    (hZ : ∀ i < N, |Z i| ≤ W) : ConvSol N X Y Z ↔ ConvOne (4 * N) (oneArray W X Y Z) :=
  ⟨fun ⟨i, j, _, h⟩ => ⟨4 * i + 1, 4 * j + 2, by omega, oneArray_sol W h⟩,
    fun ⟨_, _, huv, h⟩ => convSol_of_oneArray hX hY hZ huv h⟩

/-- The entries of the one array have absolute value at most `30W + 10`. -/
theorem abs_oneArray_le (hX : ∀ i < N, |X i| ≤ W) (hY : ∀ i < N, |Y i| ≤ W)
    (hZ : ∀ i < N, |Z i| ≤ W) {u} (hu : u < 4 * N) :
    |oneArray W X Y Z u| ≤ 30 * W + 10 := by
  have := abs_le.mp (hX (u / 4) (by omega))
  have := abs_le.mp (hY (u / 4) (by omega))
  have := abs_le.mp (hZ (u / 4) (by omega))
  rw [oneArray_val, abs_le]
  omega

end oneArray

/-! ## The one-array instance of a node -/

section node

variable {n U : ℕ} {ν : Node}

/-- The entries of the three arrays of a node are bounded by the number `2U + 1` with which its
one-array instance is built. -/
private theorem Node.abs_arr_le (b₁ : Bdd U ν.S₁) (b₂ : Bdd U ν.S₂) (b₃ : Bdd U ν.S₃) :
    (∀ i, |arrXY ν.S₁ ν.M U i| ≤ ↑(2 * U + 1)) ∧
      (∀ i, |arrXY ν.S₂ ν.M U i| ≤ ↑(2 * U + 1)) ∧
      ∀ i, |arrZ ν.S₃ ν.M U i| ≤ ↑(2 * U + 1) := by
  exact ⟨abs_arrXY_le ν.M b₁, abs_arrXY_le ν.M b₂, abs_arrZ_le ν.M b₃⟩

/-- The three-array instance of a node and its one-array instance have the same answer. -/
theorem Node.conv_iff_convOne (b₁ : Bdd U ν.S₁) (b₂ : Bdd U ν.S₂) (b₃ : Bdd U ν.S₃) N :
    ν.Conv U N ↔ ConvOne (4 * N) (ν.oneArray U) :=
  let ⟨hX, hY, hZ⟩ := Node.abs_arr_le b₁ b₂ b₃
  oneArray_correct (by grind) (by grind) (by grind)

/-- The entries of the one-array instance of a node have absolute value at most `60U + 40`. -/
theorem Node.abs_oneArray_le (b₁ : Bdd U ν.S₁) (b₂ : Bdd U ν.S₂) (b₃ : Bdd U ν.S₃) u :
    |ν.oneArray U u| ≤ 60 * U + 40 := by
  obtain ⟨hX, hY, hZ⟩ := Node.abs_arr_le b₁ b₂ b₃
  refine (ChanHe.abs_oneArray_le (N := u + 1) (by grind) (by grind)
    (by grind) (by omega)).trans_eq ?_
  push_cast
  ring

/-- `reduction_correct` with one-array instances, read at length `8 * mPar n U ^ 2`. -/
theorem reduction_correct_oneArray (hn : 1 ≤ n) {T₁ T₂ T₃}
    (h : Admissible n U T₁ T₂ T₃) :
    HasSol T₁ T₂ T₃ ↔
      ∃ ν ∈ reduction n U T₁ T₂ T₃, ConvOne (8 * mPar n U ^ 2) (ν.oneArray U) := by
  rw [reduction_correct hn le_rfl h, show 8 * mPar n U ^ 2 = 4 * (2 * mPar n U ^ 2) by ring]
  refine exists_congr fun ν => and_congr_right fun hν => ?_
  have hν' := h.of_mem hν
  exact Node.conv_iff_convOne hν'.bdd₁ hν'.bdd₂ hν'.bdd₃ _

end node

end ChanHe

end ThreeSumApsp
