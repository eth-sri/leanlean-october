/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec3.Theorem21
public import ThreeSumApsp.Sec3.Theorem21a.Convolution
public import ThreeSumApsp.Spec.Sec3.Problems

@[expose] public section

namespace ThreeSumApsp.Spec

def cellOr (N : ℕ) (F : ℤ) (X : List ℤ) (z : ℤ) : ℤ := if 0 ≤ z ∧ z < N then X.getD z.toNat 0 else F

def convAB (t N : ℕ) (F : ℤ) (X : List ℤ) : List ℤ :=
  (List.range (t * t)).map fun q : ℕ => cellOr N F X (q : ℤ)

def convBC (t N s : ℕ) (F : ℤ) (X : List ℤ) : List ℤ :=
  (List.range (t * t)).map fun q : ℕ => cellOr N F X (((q % t : ℕ) : ℤ) * t + s - ((q / t : ℕ) : ℤ))

def convAC (t N s : ℕ) (F : ℤ) (X : List ℤ) : List ℤ :=
  (List.range (t * t)).map fun q : ℕ =>
    -cellOr N (-F) X ((((q / t : ℕ) : ℤ) + ((q % t : ℕ) : ℤ)) * t + s)

@[simp] theorem length_convAB (t N : ℕ) (F : ℤ) (X : List ℤ) : (convAB t N F X).length = t * t := by simp [convAB]
@[simp] theorem length_convBC (t N s : ℕ) (F : ℤ) (X : List ℤ) : (convBC t N s F X).length = t * t := by simp [convBC]
@[simp] theorem length_convAC (t N s : ℕ) (F : ℤ) (X : List ℤ) : (convAC t N s F X).length = t * t := by simp [convAC]

theorem cellOr_of_lt {N : ℕ} {F : ℤ} {X : List ℤ} {z : ℤ} {i : ℕ} (hz : z = i) (hi : i < N) :
    cellOr N F X z = X.getD i 0 := by
  subst hz; rw [cellOr, if_pos ⟨Int.natCast_nonneg i, Int.ofNat_lt.2 hi⟩, Int.toNat_natCast]

theorem cellOr_of_not {N : ℕ} {F : ℤ} {X : List ℤ} {z : ℤ} (hz : ¬ (0 ≤ z ∧ z < N)) :
    cellOr N F X z = F := if_neg hz

theorem abs_cellOr_le {N : ℕ} {F V : ℤ} {X : List ℤ} (hX : AbsLe X V) (hF : |F| ≤ V) (z : ℤ) :
    |cellOr N F X z| ≤ V := by
  unfold cellOr; split_ifs; exact AbsLe.abs_getD_le ((abs_nonneg F).trans hF) hX _; exact hF

theorem triOf_conv (t N s : ℕ) (F : ℤ) (X : List ℤ) :
    triOf t (convAB t N F X) (convBC t N s F X) (convAC t N s F X) =
      (Theorem21.convTemplate t N s).instantiate (vecOf N X) F := by
  unfold triOf TriangleTemplate.instantiate; congr 1
  · funext a b
    rw [convAB, List.getD_map_range _ (Nat.mul_add_lt_mul a.isLt b.isLt), Theorem21.convTemplate_AB]
    split_ifs with h
    · exact cellOr_of_lt rfl h
    · exact cellOr_of_not fun h' => h (by exact_mod_cast h'.2)
  · funext b c
    rw [convBC, List.getD_map_range _ (Nat.mul_add_lt_mul b.isLt c.isLt),
      Nat.mul_add_div_of_lt c.isLt, Nat.mul_add_mod_of_lt c.isLt, Theorem21.convTemplate_BC]
    split_ifs with h
    · exact cellOr_of_lt (by push_cast [h.1]; ring) h.2
    · exact cellOr_of_not fun h' => h (by omega)
  · funext a c
    rw [convAC, List.getD_map_range _ (Nat.mul_add_lt_mul a.isLt c.isLt),
      Nat.mul_add_div_of_lt c.isLt, Nat.mul_add_mod_of_lt c.isLt, Theorem21.convTemplate_AC]
    split_ifs with h
    · exact congrArg Neg.neg (cellOr_of_lt (by push_cast; ring) h)
    · rw [cellOr_of_not fun h' => h (by exact_mod_cast h'.2), neg_neg]

theorem abs_convAB_le {t N : ℕ} {F V : ℤ} {X : List ℤ} (hX : AbsLe X V) (hF : |F| ≤ V) :
    AbsLe (convAB t N F X) V := List.forall_mem_map.2 fun _ _ => abs_cellOr_le hX hF _

theorem abs_convBC_le {t N s : ℕ} {F V : ℤ} {X : List ℤ} (hX : AbsLe X V) (hF : |F| ≤ V) :
    AbsLe (convBC t N s F X) V := List.forall_mem_map.2 fun _ _ => abs_cellOr_le hX hF _

theorem abs_convAC_le {t N s : ℕ} {F V : ℤ} {X : List ℤ} (hX : AbsLe X V) (hF : |F| ≤ V) :
    AbsLe (convAC t N s F X) V :=
  List.forall_mem_map.2 fun _ _ => (abs_neg _).trans_le (abs_cellOr_le hX (by rwa [abs_neg]) _)

theorem convolution3SUM_vecOf_iff {t N : ℕ} (hN : 1 ≤ N) (hNt : N < t * t) {X : List ℤ} {U : ℤ}
    (hU : 0 ≤ U) (hX : AbsLe X U) :
    Convolution3SUM (vecOf N X) ↔
      ∃ s < 2 * t, (triOf t (convAB t N (2 * U + 1) X) (convBC t N s (2 * U + 1) X)
        (convAC t N s (2 * U + 1) X)).HasZeroTriangle := by
  simp only [triOf_conv]; exact Theorem21.convolution3SUM_iff hN hNt fun _ => AbsLe.abs_getD_le hU hX _

end ThreeSumApsp.Spec
