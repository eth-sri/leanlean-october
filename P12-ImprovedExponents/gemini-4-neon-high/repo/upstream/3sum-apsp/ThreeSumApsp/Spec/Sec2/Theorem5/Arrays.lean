/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Spec.Sec2.Theorem5.Alphabets
public import Mathlib.Data.List.GetD

@[expose] public section

namespace ThreeSumApsp.Spec

section
variable {α : Type} {b : ℕ} (e : α ≃ Fin b) [NeZero b] {n : ℕ} (a : (Fin n → α) → ℤ)

def arrStr : List ℤ := (List.range (b ^ n)).map fun c => a (decodeStr e n c)
theorem length_arrStr : (arrStr e a).length = b ^ n := by simp [arrStr]

theorem getD_arrStr_of_lt {c : ℕ} (hc : c < b ^ n) :
    (arrStr e a).getD c 0 = a (decodeStr e n c) := by
  rw [List.getD_eq_getElem _ _ (by rwa [length_arrStr])]; simp [arrStr]

theorem getD_arrStr (u : Fin n → α) : (arrStr e a).getD (codeStr e u) 0 = a u := by
  rw [getD_arrStr_of_lt e a (codeStr_lt e u), decodeStr_codeStr]

theorem getD_arrStr_eq_zero {c : ℕ} (h : ∀ u, codeStr e u = c → a u = 0) :
    (arrStr e a).getD c 0 = 0 := by
  rcases Nat.lt_or_ge c (b ^ n) with hlt | hge
  · rw [getD_arrStr_of_lt e a hlt]; exact h _ (codeStr_decodeStr e hlt)
  · exact List.getD_eq_default _ _ (by rwa [length_arrStr])
end

def arrL {n : ℕ} (a : LeftStr n → ℤ) : List ℤ := arrStr leftEquiv a
def arrR {n : ℕ} (b : RightStr n → ℤ) : List ℤ := arrStr rightEquiv b
def arrT {n : ℕ} (enc : Leaf n → ℤ) : List ℤ := arrStr termEquiv enc

theorem length_arrL {n : ℕ} (a : LeftStr n → ℤ) : (arrL a).length = 7 ^ n := length_arrStr leftEquiv a
theorem length_arrR {n : ℕ} (b : RightStr n → ℤ) : (arrR b).length = 7 ^ n := length_arrStr rightEquiv b
theorem getD_arrL {n : ℕ} (a : LeftStr n → ℤ) (u : LeftStr n) : (arrL a).getD (codeL u) 0 = a u := getD_arrStr leftEquiv a u
theorem getD_arrR {n : ℕ} (b : RightStr n → ℤ) (v : RightStr n) : (arrR b).getD (codeR v) 0 = b v := getD_arrStr rightEquiv b v
theorem getD_arrT {n : ℕ} (enc : Leaf n → ℤ) (τ : Leaf n) : (arrT enc).getD (codeT τ) 0 = enc τ := getD_arrStr termEquiv enc τ

end ThreeSumApsp.Spec
