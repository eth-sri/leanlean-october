/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperStatements
public import ThreeSumApsp.Util.Digits

@[expose] public section

namespace ThreeSumApsp.Spec

def leftIdx : LeftVar → Fin 7
  | .x i => ⟨i, by omega⟩
  | .p i j => ⟨3 + 2 * i + j, by omega⟩

def leftOfIdx (k : Fin 7) : LeftVar :=
  if h : (k : ℕ) < 3 then .x ⟨k, h⟩
  else .p ⟨((k : ℕ) - 3) / 2, by omega⟩ ⟨((k : ℕ) - 3) % 2, by omega⟩

def rightIdx : RightVar → Fin 7
  | .y j => ⟨j, by omega⟩
  | .q i j => ⟨3 + 2 * i + j, by omega⟩

def rightOfIdx (k : Fin 7) : RightVar :=
  if h : (k : ℕ) < 3 then .y ⟨k, h⟩
  else .q ⟨((k : ℕ) - 3) / 2, by omega⟩ ⟨((k : ℕ) - 3) % 2, by omega⟩

def outIdx : OutVar → Fin 10
  | .z i j => ⟨3 * i + j, by omega⟩
  | .z0 => 9

def outOfIdx (k : Fin 10) : OutVar :=
  if h : (k : ℕ) < 9 then .z ⟨(k : ℕ) / 3, by omega⟩ ⟨(k : ℕ) % 3, by omega⟩ else .z0

def termIdx : Term → Fin 10
  | .P i j => ⟨3 * i + j, by omega⟩
  | .P0 => 9

def termOfIdx (k : Fin 10) : Term :=
  if h : (k : ℕ) < 9 then .P ⟨(k : ℕ) / 3, by omega⟩ ⟨(k : ℕ) % 3, by omega⟩ else .P0

def pairIdx (p : Fin 2 × Fin 2) : Fin 4 := ⟨2 * p.1 + p.2, by omega⟩
def pairOfIdx (k : Fin 4) : Fin 2 × Fin 2 := (⟨(k : ℕ) / 2, by omega⟩, ⟨(k : ℕ) % 2, by omega⟩)

def leftEquiv : LeftVar ≃ Fin 7 := ⟨leftIdx, leftOfIdx, by decide, by decide⟩
def rightEquiv : RightVar ≃ Fin 7 := ⟨rightIdx, rightOfIdx, by decide, by decide⟩
def outEquiv : OutVar ≃ Fin 10 := ⟨outIdx, outOfIdx, by decide, by decide⟩
def termEquiv : Term ≃ Fin 10 := ⟨termIdx, termOfIdx, by decide, by decide⟩
def pairEquiv : Fin 2 × Fin 2 ≃ Fin 4 := ⟨pairIdx, pairOfIdx, by decide, by decide⟩

def termOfNat (t : ℕ) : Term := if h : t < 10 then termEquiv.symm ⟨t, h⟩ else .P0

theorem termIdx_termOfNat {t : ℕ} (h : t < 10) : ((termIdx (termOfNat t) : Fin 10) : ℕ) = t := by
  rw [termOfNat, dif_pos h]; exact congrArg Fin.val (termEquiv.apply_symm_apply ⟨t, h⟩)

@[simp] theorem leftEquiv_apply (s : LeftVar) : leftEquiv s = leftIdx s := rfl
@[simp] theorem rightEquiv_apply (t : RightVar) : rightEquiv t = rightIdx t := rfl
@[simp] theorem outEquiv_apply (z : OutVar) : outEquiv z = outIdx z := rfl
@[simp] theorem termEquiv_apply (lam : Term) : termEquiv lam = termIdx lam := rfl
@[simp] theorem pairEquiv_apply (p : Fin 2 × Fin 2) : pairEquiv p = pairIdx p := rfl

def codeL {n : ℕ} (u : LeftStr n) : ℕ := codeStr leftEquiv u
def codeR {n : ℕ} (v : RightStr n) : ℕ := codeStr rightEquiv v
def codeO {n : ℕ} (w : OutStr n) : ℕ := codeStr outEquiv w
def codeT {n : ℕ} (τ : Vertex n) : ℕ := codeStr termEquiv τ
def codeOuter {n : ℕ} (r : Fin n → Fin 3) : ℕ := codeStr (Equiv.refl (Fin 3)) r
def codeInner {n : ℕ} (π : Fin n → Fin 2 × Fin 2) : ℕ := codeStr pairEquiv π
def decodeT (n c : ℕ) : Vertex n := decodeStr termEquiv n c

theorem codeT_cons {n : ℕ} (lam : Term) (τ' : Vertex n) :
    codeT (Fin.cons lam τ' : Vertex (n + 1)) = termIdx lam * 10 ^ n + codeT τ' :=
  codeStr_cons termEquiv lam τ'

theorem codeT_lt {n : ℕ} (τ : Vertex n) : codeT τ < 10 ^ n := codeStr_lt termEquiv τ

theorem outVar_isInner_iff (z : OutVar) : z.IsInner ↔ (outIdx z : ℕ) = 9 := by revert z; decide

theorem contributes_iff (lam : Term) (z : OutVar) :
    lam.Contributes z ↔ (outIdx z : ℕ) = 9 ∨ (termIdx lam : ℕ) = (outIdx z : ℕ) := by
  revert lam z; decide

theorem termIdx_P0 : ((termIdx .P0 : Fin 10) : ℕ) = 9 := rfl
theorem leftIdx_p (i j : Fin 2) : (leftIdx (.p i j) : ℕ) = 3 + pairIdx (i, j) := Nat.add_assoc _ _ _
theorem rightIdx_q (i j : Fin 2) : (rightIdx (.q i j) : ℕ) = 3 + pairIdx (i, j) := Nat.add_assoc _ _ _

def phiTable : List (List ℤ) :=
  [[1, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0],
   [0, 0, 1, -1, 0, -1, 0], [0, 0, 1, 0, -1, 0, -1], [0, 0, 1, 0, 0, 0, 0],
   [-1, -1, -1, 0, 0, 0, 0]]

def psiTable : List (List ℤ) :=
  [[1, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0], [0, 0, 1, -1, -1, 0, 0],
   [1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, -1, -1],
   [1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0],
   [1, 1, 1, 0, 0, 0, 0]]

def phiFlat : List ℤ := phiTable.flatten
def psiFlat : List ℤ := psiTable.flatten

@[simp] theorem length_phiFlat : phiFlat.length = 70 := rfl
@[simp] theorem length_psiFlat : psiFlat.length = 70 := rfl

theorem phiFlat_spec (lam : Term) (s : LeftVar) :
    phiFlat.getD (7 * (termIdx lam : ℕ) + (leftIdx s : ℕ)) 0 = phi lam s := by revert lam s; decide

theorem psiFlat_spec (lam : Term) (t : RightVar) :
    psiFlat.getD (7 * (termIdx lam : ℕ) + (rightIdx t : ℕ)) 0 = psi lam t := by revert lam t; decide

end ThreeSumApsp.Spec
