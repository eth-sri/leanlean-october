/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Model
public import Mathlib.Data.Set.Finite.Range

/-! # Finite tuple and padded-face geometry

Factorization, append embeddings and designated faces, independent of request enumeration
and infinite runs. All occurrence equations retain their original names and definitions. -/

@[expose] public section

namespace VaughtConjecture.Knight
open TypeTower Value ExtOrd
universe w
open KnightRealization
variable {M : Type w}

/-- The one-point extension of a coordinate embedding: the new point goes to the new point. -/
def onePointProj {n m} (e : Fin n ↪ Fin m) : Fin (n + 1) ↪ Fin (m + 1) :=
  snoc (e.trans Fin.castSuccEmb) (Fin.last m) (by simp)

@[simp] theorem onePointProj_castSucc {n m} (e : Fin n ↪ Fin m) (i) :
    onePointProj e i.castSucc = Fin.castSucc (e i) :=
  snoc_apply_castSucc _ _ _ i

@[simp] theorem onePointProj_last {n m} (e) :
    onePointProj e (Fin.last n) = Fin.last m :=
  snoc_apply_last ..

theorem castSuccEmb_trans_onePointProj {n m} (e : Fin n ↪ Fin m) :
    Fin.castSuccEmb.trans (onePointProj e) = e.trans Fin.castSuccEmb :=
  by aesop

/-- Concatenating along a restricted tuple is restricting along `onePointProj e`. -/
theorem onePointProj_trans_snoc {m n} (e : Fin m ↪ Fin n) (t : Fin n ↪ M) (y hy hy') :
    (onePointProj e).trans (snoc t y hy) = snoc (e.trans t) y hy' := by
  ext i
  induction i using Fin.lastCases <;> simp

end VaughtConjecture.Knight
