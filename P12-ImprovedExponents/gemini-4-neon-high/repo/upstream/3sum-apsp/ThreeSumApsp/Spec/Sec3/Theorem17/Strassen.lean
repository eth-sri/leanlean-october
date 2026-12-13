/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Spec.Sec3.Problems
public import ThreeSumApsp.Spec.Sec3.Theorem17.Hashing
public import ThreeSumApsp.Spec.Sec3.Theorem17.ZOrder
public import ThreeSumApsp.Util.Sum

@[expose] public section

namespace ThreeSumApsp.Spec

open Finset

section Ring
variable {p : ℕ} (hp : p ≠ 0) (K : ℕ)

noncomputable def zRing (α : ℕ → ℕ → CyclicRing p) : List ℤ := zList K fun a c => cycVec hp (α a c)

theorem zRing_add (α β : ℕ → ℕ → CyclicRing p) :
    vadd (zRing hp K α) (zRing hp K β) = zRing hp K fun a c => α a c + β a c := by
  unfold zRing zList vadd
  rw [List.zipWith_flatMap_range _ _ _ _ (fun _ => length_cycVec hp _) fun _ => length_cycVec hp _]
  exact List.flatMap_congr fun _ _ => (cycVec_add hp _ _).symm

theorem zRing_sub (α β : ℕ → ℕ → CyclicRing p) :
    vsub (zRing hp K α) (zRing hp K β) = zRing hp K fun a c => α a c - β a c := by
  unfold zRing zList vsub
  rw [List.zipWith_flatMap_range _ _ _ _ (fun _ => length_cycVec hp _) fun _ => length_cycVec hp _]
  exact List.flatMap_congr fun _ _ => (cycVec_sub hp _ _).symm

theorem quarter_zRing (α : ℕ → ℕ → CyclicRing p) {t : ℕ} (ht : t < 4) :
    quarter (4 ^ K * p) t (zRing hp (K + 1) α) =
      zRing hp K fun a c => α (a + t / 2 * 2 ^ K) (c + t % 2 * 2 ^ K) :=
  quarter_zList _ (fun _ _ => length_cycVec hp _) ht

theorem zRing_succ (α : ℕ → ℕ → CyclicRing p) :
    zRing hp (K + 1) α =
      zRing hp K (fun a c => α a c) ++ zRing hp K (fun a c => α a (c + 2 ^ K)) ++
      zRing hp K (fun a c => α (a + 2 ^ K) c) ++ zRing hp K fun a c => α (a + 2 ^ K) (c + 2 ^ K) :=
  zList_succ _ fun _ _ => length_cycVec hp _
end Ring

def strassenList (p : ℕ) : ℕ → List ℤ → List ℤ → List ℤ
  | 0, A, B => cconv p A B
  | j + 1, A, B =>
    let q := 4 ^ j * p
    let a11 := quarter q 0 A; let a12 := quarter q 1 A
    let a21 := quarter q 2 A; let a22 := quarter q 3 A
    let b11 := quarter q 0 B; let b12 := quarter q 1 B
    let b21 := quarter q 2 B; let b22 := quarter q 3 B
    let m1 := strassenList p j (vadd a11 a22) (vadd b11 b22)
    let m2 := strassenList p j (vadd a21 a22) b11
    let m3 := strassenList p j a11 (vsub b12 b22)
    let m4 := strassenList p j a22 (vsub b21 b11)
    let m5 := strassenList p j (vadd a11 a12) b22
    let m6 := strassenList p j (vsub a21 a11) (vadd b11 b12)
    let m7 := strassenList p j (vsub a12 a22) (vadd b21 b22)
    vadd (vsub (vadd m1 m4) m5) m7 ++ vadd m3 m5 ++ vadd m2 m4 ++ vadd (vadd (vsub m1 m2) m3) m6

theorem strassenList_zRing {p : ℕ} (hp : p ≠ 0) (K : ℕ) (α β : ℕ → ℕ → CyclicRing p) :
    strassenList p K (zRing hp K α) (zRing hp K β) =
      zRing hp K fun a b => ∑ c ∈ range (2 ^ K), α a c * β c b := by
  induction K generalizing α β with
  | zero => simp [strassenList, zRing, zList, zRow_zero, zCol_zero, cycVec_mul]
  | succ K ih =>
    have hq0 := fun γ => quarter_zRing hp K γ (show 0 < 4 by norm_num)
    have hq1 := fun γ => quarter_zRing hp K γ (show 1 < 4 by norm_num)
    have hq2 := fun γ => quarter_zRing hp K γ (show 2 < 4 by norm_num)
    have hq3 := fun γ => quarter_zRing hp K γ (show 3 < 4 by norm_num)
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hq0 hq1 hq2 hq3
    simp only [strassenList, hq0, hq1, hq2, hq3, zRing_add, zRing_sub, ih]
    rw [zRing_succ]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_ <;>
      refine congrArg (zRing hp K) (funext₂ fun a b => ?_) <;>
      rw [pow_succ, Nat.mul_two, Finset.sum_range_add] <;>
      simp only [Nat.add_comm (2 ^ K), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
      exact Finset.sum_congr rfl fun c _ => by ring

theorem seven_pow_clog_le {n : ℕ} (hn : 1 ≤ n) :
    (7 : ℝ) ^ Nat.clog 2 n ≤ 7 * (n : ℝ) ^ Real.logb 2 7 := by
  simpa using Real.pow_clog_le_mul_rpow_logb 2 hn (c := 7) (by norm_num)

abbrev zeros (len : ℕ) : List ℤ := List.replicate len 0

def matPList (n p K : ℕ) (RAC : List ℕ) : List ℤ :=
  zList K fun a c => if a < n ∧ c < n then vunit p (RAC.getD (a * n + c) 0) else zeros p

def matQList (n p K : ℕ) (RBC : List ℕ) : List ℤ :=
  zList K fun c b => if c < n ∧ b < n then vunit p (RBC.getD (b * n + c) 0) else zeros p

def countBy (n p : ℕ) (RM : List ℤ) (RAB : List ℕ) : ℤ :=
  ((List.range (n * n)).map fun i =>
    RM.getD (zIdx (i / n) (i % n) * p + (p - RAB.getD i 0) % p) 0).sum

def countOf (n p : ℕ) (AB BC AC : List ℤ) : ℤ :=
  let K := Nat.clog 2 n
  countBy n p (strassenList p K (matPList n p K (residList p AC)) (matQList n p K (residList p BC)))
    (residList p AB)

noncomputable def padP {n : ℕ} (T : TriangleInstance ℤ n) (p a c : ℕ) : CyclicRing p :=
  if h : a < n ∧ c < n then T.matP p ⟨a, h.1⟩ ⟨c, h.2⟩ else 0

noncomputable def padQ {n : ℕ} (T : TriangleInstance ℤ n) (p c b : ℕ) : CyclicRing p :=
  if h : c < n ∧ b < n then T.matQ p ⟨c, h.1⟩ ⟨b, h.2⟩ else 0

theorem sum_padP_mul_padQ {n : ℕ} (T : TriangleInstance ℤ n) (p : ℕ) {N : ℕ} (hN : n ≤ N)
    (a b : Fin n) : ∑ c ∈ range N, padP T p a c * padQ T p c b = (T.matP p * T.matQ p) a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hpad : ∑ x ∈ range k, padP T p a (n + x) * padQ T p (n + x) b = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp [padP]
  rw [Finset.sum_range_add, hpad, add_zero, Matrix.mul_apply, Finset.sum_range]
  exact Finset.sum_congr rfl fun c _ => by simp [padP, padQ]

theorem matPList_eq_zRing (n : ℕ) (AB BC AC : List ℤ) {p : ℕ} (hp : p ≠ 0) (K : ℕ) :
    matPList n p K (residList p AC) = zRing hp K (padP (triOf n AB BC AC) p) :=
  congrArg (zList K) (funext₂ fun a c => by
    rw [padP]; split_ifs; rw [cycVec_matP, getD_residList]; rfl; exact (cycVec_zero hp).symm)

theorem matQList_eq_zRing (n : ℕ) (AB BC AC : List ℤ) {p : ℕ} (hp : p ≠ 0) (K : ℕ) :
    matQList n p K (residList p BC) = zRing hp K (padQ (triOf n AB BC AC) p) :=
  congrArg (zList K) (funext₂ fun c b => by
    rw [padQ]; split_ifs; rw [cycVec_matQ, getD_residList]; rfl; exact (cycVec_zero hp).symm)

theorem countOf_eq (n : ℕ) (AB BC AC : List ℤ) {p : ℕ} (hp : p ≠ 0) :
    countOf n p AB BC AC = (triOf n AB BC AC).countZeroMod p := by
  have hnK : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  rw [countZeroMod_eq _ hp, countOf, matPList_eq_zRing n AB BC AC hp,
    matQList_eq_zRing n AB BC AC hp, strassenList_zRing, countBy, List.sum_map_range, sum_range_mul,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Nat.mul_add_div_of_lt b.isLt, Nat.mul_add_mod_of_lt b.isLt, getD_residList, ← resid_neg hp,
    zRing, getD_zList _ (fun _ _ => length_cycVec hp _) (a.isLt.trans_le hnK) (b.isLt.trans_le hnK)
      (resid_lt hp _), sum_padP_mul_padQ _ p hnK a b]; rfl

end ThreeSumApsp.Spec
