/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec3.Parameters
public import ThreeSumApsp.Spec.Sec3.Theorem17.Hashing
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section

namespace ThreeSumApsp.Spec

def rootFloor (e t : ℕ) : ℕ := Nat.findGreatest (fun x => x ^ e ≤ t) t
def rootCeil (e t : ℕ) : ℕ := Nat.findGreatest (fun g => g ^ e < t) t + 1

theorem rootFloor_pow_le {e : ℕ} (he : e ≠ 0) (t : ℕ) : rootFloor e t ^ e ≤ t :=
  Nat.findGreatest_spec (P := fun x => x ^ e ≤ t) (Nat.zero_le t) (by simp [he])

theorem le_rootFloor {e : ℕ} (he : e ≠ 0) {t x : ℕ} (h : x ^ e ≤ t) : x ≤ rootFloor e t :=
  Nat.le_findGreatest ((Nat.le_self_pow he x).trans h) h

theorem le_rootFloor_iff {e : ℕ} (he : e ≠ 0) {t x : ℕ} : x ≤ rootFloor e t ↔ x ^ e ≤ t :=
  ⟨fun h => (Nat.pow_le_pow_left h e).trans (rootFloor_pow_le he t), le_rootFloor he⟩

theorem floor_rpow_inv {e : ℕ} (he : e ≠ 0) (t : ℕ) :
    ⌊(t : ℝ) ^ ((e : ℝ)⁻¹)⌋₊ = rootFloor e t :=
  eq_of_forall_le_iff fun _ => by
    rw [Nat.le_floor_iff (by positivity), Real.natCast_le_rpow_inv_iff he, le_rootFloor_iff he]

theorem le_rootCeil_pow {e : ℕ} (he : e ≠ 0) (t : ℕ) : t ≤ rootCeil e t ^ e := by
  unfold rootCeil; set G := Nat.findGreatest (fun g => g ^ e < t) t
  rcases Nat.lt_or_ge t (G + 1) with h | h
  · exact h.le.trans (Nat.le_self_pow he _)
  · exact not_lt.1 (Nat.findGreatest_is_greatest (P := fun g => g ^ e < t) (Nat.lt_succ_self G) h)

theorem rootCeil_le {e : ℕ} (he : e ≠ 0) {t g : ℕ} (ht : 1 ≤ t) (h : t ≤ g ^ e) :
    rootCeil e t ≤ g :=
  lt_of_pow_lt_pow_left₀ e (Nat.zero_le g)
    ((Nat.findGreatest_spec (P := fun g => g ^ e < t) (Nat.zero_le t) (by rw [zero_pow he]; exact ht)).trans_le h)

theorem rootCeil_le_iff {e : ℕ} (he : e ≠ 0) {t g : ℕ} (ht : 1 ≤ t) :
    rootCeil e t ≤ g ↔ t ≤ g ^ e :=
  ⟨fun h => (le_rootCeil_pow he t).trans (Nat.pow_le_pow_left h e), rootCeil_le he ht⟩

theorem ceil_rpow_inv {e : ℕ} (he : e ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    ⌈(t : ℝ) ^ ((e : ℝ)⁻¹)⌉₊ = rootCeil e t :=
  eq_of_forall_ge_iff fun _ => by
    rw [Nat.ceil_le, Real.rpow_inv_le_natCast_iff he, rootCeil_le_iff he ht]

def queryCapNat (n D : ℕ) : ℕ := Nat.sqrt (n ^ 4 / D)
def pieceSizeNat (D g : ℕ) : ℕ := Nat.sqrt D ⌈/⌉ g
def numPiecesNat (n D g : ℕ) : ℕ := n ⌈/⌉ pieceSizeNat D g

theorem queryCapNat_eq (n : ℕ) {D : ℕ} (hD : 1 ≤ D) : queryCapNat n D = queryCap n D :=
  (eq_of_forall_le_iff fun _ => by
    rw [queryCap, Nat.le_floor_iff (by positivity), le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.2 hD)),
      queryCapNat, Nat.le_sqrt', Nat.le_div_iff_mul_le hD, ← sq_le_sq₀ (by positivity) (by positivity),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg D), ← pow_mul]
    exact_mod_cast Iff.rfl).symm

theorem queryCapNat_succ_le_iff {n D : ℕ} (hD : 1 ≤ D) (c : ℕ) :
    c + 1 ≤ queryCapNat n D ↔ (c + 1) * (c + 1) * D ≤ n ^ 4 := by
  rw [queryCapNat, Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega)]

theorem queryCapNat_succ_sq_mul_le {n D : ℕ} (hD : 1 ≤ D) :
    (queryCapNat n D + 1) * (queryCapNat n D + 1) * D ≤ 4 * n ^ 4 + D := by
  rcases Nat.eq_zero_or_pos (queryCapNat n D) with h | h
  · rw [h]; omega
  · obtain ⟨c, hc⟩ : ∃ c, queryCapNat n D = c + 1 := ⟨queryCapNat n D - 1, by omega⟩
    have hle := (queryCapNat_succ_le_iff hD c).1 hc.ge
    rw [hc]
    have : (c + 1 + 1) * (c + 1 + 1) * D ≤ 4 * ((c + 1) * (c + 1) * D) :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : c + 1 + 1 ≤ 2 * (c + 1))
        (by omega : c + 1 + 1 ≤ 2 * (c + 1)))).trans_eq (by ring)
    omega

theorem sOf_eq_sqrt (D : ℕ) : sOf D = Nat.sqrt D := Real.nat_floor_real_sqrt_eq_nat_sqrt

theorem pieceSizeNat_eq (D : ℕ) {g : ℕ} (hg : 1 ≤ g) : pieceSizeNat D g = pieceSize D g := by
  rw [pieceSize, Nat.ceil_div_eq_ceilDiv _ hg, sOf_eq_sqrt]; rfl

theorem numPiecesNat_eq (n D : ℕ) {g : ℕ} (hg : 1 ≤ g) (h : 1 ≤ pieceSize D g) :
    numPiecesNat n D g = numPieces n D g := by
  rw [numPiecesNat, pieceSizeNat_eq D hg, numPieces, Nat.ceil_div_eq_ceilDiv _ h]

theorem numChunks_eq {n : ℕ} (S : Finset (Fin n × Fin n)) {cap : ℕ} (hcap : 1 ≤ cap) :
    numChunks S cap = S.card ⌈/⌉ cap := by rw [numChunks, Nat.ceil_div_eq_ceilDiv _ hcap]

theorem pieceSize_mul_le {D g p : ℕ} (hD : 16 ≤ D) (hg : 1 ≤ g) (hp : p ∈ primesInRange D) :
    1 ≤ pieceSize D g ∧ pieceSize D g * p ≤ D := by
  rw [primesInRange_eq, List.mem_toFinset] at hp
  have hs : 4 ≤ Nat.sqrt D := Nat.le_sqrt'.2 (by omega)
  rw [← pieceSizeNat_eq D hg]
  exact ⟨(Nat.lt_ceilDiv_iff hg).2 (by omega),
    (Nat.mul_le_mul ((Nat.ceilDiv_le_iff hg).2 (Nat.le_mul_of_pos_right _ hg))
      (le_sqrt_of_mem_primesList hp)).trans (Nat.sqrt_le D)⟩

end ThreeSumApsp.Spec
