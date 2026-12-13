/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperStatements
public import ThreeSumApsp.Util.Index

@[expose] public section

namespace ThreeSumApsp.Spec.ChanHeArray

open ChanHe Finset

def keys (M : ℕ) (L : List ℤ) : List ℕ := L.map fun x => (x % (M : ℤ)).toNat
@[simp] theorem length_keys (M : ℕ) (L : List ℤ) : (keys M L).length = L.length := by simp [keys]

theorem keys_lt {M : ℕ} (hM : 1 ≤ M) (L : List ℤ) : ∀ r ∈ keys M L, r < M := fun r hr => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr; exact Int.toNat_emod_lt hM x

theorem map_cast_keys {M : ℕ} (hM : 1 ≤ M) (L : List ℤ) :
    (keys M L).map (fun r : ℕ => (r : ℤ)) = L.map fun x => x % (M : ℤ) := by
  rw [keys, List.map_map]; exact List.map_congr_left fun x _ => Int.natCast_toNat_emod hM x

theorem card_bucket {M : ℕ} (hM : 1 ≤ M) {L : List ℤ} (hL : L.Nodup) (r : ℕ) :
    #(bucket L.toFinset M r) = (keys M L).count r := by
  have hfilter : bucket L.toFinset M (r : ℤ) = (L.filter fun x => decide (x % (M : ℤ) = (r : ℤ))).toFinset := by
    ext x; simp [bucket]
  rw [hfilter, List.toFinset_card_of_nodup (hL.filter _), keys, List.count_eq_countP,
    List.countP_map, List.countP_eq_length_filter]
  exact congrArg List.length (List.filter_congr fun x _ => by
    have := Int.natCast_toNat_emod hM x
    change decide (x % (M : ℤ) = (r : ℤ)) = decide ((x % (M : ℤ)).toNat = r)
    exact decide_eq_decide.2 (by omega))

theorem arr_of_count_eq_one {M : ℕ} (hM : 1 ≤ M) {L : List ℤ} (hL : L.Nodup) (pd : ℤ) {j : ℕ}
    (hj : j < L.length) (hc : (keys M L).count (L[j] % (M : ℤ)).toNat = 1) :
    arr L.toFinset M pd (L[j] % (M : ℤ)).toNat = L[j] := by
  rw [arr, card_bucket hM hL, if_pos hc]; rw [← card_bucket hM hL] at hc
  obtain ⟨a, ha⟩ := card_eq_one.1 hc
  have hmem : L[j] ∈ bucket L.toFinset M ((L[j] % (M : ℤ)).toNat : ℕ) :=
    mem_filter.2 ⟨List.mem_toFinset.2 (List.getElem_mem hj), (Int.natCast_toNat_emod hM _).symm⟩
  rw [ha] at hmem ⊢; rw [sum_singleton, mem_singleton.1 hmem]

theorem arr_of_count_ne_one {M : ℕ} (hM : 1 ≤ M) {L : List ℤ} (hL : L.Nodup) (pd : ℤ) {r : ℕ}
    (hc : (keys M L).count r ≠ 1) : arr L.toFinset M pd r = pd := by rw [arr, card_bucket hM hL, if_neg hc]

theorem arr_of_le {M : ℕ} (hM : 1 ≤ M) (S : Finset ℤ) (pd : ℤ) {i : ℕ} (hi : M ≤ i) :
    arr S M pd i = pd := by
  have hempty : bucket S M i = ∅ := filter_eq_empty_iff.2 fun x _ hx => by
    have : x % (M : ℤ) < M := Int.emod_lt_of_pos _ (by exact_mod_cast hM); omega
  rw [arr, hempty, if_neg (by simp)]

theorem oneArray_cells (ν : Node) (V i : ℕ) :
    ν.oneArray V (4 * i) = 10 * (6 * V + 4) ∧
      ν.oneArray V (4 * i + 1) = arr ν.S₁ ν.M (2 * V + 1) i + (6 * V + 4) ∧
      ν.oneArray V (4 * i + 2) = arr ν.S₂ ν.M (2 * V + 1) i + 3 * (6 * V + 4) ∧
      ν.oneArray V (4 * i + 3) = arrZ ν.S₃ ν.M V i + 4 * (6 * V + 4) := by
  have hcell : ∀ r < 4, (4 * i + r) % 4 = r ∧ (4 * i + r) / 4 = i := fun r hr => by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Node.oneArray, ChanHe.oneArray, arrXY, pad, Nat.mul_mod_right 4 i, hcell 1 (by norm_num),
      hcell 2 (by norm_num), hcell 3 (by norm_num)] <;> norm_num <;> ring

end ThreeSumApsp.Spec.ChanHeArray
