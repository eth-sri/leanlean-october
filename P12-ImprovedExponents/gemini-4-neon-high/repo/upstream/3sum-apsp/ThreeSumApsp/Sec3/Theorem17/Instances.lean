/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec3.Chunks
public import ThreeSumApsp.Sec3.Parameters
public import ThreeSumApsp.Sec3.Theorem17.Hashing

@[expose] public section

namespace ThreeSumApsp

variable {n D g p : ℕ}

theorem sOf_le_sqrt (D : ℕ) : (sOf D : ℝ) ≤ Real.sqrt D := Nat.floor_le (Real.sqrt_nonneg _)
theorem sqrt_lt_sOf_add_one (D : ℕ) : Real.sqrt D < (sOf D : ℝ) + 1 := Nat.lt_floor_add_one _

private theorem sOf_pos (hD : 16 ≤ D) : (0 : ℝ) < sOf D := by
  linarith [Real.four_le_sqrt_natCast_of_sixteen_le hD, sqrt_lt_sOf_add_one D]

theorem pieceSize_pos (hD : 16 ≤ D) (hg1 : 1 ≤ g) : 0 < pieceSize D g :=
  Nat.ceil_pos.mpr (div_pos (sOf_pos hD) (by exact_mod_cast hg1))

theorem numPieces_le (hD : 16 ≤ D) (hg1 : 1 ≤ g) :
    numPieces n D g ≤ ⌈(n : ℝ) * (g : ℝ) / (sOf D : ℝ)⌉₊ := by
  have hs : (sOf D : ℝ) ≤ (pieceSize D g : ℝ) * (g : ℝ) := (div_le_iff₀ (by exact_mod_cast hg1)).mp (Nat.le_ceil _)
  refine Nat.ceil_mono ?_
  rw [div_le_div_iff₀ (by exact_mod_cast pieceSize_pos hD hg1) (sOf_pos hD)]
  calc (n : ℝ) * (sOf D : ℝ) ≤ (n : ℝ) * ((pieceSize D g : ℝ) * (g : ℝ)) := by gcongr
    _ = (n : ℝ) * (g : ℝ) * (pieceSize D g : ℝ) := by ring

def resFin (hp : p ≠ 0) (x : ℤ) : Fin p :=
  ⟨(x % (p : ℤ)).toNat, Int.toNat_emod_lt (Nat.pos_of_ne_zero hp) x⟩

theorem resFin_modEq (hp : p ≠ 0) (x : ℤ) : ((resFin hp x : ℕ) : ℤ) ≡ x [ZMOD (p : ℤ)] := by
  rw [resFin, Int.natCast_toNat_emod (Nat.pos_of_ne_zero hp)]; exact Int.mod_modEq x p

theorem le_sOf_and_sqrt_le (hD : 16 ≤ D) (hDn : D ≤ n) :
    3 * Real.sqrt D / 4 ≤ (sOf D : ℝ) ∧ Real.sqrt D ≤ 2 * (n : ℝ) / 3 := by
  have := Real.four_le_sqrt_natCast_of_sixteen_le hD
  have hsqrtn := Real.four_le_sqrt_natCast_of_sixteen_le (hD.trans hDn)
  refine ⟨by linarith [sqrt_lt_sOf_add_one D],
    (Real.sqrt_le_sqrt (show (D : ℝ) ≤ n by exact_mod_cast hDn)).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right hsqrtn (Real.sqrt_nonneg n),
    Real.mul_self_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

namespace TriangleInstance
variable (T : TriangleInstance ℤ n)

theorem mem_residueClass (hp : p ≠ 0) (ϱ : Fin p) (q : Fin n × Fin n) :
    q ∈ T.residueClass p ϱ ↔ ϱ = resFin hp (T.wAB q.1 q.2) := by
  have hiff : ((ϱ : ℕ) : ℤ) ≡ T.wAB q.1 q.2 [ZMOD (p : ℤ)] ↔ ϱ = resFin hp (T.wAB q.1 q.2) :=
    ⟨fun h => Fin.ext (Nat.ModEq.eq_of_lt_of_lt
        (Int.natCast_modEq_iff.mp (h.trans (resFin_modEq hp _).symm)) ϱ.isLt (resFin hp _).isLt),
     fun h => h ▸ resFin_modEq hp _⟩
  rw [← hiff]; simp only [residueClass, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Int.ModEq.symm, Int.ModEq.symm⟩

theorem totalChunks_le (hD : 16 ≤ D) (hDn : D ≤ n) (hp : p ∈ primesInRange D) :
    (T.totalChunks D p : ℝ) ≤ (p : ℝ) + Real.sqrt D ∧
    (p : ℝ) + Real.sqrt D ≤ 2 * Real.sqrt D := by
  obtain ⟨hprime, hge, hlt⟩ := mem_primesInRange.mp hp
  have hp0 := hprime.ne_zero
  have hcard : ∑ ϱ : Fin p, (T.residueClass p ϱ).card = n ^ 2 := by
    calc ∑ ϱ : Fin p, (T.residueClass p ϱ).card
        = ∑ ϱ : Fin p, ((Finset.univ : Finset (Fin n × Fin n)).filter fun q => resFin hp0 (T.wAB q.1 q.2) = ϱ).card :=
          Finset.sum_congr rfl fun ϱ _ => congrArg Finset.card (by ext q; rw [T.mem_residueClass hp0]; simp [eq_comm])
      _ = (Finset.univ : Finset (Fin n × Fin n)).card :=
          (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)).symm
      _ = n ^ 2 := by simp [sq]
  have hsum : T.totalChunks D p * queryCap n D + p ≤ n ^ 2 + p * queryCap n D := by
    have h := Finset.sum_le_sum fun ϱ (_ : ϱ ∈ (Finset.univ : Finset (Fin p))) =>
      show numChunks (T.residueClass p ϱ) (queryCap n D) * queryCap n D + 1 ≤
          (T.residueClass p ϱ).card + queryCap n D by
        rw [numChunks, Nat.ceil_div_eq_ceilDiv _ (one_le_queryCap (by omega) hDn)]
        exact Nat.ceilDiv_mul_lt (one_le_queryCap (by omega) hDn)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at h
    rwa [hcard] at h
  have hpairs : n ^ 2 < (sOf D + 1) * queryCap n D + p := by
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (Nat.cast_nonneg D)
    have hs := sOf_le_sqrt D; have hlt' := sqrt_lt_sOf_add_one D
    have hint : (D : ℝ) + 1 ≤ ((sOf D : ℝ) + 1) ^ 2 := by
      have : D < (sOf D + 1) ^ 2 := by exact_mod_cast hsq ▸ pow_lt_pow_left₀ hlt' (Real.sqrt_nonneg _) two_ne_zero
      exact_mod_cast this
    have hgap : 1 ≤ ((sOf D : ℝ) + 1 - Real.sqrt D) * (2 * Real.sqrt D + 1) :=
      (show (1 : ℝ) ≤ ((sOf D : ℝ) + 1 - Real.sqrt D) * ((sOf D : ℝ) + 1 + Real.sqrt D) by nlinarith).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    set r := Real.sqrt D with hr; set δ := (sOf D : ℝ) + 1 - r with hδ; set x := (n : ℝ) ^ 2 / r with hx
    have hr4 : 4 ≤ r := Real.four_le_sqrt_natCast_of_sixteen_le hD
    have hxr : x * r = (n : ℝ) ^ 2 := div_mul_cancel₀ _ (by linarith)
    have hx3 : r ^ 3 ≤ x := by
      rw [hx, le_div_iff₀ (by linarith)]
      calc r ^ 3 * r = (r ^ 2) ^ 2 := by ring
        _ = (D : ℝ) ^ 2 := by rw [hr, hsq]
        _ ≤ (n : ℝ) ^ 2 := by gcongr
    have hxδ : r / 2 + 1 ≤ x * δ := le_of_mul_le_mul_right
      (calc (r / 2 + 1) * (2 * r + 1) ≤ r ^ 3 := by nlinarith
        _ ≤ x * 1 := by rw [mul_one]; exact hx3
        _ ≤ x * (δ * (2 * r + 1)) := mul_le_mul_of_nonneg_left hgap (le_trans (by positivity) hx3)
        _ = x * δ * (2 * r + 1) := by ring) (by linarith)
    have hfloor : x < (queryCap n D : ℝ) + 1 := Nat.lt_floor_add_one _
    exact_mod_cast calc (n : ℝ) ^ 2 = x * r := hxr.symm
      _ ≤ x * r + x * δ - ((sOf D : ℝ) + 1) + r / 2 := by linarith
      _ = ((sOf D : ℝ) + 1) * (x - 1) + r / 2 := by rw [hδ]; ring
      _ < ((sOf D : ℝ) + 1) * (queryCap n D : ℝ) + p :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith) (by positivity)) hge
  have hle : T.totalChunks D p ≤ p + sOf D := by
    by_contra hmany
    have hmul : (p + sOf D + 1) * queryCap n D ≤ T.totalChunks D p * queryCap n D :=
      Nat.mul_le_mul_right _ (by omega)
    rw [show (p + sOf D + 1) * queryCap n D = p * queryCap n D + (sOf D + 1) * queryCap n D by ring] at hmul
    omega
  have hnat : (T.totalChunks D p : ℝ) ≤ (p : ℝ) + (sOf D : ℝ) := by exact_mod_cast hle
  exact ⟨by linarith [sOf_le_sqrt D], by linarith⟩

theorem card_instanceIndices (D g p : ℕ) :
    (T.instanceIndices D g p).card = T.totalChunks D p * numPieces n D g := by
  unfold instanceIndices totalChunks
  rw [Finset.card_biUnion, Finset.sum_mul]
  · exact Finset.sum_congr rfl fun ϱ _ => by
      rw [Finset.card_image_of_injective _ (Prod.mk_right_injective ϱ), Finset.card_product, Finset.card_range, Finset.card_range]
  · intro ϱ _ ϱ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro _ hx hx'
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx'
    exact hne (congrArg Prod.fst h).symm

theorem card_instanceIndices_le (hD : 16 ≤ D) (hDn : D ≤ n) (hg1 : 1 ≤ g)
    (hp : p ∈ primesInRange D) :
    ((T.instanceIndices D g p).card : ℝ) ≤ 4 * (n : ℝ) * (g : ℝ) := by
  obtain ⟨hs, hsqrt⟩ := le_sOf_and_sqrt_le hD hDn
  obtain ⟨hchunks, hchunks'⟩ := T.totalChunks_le hD hDn hp
  have hpieces : (numPieces n D g : ℝ) ≤ (n : ℝ) * (g : ℝ) / (sOf D : ℝ) + 1 :=
    (by exact_mod_cast numPieces_le hD hg1 : (numPieces n D g : ℝ) ≤ ⌈(n : ℝ) * g / sOf D⌉₊).trans
      (Nat.ceil_lt_add_one (by positivity)).le
  have hmain : Real.sqrt D * ((n : ℝ) * (g : ℝ) / (sOf D : ℝ)) ≤ 4 / 3 * ((n : ℝ) * (g : ℝ)) := by
    rw [← mul_div_assoc, div_le_iff₀ (sOf_pos hD)]
    calc Real.sqrt D * ((n : ℝ) * (g : ℝ)) = 4 / 3 * ((n : ℝ) * (g : ℝ)) * (3 * Real.sqrt D / 4) := by ring
      _ ≤ 4 / 3 * ((n : ℝ) * (g : ℝ)) * (sOf D : ℝ) := by gcongr
  have hng : (n : ℝ) ≤ (n : ℝ) * (g : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg n) (by exact_mod_cast hg1)
  calc ((T.instanceIndices D g p).card : ℝ) = (T.totalChunks D p : ℝ) * (numPieces n D g : ℝ) := by
        rw [card_instanceIndices, Nat.cast_mul]
    _ ≤ 2 * Real.sqrt D * (numPieces n D g : ℝ) := by gcongr; exact hchunks.trans hchunks'
    _ ≤ 2 * Real.sqrt D * ((n : ℝ) * (g : ℝ) / (sOf D : ℝ) + 1) := by gcongr
    _ ≤ 4 * (n : ℝ) * (g : ℝ) := by linarith

end TriangleInstance

end ThreeSumApsp
