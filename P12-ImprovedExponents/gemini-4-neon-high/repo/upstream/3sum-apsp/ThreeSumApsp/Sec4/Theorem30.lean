/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec2.Tiling
public import ThreeSumApsp.Sec4.Lemma27_28
public import ThreeSumApsp.Sec4.Lemma29
public import ThreeSumApsp.Util.Basic
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

open Finset

namespace ThreeSumApsp

theorem sec4_rho_lt_one (L m : ℕ) (hL : 10 * m ≤ L) : rho L m < 1 := by
  have : (10 : ℝ) * m ≤ L := by exact_mod_cast hL
  rw [rho, div_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) m])]; linarith

theorem rho_nonneg {L m : ℕ} (hL : 10 * m ≤ L) : 0 ≤ rho L m := by
  have : (10 : ℝ) * m ≤ L := by exact_mod_cast hL
  exact div_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])

noncomputable def sqrtKN0 (L m : ℕ) : ℝ := Real.sqrt (K L m : ℝ) * (N0 L m : ℝ)

theorem sqrtKN0_pos {L m : ℕ} (hmL : m ≤ L) : 0 < sqrtKN0 L m :=
  mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hmL)) (by exact_mod_cast N0_pos L m)

theorem sqrtKN0_sq (L m : ℕ) : sqrtKN0 L m ^ 2 = (M L m : ℝ) := by
  rw [sqrtKN0, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp [M]

theorem Theorem30.subsets (L m : ℕ) : K L m * L ≤ 10 ^ L :=
  (Nat.mul_le_mul (Nat.choose_le_two_pow L m) Nat.lt_two_pow_self.le).trans <|
    (Nat.mul_pow 2 2 L).symm.trans_le (Nat.pow_le_pow_left (by norm_num) L)

theorem Theorem30.numBands_mul_le {L m N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L)
    (hN : sqrtKN0 L m ≤ N) : (numBands L m N : ℝ) * sqrtKN0 L m ≤ 2 * (N : ℝ) := by
  have hLch : ∀ r, 1 ≤ r → r ≤ L / 2 → L ≤ L.choose r := fun r h1 => by
    induction r, h1 using Nat.le_induction with
    | base => intro _; simp
    | succ r _ ih => intro h; exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hK0 : (3 : ℝ) ≤ (K0 L m : ℝ) := by
    exact_mod_cast Nat.le_sqrt.2 (show 3 * 3 ≤ K L m by have := hLch m hm (by omega); unfold K; omega)
  have hN0 : (0 : ℝ) < (N0 L m : ℝ) := by exact_mod_cast N0_pos L m
  have hsqrt : Real.sqrt (K L m : ℝ) ≤ (K0 L m : ℝ) + 1 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast (Nat.lt_succ_sqrt' (K L m)).le⟩
  have hceil : (numBands L m N : ℝ) * ((K0 L m : ℝ) * (N0 L m : ℝ))
      ≤ (N : ℝ) + (K0 L m : ℝ) * (N0 L m : ℝ) := by
    have h : numBands L m N * bandSize L m ≤ N + bandSize L m - 1 := Nat.div_mul_le_self _ _
    exact_mod_cast show numBands L m N * (K0 L m * N0 L m) ≤ N + K0 L m * N0 L m by unfold bandSize at h; omega
  rcases Nat.lt_or_ge (numBands L m N) 3 with hb | hb
  · have hb' : (numBands L m N : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hb
    exact (mul_le_mul_of_nonneg_right hb' (sqrtKN0_pos (by omega)).le).trans (mul_le_mul_of_nonneg_left hN zero_le_two)
  · have hb' : (3 : ℝ) ≤ (numBands L m N : ℝ) := by exact_mod_cast hb
    have hwide : sqrtKN0 L m ≤ 4 / 3 * ((K0 L m : ℝ) * (N0 L m : ℝ)) := by unfold sqrtKN0; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hwide (by linarith : (0 : ℝ) ≤ (numBands L m N : ℝ)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ (numBands L m N : ℝ) - 3) (mul_pos (by linarith : (0 : ℝ) < K0 L m) hN0).le]

theorem Theorem30.bands {L m N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L) (hN : sqrtKN0 L m ≤ N) :
    (2 * numBands L m N : ℝ) ≤ 4 * (N : ℝ) / sqrtKN0 L m := by
  rw [le_div_iff₀ (sqrtKN0_pos (by omega))]; linarith [Theorem30.numBands_mul_le hm hL hN]

theorem Theorem30.K_mul_N0_mul_D_le (L m : ℕ) : K L m * N0 L m * D m ≤ 7 ^ L :=
  (show K L m * N0 L m * D m = L.choose m * 4 ^ m * 3 ^ (L - m) by unfold K N0 D; ring).trans_le
    (Nat.choose_mul_pow_mul_pow_le 4 3 L m)

theorem Theorem30.form_array : ∀ L : ℕ, L * 7 ^ L ≤ 2 * 10 ^ L
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | L + 4 =>
    calc (L + 4) * 7 ^ (L + 4) = 7 * (L + 4) * 7 ^ (L + 3) := by ring
      _ ≤ 10 * (L + 3) * 7 ^ (L + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = 10 * ((L + 3) * 7 ^ (L + 3)) := by ring
      _ ≤ 10 * (2 * 10 ^ (L + 3)) := Nat.mul_le_mul_left _ (Theorem30.form_array (L + 3))
      _ = 2 * 10 ^ (L + 4) := by ring

theorem Theorem30.tiles {L m N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L) (hN : sqrtKN0 L m ≤ N) :
    ((numBands L m N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) ^ 2 / (M L m : ℝ) := by
  have hpos := sqrtKN0_pos (L := L) (m := m) (by omega)
  rw [← sqrtKN0_sq, le_div_iff₀ (pow_pos hpos 2), ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) (Theorem30.numBands_mul_le hm hL hN) 2).trans_eq (by ring)

theorem Theorem30.query {L m N : ℕ} (t : ℕ) (ht : t ≤ m) (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (I J : Fin N) :
    querySum m t (bandArrayL lay X (bandOf L m I)) (bandArrayR lay Y (bandOf L m J))
        (outStrOfPos lay I J) = (X * Y) I J := by
  rw [← Lemma28.Mult_eq_querySum m t ht _ _ _ (card_innerSetO_outStrOfPos lay I J)]
  exact Mult_bandArray_eq_mul lay X Y I J

theorem Theorem30.lookup {L m t : ℕ} {η : OutStr L} {V : Finset (Fin L)} (hV : V ∈ Vsets m t η)
    {π : Cube L} (hπ : π ∈ BV η V) : π ∈ boxes L m t := mem_boxes.2 (BV_isBox hV hπ)

theorem dpValue_card_starLevels {L m t : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) {π : Cube L}
    (hπ : π ∈ boxes L m t) :
    dpValue (encodingL a) (encodingR b) (Cube.starLevels π).card π = Cube.val a b π :=
  lemma_29_values L m t _ a b π (mem_boxesWithStars.2 ⟨mem_boxes.1 hπ, rfl⟩)

def queryValue {L : ℕ} (m t : ℕ) (encA encB : Leaf L → ℤ) (η : OutStr L) : ℤ :=
  ∑ τ ∈ lowLeaves m t η, encA τ * encB τ
    + ∑ V ∈ Vsets m t η, ∑ π ∈ BV η V, dpValue encA encB (Cube.starLevels π).card π

theorem Theorem30.correct {L m N : ℕ} (t : ℕ) (ht : t ≤ m) (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (I J : Fin N) :
    queryValue m t (encodingL (bandArrayL lay X (bandOf L m I)))
        (encodingR (bandArrayR lay Y (bandOf L m J))) (outStrOfPos lay I J) = (X * Y) I J := by
  rw [← Theorem30.query t ht lay X Y I J]; unfold queryValue querySum; congr 1
  exact sum_congr rfl fun _ hV => sum_congr rfl fun _ hπ => dpValue_card_starLevels _ _ (Theorem30.lookup hV hπ)

theorem Theorem30.ten_pow_le (L m N : ℕ) (hL : 10 * m ≤ L) (hN : N0 L m ≤ N) :
    (10 ^ L) ^ 2 ≤ N ^ 5 := by
  have hsq : ((10 ^ L) ^ 2) ^ 2 ≤ ((3 ^ (L - m)) ^ 5) ^ 2 :=
    calc ((10 ^ L) ^ 2) ^ 2 = 10000 ^ L := by rw [← pow_mul, ← pow_mul, mul_comm L, pow_mul]; norm_num
      _ ≤ 19683 ^ L := Nat.pow_le_pow_left (by norm_num) L
      _ = 3 ^ (9 * L) := by rw [pow_mul]; norm_num
      _ ≤ 3 ^ ((L - m) * 5 * 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = ((3 ^ (L - m)) ^ 5) ^ 2 := by rw [pow_mul, pow_mul]
  exact ((Nat.pow_le_pow_iff_left (by norm_num)).mp hsq).trans (Nat.pow_le_pow_left hN 5)

end ThreeSumApsp
