/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Spec.Sec3.Theorem17.Parameters
public import ThreeSumApsp.Spec.Sec3.Theorem17.Strassen
public import Mathlib.Data.List.MinMax

@[expose] public section

namespace ThreeSumApsp.Spec

def chosenPrime (n D : ℕ) (AB BC AC : List ℤ) : ℕ :=
  ((primesList D).argmin fun p => (countOf n p AB BC AC).toNat).getD 0

theorem chosenPrime_isSelected {n D : ℕ} (AB BC AC : List ℤ) (hD : 16 ≤ D) :
    (triOf n AB BC AC).IsSelectedPrime D (chosenPrime n D AB BC AC) := by
  obtain ⟨p₀, hp₀, -⟩ := TriangleInstance.exists_isSelectedPrime (triOf n AB BC AC) D hD
  rw [primesInRange_eq, List.mem_toFinset] at hp₀
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1
    (mt (List.argmin_eq_none (f := fun p => (countOf n p AB BC AC).toNat)).1 (List.ne_nil_of_mem hp₀))
  have hcount : ∀ q ∈ primesList D, (triOf n AB BC AC).countZeroMod q = (countOf n q AB BC AC).toNat :=
    fun q hq => by rw [countOf_eq n AB BC AC (mem_primesList.1 hq).1.ne_zero, Int.toNat_natCast]
  rw [chosenPrime, hm, Option.getD_some, TriangleInstance.IsSelectedPrime, primesInRange_eq]
  refine ⟨List.mem_toFinset.2 (List.argmin_mem hm), fun q hq => ?_⟩
  rw [hcount m (List.argmin_mem hm), hcount q (List.mem_toFinset.1 hq)]
  exact List.le_of_mem_argmin (f := fun p => (countOf n p AB BC AC).toNat) (List.mem_toFinset.1 hq) hm

theorem chosenPrime_mem {n D : ℕ} (AB BC AC : List ℤ) (hD : 16 ≤ D) :
    chosenPrime n D AB BC AC ∈ primesInRange D := (chosenPrime_isSelected AB BC AC hD).1

theorem two_le_chosenPrime {n D : ℕ} (AB BC AC : List ℤ) (hD : 16 ≤ D) :
    2 ≤ chosenPrime n D AB BC AC :=
  (mem_primesList.1 (List.mem_toFinset.1 (primesInRange_eq D ▸ chosenPrime_mem (n := n) AB BC AC hD))).1.two_le

theorem chosenPrime_le_sqrt {n D : ℕ} (AB BC AC : List ℤ) (hD : 16 ≤ D) :
    chosenPrime n D AB BC AC ≤ Nat.sqrt D :=
  le_sqrt_of_mem_primesList (List.mem_toFinset.1 (primesInRange_eq D ▸ chosenPrime_mem (n := n) AB BC AC hD))

def bestOf (f : ℕ → ℕ) (L : List ℕ) (i : ℕ) : ℕ := ((L.take i).argmin f).getD 0

theorem bestOf_one (f : ℕ → ℕ) (L : List ℕ) : bestOf f L 1 = L.getD 0 0 := by cases L <;> simp [bestOf]

theorem bestOf_succ (f : ℕ → ℕ) (L : List ℕ) {i : ℕ} (hi : 1 ≤ i) (hiL : i < L.length) :
    bestOf f L (i + 1) = if f L[i] < f (bestOf f L i) then L[i] else bestOf f L i := by
  rw [bestOf, bestOf, List.take_succ_eq_append_getElem hiL, List.argmin_concat]
  cases h : (L.take i).argmin f with
  | none => exact absurd (List.argmin_eq_none.1 h) (List.ne_nil_of_length_pos (by simp; omega))
  | some c => simp only [Option.getD_some]; split_ifs <;> rfl

theorem bestOf_length (f : ℕ → ℕ) (L : List ℕ) : (L.argmin f).getD 0 = bestOf f L L.length := by
  rw [bestOf, List.take_length]

noncomputable def kappaOf (n U : ℕ) : ℝ := max 1 (Real.log U / Real.log n)
theorem one_le_kappaOf (n U : ℕ) : 1 ≤ kappaOf n U := le_max_left _ _

theorem le_rpow_kappaOf {n U : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) :
    (U : ℝ) ≤ (n : ℝ) ^ kappaOf n U := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  exact (Real.rpow_logb (by linarith) hn1.ne' (by exact_mod_cast hU)).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hn1.le (le_max_right _ _))

theorem kappaOf_le {n U : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) {κ' : ℝ} (h1 : 1 ≤ κ')
    (h : (U : ℝ) ≤ (n : ℝ) ^ κ') : kappaOf n U ≤ κ' :=
  max_le h1 <| by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (Real.log_pos hn1), ← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by exact_mod_cast hU) h

theorem weightsPolyBounded_kappaOf {n U : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) {AB BC AC : List ℤ}
    (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U) :
    (triOf n AB BC AC).WeightsPolyBounded (kappaOf n U) := by
  have key : ∀ l : List ℤ, AbsLe l U → ∀ i, ((|l.getD i 0| : ℤ) : ℝ) ≤ (n : ℝ) ^ kappaOf n U :=
    fun l hl i => le_trans (by exact_mod_cast AbsLe.abs_getD_le (Int.natCast_nonneg U) hl i) (le_rpow_kappaOf hn hU)
  exact ⟨fun _ _ => key AB hAB _, fun _ _ => key BC hBC _, fun _ _ => key AC hAC _⟩

theorem F_chosenPrime_le {n D U : ℕ} (hD : 16 ≤ D) (hDn : D ≤ n) (hU : 1 ≤ U) {AB BC AC : List ℤ}
    (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U) :
    ((triOf n AB BC AC).F (chosenPrime n D AB BC AC) : ℝ) ≤
      Hashing.falsePositiveConst * (kappaOf n U * (n : ℝ) ^ 3 * Real.log n / Real.sqrt D) :=
  Hashing.F_le_falsePositiveConst_mul hD hDn (one_le_kappaOf n U) _
    (weightsPolyBounded_kappaOf (by omega) hU hAB hBC hAC) (chosenPrime_isSelected AB BC AC hD)

end ThreeSumApsp.Spec
