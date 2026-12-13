/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec3.Theorem17.Hashing
public import ThreeSumApsp.Util.List

@[expose] public section

namespace ThreeSumApsp.Spec

noncomputable def cycVec {p : ℕ} (hp : p ≠ 0) (z : CyclicRing p) : List ℤ :=
  (List.range p).map fun r => CyclicRing.coeff hp r z

def vadd (u v : List ℤ) : List ℤ := List.zipWith (· + ·) u v
def vsub (u v : List ℤ) : List ℤ := List.zipWith (· - ·) u v
def vunit (p k : ℕ) : List ℤ := (List.range p).map fun i => if i = k then 1 else 0

def cconv (p : ℕ) (u v : List ℤ) : List ℤ :=
  (List.range p).map fun r =>
    ((List.range p).map fun i => u.getD i 0 * v.getD (if i ≤ r then r - i else r + p - i) 0).sum

variable {p : ℕ} (hp : p ≠ 0)

theorem coeff_eq_zero_of_le (z : CyclicRing p) {r : ℕ} (hr : p ≤ r) :
    CyclicRing.coeff hp r z = 0 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [CyclicRing.coeff_apply, AdjoinRoot.modByMonicHom_mk]
  refine Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le
    (Polynomial.degree_modByMonic_lt f (Polynomial.monic_X_pow_sub_C (1 : ℤ) hp)) ?_)
  rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero hp)]; exact_mod_cast hr

theorem eq_sum_coeff (z : CyclicRing p) :
    z = ∑ i ∈ Finset.range p, CyclicRing.coeff hp i z • CyclicRing.x p ^ i := by
  have hmk := AdjoinRoot.mk_leftInverse (Polynomial.monic_X_pow_sub_C (1 : ℤ) hp) z
  set f := AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow_sub_C (1 : ℤ) hp) z with hf
  have hdeg : f.natDegree < p := by
    by_contra hc
    have hlead : f.coeff f.natDegree = 0 := coeff_eq_zero_of_le hp z (not_lt.mp hc)
    rw [Polynomial.leadingCoeff_eq_zero.mp hlead, Polynomial.natDegree_zero] at hc
    exact hc (Nat.pos_of_ne_zero hp)
  conv_lhs => rw [← hmk, Polynomial.as_sum_range' f p hdeg, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, zsmul_eq_mul]
    simp [CyclicRing.coeff_apply, CyclicRing.x, hf]

theorem length_cycVec (z : CyclicRing p) : (cycVec hp z).length = p := by simp [cycVec]

theorem getD_cycVec (z : CyclicRing p) {r : ℕ} (hr : r < p) :
    (cycVec hp z).getD r 0 = CyclicRing.coeff hp r z := List.getD_map_range _ hr 0

theorem cycVec_zero : cycVec hp 0 = List.replicate p 0 := by
  rw [cycVec, List.eq_replicate_iff]
  exact ⟨by simp, fun _ hb => by obtain ⟨r, -, rfl⟩ := List.mem_map.mp hb; exact map_zero (CyclicRing.coeff hp r)⟩

theorem cycVec_add (z w : CyclicRing p) : cycVec hp (z + w) = vadd (cycVec hp z) (cycVec hp w) :=
  List.ext_getElem (by simp [vadd, length_cycVec]) fun r _ _ => by
    simp only [vadd, cycVec, List.getElem_zipWith, List.getElem_map, List.getElem_range]
    exact map_add (CyclicRing.coeff hp r) z w

theorem cycVec_sub (z w : CyclicRing p) : cycVec hp (z - w) = vsub (cycVec hp z) (cycVec hp w) :=
  List.ext_getElem (by simp [vsub, length_cycVec]) fun r _ _ => by
    simp only [vsub, cycVec, List.getElem_zipWith, List.getElem_map, List.getElem_range]
    exact map_sub (CyclicRing.coeff hp r) z w

theorem cycVec_x_pow (k : ℕ) : cycVec hp (CyclicRing.x p ^ k) = vunit p (k % p) :=
  List.map_congr_left fun r _ => CyclicRing.coeff_x_pow hp k r

theorem cycVec_mul (z w : CyclicRing p) : cycVec hp (z * w) = cconv p (cycVec hp z) (cycVec hp w) := by
  have hmod : ∀ {i j r}, i < p → j < p → r < p → (r = (i + j) % p ↔ j = if i ≤ r then r - i else r + p - i) :=
    fun {i j r} hi hj hr => by
      by_cases h : i + j < p
      · rw [Nat.mod_eq_of_lt h]; split_ifs <;> omega
      · rw [Nat.mod_eq_sub_mod (not_lt.mp h), Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
  refine List.map_congr_left fun r hr => ?_
  have hr' := List.mem_range.mp hr
  conv_lhs => rw [eq_sum_coeff hp z, eq_sum_coeff hp w, Finset.sum_mul_sum]
  rw [map_sum, List.sum_map_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hj : (if i ≤ r then r - i else r + p - i) < p := by split_ifs <;> omega
  rw [getD_cycVec hp z hi', getD_cycVec hp w hj, map_sum]
  simp only [smul_mul_smul_comm, ← pow_add, map_zsmul, CyclicRing.coeff_x_pow, smul_eq_mul]
  rw [Finset.sum_eq_single (if i ≤ r then r - i else r + p - i)]
  · rw [if_pos ((hmod hi' hj hr').mpr rfl), mul_one]
  · intro j hj' hne; rw [if_neg fun h => hne ((hmod hi' (Finset.mem_range.mp hj') hr').mp h), mul_zero]
  · exact fun h => absurd (Finset.mem_range.mpr hj) h

end ThreeSumApsp.Spec
