/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Hilbert.FilteredIntersection
import CCDN.Algebra.PointSeparation
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section
namespace CCDN
noncomputable section

theorem polynomial_section_card_le_degree {K σ ι : Type*} [Field K] [Fintype σ]
    [Fintype ι] [DecidableEq ι]
    (p : Ideal (MvPolynomial σ K)) [p.IsPrime] (d : ℕ) (hdegree : HasFilteredCurveDegree p d)
    (l : MvPolynomial σ K) (hl : l ∉ p) (m : ℕ) (hld : l.totalDegree ≤ m)
    (z : ι → σ → K) (hz : Function.Injective z)
    (hzp : ∀ i, z i ∈ idealZeroLocus p) (hzl : ∀ i, MvPolynomial.eval (z i) l = 0) :
    Fintype.card ι ≤ d * m := by
  classical
  by_cases hm : m = 0
  · have hlC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show l.totalDegree = 0 by omega)
    let : IsEmpty ι := ⟨fun i => hl (by have he := hzl i; rw [hlC, MvPolynomial.eval_C] at he; rw [hlC, he, map_zero]; exact p.zero_mem)⟩
    simp
  obtain ⟨h, hsep⟩ := exists_point_separators z hz
  let φ : ι → (MvPolynomial σ K ⧸ p) →ₐ[K] K := fun i =>
    Ideal.Quotient.liftₐ p (MvPolynomial.aeval (z i)) fun f hf => by simpa only [MvPolynomial.aeval_eq_eval] using hzp i f hf
  let D := Finset.univ.sup (fun i => (h i).totalDegree)
  obtain ⟨N₀, c, hN₀⟩ := hdegree
  by_contra hbad
  have hcard : d * m + 1 ≤ Fintype.card ι := by omega
  let N := d * D + c.natAbs + N₀ + 1
  have hlin := separator_powers_independent φ (fun i => (Ideal.Quotient.mk p) (h i)) ((Ideal.Quotient.mk p) l)
    (fun hzero => hl (Ideal.Quotient.eq_zero_iff_mem.mp hzero)) (fun i => by simpa [φ] using hzl i)
    (fun i j => by simpa [φ] using hsep i j) (N + 1)
  have hmem (t : ι × Fin (N + 1)) : (Ideal.Quotient.mk p) (h t.1) * ((Ideal.Quotient.mk p) l) ^ t.2.val ∈
      filteredCoordinateSpace p (D + m * N) :=
    ⟨h t.1 * l ^ t.2.val, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (Finset.le_sup (f := fun i => (h i).totalDegree) (Finset.mem_univ t.1))
        ((MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hld).trans (by nlinarith [t.2.isLt]))))), by simp⟩
  have hlow : Fintype.card ι * (N + 1) ≤ Module.finrank K (filteredCoordinateSpace p (D + m * N)) := by
    have hv : LinearIndependent K (fun t : ι × Fin (N + 1) =>
        (⟨_, hmem t⟩ : filteredCoordinateSpace p (D + m * N))) :=
      LinearIndependent.of_comp (filteredCoordinateSpace p (D + m * N)).subtype hlin
    simpa only [Fintype.card_prod, Fintype.card_fin] using hv.fintype_card_le_finrank
  have he := hN₀ (D + m * N) (by have : N₀ ≤ N := by dsimp [N]; omega
                                 have : 1 ≤ m := by omega
                                 nlinarith)
  push_cast at he
  have hlo : (Fintype.card ι : ℤ) * (N + 1) ≤ (d : ℤ) * (D + m * N) + c := by rw [← he]; exact_mod_cast hlow
  have hmul : ((d : ℤ) * m + 1) * (N + 1) ≤ (Fintype.card ι : ℤ) * (N + 1) := by exact_mod_cast Nat.mul_le_mul_right (N + 1) hcard
  have := Int.le_natAbs (a := c); have : (N : ℤ) = d * D + c.natAbs + N₀ + 1 := by simp [N]
  nlinarith

end
end CCDN
