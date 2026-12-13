/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import CCDN.Algebra.PolynomialKernelOrigin
import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Matrix

theorem polynomial_family_relation_nonzero_at_zero {K A κ : Type*}
    [Field K] [CharZero K] [CommRing A] [Algebra K A] [Fintype κ] [DecidableEq κ]
    (g : κ → Polynomial A)
    (hdep : ∀ k : ℕ, ∃ c : κ → K, c ≠ 0 ∧ ∑ j, c j • (g j).eval (k : A) = 0) :
    ∃ v : κ → Polynomial K, (∑ j, (v j).map (algebraMap K A) * g j) = 0 ∧ ∃ j, (v j).eval 0 ≠ 0 := by
  classical
  let cl (ψ : A →ₗ[K] K) (p : Polynomial A) : Polynomial K := ∑ n ∈ p.support, monomial n (ψ (p.coeff n))
  have hcl_coeff (ψ : A →ₗ[K] K) (p : Polynomial A) (n : ℕ) : (cl ψ p).coeff n = ψ (p.coeff n) := by
    by_cases hn : n ∈ p.support
    · simp [cl, coeff_monomial, hn]
    · simp [cl, coeff_monomial, hn, notMem_support_iff.mp hn]
  let s := Finset.univ.biUnion (fun j => (g j).support.image (fun n => (g j).coeff n))
  let S := Submodule.span K (s : Set A)
  let : Module.Finite K S := Module.Finite.span_of_finite K s.finite_toSet
  have hmem (j : κ) (n : ℕ) : (g j).coeff n ∈ S := by
    by_cases hn : n ∈ (g j).support
    · exact Submodule.subset_span (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨n, hn, rfl⟩⟩)
    · rw [notMem_support_iff.mp hn]; exact S.zero_mem
  obtain ⟨T, hT⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let b := Module.finBasis K S
  let φ : Fin (Module.finrank K S) → A →ₗ[K] K := fun i => (b.coord i).comp T
  have hφ : ∀ x ∈ S, (∀ i, φ i x = 0) → x = 0 := fun x hx hz => by
    have h0 : T x = 0 := b.repr.injective (by
      ext i; simpa only [φ, map_zero, Finsupp.zero_apply, LinearMap.comp_apply, Module.Basis.coord_apply] using hz i)
    exact congrArg Subtype.val ((congrArg (fun f : S →ₗ[K] S => f ⟨x, hx⟩) hT).symm.trans h0)
  let M : Matrix (Fin (Module.finrank K S)) κ (Polynomial K) := fun i j => cl (φ i) (g j)
  have hM (k : ℕ) : ¬ Function.Injective (M.map (Polynomial.evalRingHom (k : K))).mulVecLin := fun hi => by
    obtain ⟨c, hc, hrel⟩ := hdep k
    refine hc (hi ?_)
    rw [map_zero]; funext i; change ∑ j, (cl (φ i) (g j)).eval (k : K) * c j = 0
    have hev (p : Polynomial A) : (cl (φ i) p).eval (k : K) = φ i (p.eval (k : A)) := by
      rw [Polynomial.eval_finsetSum]; conv_rhs => rw [p.as_sum_support, Polynomial.eval_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [eval_monomial, eval_monomial, show ((k : A) ^ n) = algebraMap K A ((k : K) ^ n) by simp]
      simpa [Algebra.smul_def, mul_comm] using ((φ i).map_smul ((k : K) ^ n) (p.coeff n)).symm
    simp_rw [hev]; rw [← map_zero (φ i), ← hrel, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [map_smul, mul_comm]
  obtain ⟨v, hv, hv0⟩ := polynomial_matrix_kernel_nonzero_at_zero M hM
  refine ⟨v, ?_, hv0⟩
  let P := ∑ j, (v j).map (algebraMap K A) * g j
  ext n
  refine hφ (P.coeff n) (by
    simp only [P, finsetSum_coeff, coeff_mul, coeff_map]
    exact S.sum_mem fun j _ => S.sum_mem fun t _ => by simpa only [Algebra.smul_def] using S.smul_mem ((v j).coeff t.1) (hmem j t.2)) fun i => ?_
  rw [← hcl_coeff (φ i) P n]
  have hclP : cl (φ i) P = 0 := by
    ext m; rw [hcl_coeff, coeff_zero]; simp only [P, finsetSum_coeff, map_sum]
    have hh : (∑ j, M i j * v j).coeff m = 0 := by
      have := congrFun hv i; change ∑ j, M i j * v j = 0 at this; rw [this, coeff_zero]
    rw [← hh, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (M i j) (v j), coeff_mul, coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun t _ => by
      rw [coeff_map, hcl_coeff]; simpa [Algebra.smul_def] using (φ i).map_smul ((v j).coeff t.1) ((g j).coeff t.2)
  rw [hclP, coeff_zero]

end
end CCDN
