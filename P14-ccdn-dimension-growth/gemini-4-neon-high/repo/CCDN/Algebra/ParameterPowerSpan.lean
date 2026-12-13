/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section
namespace CCDN
noncomputable section

def parameterPowerSpan (K : Type*) {F ι : Type*} [Field K] [Field F] [Algebra K F]
    (u : F) (v : ι → F) (N : ℕ) : Submodule K F :=
  Submodule.span K (Set.range (fun t : ι × Fin (N + 1) => u ^ t.2.val * v t.1))

instance parameterPowerSpan_finite {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype ι] (u : F) (v : ι → F) (N : ℕ) : Module.Finite K (parameterPowerSpan K u v N) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

lemma parameterPowerSpan_finrank_le {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype ι] (u : F) (v : ι → F) (N : ℕ) :
    Module.finrank K (parameterPowerSpan K u v N) ≤ Fintype.card ι * (N + 1) :=
  (finrank_range_le_card (R := K) (fun t : ι × Fin (N + 1) => u ^ t.2.val * v t.1)).trans_eq (by simp)

lemma parameterPowerSpan_mono {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    (u : F) (v : ι → F) {M N : ℕ} (hMN : M ≤ N) :
    parameterPowerSpan K u v M ≤ parameterPowerSpan K u v N :=
  Submodule.span_le.mpr fun _ ⟨⟨i, j⟩, h⟩ => h ▸ Submodule.subset_span ⟨(i, ⟨j.val, by omega⟩), rfl⟩

lemma parameterPowerSpan_mul_mem {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    (u : F) (v : ι → F) (N : ℕ) {x : F} (hx : x ∈ parameterPowerSpan K u v N) :
    u * x ∈ parameterPowerSpan K u v (N + 1) := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    rw [show u * (u ^ j.val * v i) = u ^ (j.val + 1) * v i by ring]
    exact Submodule.subset_span ⟨(i, ⟨j.val + 1, by omega⟩), rfl⟩
  | zero => simpa only [mul_zero] using (parameterPowerSpan K u v (N + 1)).zero_mem
  | add _ _ _ _ h1 h2 => simpa only [mul_add] using (parameterPowerSpan K u v (N + 1)).add_mem h1 h2
  | smul c _ _ h => simpa only [mul_smul_comm] using (parameterPowerSpan K u v (N + 1)).smul_mem c h

lemma polynomial_parameter_mul_mem {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    (u : F) (v : ι → F) (i : ι) (p : Polynomial K) (N : ℕ) (hp : p.natDegree ≤ N) :
    Polynomial.aeval u p * v i ∈ parameterPowerSpan K u v N := by
  classical
  rw [p.as_sum_support, map_sum, Finset.sum_mul]
  refine (parameterPowerSpan K u v N).sum_mem fun j hj => ?_
  rw [Polynomial.aeval_monomial]
  have hjN := (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans hp
  simpa only [Algebra.smul_def, mul_assoc] using
    (parameterPowerSpan K u v N).smul_mem (p.coeff j) (Submodule.subset_span ⟨(i, ⟨j, by omega⟩), rfl⟩)

end
end CCDN
