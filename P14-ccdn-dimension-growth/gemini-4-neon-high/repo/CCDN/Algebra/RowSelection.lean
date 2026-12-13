/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.MonomialEvaluationMatrix
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import CCDN.ForMathlib.Matrix

@[expose] public section
namespace CCDN
open Matrix

private lemma dotProduct_eq_zero_of_mem_span {s N : ℕ}
    (A : Matrix (Fin s) (Fin N) ℚ) (v : Fin N → ℚ) (hAv : A *ᵥ v = 0)
    {r : Fin N → ℚ} (hr : r ∈ Submodule.span ℚ (Set.range A.row)) : r ⬝ᵥ v = 0 := by
  induction hr using Submodule.span_induction with
  | mem _ hr => obtain ⟨i, rfl⟩ := hr; exact congrFun hAv i
  | zero => simp
  | add _ _ _ _ hx hy => simp [add_dotProduct, hx, hy]
  | smul _ _ _ h => simp [smul_dotProduct, h]

theorem vanishes_of_evaluation_row_mem_span {n N s : ℕ}
    (mon : Fin N → (Fin n →₀ ℕ)) (points : Fin s → (Fin n → ℤ))
    (v : Fin N → ℤ) (hAv : evaluationMatrix mon points *ᵥ v = 0) (x : Fin n → ℤ)
    (hx : (fun j => (((mon j).prod (fun k e => x k ^ e) : ℤ) : ℚ)) ∈
      Submodule.span ℚ (Set.range ((evaluationMatrix mon points).map ((↑) : ℤ → ℚ)).row)) :
    MvPolynomial.eval x (polynomialOfCoefficients mon v) = 0 := by
  have hAvQ : (evaluationMatrix mon points).map ((↑) : ℤ → ℚ) *ᵥ (fun j => (v j : ℚ)) = 0 :=
    funext fun i => by have hi := congrFun hAv i; change ∑ j, ((evaluationMatrix mon points i j : ℤ) : ℚ) * (v j : ℚ) = 0; exact_mod_cast hi
  have h := dotProduct_eq_zero_of_mem_span _ _ hAvQ hx
  have hZ : (fun j => (mon j).prod (fun k e => x k ^ e)) ⬝ᵥ v = 0 := by simp only [dotProduct] at h ⊢; exact_mod_cast h
  simpa [polynomialOfCoefficients, MvPolynomial.eval_monomial, dotProduct, mul_comm] using hZ

theorem exists_independent_spanning_rows {F ι : Type*} [Field F] {N : ℕ} (A : Matrix ι (Fin N) F) :
    ∃ (s : ℕ) (a : Fin s → ι), Function.Injective a ∧ LinearIndependent F (A.submatrix a id).row ∧
      Submodule.span F (Set.range (A.submatrix a id).row) = Submodule.span F (Set.range A.row) ∧ s ≤ N := by
  obtain ⟨s, a, ha, hli, hs⟩ := Matrix.exists_fin_linearIndependent_row_span_eq A
  exact ⟨s, a, ha, hli, hs, by simpa using hli.fintype_card_le_finrank⟩

theorem exists_independent_spanning_rows_lt {t N : ℕ}
    (A : Matrix (Fin t) (Fin N) ℚ) (v : Fin N → ℚ) (hv : v ≠ 0) (hker : A *ᵥ v = 0) :
    ∃ (s : ℕ) (a : Fin s → Fin t), Function.Injective a ∧ LinearIndependent ℚ (A.submatrix a id).row ∧
      Submodule.span ℚ (Set.range (A.submatrix a id).row) = Submodule.span ℚ (Set.range A.row) ∧ s < N := by
  obtain ⟨s, a, ha, hi, hs, hle⟩ := exists_independent_spanning_rows A
  refine ⟨s, a, ha, hi, hs, ?_⟩
  by_contra hlt
  have he : s = N := by omega
  by_cases hs0 : s = 0
  · exact hv (funext fun j => by have := j.isLt; omega)
  let : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  have hspan : Submodule.span ℚ (Set.range (A.submatrix a id).row) = ⊤ :=
    hi.span_eq_top_of_card_eq_finrank (by simpa using he)
  exact hv (funext fun j => by
    simpa using dotProduct_eq_zero_of_mem_span (A.submatrix a id) v (funext fun i => congrFun hker (a i))
      (r := Pi.single j 1) (by rw [hspan]; trivial))

end CCDN
