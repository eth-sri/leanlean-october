/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-!
# Point separation for polynomial sections

Powers of any nonzero element vanishing at the selected points give
independent classes.
-/

@[expose] public section
namespace CCDN
noncomputable section

/-- Powers of a nonzero element times point separators are jointly independent
when that element vanishes under all point evaluations. -/
theorem separator_powers_independent {K A ι : Type*} [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] [Fintype ι] [DecidableEq ι]
    (φ : ι → A →ₐ[K] K) (h : ι → A) (l : A) (hl : l ≠ 0)
    (hzero : ∀ i, φ i l = 0)
    (hsep : ∀ i j, φ i (h j) = if i = j then 1 else 0) (N : ℕ) :
    LinearIndependent K (fun t : ι × Fin N => h t.1 * l ^ t.2.val) := by
  classical
  induction N with
  | zero => exact linearIndependent_empty_type
  | succ N ih =>
    rw [Fintype.linearIndependent_iff]
    intro a ha ⟨i, k⟩
    have hconst (j : ι) : a (j, 0) = 0 := by
      simpa [Fintype.sum_prod_type, Fin.sum_univ_succ, hzero, hsep, eq_comm] using congrArg (φ j) ha
    have hcoeff := Fintype.linearIndependent_iff.mp ih (fun t => a (t.1, t.2.succ)) <|
      mul_left_cancel₀ hl <| by
        rw [mul_zero, Finset.mul_sum, ← ha]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, hconst, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
        simp only [Fin.val_succ, pow_succ, Algebra.smul_def]; ring
    exact Fin.cases (hconst i) (fun k => hcoeff (i, k)) k

/-- Explicit polynomial interpolation at a finite family of distinct affine points. -/
theorem exists_point_separators {K σ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (z : ι → σ → K) (hz : Function.Injective z) :
    ∃ h : ι → MvPolynomial σ K, ∀ i j,
      MvPolynomial.eval (z i) (h j) = if i = j then 1 else 0 := by
  classical
  have hex (i : ι) : ∃ h : MvPolynomial σ K,
      MvPolynomial.eval (z i) h = 1 ∧ ∀ j, j ≠ i → MvPolynomial.eval (z j) h = 0 := by
    choose k hk using fun j : {j : ι // j ≠ i} =>
      Function.ne_iff.mp fun he => j.2 (hz he).symm
    let factor (j : {j : ι // j ≠ i}) : MvPolynomial σ K :=
      MvPolynomial.C ((z i (k j) - z j.1 (k j))⁻¹) *
        (MvPolynomial.X (k j) - MvPolynomial.C (z j.1 (k j)))
    refine ⟨∏ j, factor j, ?_, fun j hji => ?_⟩
    · rw [MvPolynomial.eval_prod]
      exact Finset.prod_eq_one fun j _ => by
        simpa [factor] using inv_mul_cancel₀ (sub_ne_zero.mpr (hk j))
    · rw [MvPolynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨j, hji⟩ : {j : ι // j ≠ i})) (by simp [factor])
  choose h hon hoff using hex
  refine ⟨h, fun i j => ?_⟩
  by_cases he : i = j
  · subst j; simpa using hon i
  · simpa [he] using hoff j i he

end
end CCDN
