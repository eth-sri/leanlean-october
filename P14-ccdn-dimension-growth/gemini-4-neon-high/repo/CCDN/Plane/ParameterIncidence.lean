/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.UniversalPlaneSpecialization

/-! Exact incidence averaging over every affine-plane parameter triple. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def PlaneSectionPoints {K σ : Type*} [CommRing K]
    (f : MvPolynomial σ K) (v : PlaneParameters σ → K) :=
  {t : Fin 2 → K // bivariateEval (t 0) (t 1) (universalPlaneSection f v) = 0}

theorem sum_planeSectionPoints_card {K σ : Type*} [CommRing K] [Fintype K] [Fintype σ]
    [DecidableEq σ] (f : MvPolynomial σ K) :
    ∑ v : PlaneParameters σ → K, Nat.card (PlaneSectionPoints f v) =
      Nat.card {z : σ → K // eval z f = 0} * Fintype.card K ^ (2 * Fintype.card σ + 2) := by
  classical
  have hL (v) : Nat.card (PlaneSectionPoints f v) =
      ∑ t : Fin 2 → K, if eval (fun i => v (i, 0) + v (i, 1) * t 0 + v (i, 2) * t 1) f = 0 then 1 else 0 := by
    unfold PlaneSectionPoints
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_congr rfl fun t _ => by rw [universalPlaneSection_eval]
  simp_rw [hL]
  rw [Finset.sum_comm]
  have hinner (t : Fin 2 → K) :
      (∑ v : PlaneParameters σ → K,
          if eval (fun i => v (i, 0) + v (i, 1) * t 0 + v (i, 2) * t 1) f = 0 then 1 else 0) =
        Nat.card {z : σ → K // eval z f = 0} * Fintype.card K ^ (2 * Fintype.card σ) := by
    let e : (PlaneParameters σ → K) ≃ (σ → K) × (σ → K) × (σ → K) :=
      { toFun := fun v => (fun i => v (i, 0) + v (i, 1) * t 0 + v (i, 2) * t 1, fun i => v (i, 1), fun i => v (i, 2))
        invFun := fun ⟨z, d1, d2⟩ p => match p.2 with
          | 0 => z p.1 - d2 p.1 * t 1 - d1 p.1 * t 0
          | 1 => d1 p.1
          | 2 => d2 p.1
        left_inv := fun v => funext fun ⟨i, j⟩ => by fin_cases j <;> simp [add_sub_cancel_right]
        right_inv := fun ⟨z, d1, d2⟩ =>
          Prod.ext (funext fun i => by simp only [sub_add_cancel]) (Prod.ext rfl rfl) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_symm_mk, sub_add_cancel, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Finset.mul_sum, Finset.sum_boole, Fintype.card_prod, Fintype.card_fun,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_id]
    rw [mul_comm, two_mul, pow_add]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  rw [mul_comm (Fintype.card K ^ 2), mul_assoc, ← pow_add]

end
end CCDN
