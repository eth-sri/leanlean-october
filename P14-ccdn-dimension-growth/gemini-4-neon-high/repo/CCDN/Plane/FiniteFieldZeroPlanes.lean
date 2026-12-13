/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Plane.FiniteFieldBadPlanes
import CCDN.Noether.UniversalPlaneSpecialization
import CCDN.Plane.FiniteFieldPolynomialZeros

/-! Identically zero sections bounded separately via their three defining points. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma finite_field_polynomial_zeros_card {K τ : Type*} [Field K] [Fintype K]
    [Fintype τ] [Nonempty τ] (f : MvPolynomial τ K) (hf : f ≠ 0) :
    Nat.card {x : τ → K // eval x f = 0} ≤ f.totalDegree * Fintype.card K ^ (Fintype.card τ - 1) := by
  have h := finite_field_polynomial_zeros_mul_card f hf
  rw [show Fintype.card K ^ Fintype.card τ = Fintype.card K ^ (Fintype.card τ - 1) * Fintype.card K by
    rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos], ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h Fintype.card_pos

def ZeroPlaneParameters {K σ : Type*} [CommRing K] (f : MvPolynomial σ K) :=
  {v : PlaneParameters σ → K // universalPlaneSection f v = 0}

theorem finite_field_zero_plane_parameters_card
    {K σ : Type*} [Field K] [Fintype K] [Fintype σ]
    (f : MvPolynomial (Option σ) K) (hf : f ≠ 0) :
    Nat.card (ZeroPlaneParameters f) ≤ f.totalDegree ^ 3 * Fintype.card K ^ (3 * Fintype.card σ) := by
  classical
  have hcube : Nat.card (ZeroPlaneParameters f) ≤ (Nat.card {x : Option σ → K // eval x f = 0}) ^ 3 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
      Nat.card_le_card_of_injective
        (fun v : ZeroPlaneParameters f => fun j : Fin 3 =>
          (⟨planeTriplePointsEquiv v.1 j, zero_universalPlaneSection_three_points f v.1 v.2 j⟩ :
            {x : Option σ → K // eval x f = 0}))
        fun _ _ h => Subtype.ext (planeTriplePointsEquiv.injective (funext fun j => congrArg Subtype.val (congrFun h j)))
  simpa only [Fintype.card_option, Nat.add_sub_cancel, mul_pow, ← pow_mul, Nat.mul_comm] using
    hcube.trans (Nat.pow_le_pow_left (finite_field_polynomial_zeros_card f hf) 3)

end
end CCDN
