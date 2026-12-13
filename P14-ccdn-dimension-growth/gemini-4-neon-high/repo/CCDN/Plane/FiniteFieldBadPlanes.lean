/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.UniversalPlaneBadWitness
import CCDN.Plane.FiniteFieldPolynomialZeros

/-! Counting affine-plane parameter choices whose section drops degree or is not geometrically irreducible. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def universalPlaneSection {K σ : Type*} [CommRing K]
    (f : MvPolynomial σ K) (v : PlaneParameters σ → K) : Polynomial (Polynomial K) :=
  bivariateMap (eval v) (universalPlanePolynomial f)

def BadPlaneParameters {K σ : Type*} [Field K] (f : MvPolynomial σ K) :=
  {v : PlaneParameters σ → K //
    bivariateTotalDegree (universalPlaneSection f v) ≠ f.totalDegree ∨
      ¬Irreducible (bivariateMap (algebraMap K (AlgebraicClosure K)) (universalPlaneSection f v))}

lemma bivariateMap_comp_apply {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) (f : Polynomial (Polynomial R)) :
    bivariateMap (ψ.comp φ) f = bivariateMap ψ (bivariateMap φ f) := by
  ext i j; simp only [bivariateMap_coeff, RingHom.comp_apply]

theorem finite_field_bad_plane_parameters_card
    {K σ : Type*} [Field K] [Fintype K] [Fintype σ] {p : ℕ} [CharP K p]
    (f : MvPolynomial (Option σ) K)
    (hf : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f))
    (hpos : 0 < f.totalDegree) (hchar : 2 * f.totalDegree ^ 2 < p) :
    Nat.card (BadPlaneParameters f) ≤
      (2 * f.totalDegree ^ 3) * Fintype.card K ^ (3 * (Fintype.card σ + 1) - 1) := by
  classical
  obtain ⟨rows, cols, hw, hdeg⟩ := exists_universalPlane_badWitness f hf hpos (.of_charP hchar)
  let W := universalPlaneBadWitness f rows cols
  have hdp : f.totalDegree < p := by nlinarith
  have hzero (v : BadPlaneParameters f) : eval v.1 W = 0 := by
    by_contra h
    have hbase := universalPlaneBadWitness_good_specialization f hpos (.of_charP hdp) rows cols (eval v.1) h
    rcases v.2 with hd | hir
    · exact hd hbase.2.1
    · let φ : K →+* AlgebraicClosure K := algebraMap K _
      have hh := universalPlaneBadWitness_good_specialization f hpos ((CharZeroOrGT.of_charP hdp).map φ)
        rows cols (φ.comp (eval v.1)) ((map_ne_zero_iff φ φ.injective).mpr h)
      exact hir (by simpa only [bivariateMap_comp_apply, universalPlaneSection, φ] using hh.2.2)
  have hcard := Nat.card_le_card_of_injective
    (fun v : BadPlaneParameters f => (⟨v.1, hzero v⟩ : {v : PlaneParameters (Option σ) → K // eval v W = 0}))
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : {v : PlaneParameters (Option σ) → K // eval v W = 0} → _) h)
  have hmul := ((Nat.mul_le_mul_right (Fintype.card K) hcard).trans (finite_field_polynomial_zeros_mul_card W hw)).trans
    (Nat.mul_le_mul_right _ hdeg)
  have he : Fintype.card K ^ Fintype.card (PlaneParameters (Option σ)) =
      Fintype.card K ^ (Fintype.card (PlaneParameters (Option σ)) - 1) * Fintype.card K := by
    rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
  rw [he, ← Nat.mul_assoc] at hmul
  simpa [PlaneParameters, Nat.mul_comm] using Nat.le_of_mul_le_mul_right hmul Fintype.card_pos

end
end CCDN
