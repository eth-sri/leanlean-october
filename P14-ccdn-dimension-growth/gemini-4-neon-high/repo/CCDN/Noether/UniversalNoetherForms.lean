/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.AmbientNoetherForms
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import CCDN.Determinant.GenericPlaneEulerMinorCharZero
import CCDN.Determinant.UniversalPlaneMinor
import CCDN.Noether.AmbientNoetherVanishing
import CCDN.Noether.EulerPairSpecialization

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_ambientNoetherForm_nonzero {K σ : Type*}
    [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]
    (k : ℕ) (f : MvPolynomial (Option σ) K) (hf : f.IsHomogeneous (k + 2))
    (hir : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f)) :
    ∃ (rows : Fin ((k + 2) ^ 2 - 1) → ℕ × ℕ)
      (cols : Fin ((k + 2) ^ 2 - 1) → EulerColumns k)
      (m : PlaneParameters (Option σ) →₀ ℕ),
      homogeneousCoefficientSpecialization (k + 2) f
        (ambientNoetherForm (Option σ) k rows cols m) ≠ 0 := by
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  obtain ⟨a, b, hb, _, rows, cols, hdet⟩ :=
    exists_positioned_genericPlane_euler_minor_charZero k (MvPolynomial.map φ f) hir ((hf.map φ).totalDegree hir.ne_zero)
  have hsmul (u : FractionRing (MvPolynomial σ L)) (g : Polynomial (Polynomial (FractionRing (MvPolynomial σ L)))) :
      ((eulerClosedFormCoefficientMatrix k (u • g)).submatrix rows cols).det =
        u ^ ((k + 2) ^ 2 - 1) * ((eulerClosedFormCoefficientMatrix k g).submatrix rows cols).det := by
    have hmat : eulerClosedFormCoefficientMatrix k (u • g) = u • eulerClosedFormCoefficientMatrix k g :=
      Matrix.ext fun row col => map_smul (eulerCoefficientEntryLinear k row col) u g
    rw [hmat]; change (u • (eulerClosedFormCoefficientMatrix k g).submatrix rows cols).det = _
    rw [Matrix.det_smul, Fintype.card_fin]
  have hne : (algebraMap (MvPolynomial σ L) (FractionRing (MvPolynomial σ L)))
      (((eulerClosedFormCoefficientMatrix k (genericPlanePolynomial (normalizedHypersurfaceCoordinates a b hb (MvPolynomial.map φ f)))).submatrix rows cols).det) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hdet
  rw [eulerClosedForm_minor_map, normalized_genericPlane_universal_specialization, hsmul, ← eulerClosedForm_minor_map] at hne
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero (p := ((eulerClosedFormCoefficientMatrix k (universalPlanePolynomial (MvPolynomial.map φ f))).submatrix rows cols).det) fun he => hne (by rw [he, map_zero, mul_zero])
  exact ⟨rows, cols, m, fun hz => hm (by
    rw [← ambientEuler_minor_map φ k f rows cols, coeff_map, ← ambientNoetherForm_specialize k f hf rows cols m, hz, map_zero])⟩

end
end CCDN
