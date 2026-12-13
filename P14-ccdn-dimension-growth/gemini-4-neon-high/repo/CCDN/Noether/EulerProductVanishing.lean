/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.EulerGenericFactors
import CCDN.ForMathlib.Matrix
import CCDN.Noether.EulerPairSpecialization

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Module Polynomial

theorem eulerClosedForm_minor_eq_zero_of_product
    {R : Type*} [CommRing R] (k a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = k + 2)
    (g h : R[X][X]) (hg : bivariateTotalDegree g ≤ a) (hh : bivariateTotalDegree h ≤ b)
    (rows : Fin ((k + 2) ^ 2 - 1) → ℕ × ℕ) (cols : Fin ((k + 2) ^ 2 - 1) → EulerColumns k) :
    ((eulerClosedFormCoefficientMatrix k (g * h)).submatrix rows cols).det = 0 := by
  have hgen : ((eulerClosedFormCoefficientMatrix k
      (genericEulerFactorLeft a b * genericEulerFactorRight a b)).submatrix rows cols).det = 0 := by
    let R₀ := MvPolynomial (EulerFactorParameters a b) ℤ
    let F := FractionRing R₀; let φ := algebraMap R₀ F
    let G := genericEulerFactorLeft a b; let H := genericEulerFactorRight a b
    have hφ := IsFractionRing.injective R₀ F
    have hmap : Function.Injective (bivariateMap φ) := Polynomial.map_injective _ (Polynomial.map_injective φ hφ)
    have hne : eulerFactorPair a b (bivariateMap φ G) (bivariateMap φ H) ≠ 0 := fun hz => by
      have he := eulerFactorPair_map φ a b G H; rw [hz] at he
      exact genericEulerFactorPair_ne_zero a b ha hb (Prod.ext
        (hmap (by simpa only [Prod.fst_zero, map_zero] using congrArg Prod.fst he))
        (hmap (by simpa only [Prod.snd_zero, map_zero] using congrArg Prod.snd he)))
    obtain ⟨u, hu, hk⟩ := exists_eulerFactorKernel k a b ha hb hab (bivariateMap φ G) (bivariateMap φ H)
      ((bivariateTotalDegree_map_le φ G).trans (eulerPolynomialFromCoefficients_degree a _))
      ((bivariateTotalDegree_map_le φ H).trans (eulerPolynomialFromCoefficients_degree b _)) hne
    have hdet : ((eulerClosedFormCoefficientMatrix k (bivariateMap φ G * bivariateMap φ H)).submatrix rows cols).det = 0 := by
      classical
      by_contra hdet
      let A := eulerClosedFormCoefficientMatrix k (bivariateMap φ G * bivariateMap φ H)
      have hr : A.rank = Fintype.card (EulerColumns k) :=
        le_antisymm (Matrix.rank_le_card_width _) (by simpa only [card_eulerColumns] using A.le_rank_of_det_submatrix_ne_zero rows cols hdet)
      have hi : LinearIndependent F A.col := by
        rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_cols, hr]
      have hsum : ∑ i, (eulerPairBasis F k).repr u i • A.col i = 0 := by
        have h' := congrArg ((bivariateCoefficients F).comp (eulerClosedFormOperator k (bivariateMap φ G * bivariateMap φ H)))
          ((eulerPairBasis F k).sum_repr u)
        rw [map_sum] at h'; simp only [map_smul] at h'
        change (∑ i, (eulerPairBasis F k).repr u i • A.col i) =
          bivariateCoefficients F (eulerClosedFormOperator k (bivariateMap φ G * bivariateMap φ H) u) at h'
        rw [hk, map_zero] at h'; exact h'
      have hz := Fintype.linearIndependent_iff.mp hi _ hsum
      exact hu ((eulerPairBasis F k).repr.injective (by ext i; simpa only [map_zero, Finsupp.zero_apply] using hz i))
    exact hφ (by rw [map_zero, eulerClosedForm_minor_map, map_mul]; exact hdet)
  have hz := congrArg (genericEulerFactorSpecialization a b g h) hgen
  rw [map_zero, eulerClosedForm_minor_map, map_mul,
    genericEulerFactorLeft_specialize a b g h hg, genericEulerFactorRight_specialize a b g h hh] at hz
  exact hz

end
end CCDN
