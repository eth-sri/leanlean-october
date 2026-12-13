/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Plane.AffineNonzeroConstant
import CCDN.AuxiliaryPolynomial.AffineTranslationCount
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.ForMathlib.Log

/-! Translating to a nonzero constant term for primitive absolutely irreducible plane equations. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Real

theorem count_plane_of_residue_bound
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (f : MvPolynomial (Fin 2) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom F) f)) (hd : 0 < f.totalDegree)
    {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (hcount : PlaneResidueCountBound C f.totalDegree f) :
    (count (zeroLocus (MvPolynomial.map (Int.castRingHom ℚ) f)) B : ℝ) ≤
      (2 * Real.exp 1 * affineNonzeroConstantBound C) * curveBound f.totalDegree B := by
  refine integer_zero_count_le_of_family_bound f B _ fun t z hinj hz hbox => ?_
  obtain ⟨a, ha, ha0⟩ := exists_bounded_translation_nonzero_constant f fun h => hir.ne_zero (by simp [h])
  let q := affineTranslation ℤ a f
  let z' : Fin t → Fin 2 → ℤ := fun i => z i - a
  let d := f.totalDegree; let R := ((d : ℝ) + 1) * B
  have hdeg : q.totalDegree = d := affineTranslation_totalDegree a f
  have hirq : Irreducible (MvPolynomial.map (Int.castRingHom F) q) := by
    dsimp [q]; rwa [affineTranslation_map, affineTranslation_irreducible_iff]
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) hB
  have hcount' : PlaneResidueCountBound C q.totalDegree q := fun ℓ hℓ hsize hirℓ => by
    rw [hdeg] at hsize ⊢
    rw [affineTranslation_residue_card a f ℓ]
    exact hcount ℓ hℓ hsize (by dsimp [q] at hirℓ; rwa [affineTranslation_map, affineTranslation_irreducible_iff] at hirℓ)
  have hh := plane_finite_count_nonzero_constant q (hprim.translate_affine a) hirq (by rwa [hdeg]) ha0 z'
    (fun _ _ hij => hinj <| by simpa only [z', sub_add_cancel] using congrArg (· + a) hij)
    ⟨hR, fun i => by dsimp [q, z']; rw [affineTranslation_eval, sub_add_cancel]; exact hz i,
      fun i j => homogeneousTranslation_integer_point_box hB a (z i) ha (hbox i) j⟩ hC hcount'
  rw [hdeg] at hh
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hB0 : 0 < B := by linarith
  have hpow : ((d : ℝ) + 1) ^ (1 / (d : ℝ)) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by positivity), mul_one_div]
    exact Real.exp_le_exp.mpr ((div_le_one hd0).mpr (Real.log_add_one_le_self d.cast_nonneg))
  have hlog : Real.log R + d ≤ 2 * (Real.log B + d) := by
    dsimp [R]; rw [Real.log_mul (by positivity) hB0.ne']; linarith [Real.log_add_one_le_self d.cast_nonneg, Real.log_nonneg hB]
  have hcb : curveBound d R ≤ 2 * Real.exp 1 * curveBound d B := by
    unfold curveBound; rw [Real.mul_rpow (by positivity) hB0.le]
    have hm := mul_le_mul hpow hlog (by linarith [Real.log_nonneg hR, hd0]) (Real.exp_pos 1).le
    have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (d : ℝ) ^ 3 * B ^ (1 / (d : ℝ)))
    ring_nf at hmul ⊢; exact hmul
  exact (hh.trans (mul_le_mul_of_nonneg_left hcb (affineNonzeroConstantBound_pos C).le)).trans_eq (by ring)

end
end CCDN
