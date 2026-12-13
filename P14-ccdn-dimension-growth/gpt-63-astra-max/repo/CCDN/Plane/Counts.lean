/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.AffineHypersurfaceAuxiliary
public import CCDN.Statements
import CCDN.Algebra.PrimitiveNormalization
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.Height.ProjectiveZeroLocus
import CCDN.Plane.Bezout
import CCDN.Plane.ProjectivePlaneBezout

/-! # Plane curves

In both counts, use the hypersurface auxiliary theorem in dimension one and Bézout.
This works even for lines and for equations that split over the algebraic closure.
In the affine case retain both choices in the minimum; norm curves of odd degree
will use the bad-prime estimate instead of the uniform logarithmic estimate. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

abbrev projectivePlaneAbsoluteConstant := auxiliaryConstant 0
lemma projectivePlaneAbsoluteConstant_pos : 0 < projectivePlaneAbsoluteConstant := auxiliaryConstant_pos 0

/-- The rational plane bound, with no condition on the coefficients. -/
theorem projective_plane_equation_bound {d : ℕ}
    (f : MvPolynomial (Fin 3) ℚ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (hir : Irreducible f) {B : ℝ} (hB : 1 ≤ B) :
    (projectiveCount (projectiveZeroLocus f) B : ℝ) ≤
      projectivePlaneAbsoluteConstant * (d : ℝ) ^ 4 * B ^ (2 / (d : ℝ)) := by
  classical
  obtain ⟨F, a, hprim, ha, he⟩ := exists_primitive_integer_model f hir.ne_zero
  have hF := rational_scalar_model_homogeneous he hf
  have hQ : Irreducible (map (Int.castRingHom ℚ) F) := by
    rw [he, irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ha).map C)]
    exact hir
  rw [← show projectiveZeroLocus (map (Int.castRingHom ℚ) F) = projectiveZeroLocus f from
    Set.ext fun z => rational_scalar_model_zero_iff ha he z.rep]
  let S := projectivePoints (projectiveZeroLocus (map (Int.castRingHom ℚ) F)) B
  let e := (Fintype.equivFin S).symm
  let z := fun i => (e i).val
  have hz (i) := mem_projectivePoints.mp (e i).property
  obtain ⟨M,hdeg,G,_,hG,hzero,hnd⟩ := plane_forms_auxiliary F hF hd hQ
    (z := fun i => primitiveProjectiveRep (z i)) (B := B)
    ⟨⟨hB,fun i => (mem_integer_projectiveZeroLocus hF _).mp (hz i).2,
      fun i j => (primitiveProjectiveRep_bound _ j).trans (hz i).1⟩,fun _ => primitiveProjectiveRep_gcd _⟩
  have h := projective_plane_common_zeros_card_le _ (map (Int.castRingHom ℚ) G)
    (hF.map _) hQ (hG.map _) (fun h => hnd (hprim.rational_map_dvd_iff.mp h)) z
    (Subtype.val_injective.comp e.injective) (fun i => (hz i).2)
    (fun i => (mem_integer_projectiveZeroLocus hG _).mpr (hzero i))
  rw [Fintype.card_fin,Fintype.card_coe] at h
  refine le_trans (b := (d : ℝ) * M) (by exact_mod_cast h) ?_
  unfold projectivePlaneAbsoluteConstant
  convert mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg (α := ℝ) d) using 1
  ring

theorem affine_plane_count
    (f : MvPolynomial (Fin 2) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible (map (Int.castRingHom ℚ) f))
    (hd : 0 < f.totalDegree) {B : ℝ} (hB : 1 ≤ B) (K : ℝ)
    (hK : AffineCharge f B K) :
    (count (zeroLocus (map (Int.castRingHom ℚ) f)) B : ℝ) ≤
      auxiliaryConstant 0 * (f.totalDegree : ℝ)^4 * K *
        B ^ (1 / (f.totalDegree : ℝ)) := by
  obtain ⟨g, ⟨_, hfg, hgz⟩, hdeg⟩ := affine_hypersurface_auxiliary f hir hd hB hK
  norm_num only [degreeAllowance,Nat.cast_zero, zero_add, div_one, degreeRoot, Real.rpow_one,
    show (4 - 1 : ℝ) = 3 by norm_num, Real.rpow_ofNat] at hdeg
  have hfgQ : ¬ map (Int.castRingHom ℚ) f ∣ map (Int.castRingHom ℚ) g :=
    fun h => hfg (hprim.rational_map_dvd_iff.mp h)
  apply integer_zero_count_le_of_family_bound
  intro t z hinj hzf hbox
  have hzQ : Function.Injective (fun i => rationalPoint (z i)) := by
    intro i j h
    apply hinj
    funext k
    exact Int.cast_injective (congrFun h k)
  have hmapzero (p : MvPolynomial (Fin 2) ℤ) (i : Fin t) (hp : eval (z i) p = 0) :
      eval (rationalPoint (z i)) (map (Int.castRingHom ℚ) p) = 0 := by
    have hh := congrArg (Int.castRingHom ℚ) hp
    rw [map_eval, map_zero] at hh
    exact hh
  have hbezout := plane_common_zeros_card_le (map (Int.castRingHom ℚ) f)
    (map (Int.castRingHom ℚ) g) hir hfgQ (fun i => rationalPoint (z i)) hzQ
    (fun i => hmapzero f i (hzf i)) (fun i => hmapzero g i (hgz (z i) (hbox i) (hzf i)))
  rw [Fintype.card_fin, rational_map_totalDegree, rational_map_totalDegree] at hbezout
  have hcount : (t : ℝ) ≤ (f.totalDegree : ℝ) * g.totalDegree := by exact_mod_cast hbezout
  have hm := mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg (α := ℝ) f.totalDegree)
  apply hcount.trans
  convert hm using 1
  ring

abbrev planeCurveConstant := auxiliaryConstant 0

theorem planeCurveConstant_pos : 0 < planeCurveConstant := auxiliaryConstant_pos 0

theorem count_rational_plane
    (f : MvPolynomial (Fin 2) ℚ) (hir : Irreducible f) (hd : 0 < f.totalDegree)
    {B : ℝ} (hB : 1 ≤ B) :
    (count (zeroLocus f) B : ℝ) ≤ planeCurveConstant * curveBound f.totalDegree B := by
  obtain ⟨F, a, hprim, ha, he⟩ := exists_primitive_integer_model f hir.ne_zero
  have hQ : Irreducible (map (Int.castRingHom ℚ) F) := by
    rw [he, irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ha).map C)]
    exact hir
  rw [← show zeroLocus (map (Int.castRingHom ℚ) F) = zeroLocus f from
    Set.ext (rational_scalar_model_zero_iff ha he)]
  have hdf := rational_scalar_model_degree ha hir.ne_zero he
  have h := affine_plane_count F hprim hQ (by omega) hB _ (Or.inl rfl)
  rw [hdf] at h
  apply h.trans_eq
  unfold planeCurveConstant curveBound
  field_simp; ring

lemma degree_four_le_curveBound {d : ℕ} (hd : 0 < d) {B : ℝ} (hB : 1 ≤ B) :
    (d : ℝ) ^ 4 ≤ curveBound d B := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog := Real.log_nonneg hB
  have hp : 1 ≤ B ^ (1 / (d : ℝ)) := Real.one_le_rpow hB (by positivity)
  have hh : (d : ℝ) ≤ B ^ (1 / (d : ℝ)) * (Real.log B + d) := by nlinarith
  have ht := mul_le_mul_of_nonneg_left hh (pow_nonneg hd0.le 3)
  unfold curveBound
  nlinarith only [ht]

theorem planeCurveBound : PlaneCurveBound :=
  ⟨_, planeCurveConstant_pos, fun f hir hd _ hB => count_rational_plane f hir hd hB⟩

end
end CCDN
