/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ProjectiveSection
public import CCDN.Height.ProjectiveZeroLocus
import CCDN.Algebra.ScaledHypersurfaceModel
import CCDN.AuxiliaryPolynomial.AffineTranslationCount
import CCDN.AuxiliaryPolynomial.PlaneBadPrimes
import CCDN.ForMathlib.MvPolynomial
import CCDN.Height.ProjectiveIntegerHeight
import CCDN.Noether.BivariateTotalDegree
import CCDN.Noether.ShearNormalization
import CCDN.Plane.GridHeight
import CCDN.Plane.ProjectivePlaneBezout
import CCDN.Projection.ProjectivePlaneProjection
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Tactic.IntervalCases

/-! CCDN Proposition 5 with its exact constant 1/5, for an absolutely
irreducible projective plane equation. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

private def gridPoly {K : Type*} [Field K] (W : Polynomial K) (k : ℕ) :
    Polynomial (Polynomial K) :=
  W.map Polynomial.C +
    Polynomial.C (W * Polynomial.C (W.coeff 0)⁻¹) * (Polynomial.X ^ W.natDegree - W.map Polynomial.C) +
    Polynomial.C (W * Polynomial.X ^ k)

private lemma gridPoly_coeff {K : Type*} [Field K] (W : Polynomial K) (k i : ℕ) :
    (gridPoly W k).coeff i = Polynomial.C (W.coeff i) +
      W * Polynomial.C (W.coeff 0)⁻¹ *
        ((Polynomial.X ^ W.natDegree : Polynomial (Polynomial K)).coeff i - Polynomial.C (W.coeff i)) +
      if i = 0 then W * Polynomial.X ^ k else 0 := by
  simp only [gridPoly, Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C_mul,
    Polynomial.coeff_sub, Polynomial.coeff_C]

private lemma projective_closure_irred {d : ℕ} (f : MvPolynomial (Fin 2) ℚ)
    (hd : f.totalDegree = d) (hf : AbsolutelyIrreducibleRat f) :
    (scaledHomogenize d 1 f).IsHomogeneous d ∧
      (scaledHomogenize d 1 f).totalDegree = d ∧
        AbsolutelyIrreducibleRat (scaledHomogenize d 1 f) := by
  have hhom := scaledHomogenize_homogeneous 1 f hd.le
  have h0 : scaledHomogenize d 1 f ≠ 0 := fun h => hf.ne_zero <| by
    have := affineChart_scaledHomogenize_one d f; rw [h, map_zero] at this; rw [← this, map_zero]
  refine ⟨hhom, hhom.totalDegree h0, ?_⟩
  dsimp only [AbsolutelyIrreducibleRat]; rw [scaledHomogenize_map, map_one]
  simpa only [(totalDegree_map_of_injective (algebraMap ℚ (AlgebraicClosure ℚ)).injective _).trans hd] using
    scaledHomogenize_irreducible _ hf one_ne_zero

private lemma affineProj_height_le (z : IntPoint 2) {B : ℝ} (hB : 1 ≤ B) (hz : InBox z B) :
    (affineProjectivePoint (rationalPoint z)).mulHeight ≤ B := by
  let w : IntPoint 3 := Fin.cons 1 z
  have hw : w ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  rw [show affineProjectivePoint (rationalPoint z) =
      Projectivization.mk ℚ (rationalPoint w) (rationalPoint_ne_zero hw) by
    convert affineProjectivePoint_eq_integer w one_ne_zero using 1
    congr 1; funext j; simp [w, rationalPoint]]
  exact projective_integer_height_le w hw (Fin.cases (by simpa [w] using hB) hz)

/-- The lower-bound equation defines an integral homogeneous plane curve
whose degree is also certified by the projective Hilbert function. -/
theorem projective_integral_curve_lower_bound (d : ℕ) (hd : 0 < d) :
    ∃ F : MvPolynomial (Fin 3) ℚ, ∃ B : ℕ, 1 ≤ B ∧
      F.IsHomogeneous d ∧ F.totalDegree = d ∧
        AbsolutelyIrreducibleRat F ∧
          (Ideal.span {F}).IsPrime ∧ HasProjectiveCurveDegree (Ideal.span {F}) d ∧
            ((d : ℝ) ^ 2 / 5) * (B : ℝ) ^ (2 / (d : ℝ)) ≤
              (projectiveCount (projectiveIdealZeroLocus (Ideal.span {F})) B : ℝ) := by
  classical
  let φ := algebraMap ℚ (AlgebraicClosure ℚ)
  suffices ∃ F : MvPolynomial (Fin 3) ℚ, ∃ B : ℕ, 1 ≤ B ∧
      F.IsHomogeneous d ∧ F.totalDegree = d ∧ AbsolutelyIrreducibleRat F ∧
      ((d : ℝ) ^ 2 / 5) * (B : ℝ) ^ (2 / (d : ℝ)) ≤
        (projectiveCount (projectiveZeroLocus F) B : ℝ) by
    obtain ⟨F, B, hB, hhom, hdeg, habs, hcount⟩ := this
    have hir := mvPolynomial_irreducible_of_field_map φ F habs
    refine ⟨F, B, hB, hhom, hdeg, habs, Ideal.isPrime_span_singleton_of_prime hir.prime,
      principal_plane_hasProjectiveCurveDegree F hhom hir.ne_zero, ?_⟩
    rwa [projectiveIdealZeroLocus_span_singleton F hhom]
  by_cases hlarge : 4 ≤ d
  · let q := (d - 1) / 2
    let r := (d - 1) / 4
    let B := q - r
    have hB1 : 1 ≤ B := by dsimp [B, q, r]; omega
    let s : Finset ℤ := Finset.Icc (-(B : ℤ)) (r : ℤ)
    have hscard : s.card = q + 1 := by rw [Int.card_Icc]; dsimp [B, q, r]; omega
    let a : ℚ := (r : ℚ) + 1
    let t : Finset ℚ := s.image (fun x : ℤ => (x : ℚ) - a)
    have htcard : t.card = q + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Int.cast_injective (sub_left_inj.mp h)), hscard]
    have htneg : ∀ y ∈ t, y < 0 := by
      rintro _ hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have : (x : ℚ) ≤ (r : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hx).2
      dsimp [a]; linarith
    let V : Polynomial ℚ := ∏ x ∈ t, (Polynomial.X - Polynomial.C x)
    have hVm : V.Monic := Polynomial.monic_prod_X_sub_C id t
    have hVdeg : V.natDegree = q + 1 := (Polynomial.natDegree_finsetProd_X_sub_C_eq_card t id).trans htcard
    have hVpos : ∀ u : Finset ℚ, (∀ y ∈ u, y < 0) →
        0 < (∏ y ∈ u, (Polynomial.X - Polynomial.C y)).coeff 0 ∧
        (u.Nonempty → 0 < (∏ y ∈ u, (Polynomial.X - Polynomial.C y)).coeff 1) := by
      intro u hu
      induction u using Finset.induction_on with
      | empty => simp
      | @insert y u hy ih =>
        obtain ⟨h0, h1⟩ := ih fun z hz => hu z (Finset.mem_insert_of_mem hz)
        have hy0 := hu y (Finset.mem_insert_self y u)
        rw [Finset.prod_insert hy, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_C_mul, zero_sub]
        refine ⟨by nlinarith, fun _ => ?_⟩
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        have hq1 : 0 ≤ (∏ z ∈ u, (Polynomial.X - Polynomial.C z)).coeff 1 :=
          u.eq_empty_or_nonempty.elim (fun h => by simp [h, Polynomial.coeff_one]) (fun h => (h1 h).le)
        nlinarith
    obtain ⟨hV0pos, hV1pos⟩ := hVpos t htneg
    have hV0 : V.coeff 0 ≠ 0 := hV0pos.ne'
    have hV1 : V.coeff 1 ≠ 0 := (hV1pos (Finset.card_pos.mp (by omega))).ne'
    let k := d - (q + 1)
    have hk : 2 ≤ k := by dsimp [k, q]; omega
    let g0 := gridPoly V k
    have hg0_deg : bivariateTotalDegree g0 = d := by
      refine le_antisymm ((bivariateTotalDegree_le_iff _ _).mpr fun i j hij => ?_) ?_
      · by_cases hi : i = 0
        · subst hi
          have h0 : (g0.coeff 0).natDegree ≤ d := by
            rw [show g0 = gridPoly V k from rfl, gridPoly_coeff]
            simp only [Polynomial.coeff_X_pow, show (0 : ℕ) ≠ V.natDegree by omega, ↓reduceIte,
              zero_sub, mul_neg, mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hV0, Polynomial.C_1, mul_one]
            exact (Polynomial.natDegree_add_le _ _).trans (max_le
              ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by rw [Polynomial.natDegree_neg, hVdeg]; omega)))
              ((Polynomial.natDegree_mul_le).trans (by simp [hVdeg]; omega)))
          have := Polynomial.le_natDegree_of_ne_zero hij; omega
        · rw [show g0 = gridPoly V k from rfl, gridPoly_coeff, ite_eq_right hi, add_zero] at hij
          by_cases his : i < V.natDegree
          · rw [Polynomial.coeff_X_pow, ite_eq_right (ne_of_lt his), zero_sub] at hij
            have hnat : (Polynomial.C (V.coeff i) +
                V * Polynomial.C (V.coeff 0)⁻¹ * -Polynomial.C (V.coeff i)).natDegree ≤ q + 1 :=
              (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
                ((Polynomial.natDegree_mul_le).trans <| by
                  have := Polynomial.natDegree_mul_le (p := V) (q := Polynomial.C (V.coeff 0)⁻¹)
                  simp [hVdeg] at this ⊢; omega))
            have := Polynomial.le_natDegree_of_ne_zero hij; dsimp [q] at *; omega
          · by_cases hieq : i = V.natDegree
            · subst hieq; simp [hVm.coeff_natDegree] at hij
              have : j = 0 := by_contra fun hj => by simp [Polynomial.coeff_one, hj] at hij
              omega
            · have hgt : V.natDegree < i := by omega
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X_pow, ne_of_gt hgt] at hij
      · have hc : (g0.coeff 0).coeff d ≠ 0 := by
          rw [show g0 = gridPoly V k from rfl, gridPoly_coeff]
          simp only [Polynomial.coeff_X_pow, show (0 : ℕ) ≠ V.natDegree by omega, ↓reduceIte,
            zero_sub, mul_neg, mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hV0, Polynomial.C_1,
            mul_one, Polynomial.coeff_add, Polynomial.coeff_C, show d ≠ 0 by omega,
            Polynomial.coeff_neg, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < d),
            neg_zero, add_zero, zero_add, Polynomial.coeff_mul_X_pow', show k ≤ d by omega]
          rw [show d - k = V.natDegree by omega, hVm.coeff_natDegree]; exact one_ne_zero
        simpa using bivariateTotalDegree_coeff_le g0 0 d hc
    let W := V.map φ
    have hWm : W.Monic := hVm.map φ
    have hWdeg : W.natDegree = q + 1 := by rw [hVm.natDegree_map φ, hVdeg]
    have hW0 : W.coeff 0 ≠ 0 := by rw [Polynomial.coeff_map]; exact (map_ne_zero φ).mpr hV0
    have hW1 : W.coeff 1 ≠ 0 := by rw [Polynomial.coeff_map]; exact (map_ne_zero φ).mpr hV1
    have hmap : bivariateMap φ g0 = gridPoly W k := by
      have hVC : (V.map Polynomial.C).map (Polynomial.mapRingHom φ) = W.map Polynomial.C := by
        rw [Polynomial.map_map, show (Polynomial.mapRingHom φ).comp Polynomial.C = Polynomial.C.comp φ by
          ext; simp, ← Polynomial.map_map]
      simp only [bivariateMap, g0, gridPoly, W, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        Polynomial.coe_mapRingHom, hVC, hVm.natDegree_map φ, Polynomial.coeff_map, map_inv₀]
    have hir_g0 : Irreducible (map φ ((bivariatePolynomialEquiv ℚ).symm g0)) := by
      apply (MulEquiv.irreducible_iff (f := bivariatePolynomialEquiv (AlgebraicClosure ℚ))).mp
      rw [← bivariatePolynomialEquiv_map, AlgEquiv.apply_symm_apply, hmap]
      set gL := gridPoly W k
      have hdegL : gL.natDegree = W.natDegree := le_antisymm
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
          rw [gridPoly_coeff, ite_eq_right (by omega)]
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hi, Polynomial.coeff_X_pow, ne_of_gt hi])
        (Polynomial.le_natDegree_of_ne_zero <| by
          rw [gridPoly_coeff, ite_eq_right (by omega), hWm.coeff_natDegree]; simp)
      have hmonL : gL.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdegL, gridPoly_coeff, ite_eq_right (by omega),
          hWm.coeff_natDegree]; simp
      let P : Ideal (Polynomial (AlgebraicClosure ℚ)) := Ideal.span {Polynomial.X}
      have hP : P.IsPrime := Ideal.isPrime_span_singleton_of_prime Polynomial.prime_X
      refine Polynomial.IsEisensteinAt.irreducible (𝓟 := P)
        ⟨hmonL.leadingCoeff_notMem hP.ne_top, fun {i} hi => ?_, fun h => ?_⟩ hP hmonL.isPrimitive (by omega)
      · rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, gridPoly_coeff]
        by_cases hi0 : i = 0
        · subst hi0; simp [Polynomial.coeff_X_pow, show (0 : ℕ) ≠ W.natDegree by omega, hW0, show (0 : ℕ) ≠ k by omega]
        · rw [ite_eq_right hi0, Polynomial.coeff_X_pow, ite_eq_right (by omega), zero_sub, mul_neg]
          simp; field_simp; ring
      · rw [show P ^ 2 = Ideal.span {Polynomial.X ^ 2} by rw [Ideal.span_singleton_pow],
          Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h
        have h1 := h 1 (by decide)
        rw [gridPoly_coeff, ite_eq_left rfl, Polynomial.coeff_X_pow, ite_eq_right (by omega),
          zero_sub, mul_neg, mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hW0, Polynomial.C_1,
          mul_one, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
          ite_eq_right one_ne_zero, zero_add, Polynomial.coeff_neg,
          Polynomial.coeff_mul_X_pow', ite_eq_right (by omega), add_zero] at h1
        exact hW1 (neg_eq_zero.mp h1)
    let f := affineTranslation ℚ (fun _ => -a) ((bivariatePolynomialEquiv ℚ).symm g0)
    obtain ⟨hhom, hFdeg, hFir⟩ := projective_closure_irred (d := d) f
      (by rw [affineTranslation_totalDegree]; exact hg0_deg)
      (by dsimp [AbsolutelyIrreducibleRat]; rw [affineTranslation_map, affineTranslation_irreducible_iff]; exact hir_g0)
    refine ⟨scaledHomogenize d 1 f, B, hB1, hhom, hFdeg, hFir, ?_⟩
    have hcount : (q + 1) ^ 2 ≤ projectiveCount (projectiveZeroLocus (scaledHomogenize d 1 f)) B := by
      let S : Finset (IntPoint 2) := Fintype.piFinset fun _ => s
      rw [show (q + 1) ^ 2 = S.card by simp [S, Fintype.card_piFinset, hscard]]
      refine Finset.card_le_card_of_injOn (fun z => affineProjectivePoint (rationalPoint z))
        (fun z hz => ?_) (fun _ _ _ _ he => funext fun j =>
          Int.cast_injective (congrFun (affineProjectivePoint_injective 2 he) j))
      have hz' : ∀ j, z j ∈ s := Fintype.mem_piFinset.mp hz
      refine mem_projectivePoints.mpr ⟨affineProj_height_le z (by exact_mod_cast hB1) fun j => ?_, ?_⟩
      · have hab := Finset.mem_Icc.mp (hz' j)
        exact_mod_cast abs_le.mpr ⟨hab.1, hab.2.trans (by exact_mod_cast (show r ≤ B by dsimp [B, q, r]; omega))⟩
      · unfold affineProjectivePoint
        rw [mem_projectiveZeroLocus_mk hhom, ← affineChart_eval, affineChart_scaledHomogenize_one,
          affineTranslation_eval]
        have hVzero (j : Fin 2) : V.eval ((z j : ℚ) - a) = 0 := by
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_image.mpr ⟨z j, hz' j, rfl⟩) (by simp)
        have he := bivariatePolynomialEquiv_eval ((bivariatePolynomialEquiv ℚ).symm g0)
          ((z 0 : ℚ) - a) ((z 1 : ℚ) - a)
        change ((bivariatePolynomialEquiv ℚ ((bivariatePolynomialEquiv ℚ).symm g0)).map
          (Polynomial.evalRingHom ((z 1 : ℚ) - a))).eval ((z 0 : ℚ) - a) = _ at he
        rw [AlgEquiv.apply_symm_apply] at he
        rw [show rationalPoint z + (fun _ => -a) = ![(z 0 : ℚ) - a, (z 1 : ℚ) - a] from
          funext fun j => by fin_cases j <;> simp [rationalPoint, sub_eq_add_neg], ← he]
        simp only [g0, gridPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
          Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_map,
          show (Polynomial.evalRingHom ((z 1 : ℚ) - a)).comp Polynomial.C = RingHom.id ℚ by ext; simp,
          Polynomial.map_id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.coe_evalRingHom, hVzero 0, hVzero 1, zero_mul, add_zero]
    have hpow : ((d : ℝ) + 1) ^ 2 ≤ 16 * (5 / 4 : ℝ) ^ d := by
      clear * -
      induction d with
      | zero => norm_num
      | succ n ih =>
        by_cases hn : n < 8
        · interval_cases n <;> norm_num
        · have : (8 : ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
          rw [pow_succ (5 / 4 : ℝ)]; push_cast; nlinarith [sq_nonneg ((n : ℝ) - 8)]
    have hBsq : (B : ℝ) ^ 2 ≤ (5 / 4 : ℝ) ^ d := by
      have : (4 * (B : ℝ)) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 4 * B ≤ d + 1 by dsimp [B, q, r]; omega)) 2
      nlinarith
    have hBrpow : (B : ℝ) ^ (2 / (d : ℝ)) ≤ 5 / 4 := by
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      refine (Real.rpow_le_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg B) _) (by norm_num) hdR).mp ?_
      rw [← Real.rpow_mul (Nat.cast_nonneg B), div_mul_cancel₀ _ hdR.ne']
      simpa only [Real.rpow_two, Real.rpow_natCast] using hBsq
    have hds : (d : ℝ) ≤ 2 * ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (show d ≤ 2 * (q + 1) by dsimp [q]; omega)
    exact (show ((d : ℝ) ^ 2 / 5) * (B : ℝ) ^ (2 / (d : ℝ)) ≤ (((q + 1 : ℕ) : ℝ)) ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left hBrpow (show 0 ≤ (d : ℝ) ^ 2 / 5 by positivity),
        sq_nonneg (((q + 1 : ℕ) : ℝ) - (d : ℝ) / 2)]).trans (by exact_mod_cast hcount)
  · let f : MvPolynomial (Fin 2) ℚ := X 0 - X 1 ^ d
    have hfdeg : f.totalDegree = d := le_antisymm
      ((totalDegree_sub _ _).trans (by simp [max_eq_right (show 1 ≤ d by omega)]))
      (by simpa [bivariateTotalDegree] using bivariateTotalDegree_coeff_le (bivariatePolynomialEquiv ℚ f) 0 d (by
        simp only [f, map_sub, map_pow, bivariatePolynomialEquiv_X_zero, bivariatePolynomialEquiv_X_one]
        rw [← Polynomial.C_pow, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]; simp))
    have hfir : AbsolutelyIrreducibleRat f :=
      (MulEquiv.irreducible_iff (f := bivariatePolynomialEquiv (AlgebraicClosure ℚ))).mp <| by
        simp only [f, map_sub, map_pow, map_X, bivariatePolynomialEquiv_X_zero,
          bivariatePolynomialEquiv_X_one]
        rw [← Polynomial.C_pow]
        exact Polynomial.irreducible_X_sub_C _
    obtain ⟨hhom, hFdeg, hFir⟩ := projective_closure_irred f hfdeg hfir
    refine ⟨scaledHomogenize d 1 f, 1, le_rfl, hhom, hFdeg, hFir, ?_⟩
    have hcount : (2 : ℝ) ≤ projectiveCount (projectiveZeroLocus (scaledHomogenize d 1 f)) 1 := by
      exact_mod_cast (show ({(0 : ℤ), 1} : Finset ℤ).card ≤ _ from
        Finset.card_le_card_of_injOn (fun a : ℤ => affineProjectivePoint (rationalPoint fun _ => a))
          (fun a ha => by
            have ha' : a = 0 ∨ a = 1 := by simpa using ha
            refine mem_projectivePoints.mpr ⟨affineProj_height_le _ le_rfl (fun _ => by
              rcases ha' with rfl | rfl <;> norm_num), ?_⟩
            unfold affineProjectivePoint
            rw [mem_projectiveZeroLocus_mk hhom, ← affineChart_eval, affineChart_scaledHomogenize_one]
            rcases ha' with rfl | rfl <;> simp [f, rationalPoint, ne_of_gt hd])
          (fun _ _ _ _ he => Int.cast_injective (congrFun (affineProjectivePoint_injective 2 he) 0)))
    have hdR : (d : ℝ) ≤ 3 := by exact_mod_cast (show d ≤ 3 by omega)
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (show 0 ≤ 3 - (d : ℝ) by linarith)]

end
end CCDN
