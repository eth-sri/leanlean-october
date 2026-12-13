module

public import Glennie.UnitShifts
public import Glennie.Compact.InnerDerivation
public import Glennie.Compact.LocalReconstruction
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace Glennie.NativeGenerationEndpointR01
noncomputable section
open Glennie.Compact.Affine20 Glennie.Compact.Sections Glennie.Compact.LocalContrast

private def E01 : Octonion →ₗ[ℝ] Albert where
  toFun q := ⟨0, 0, 0, q, 0, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private def E02 : Octonion →ₗ[ℝ] Albert where
  toFun q := ⟨0, 0, 0, 0, q, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private def E12 : Octonion →ₗ[ℝ] Albert where
  toFun q := ⟨0, 0, 0, 0, 0, q⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private lemma octMul_complexOct (u v : ℂ) :
    octMul (complexOct u) (complexOct v) = complexOct (u * v) := by
  apply Prod.ext <;> apply Quaternion.ext <;>
    simp [complexOct, octMul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Complex.mul_re, Complex.mul_im] <;> ring

private lemma octConj_complexOct (u : ℂ) :
    octConj (complexOct u) = complexOct (star u) := by
  apply Prod.ext <;> apply Quaternion.ext <;> simp [complexOct, octConj]

private lemma cross01_12 (q r : Octonion) :
    (2 : ℝ) • jordan (E01 q) (E12 r) = E02 (octMul q r) := by
  ext <;> simp [E01, E02, E12, jordan_d0, jordan_d1, jordan_d2, jordan_o01, jordan_o02, jordan_o12,
    octDot_coordinates, octMul, octConj, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, smul_eq_mul] <;> first | (ring; done) | norm_num [octNormSq, Quaternion.normSq_def']

private lemma cross01_02 (q r : Octonion) :
    (2 : ℝ) • jordan (E01 q) (E02 r) = E12 (octMul (octConj q) r) := by
  ext <;> simp [E01, E02, E12, jordan_d0, jordan_d1, jordan_d2, jordan_o01, jordan_o02, jordan_o12,
    octDot_coordinates, octMul, octConj, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, smul_eq_mul] <;> first | (ring; done) | norm_num [octNormSq, Quaternion.normSq_def']

private lemma cross02_12 (q r : Octonion) :
    (2 : ℝ) • jordan (E02 q) (E12 r) = E01 (octMul q (octConj r)) := by
  ext <;> simp [E01, E02, E12, jordan_d0, jordan_d1, jordan_d2, jordan_o01, jordan_o02, jordan_o12,
    octDot_coordinates, octMul, octConj, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, smul_eq_mul] <;> first | (ring; done) | norm_num [octNormSq, Quaternion.normSq_def']

private lemma diag_poly (a b c p q : ℝ) :
    jordan (diagonalAlbert a b c) (diagonalAlbert a b c) -
      (p + q) • diagonalAlbert a b c + (p * q) • (1 : Albert) =
      diagonalAlbert ((a - p) * (a - q)) ((b - p) * (b - q)) ((c - p) * (c - q)) := by
  apply Albert.ext <;> simp [diagonalAlbert, unit, jordan_d0, jordan_d1, jordan_d2,
    jordan_o01, jordan_o02, jordan_o12, octDot, octRe, octMul, octConj] <;> ring

private lemma complex_line_mem (K : Submodule ℝ Albert) (T : Octonion →ₗ[ℝ] Albert)
    (u v : ℂ) (hu : T (complexOct u) ∈ K) (hv : T (complexOct v) ∈ K)
    (hd : u.re * v.im - u.im * v.re ≠ 0) (z : ℂ) : T (complexOct z) ∈ K := by
  have he : (u.re * v.im - u.im * v.re) • complexOct z =
      (z.re * v.im - z.im * v.re) • complexOct u + (u.re * z.im - u.im * z.re) • complexOct v := by
    apply Prod.ext <;> apply Quaternion.ext <;> simp [complexOct, smul_eq_mul] <;> ring
  have hm : (u.re * v.im - u.im * v.re) • T (complexOct z) ∈ K := by
    rw [← map_smul, he, map_add, map_smul, map_smul]
    exact K.add_mem (K.smul_mem _ hu) (K.smul_mem _ hv)
  simpa only [smul_smul, inv_mul_cancel₀ hd, one_smul] using K.smul_mem ((u.re * v.im - u.im * v.re)⁻¹) hm

private lemma hiddenOct_mulVec_real (M : Matrix (Fin 3) (Fin 3) ℂ) (c : Fin 3 → ℂ) :
    hiddenOct (M.mulVec c) =
      ∑ j : Fin 3, ((c j).re • hiddenOct (fun i => M i j) +
        (c j).im • octMul (complexOct Complex.I) (hiddenOct (fun i => M i j))) := by
  apply Prod.ext <;> apply Quaternion.ext <;>
    simp [hiddenOct, Matrix.mulVec, dotProduct, Fin.sum_univ_three, complexOct, octMul,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring

private lemma eq_top_of_phi_ne_zero_diagonal_complex
    (K : Submodule ℝ Albert) (h1 : (1 : Albert) ∈ K)
    (hJ : ∀ p ∈ K, ∀ q ∈ K, jordan p q ∈ K)
    (x y z : Albert) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (hxd : IsDiagonal x) (hyc : InComplexSector y) (hphi : phi x y z ≠ 0) : K = ⊤ := by
  have hF := phi_of_diagonal_complex x y z hxd hyc
  have hab : x.d0 - x.d1 ≠ 0 := fun h => hphi (by rw [hF, h]; ring)
  have hbc : x.d1 - x.d2 ≠ 0 := fun h => hphi (by rw [hF, h]; ring)
  have hca : x.d2 - x.d0 ≠ 0 := fun h => hphi (by rw [hF, h]; ring)
  have ht : (complexPart y.o01 * complexPart y.o12 * star (complexPart y.o02)).im ≠ 0 :=
    fun h => hphi (by rw [hF, h]; ring)
  have hd : (hiddenMatrix z).det ≠ 0 := fun h => hphi (by rw [hF, h]; simp)
  have hx' : diagonalAlbert x.d0 x.d1 x.d2 ∈ K := diagonalAlbert_eq x hxd ▸ hx
  have hpoly (p q : ℝ) : diagonalAlbert ((x.d0 - p) * (x.d0 - q))
      ((x.d1 - p) * (x.d1 - q)) ((x.d2 - p) * (x.d2 - q)) ∈ K := by
    rw [← diag_poly]; exact K.add_mem (K.sub_mem (hJ _ hx' _ hx') (K.smul_mem _ hx')) (K.smul_mem _ h1)
  have hscale (r : ℝ) (hr : r ≠ 0) (a b c : ℝ) (hm : diagonalAlbert (r * a) (r * b) (r * c) ∈ K) :
      diagonalAlbert a b c ∈ K := by
    have := K.smul_mem r⁻¹ hm
    rwa [show r⁻¹ • diagonalAlbert (r * a) (r * b) (r * c) = diagonalAlbert a b c by
      ext <;> simp [diagonalAlbert, inv_mul_cancel_left₀ hr]] at this
  have he0 : diagonalAlbert 1 0 0 ∈ K := hscale _ (mul_ne_zero hab (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hca)))) 1 0 0
    (by simpa [sub_self] using hpoly x.d1 x.d2)
  have he1 : diagonalAlbert 0 1 0 ∈ K := hscale _ (mul_ne_zero (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hab))) hbc) 0 1 0
    (by simpa [sub_self] using hpoly x.d0 x.d2)
  have he2 : diagonalAlbert 0 0 1 ∈ K := hscale _ (mul_ne_zero hca (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hbc)))) 0 0 1
    (by simpa [sub_self] using hpoly x.d0 x.d1)
  have hp01 (w : Albert) (hw : w ∈ K) : E01 w.o01 ∈ K := by
    have : (4 : ℝ) • jordan (diagonalAlbert 1 0 0) (jordan (diagonalAlbert 0 1 0) w) = E01 w.o01 := by
      apply Albert.ext <;> norm_num [E01, diagonalAlbert, jordan_d0, jordan_d1, jordan_d2,
        jordan_o01, jordan_o02, jordan_o12, octDot, octRe, octMul, octConj, smul_smul] <;>
        apply Prod.ext <;> apply Quaternion.ext <;> norm_num
    rw [← this]; exact K.smul_mem 4 (hJ _ he0 _ (hJ _ he1 _ hw))
  have hp02 (w : Albert) (hw : w ∈ K) : E02 w.o02 ∈ K := by
    have : (4 : ℝ) • jordan (diagonalAlbert 1 0 0) (jordan (diagonalAlbert 0 0 1) w) = E02 w.o02 := by
      apply Albert.ext <;> norm_num [E02, diagonalAlbert, jordan_d0, jordan_d1, jordan_d2,
        jordan_o01, jordan_o02, jordan_o12, octDot, octRe, octMul, octConj, smul_smul] <;>
        apply Prod.ext <;> apply Quaternion.ext <;> norm_num
    rw [← this]; exact K.smul_mem 4 (hJ _ he0 _ (hJ _ he2 _ hw))
  have hp12 (w : Albert) (hw : w ∈ K) : E12 w.o12 ∈ K := by
    have : (4 : ℝ) • jordan (diagonalAlbert 0 1 0) (jordan (diagonalAlbert 0 0 1) w) = E12 w.o12 := by
      apply Albert.ext <;> norm_num [E12, diagonalAlbert, jordan_d0, jordan_d1, jordan_d2,
        jordan_o01, jordan_o02, jordan_o12, octDot, octRe, octMul, octConj, smul_smul] <;>
        apply Prod.ext <;> apply Quaternion.ext <;> norm_num
    rw [← this]; exact K.smul_mem 4 (hJ _ he1 _ (hJ _ he2 _ hw))
  set u := complexPart y.o01; set v := complexPart y.o02; set w := complexPart y.o12
  have hu : E01 (complexOct u) ∈ K := by rw [← complexAlbert_eq y hyc] at hy; simpa [complexAlbert] using hp01 _ hy
  have hv : E02 (complexOct v) ∈ K := by rw [← complexAlbert_eq y hyc] at hy; simpa [complexAlbert] using hp02 _ hy
  have hw : E12 (complexOct w) ∈ K := by rw [← complexAlbert_eq y hyc] at hy; simpa [complexAlbert] using hp12 _ hy
  have huv : E12 (complexOct (star u * v)) ∈ K := by
    rw [← octMul_complexOct, ← octConj_complexOct, ← cross01_02]; exact K.smul_mem 2 (hJ _ hu _ hv)
  have huw : E02 (complexOct (u * w)) ∈ K := by
    rw [← octMul_complexOct, ← cross01_12]; exact K.smul_mem 2 (hJ _ hu _ hw)
  have hvw : E01 (complexOct (v * star w)) ∈ K := by
    rw [← octMul_complexOct, ← octConj_complexOct, ← cross02_12]; exact K.smul_mem 2 (hJ _ hv _ hw)
  have hc01 : ∀ c : ℂ, E01 (complexOct c) ∈ K := complex_line_mem K E01 u (v * star w) hu hvw
    (by rw [show u.re * (v * star w).im - u.im * (v * star w).re = -(u * w * star v).im by
          simp [Complex.mul_re, Complex.mul_im]; ring]; exact neg_ne_zero.mpr ht)
  have hc02 : ∀ c : ℂ, E02 (complexOct c) ∈ K := complex_line_mem K E02 v (u * w) hv huw
    (by rw [show v.re * (u * w).im - v.im * (u * w).re = (u * w * star v).im by
          simp [Complex.mul_re, Complex.mul_im]; ring]; exact ht)
  have hc12 : ∀ c : ℂ, E12 (complexOct c) ∈ K := complex_line_mem K E12 w (star u * v) hw huv
    (by rw [show w.re * (star u * v).im - w.im * (star u * v).re = -(u * w * star v).im by
          simp [Complex.mul_re, Complex.mul_im]; ring]; exact neg_ne_zero.mpr ht)
  have h1oct : complexOct 1 = octScalar 1 := by
    apply Prod.ext <;> apply Quaternion.ext <;> simp [complexOct, octScalar]
  have h01_1 : E01 (octScalar 1) ∈ K := h1oct ▸ hc01 1
  have h12_1 : E12 (octScalar 1) ∈ K := h1oct ▸ hc12 1
  have htr01 (q : Octonion) (hq : E01 q ∈ K) : E02 q ∈ K := by
    have := cross01_12 q (octScalar 1); simp only [octMul_scalar_right, one_smul] at this
    rw [← this]; exact K.smul_mem 2 (hJ _ hq _ h12_1)
  have htr12 (q : Octonion) (hq : E12 q ∈ K) : E02 q ∈ K := by
    have := cross01_12 (octScalar 1) q; simp only [octMul_scalar_left, one_smul] at this
    rw [← this]; exact K.smul_mem 2 (hJ _ h01_1 _ hq)
  have hcols : ∀ j : Fin 3, E02 (hiddenOct (fun i => hiddenMatrix z i j)) ∈ K := by
    intro j; fin_cases j
    · change E02 (hiddenOct (fun i => hiddenMatrix z i 0)) ∈ K
      rw [show hiddenOct (fun i => hiddenMatrix z i 0) = -(z.o12 - complexOct (complexPart z.o12)) by
        apply Prod.ext <;> apply Quaternion.ext <;> simp [hiddenOct, hiddenMatrix, hiddenColumn, complexOct, complexPart], map_neg]
      exact K.neg_mem (htr12 _ (by rw [map_sub]; exact K.sub_mem (hp12 z hz) (hc12 _)))
    · change E02 (hiddenOct (fun i => hiddenMatrix z i 1)) ∈ K
      rw [show hiddenOct (fun i => hiddenMatrix z i 1) = z.o02 - complexOct (complexPart z.o02) by
        apply Prod.ext <;> apply Quaternion.ext <;> simp [hiddenOct, hiddenMatrix, hiddenColumn, complexOct, complexPart], map_sub]
      exact K.sub_mem (hp02 z hz) (hc02 _)
    · change E02 (hiddenOct (fun i => hiddenMatrix z i 2)) ∈ K
      rw [show hiddenOct (fun i => hiddenMatrix z i 2) = -(z.o01 - complexOct (complexPart z.o01)) by
        apply Prod.ext <;> apply Quaternion.ext <;> simp [hiddenOct, hiddenMatrix, hiddenColumn, complexOct, complexPart], map_neg]
      exact K.neg_mem (htr01 _ (by rw [map_sub]; exact K.sub_mem (hp01 z hz) (hc01 _)))
  have hI (q : Octonion) (hq : E02 q ∈ K) : E02 (octMul (complexOct Complex.I) q) ∈ K := by
    have hq12 : E12 q ∈ K := by
      have := cross01_02 (octScalar 1) q; simp only [octConj_scalar, octMul_scalar_left, one_smul] at this
      rw [← this]; exact K.smul_mem 2 (hJ _ h01_1 _ hq)
    rw [← cross01_12]; exact K.smul_mem 2 (hJ _ (hc01 Complex.I) _ hq12)
  have hall02 (q : Octonion) : E02 q ∈ K := by
    rw [← oct_complex_hidden_decomposition q, map_add]
    refine K.add_mem (hc02 _) ?_
    have hc : (hiddenMatrix z).mulVec ((hiddenMatrix z)⁻¹.mulVec (hiddenColumn q)) = hiddenColumn q := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
    rw [← hc, hiddenOct_mulVec_real, map_sum]
    exact K.sum_mem fun j _ => by
      rw [map_add, map_smul, map_smul]; exact K.add_mem (K.smul_mem _ (hcols j)) (K.smul_mem _ (hI _ (hcols j)))
  have hall01 (q : Octonion) : E01 q ∈ K := by
    have := cross02_12 q (octScalar 1); simp only [octConj_scalar, octMul_scalar_right, one_smul] at this
    rw [← this]; exact K.smul_mem 2 (hJ _ (hall02 q) _ h12_1)
  have hall12 (q : Octonion) : E12 q ∈ K := by
    have := cross01_02 (octScalar 1) q; simp only [octConj_scalar, octMul_scalar_left, one_smul] at this
    rw [← this]; exact K.smul_mem 2 (hJ _ h01_1 _ (hall02 q))
  refine top_unique fun t _ => ?_
  rw [show t = t.d0 • diagonalAlbert 1 0 0 + t.d1 • diagonalAlbert 0 1 0 + t.d2 • diagonalAlbert 0 0 1 +
      E01 t.o01 + E02 t.o02 + E12 t.o12 by ext <;> simp [diagonalAlbert, E01, E02, E12]]
  exact K.add_mem (K.add_mem (K.add_mem (K.add_mem (K.add_mem
    (K.smul_mem _ he0) (K.smul_mem _ he1)) (K.smul_mem _ he2)) (hall01 _)) (hall02 _)) (hall12 _)

theorem eq_top_of_phi_ne_zero
    (K : Submodule ℝ Albert) (h1 : (1 : Albert) ∈ K)
    (hJ : ∀ p ∈ K, ∀ q ∈ K, jordan p q ∈ K)
    (x y z : Albert) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (hphi : phi x y z ≠ 0) : K = ⊤ := by
  obtain ⟨g, hxd, hyc⟩ := universal_pair_reduction x y
  have hL : K.map g.equiv.toLinearMap = ⊤ := eq_top_of_phi_ne_zero_diagonal_complex
    (K.map g.equiv.toLinearMap) ⟨1, h1, g.map_unit⟩
    (by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact ⟨jordan p q, hJ p hp q hq, g.map_jordan p q⟩)
    (g.equiv x) (g.equiv y) (g.equiv z) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ hxd hyc
    (by rw [g.phi_map]; exact hphi)
  refine top_unique fun t _ => ?_
  obtain ⟨s, hs, he⟩ : g.equiv t ∈ K.map g.equiv.toLinearMap := by rw [hL]; trivial
  exact g.equiv.injective he ▸ hs

theorem automorphism_eq_refl_of_phi_ne_zero
    (g : CompactAutomorphism) (x y z : Albert) (hphi : phi x y z ≠ 0)
    (hx : g.equiv x = x) (hy : g.equiv y = y) (hz : g.equiv z = z) :
    g = CompactAutomorphism.refl := by
  have hK : LinearMap.eqLocus g.equiv.toLinearMap LinearMap.id = ⊤ := eq_top_of_phi_ne_zero
    (LinearMap.eqLocus g.equiv.toLinearMap LinearMap.id) g.map_unit
    (fun p hp q hq => by
      change g.equiv p = p at hp; change g.equiv q = q at hq
      change g.equiv (jordan p q) = jordan p q; rw [g.map_jordan, hp, hq])
    x y z hx hy hz hphi
  have hfix : ∀ t : Albert, g.equiv t = t := fun t => by
    have : t ∈ LinearMap.eqLocus g.equiv.toLinearMap LinearMap.id := by rw [hK]; trivial
    exact this
  cases g; congr 1; exact LinearEquiv.ext hfix

theorem derivation_eq_zero_of_phi_ne_zero
    (D : Albert →ₗ[ℝ] Albert) (hD : Glennie.Compact.IsJordanDerivation D)
    (x y z : Albert) (hphi : phi x y z ≠ 0)
    (hx : D x = 0) (hy : D y = 0) (hz : D z = 0) : D = 0 := by
  have hK : LinearMap.ker D = ⊤ := eq_top_of_phi_ne_zero (LinearMap.ker D) hD.map_one
    (fun p hp q hq => by
      change D p = 0 at hp; change D q = 0 at hq
      change D (jordan p q) = 0; rw [hD p q, hp, hq]; simp)
    x y z hx hy hz hphi
  apply LinearMap.ext; intro t
  have : t ∈ LinearMap.ker D := by rw [hK]; trivial
  exact this

theorem ordered_frame_atoms_generate_of_score
    (T : Triple) (hT : ∀ a, Frame (T a)) (hs : score T ≠ 0)
    (K : Submodule ℝ Albert) (hJ : ∀ p ∈ K, ∀ q ∈ K, jordan p q ∈ K)
    (hAtoms : ∀ a i, T a i ∈ K) : K = ⊤ :=
  eq_top_of_phi_ne_zero K
    ((hT 0).sum_unit ▸ K.add_mem (K.add_mem (hAtoms 0 0) (hAtoms 0 1)) (hAtoms 0 2)) hJ
    (encoder (T 0)) (encoder (T 1)) (encoder (T 2))
    (K.sub_mem (hAtoms 0 2) (hAtoms 0 0)) (K.sub_mem (hAtoms 1 2) (hAtoms 1 0))
    (K.sub_mem (hAtoms 2 2) (hAtoms 2 0))
    fun hz => hs (by rw [score_eq_two_phi, phiOf, hz, mul_zero])

end
end Glennie.NativeGenerationEndpointR01
