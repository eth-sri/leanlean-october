module

public import Glennie.Compact.FrameTopology
public import Glennie.Compact.Sections.Reversal
public import Glennie.Native.OrderedPositivePair
public import Glennie.Native.SectorLeftAction
public import Glennie.Theorems.ComplexSectorSpan
public import Glennie.Theorems.OctonionAutomorphisms
public import Glennie.UnitShifts

@[expose] public section
namespace Glennie.Compact.PairNormNearby

open Glennie Glennie.Compact.FlatBase Glennie.Compact.Affine20
open Glennie.Compact.FrameTopology Glennie.Compact.Sections
open Glennie.NativeOrderedPositivePair

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

private lemma nondegenerate_core {a b D0 D1 D2 e0 e1 e2 v R Sg : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD0 : |D0| < 1 / 25) (hD1 : |D1| < 1 / 25) (hD2 : |D2| < 1 / 25)
    (he0 : |e0 - 2 / 3| < 1 / 25) (he1 : |e1 - 2 / 3| < 1 / 25) (he2 : |e2 - 2 / 3| < 1 / 25)
    (hv0 : 0 ≤ v) (E0 : e0 = D0 ^ 2 + a ^ 2 + v) (E1 : e1 = D1 ^ 2 + a ^ 2 + b ^ 2)
    (E2 : e2 = D2 ^ 2 + v + b ^ 2)
    (C : 0 = D0 * D1 * D2 - D0 * b ^ 2 - D1 * v - D2 * a ^ 2 + 2 * (a * b * R))
    (hsplit : v = R ^ 2 + Sg ^ 2) : 1 / 2 < a ∧ 1 / 2 < b ∧ Sg ≠ 0 := by
  have q0 : D0 ^ 2 < (1 / 25 : ℝ) ^ 2 := sq_lt_sq' (abs_lt.mp hD0).1 (abs_lt.mp hD0).2
  have q1 : D1 ^ 2 < (1 / 25 : ℝ) ^ 2 := sq_lt_sq' (abs_lt.mp hD1).1 (abs_lt.mp hD1).2
  have q2 : D2 ^ 2 < (1 / 25 : ℝ) ^ 2 := sq_lt_sq' (abs_lt.mp hD2).1 (abs_lt.mp hD2).2
  have ⟨m0, n0⟩ := abs_lt.mp he0; have ⟨m1, n1⟩ := abs_lt.mp he1; have ⟨m2, n2⟩ := abs_lt.mp he2
  have p0 := sq_nonneg D0; have p1 := sq_nonneg D1; have p2 := sq_nonneg D2
  have hasq : (1 : ℝ) / 4 < a ^ 2 := by linarith
  have hasq' : a ^ 2 < (1 : ℝ) / 2 := by linarith
  have hbsq : (1 : ℝ) / 4 < b ^ 2 := by linarith
  have hbsq' : b ^ 2 < (1 : ℝ) / 2 := by linarith
  have hvlb : (1 : ℝ) / 4 < v := by linarith
  have hvub : v < (1 : ℝ) / 2 := by linarith
  have halt : 1 / 2 < a := by nlinarith only [ha, hasq]
  have hblt : 1 / 2 < b := by nlinarith only [hb, hbsq]
  have hab : (1 : ℝ) / 4 < a * b := by nlinarith only [halt, hblt]
  have habs {x y bx by' : ℝ} (hx : |x| < bx) (hy : |y| < by') : |x * y| < bx * by' := by
    rw [abs_mul]; nlinarith only [hx, hy, abs_nonneg x, abs_nonneg y]
  have t1 := abs_lt.mp (habs hD0 (by rwa [abs_of_nonneg (sq_nonneg b)]))
  have t2 := abs_lt.mp (habs hD1 (by rwa [abs_of_nonneg hv0]))
  have t3 := abs_lt.mp (habs hD2 (by rwa [abs_of_nonneg (sq_nonneg a)]))
  have t4 := abs_lt.mp (habs (habs hD0 hD1) hD2)
  have hABR : |a * b * R| < (1 : ℝ) / 16 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hb2 : (a * b * R) ^ 2 < ((1 : ℝ) / 16) ^ 2 := sq_lt_sq' (abs_lt.mp hABR).1 (abs_lt.mp hABR).2
  have hABsq : (1 : ℝ) / 16 < (a * b) ^ 2 := by nlinarith only [hab]
  have hkey : R ^ 2 * (1 / 16) ≤ (a * b * R) ^ 2 := by
    calc R ^ 2 * (1 / 16) ≤ R ^ 2 * (a * b) ^ 2 := mul_le_mul_of_nonneg_left hABsq.le (sq_nonneg R)
      _ = (a * b * R) ^ 2 := by ring
  have hR2 : R ^ 2 < (1 : ℝ) / 16 := by linarith only [hkey, hb2]
  refine ⟨halt, hblt, fun h => by subst h; linarith only [hsplit, hvlb, hR2]⟩

private lemma frame_eq_of_enc (q s : Fin 3 → Albert) (hq : Frame q) (hs : Frame s)
    (m : CompactAutomorphism) (hEnc : m.equiv (encoder q) = encoder s) (i : Fin 3) :
    m.equiv (q i) = s i := by
  have hp (r : Fin 3 → Albert) (hr : Frame r) : r = projectorFrame (encoder r) := by
    funext k; fin_cases k
    · exact (frame_projector_first r hr).symm
    · exact (frame_projector_middle r hr).symm
    · exact (frame_projector_last r hr).symm
  rw [congrFun (hp q hq) i, compactAutomorphism_projectorFrame, hEnc, ← congrFun (hp s hs) i]

private lemma flatFrameP_diag :
    flatFrameP 0 = diagonalAlbert 0 0 1 ∧ flatFrameP 1 = diagonalAlbert 0 1 0 ∧
    flatFrameP 2 = diagonalAlbert 1 0 0 := by
  have hJ : jordan flatXN flatXN = diagonalAlbert 1 0 1 := by
    ext <;> simp [jordan_d0, jordan_d1, jordan_d2, jordan_o01, jordan_o02, jordan_o12,
      flatXN, diagonalAlbert, octNormSq, Quaternion.normSq_def', octMul, octConj]
  refine ⟨?_, ?_, ?_⟩ <;>
    (change _ = diagonalAlbert _ _ _; simp only [flatFrameP, projectorFrame,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hJ]
     ext <;> simp [diagonalAlbert, flatXN] <;> norm_num)

private lemma inner_flatFrameP (x : Albert) :
    inner (flatFrameP 0) x = x.d2 ∧ inner (flatFrameP 1) x = x.d1 ∧
    inner (flatFrameP 2) x = x.d0 := by
  rw [flatFrameP_diag.1, flatFrameP_diag.2.1, flatFrameP_diag.2.2]
  refine ⟨?_, ?_, ?_⟩ <;> simp [inner_coordinates, diagonalAlbert, octDot_coordinates]

private lemma flatFrameP_isDiagonal (i : Fin 3) : IsDiagonal (flatFrameP i) :=
  frame_projectors_diagonal flatFrameP flatFrameP_frame
    (by rw [flatFrameP_encoder]; simp [IsDiagonal, flatXN]) i

private lemma flatFrameP_inComplexSector (i : Fin 3) : InComplexSector (flatFrameP i) :=
  diagonal_inComplex _ (flatFrameP_isDiagonal i)

private lemma complex_square_formulas_aux (d e f : ℝ) (u v w : ℂ) :
    let y := complexAlbert d e f u v w
    (jordan y y).d0 = d ^ 2 + Complex.normSq u + Complex.normSq v ∧
    (jordan y y).d1 = e ^ 2 + Complex.normSq u + Complex.normSq w ∧
    (jordan y y).d2 = f ^ 2 + Complex.normSq v + Complex.normSq w ∧
    newtonCubicNorm y = d * e * f - d * Complex.normSq w - e * Complex.normSq v -
      f * Complex.normSq u + 2 * (u * w * star v).re ∧
    complexPart (jordan y y).o01 = u * (d + e) + v * star w ∧
    complexPart (jordan y y).o02 = v * (d + f) + u * w ∧
    complexPart (jordan y y).o12 = w * (e + f) + star u * v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [jordan_d0, complexAlbert, complexOct, octNormSq, Quaternion.normSq_def', Complex.normSq_apply]; ring
  · simp [jordan_d1, complexAlbert, complexOct, octNormSq, Quaternion.normSq_def', Complex.normSq_apply]; ring
  · simp [jordan_d2, complexAlbert, complexOct, octNormSq, Quaternion.normSq_def', Complex.normSq_apply]; ring
  · rw [newtonCubicNorm_coordinates]
    simp [complexAlbert, complexOct, octNormSq, Quaternion.normSq_def', octMul, octConj, octRe,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
  · apply Complex.ext <;> simp [jordan_o01, complexAlbert, complexOct, complexPart, octMul, octConj,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, smul_eq_mul] <;> ring
  · apply Complex.ext <;> simp [jordan_o02, complexAlbert, complexOct, complexPart, octMul, octConj,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, smul_eq_mul] <;> ring
  · apply Complex.ext <;> simp [jordan_o12, complexAlbert, complexOct, complexPart, octMul, octConj,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, smul_eq_mul] <;> ring

private lemma complex_square_formulas (y : Albert) (hc : InComplexSector y) :
    (jordan y y).d0 = y.d0 ^ 2 + Complex.normSq (complexPart y.o01) + Complex.normSq (complexPart y.o02) ∧
    (jordan y y).d1 = y.d1 ^ 2 + Complex.normSq (complexPart y.o01) + Complex.normSq (complexPart y.o12) ∧
    (jordan y y).d2 = y.d2 ^ 2 + Complex.normSq (complexPart y.o02) + Complex.normSq (complexPart y.o12) ∧
    newtonCubicNorm y = y.d0 * y.d1 * y.d2 -
      y.d0 * Complex.normSq (complexPart y.o12) - y.d1 * Complex.normSq (complexPart y.o02) -
      y.d2 * Complex.normSq (complexPart y.o01) +
      2 * (complexPart y.o01 * complexPart y.o12 * star (complexPart y.o02)).re ∧
    complexPart (jordan y y).o01 = complexPart y.o01 * (y.d0 + y.d1) + complexPart y.o02 * star (complexPart y.o12) ∧
    complexPart (jordan y y).o02 = complexPart y.o02 * (y.d0 + y.d2) + complexPart y.o01 * complexPart y.o12 ∧
    complexPart (jordan y y).o12 = complexPart y.o12 * (y.d1 + y.d2) + star (complexPart y.o01) * complexPart y.o02 := by
  have h := complex_square_formulas_aux y.d0 y.d1 y.d2 (complexPart y.o01) (complexPart y.o02) (complexPart y.o12)
  rwa [complexAlbert_eq y hc] at h

private lemma octInComplex_ext {x x' : Octonion} (hx : OctInComplex x) (hx' : OctInComplex x')
    (h : complexPart x = complexPart x') : x = x' := by
  apply Prod.ext
  · apply Quaternion.ext
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
    · rw [hx.1, hx'.1]
    · rw [hx.2.1, hx'.2.1]
  · rw [hx.2.2, hx'.2.2]

private lemma octDot_inComplex {x x' : Octonion} (hx : OctInComplex x) (hx' : OctInComplex x') :
    octDot x x' = (complexPart x).re * (complexPart x').re +
      (complexPart x).im * (complexPart x').im := by
  rw [octDot_coordinates]; simp [complexPart, hx.1, hx.2.1, hx.2.2, hx'.1, hx'.2.1, hx'.2.2]

private lemma exists_slot_conjugator :
    ∃ m : CompactAutomorphism,
      (∀ i : Fin 3, m.equiv (flatFrameP i) = flatFrameP i) ∧
      (∀ y : Albert, InComplexSector y →
        (m.equiv y).d0 = y.d0 ∧ (m.equiv y).d1 = y.d1 ∧ (m.equiv y).d2 = y.d2 ∧
        complexPart (m.equiv y).o01 = star (complexPart y.o01) ∧
        complexPart (m.equiv y).o02 = star (complexPart y.o02) ∧
        complexPart (m.equiv y).o12 = star (complexPart y.o12) ∧
        InComplexSector (m.equiv y)) := by
  have hneg : -octI = ((⟨0, -1, 0, 0⟩ : Quaternion ℝ), (0 : Quaternion ℝ)) := by
    apply Prod.ext <;> apply Quaternion.ext <;> simp [octI, quatI]
  obtain ⟨k, hk, hkI⟩ := exists_octAutomorphism_to_i (-octI)
    (by rw [hneg]; rfl) (by rw [hneg]; norm_num [octNormSq, Quaternion.normSq_def'])
  have hkIneg : k.A octI = -octI := by
    have h : -k.A octI = octI := by simpa [map_neg] using hkI
    simpa using congrArg Neg.neg h
  have hconj (x : Octonion) (hx : OctInComplex x) :
      OctInComplex (k.A x) ∧ complexPart (k.A x) = star (complexPart x) := by
    have hd : x = octScalar (complexPart x).re + (complexPart x).im • octI := by
      apply Prod.ext
      · apply Quaternion.ext <;> simp [octScalar, octI, quatI, complexPart, hx.1, hx.2.1]
      · simp [octScalar, octI, quatI, hx.2.2]
    have hka : k.A x = octScalar (complexPart x).re - (complexPart x).im • octI := by
      conv_lhs => rw [hd]
      rw [map_add, map_smul, diagonalOctTriple_scalar k hk, hkIneg, smul_neg, ← sub_eq_add_neg]
    rw [hka]
    refine ⟨⟨by simp [octScalar, octI, quatI], by simp [octScalar, octI, quatI],
      by simp [octScalar, octI, quatI]⟩, Complex.ext
      (by simp [complexPart, octScalar, octI, quatI])
      (by simp [complexPart, octScalar, octI, quatI])⟩
  refine ⟨k.compactAutomorphism, fun i => frame_eq_of_enc flatFrameP flatFrameP
    flatFrameP_frame flatFrameP_frame k.compactAutomorphism
    (by rw [flatFrameP_encoder]; change (⟨flatXN.d0, flatXN.d1, flatXN.d2, k.A flatXN.o01,
      k.C flatXN.o02, k.B flatXN.o12⟩ : Albert) = flatXN; simp [flatXN, map_zero]) i, fun y hy => ?_⟩
  have h01 := hconj y.o01 hy.1; have h02 := hconj y.o02 hy.2.1; have h12 := hconj y.o12 hy.2.2
  refine ⟨rfl, rfl, rfl, h01.2, ?_, ?_, h01.1, ?_, ?_⟩
  · change complexPart (k.C y.o02) = _; rw [hk.2.1]; exact h02.2
  · change complexPart (k.B y.o12) = _; rw [hk.1]; exact h12.2
  · change OctInComplex (k.C y.o02); rw [hk.2.1]; exact h02.1
  · change OctInComplex (k.B y.o12); rw [hk.1]; exact h12.1

private lemma nearby_pair_normalization (p q p' q' : Fin 3 → Albert)
    (hp : Frame p) (hq : Frame q) (hp' : Frame p') (hq' : Frame q')
    (hbox : ∀ i j : Fin 3, |inner (p i) (q j) - 1 / 3| < 1 / 50)
    (hEq : ∀ i j : Fin 3, inner (p i) (q j) = inner (p' i) (q' j)) :
    ∃ (g g' : CompactAutomorphism) (a b : ℝ),
      (∀ i : Fin 3, g.equiv (p i) = flatFrameP i) ∧
      (∀ i : Fin 3, g'.equiv (p' i) = flatFrameP i) ∧
      (∀ i : Fin 3, g.equiv (q i) = g'.equiv (q' i)) ∧
      InComplexSector (encoder fun i => g'.equiv (q' i)) ∧
      (encoder fun i => g'.equiv (q' i)).o01 = octScalar a ∧
      (encoder fun i => g'.equiv (q' i)).o12 = octScalar b ∧
      0 < a ∧ 0 < b ∧ (complexPart (encoder fun i => g'.equiv (q' i)).o02).im ≠ 0 := by
  obtain ⟨g, a, b, ha, hb, hgp, h01g, h12g, hsecg⟩ := native_ordered_positive_pair p hp (encoder q)
  obtain ⟨g', a', b', ha', hb', hgp', h01g', h12g', hsecg'⟩ := native_ordered_positive_pair p' hp' (encoder q')
  let qg := fun i => g.equiv (q i); let qg' := fun i => g'.equiv (q' i)
  have hQf := g.map_frame q hq; have hQf' := g'.map_frame q' hq'
  have hyg : encoder qg = g.equiv (encoder q) := g.encoder_map q
  have hyg' : encoder qg' = g'.equiv (encoder q') := g'.encoder_map q'
  have hcy : InComplexSector (encoder qg) := hyg ▸ hsecg
  have hcy' : InComplexSector (encoder qg') := hyg' ▸ hsecg'
  have hy01 : (encoder qg).o01 = octScalar a := by rw [hyg]; exact h01g
  have hy12 : (encoder qg).o12 = octScalar b := by rw [hyg]; exact h12g
  have hy01' : (encoder qg').o01 = octScalar a' := by rw [hyg']; exact h01g'
  have hy12' : (encoder qg').o12 = octScalar b' := by rw [hyg']; exact h12g'
  have hdiag (r : Fin 3 → Albert) (hr : Frame r) (hP : ∀ i j, inner (flatFrameP i) (r j) = inner (p i) (q j)) :
      (encoder r).d0 = inner (p 2) (q 2) - inner (p 2) (q 0) ∧
      (encoder r).d1 = inner (p 1) (q 2) - inner (p 1) (q 0) ∧
      (encoder r).d2 = inner (p 0) (q 2) - inner (p 0) (q 0) ∧
      (jordan (encoder r) (encoder r)).d0 = inner (p 2) (q 2) + inner (p 2) (q 0) ∧
      (jordan (encoder r) (encoder r)).d1 = inner (p 1) (q 2) + inner (p 1) (q 0) ∧
      (jordan (encoder r) (encoder r)).d2 = inner (p 0) (q 2) + inner (p 0) (q 0) := by
    have h2 (j) : (r j).d0 = inner (p 2) (q j) := by rw [← (inner_flatFrameP _).2.2, hP]
    have h1 (j) : (r j).d1 = inner (p 1) (q j) := by rw [← (inner_flatFrameP _).2.1, hP]
    have h0 (j) : (r j).d2 = inner (p 0) (q j) := by rw [← (inner_flatFrameP _).1, hP]
    rw [frame_encoder_square r hr]
    exact ⟨by simp [encoder, h2], by simp [encoder, h1], by simp [encoder, h0],
      by simp [h2], by simp [h1], by simp [h0]⟩
  obtain ⟨d0, d1, d2, e0, e1, e2⟩ := hdiag qg hQf fun i j => by rw [← hgp i]; exact g.inner_map _ _
  obtain ⟨d0', d1', d2', e0', e1', e2'⟩ := hdiag qg' hQf' fun i j => by
    rw [← hgp' i, g'.inner_map]; exact (hEq i j).symm
  obtain ⟨E0, E1, E2, C, _, _, _⟩ := complex_square_formulas (encoder qg) hcy
  obtain ⟨E0', E1', E2', C', _, _, _⟩ := complex_square_formulas (encoder qg') hcy'
  have hcub := frame_encoder_cubicNorm qg hQf; have hcub' := frame_encoder_cubicNorm qg' hQf'
  have hbox' (i : Fin 3) : |inner (p i) (q 2) - inner (p i) (q 0)| < 1 / 25 ∧
      |inner (p i) (q 2) + inner (p i) (q 0) - 2 / 3| < 1 / 25 := by
    have ⟨l1, r1⟩ := abs_lt.mp (hbox i 2); have ⟨l2, r2⟩ := abs_lt.mp (hbox i 0)
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hns (r : ℝ) : Complex.normSq (complexPart (octScalar r)) = r ^ 2 := by
    change Complex.normSq (r : ℂ) = _; simp [Complex.normSq_ofReal, pow_two]
  have htri (x y : ℝ) (z : ℂ) : ((x : ℂ) * (y : ℂ) * star z).re = x * y * z.re := by
    simp [Complex.mul_re, Complex.mul_im]
  have htri1 : (complexPart (encoder qg).o01 * complexPart (encoder qg).o12 *
      star (complexPart (encoder qg).o02)).re = a * b * (complexPart (encoder qg).o02).re := by
    rw [hy01, hy12]; exact htri a b _
  have htri2 : (complexPart (encoder qg').o01 * complexPart (encoder qg').o12 *
      star (complexPart (encoder qg').o02)).re = a' * b' * (complexPart (encoder qg').o02).re := by
    rw [hy01', hy12']; exact htri a' b' _
  have hsplit : Complex.normSq (complexPart (encoder qg).o02) =
      (complexPart (encoder qg).o02).re ^ 2 + (complexPart (encoder qg).o02).im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  have ⟨hapos, hbpos, hsigma⟩ := nondegenerate_core ha hb
    (d0 ▸ (hbox' 2).1) (d1 ▸ (hbox' 1).1) (d2 ▸ (hbox' 0).1)
    (e0 ▸ (hbox' 2).2) (e1 ▸ (hbox' 1).2) (e2 ▸ (hbox' 0).2) (Complex.normSq_nonneg _)
    (by rwa [hy01, hns] at E0) (by rwa [hy01, hy12, hns, hns] at E1) (by rwa [hy12, hns] at E2)
    (by rwa [hcub, htri1, hy01, hy12, hns, hns] at C) hsplit
  have hd0 : (encoder qg).d0 = (encoder qg').d0 := d0.trans d0'.symm
  have hd1 : (encoder qg).d1 = (encoder qg').d1 := d1.trans d1'.symm
  have hd2 : (encoder qg).d2 = (encoder qg').d2 := d2.trans d2'.symm
  have he0 : (jordan (encoder qg) (encoder qg)).d0 = (jordan (encoder qg') (encoder qg')).d0 := e0.trans e0'.symm
  have he1 : (jordan (encoder qg) (encoder qg)).d1 = (jordan (encoder qg') (encoder qg')).d1 := e1.trans e1'.symm
  have he2 : (jordan (encoder qg) (encoder qg)).d2 = (jordan (encoder qg') (encoder qg')).d2 := e2.trans e2'.symm
  rw [hy01, hns] at E0 E1; rw [hy01', hns] at E0' E1'
  rw [hy12, hns] at E1 E2; rw [hy12', hns] at E1' E2'
  have hn01 : a ^ 2 = a' ^ 2 := by
    rw [hd0, he0] at E0; rw [hd1, he1] at E1; rw [hd2, he2] at E2
    linarith only [E0, E0', E1, E1', E2, E2']
  have hn12 : b ^ 2 = b' ^ 2 := by
    rw [hd0, he0] at E0; rw [hd1, he1] at E1; rw [hd2, he2] at E2
    linarith only [E0, E0', E1, E1', E2, E2']
  have hn02 : Complex.normSq (complexPart (encoder qg).o02) =
      Complex.normSq (complexPart (encoder qg').o02) := by
    rw [hd0, he0] at E0; linarith only [E0, E0', hn01]
  have haa : a = a' := by nlinarith only [ha, ha', hn01]
  have hbb : b = b' := by nlinarith only [hb, hb', hn12]
  have hre : (complexPart (encoder qg).o02).re = (complexPart (encoder qg').o02).re := by
    rw [hcub, htri1, hy01, hy12, hns, hns, hd0, hd1, hd2, haa, hbb, hn02] at C
    rw [hcub', htri2, hy01', hy12', hns, hns] at C'
    have hmul : a' * b' * (complexPart (encoder qg).o02).re =
        a' * b' * (complexPart (encoder qg').o02).re := by linarith only [C, C']
    exact mul_left_cancel₀ (ne_of_gt (mul_pos (by linarith) (by linarith))) hmul
  have himsq : (complexPart (encoder qg).o02).im ^ 2 = (complexPart (encoder qg').o02).im ^ 2 := by
    rw [Complex.normSq_apply, Complex.normSq_apply, hre] at hn02; nlinarith only [hn02]
  have hsigma' : (complexPart (encoder qg').o02).im ≠ 0 := fun h => hsigma (by nlinarith only [h, himsq])
  have ⟨m, hmP, hmy⟩ : ∃ m : CompactAutomorphism,
      (∀ i, m.equiv (flatFrameP i) = flatFrameP i) ∧ m.equiv (encoder qg) = encoder qg' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp himsq with him | him
    · exact ⟨CompactAutomorphism.refl, fun _ => rfl, show encoder qg = encoder qg' from
        Albert.ext hd0 hd1 hd2 (by rw [hy01, hy01', haa])
          (octInComplex_ext hcy.2.1 hcy'.2.1 (Complex.ext hre him)) (by rw [hy12, hy12', hbb])⟩
    · obtain ⟨m, hmP, hms⟩ := exists_slot_conjugator
      obtain ⟨e0m, e1m, e2m, c01, c02, c12, hsec⟩ := hms (encoder qg) hcy
      refine ⟨m, hmP, Albert.ext (e0m.trans hd0) (e1m.trans hd1) (e2m.trans hd2)
        (octInComplex_ext hsec.1 hcy'.1 (by rw [c01, hy01, hy01', haa]; exact Complex.conj_ofReal a'))
        (octInComplex_ext hsec.2.1 hcy'.2.1 (by rw [c02]; exact Complex.ext hre (by change -_ = _; linarith)))
        (octInComplex_ext hsec.2.2 hcy'.2.2 (by rw [c12, hy12, hy12', hbb]; exact Complex.conj_ofReal b'))⟩
  refine ⟨m.comp g, g', a', b', fun i => by rw [CompactAutomorphism.comp_apply, hgp i, hmP i], hgp',
    fun i => frame_eq_of_enc q qg' hq hQf' (m.comp g) (by rw [CompactAutomorphism.comp_apply, ← hyg, hmy]) i,
    hcy', hy01', hy12', by linarith, by linarith, hsigma'⟩

private lemma sector_slot_recovery {y E : Albert} {a b : ℝ}
    (hcy : InComplexSector y) (hcE : InComplexSector E)
    (h01 : y.o01 = octScalar a) (h12 : y.o12 = octScalar b)
    (hapos : 0 < a) (hbpos : 0 < b) (hsigma : (complexPart y.o02).im ≠ 0)
    (hE0 : E.d0 = 0) (hE1 : E.d1 = 0) (hE2 : E.d2 = 0)
    (hpy : ∀ i, inner (jordan (flatFrameP i) y) E = 0)
    (hpy2 : ∀ i, inner (jordan (flatFrameP i) (jordan y y)) E = 0) : E = 0 := by
  have hslots (z : Albert) (hz : ∀ i, inner (jordan (flatFrameP i) z) E = 0) :
      octDot z.o01 E.o01 = 0 ∧ octDot z.o02 E.o02 = 0 ∧ octDot z.o12 E.o12 = 0 := by
    have hcz : octConj (0 : Octonion) = 0 := Prod.ext (by simp [octConj]) (by simp [octConj])
    have hmL (w : Octonion) : octMul 0 w = 0 := Prod.ext (by simp [octMul]) (by simp [octMul])
    have hmR (w : Octonion) : octMul w 0 = 0 := Prod.ext (by simp [octMul]) (by simp [octMul])
    have hdiag (x : Albert) (hxd : IsDiagonal x) :
        inner (jordan x z) E = (x.d0 + x.d1) * octDot z.o01 E.o01 +
          (x.d0 + x.d2) * octDot z.o02 E.o02 + (x.d1 + x.d2) * octDot z.o12 E.o12 := by
      have s01 : (jordan x z).o01 = (1 / 2 : ℝ) • ((x.d0 + x.d1) • z.o01) := by
        rw [jordan_o01, hxd.1, hxd.2.1, hxd.2.2]; simp [hcz, hmL, hmR]
      have s02 : (jordan x z).o02 = (1 / 2 : ℝ) • ((x.d0 + x.d2) • z.o02) := by
        rw [jordan_o02, hxd.1, hxd.2.1, hxd.2.2]; simp [hcz, hmL, hmR]
      have s12 : (jordan x z).o12 = (1 / 2 : ℝ) • ((x.d1 + x.d2) • z.o12) := by
        rw [jordan_o12, hxd.1, hxd.2.1, hxd.2.2]; simp [hcz, hmL, hmR]
      rw [inner_coordinates, hE0, hE1, hE2, s01, s02, s12]
      simp only [octDot_smul_left]; ring
    have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
    rw [hdiag _ (flatFrameP_isDiagonal 0), flatFrameP_diag.1] at h0
    rw [hdiag _ (flatFrameP_isDiagonal 1), flatFrameP_diag.2.1] at h1
    rw [hdiag _ (flatFrameP_isDiagonal 2), flatFrameP_diag.2.2] at h2
    simp only [diagonalAlbert] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  have ⟨p1, p2, p3⟩ := hslots y hpy
  have ⟨q1, q2, q3⟩ := hslots (jordan y y) hpy2
  have hcsq := complexSector_jordan y y hcy hcy
  obtain ⟨_, _, _, _, S01, S02, S12⟩ := complex_square_formulas y hcy
  have two2 {A B C D X Y : ℝ} (h1 : A * X + B * Y = 0) (h2 : C * X + D * Y = 0)
      (hd : A * D - B * C ≠ 0) : X = 0 ∧ Y = 0 :=
    ⟨(mul_eq_zero.mp (show (A * D - B * C) * X = 0 by linear_combination D * h1 - B * h2)).resolve_left hd,
     (mul_eq_zero.mp (show (A * D - B * C) * Y = 0 by linear_combination A * h2 - C * h1)).resolve_left hd⟩
  have hua : complexPart y.o01 = (a : ℂ) := by rw [h01]; rfl
  have hwb : complexPart y.o12 = (b : ℂ) := by rw [h12]; rfl
  rw [octDot_inComplex hcy.1 hcE.1, hua] at p1
  rw [octDot_inComplex hcsq.1 hcE.1, S01, hua, hwb] at q1
  rw [octDot_inComplex hcy.2.1 hcE.2.1] at p2
  rw [octDot_inComplex hcsq.2.1 hcE.2.1, S02, hua, hwb] at q2
  rw [octDot_inComplex hcy.2.2 hcE.2.2, hwb] at p3
  rw [octDot_inComplex hcsq.2.2 hcE.2.2, S12, hua, hwb] at q3
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero] at p1 q1 p2 q2 p3 q3
  have r01 : (complexPart E.o01).re = 0 := (mul_eq_zero.mp p1).resolve_left (ne_of_gt hapos)
  have i01 : (complexPart E.o01).im = 0 := by
    rw [r01, mul_zero, zero_add] at q1
    exact (mul_eq_zero.mp (show (b * (complexPart y.o02).im) * (complexPart E.o01).im = 0 by
      linear_combination q1)).resolve_left (mul_ne_zero (ne_of_gt hbpos) hsigma)
  have ⟨r02, i02⟩ := two2 p2 q2 (by
    have : (complexPart y.o02).re * ((complexPart y.o02).im * (y.d0 + y.d2)) -
        (complexPart y.o02).im * ((complexPart y.o02).re * (y.d0 + y.d2) + a * b) =
        -(a * b * (complexPart y.o02).im) := by ring
    rw [this, neg_ne_zero]; exact mul_ne_zero (mul_ne_zero (ne_of_gt hapos) (ne_of_gt hbpos)) hsigma)
  have r12 : (complexPart E.o12).re = 0 := (mul_eq_zero.mp p3).resolve_left (ne_of_gt hbpos)
  have i12 : (complexPart E.o12).im = 0 := by
    rw [r12, mul_zero, zero_add] at q3
    exact (mul_eq_zero.mp (show (a * (complexPart y.o02).im) * (complexPart E.o12).im = 0 by
      linear_combination q3)).resolve_left (mul_ne_zero (ne_of_gt hapos) hsigma)
  have h0 (x : Octonion) (hx : OctInComplex x) (hr : (complexPart x).re = 0)
      (hi : (complexPart x).im = 0) : x = 0 :=
    octInComplex_ext hx ⟨rfl, rfl, rfl⟩ (Complex.ext hr hi)
  exact Albert.ext hE0 hE1 hE2 (h0 _ hcE.1 r01 i01) (h0 _ hcE.2.1 r02 i02) (h0 _ hcE.2.2 r12 i12)

private lemma inner_sector_complexProjection {v : Albert} (hv : InComplexSector v) (W : Albert) :
    inner v W = inner v (complexProjection W) := by
  conv_lhs => rw [← complex_hidden_decomposition W]
  rw [inner_add_right, ← complexProjection_eq_self v hv, complex_hidden_orthogonal, add_zero,
    complexProjection_eq_self v hv]

private lemma hiddenAlbert_cubicNorm (M : Matrix (Fin 3) (Fin 3) ℂ) :
    newtonCubicNorm (hiddenAlbert M) = 2 * M.det.re := by
  rw [newtonCubicNorm_coordinates]
  simp [hiddenAlbert, hiddenOct, octMul, octConj, octRe, Matrix.det_fin_three,
    Complex.mul_re, Complex.mul_im, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]; ring

private lemma gram_and_det_re_eq (z z' : Albert)
    (hS : complexProjection z = complexProjection z')
    (hT : complexProjection (jordan z z) = complexProjection (jordan z' z'))
    (hcub : newtonCubicNorm z = newtonCubicNorm z') :
    sectorColumnGram (hiddenMatrix z) = sectorColumnGram (hiddenMatrix z') ∧
    (hiddenMatrix z).det.re = (hiddenMatrix z').det.re := by
  have hcross (x : Albert) : complexProjection (jordan (complexProjection x) (hiddenAlbert (hiddenMatrix x))) = 0 :=
    complexProjection_zero_of_perp _ fun v hv => by
      rw [← inner_jordan_associative, ← complexProjection_eq_self _
        (complexSector_jordan _ _ ((complexSector_mem_iff _).mp hv)
          ((complexSector_mem_iff _).mp (complexProjection_mem x)))]
      exact complex_hidden_orthogonal _ _
  have hsplit (x : Albert) : complexProjection (jordan x x) =
      jordan (complexProjection x) (complexProjection x) +
      complexProjection (jordan (hiddenAlbert (hiddenMatrix x)) (hiddenAlbert (hiddenMatrix x))) := by
    have hsec := (complexSector_mem_iff _).mp (complexProjection_mem x)
    conv_lhs => rw [← complex_hidden_decomposition x]
    rw [jordan_add_left, jordan_add_right, jordan_add_right, jordan_comm (hiddenAlbert _),
      complexProjection_add, complexProjection_add, complexProjection_add,
      complexProjection_eq_self _ (complexSector_jordan _ _ hsec hsec), hcross x, add_zero, zero_add]
  have hcore : complexProjection (jordan (hiddenAlbert (hiddenMatrix z)) (hiddenAlbert (hiddenMatrix z))) =
      complexProjection (jordan (hiddenAlbert (hiddenMatrix z')) (hiddenAlbert (hiddenMatrix z'))) := by
    have h := hsplit z; have h' := hsplit z'; rw [hS, hT] at h; exact add_left_cancel (h.symm.trans h')
  rw [hidden_square_complexProjection, hidden_square_complexProjection] at hcore
  have hherm : (sectorColumnGram (hiddenMatrix z)).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_self (hiddenMatrix z)
  have hherm' : (sectorColumnGram (hiddenMatrix z')).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_self (hiddenMatrix z')
  have hS0 : sectorFrobeniusSq (hiddenMatrix z) - (sectorColumnGram (hiddenMatrix z) 0 0).re =
      sectorFrobeniusSq (hiddenMatrix z') - (sectorColumnGram (hiddenMatrix z') 0 0).re := congrArg Albert.d0 hcore
  have hS1 : sectorFrobeniusSq (hiddenMatrix z) - (sectorColumnGram (hiddenMatrix z) 1 1).re =
      sectorFrobeniusSq (hiddenMatrix z') - (sectorColumnGram (hiddenMatrix z') 1 1).re := congrArg Albert.d1 hcore
  have hS2 : sectorFrobeniusSq (hiddenMatrix z) - (sectorColumnGram (hiddenMatrix z) 2 2).re =
      sectorFrobeniusSq (hiddenMatrix z') - (sectorColumnGram (hiddenMatrix z') 2 2).re := congrArg Albert.d2 hcore
  have hg01 : sectorColumnGram (hiddenMatrix z) 0 1 = sectorColumnGram (hiddenMatrix z') 0 1 := by
    have h := congrArg (fun x => complexPart x.o01) hcore
    exact neg_inj.mp (Complex.ext (congrArg Complex.re h) (congrArg Complex.im h))
  have hg02 : sectorColumnGram (hiddenMatrix z) 0 2 = sectorColumnGram (hiddenMatrix z') 0 2 := by
    have h := congrArg (fun x => complexPart x.o02) hcore
    exact neg_inj.mp (Complex.ext (congrArg Complex.re h) (congrArg Complex.im h))
  have hg12 : sectorColumnGram (hiddenMatrix z) 1 2 = sectorColumnGram (hiddenMatrix z') 1 2 := by
    have h := congrArg (fun x => complexPart x.o12) hcore
    exact neg_inj.mp (Complex.ext (congrArg Complex.re h) (congrArg Complex.im h))
  have hFroDiag (M : Matrix (Fin 3) (Fin 3) ℂ) :
      (sectorColumnGram M 0 0).re + (sectorColumnGram M 1 1).re + (sectorColumnGram M 2 2).re =
      sectorFrobeniusSq M := by
    simp [sectorColumnGram, sectorFrobeniusSq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, Complex.normSq_apply, Complex.mul_re]; ring
  have hFro : sectorFrobeniusSq (hiddenMatrix z) = sectorFrobeniusSq (hiddenMatrix z') := by
    linarith [hFroDiag (hiddenMatrix z), hFroDiag (hiddenMatrix z')]
  have hdiagIm (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : (sectorColumnGram M).IsHermitian) (i : Fin 3) :
      (sectorColumnGram M i i).im = 0 := by
    have := congrArg Complex.im (hM.apply i i); simp at this; linarith
  have hGram : sectorColumnGram (hiddenMatrix z) = sectorColumnGram (hiddenMatrix z') := by
    ext i j; match i, j with
    | 0, 0 => exact Complex.ext (by linarith) (by rw [hdiagIm _ hherm 0, hdiagIm _ hherm' 0])
    | 0, 1 => exact hg01
    | 0, 2 => exact hg02
    | 1, 0 => rw [← hherm.apply 1 0, ← hherm'.apply 1 0, hg01]
    | 1, 1 => exact Complex.ext (by linarith) (by rw [hdiagIm _ hherm 1, hdiagIm _ hherm' 1])
    | 1, 2 => exact hg12
    | 2, 0 => rw [← hherm.apply 2 0, ← hherm'.apply 2 0, hg02]
    | 2, 1 => rw [← hherm.apply 2 1, ← hherm'.apply 2 1, hg12]
    | 2, 2 => exact Complex.ext (by linarith) (by rw [hdiagIm _ hherm 2, hdiagIm _ hherm' 2])
  have hcubSplit (x : Albert) :
      newtonCubicNorm x = ((trace (complexProjection x)) ^ 3 -
        3 * trace (complexProjection x) * trace (complexProjection (jordan x x)) +
        2 * (3 * inner (complexProjection x) (complexProjection (jordan x x)) -
          2 * inner (complexProjection x) (jordan (complexProjection x) (complexProjection x)) +
          6 * (hiddenMatrix x).det.re)) / 6 := by
    let S := complexProjection x; let H := hiddenAlbert (hiddenMatrix x)
    have hdec : S + H = x := complex_hidden_decomposition x
    have hsec : InComplexSector S := (complexSector_mem_iff _).mp (complexProjection_mem x)
    have hHtr : ∀ M, trace (hiddenAlbert M) = 0 := fun _ => by simp [hiddenAlbert, trace]
    have htr (w : Albert) : trace w = trace (complexProjection w) := by
      have h := trace_add (complexProjection w) (hiddenAlbert (hiddenMatrix w))
      rw [complex_hidden_decomposition, hHtr, add_zero] at h; exact h
    have hc1 : inner S (jordan S H) = 0 := by
      rw [← inner_jordan_associative, ← complexProjection_eq_self _ (complexSector_jordan _ _ hsec hsec)]
      exact complex_hidden_orthogonal _ _
    have hc2 : inner H (jordan S S) = 0 := by
      rw [inner_comm, ← complexProjection_eq_self _ (complexSector_jordan _ _ hsec hsec)]
      exact complex_hidden_orthogonal _ _
    have hc3 : inner H (jordan S H) = inner S (jordan H H) := by
      rw [inner_comm H, inner_jordan_associative]
    have hcube : inner H (jordan H H) = 6 * (hiddenMatrix x).det.re := by
      have h := hiddenAlbert_cubicNorm (hiddenMatrix x); rw [newtonCubicNorm, hHtr] at h
      change trace (jordan H (jordan H H)) = _; linarith
    have hJSH : jordan (S + H) (S + H) = jordan S S + jordan S H + (jordan S H + jordan H H) := by
      rw [jordan_add_left, jordan_add_right, jordan_add_right, jordan_comm H S]
    have hmix : inner S (jordan H H) = inner S (complexProjection (jordan x x)) - inner S (jordan S S) := by
      have h1 : inner S (jordan (S + H) (S + H)) = inner S (jordan S S) + inner S (jordan H H) := by
        rw [hJSH]; simp only [inner_add_right, hc1]; ring
      rw [hdec, inner_sector_complexProjection hsec] at h1; linarith
    have h3 : trace (jordan x (jordan x x)) =
        inner S (jordan S S) + 3 * inner S (jordan H H) + 6 * (hiddenMatrix x).det.re := by
      have h : inner (S + H) (jordan (S + H) (S + H)) =
          inner S (jordan S S) + 3 * inner S (jordan H H) + inner H (jordan H H) := by
        rw [hJSH]; simp only [inner_add_left, inner_add_right, hc1, hc2, hc3]; ring
      rw [hdec, hcube] at h; exact h
    rw [newtonCubicNorm, htr x, htr (jordan x x), h3, hmix]; ring
  rw [hcubSplit z, hcubSplit z', hS, hT] at hcub
  exact ⟨hGram, by linarith⟩

private lemma su3_transport_general (M N : Matrix (Fin 3) (Fin 3) ℂ)
    (hG : sectorColumnGram M = sectorColumnGram N)
    (hUnit : IsUnit (sectorColumnGram M).det) (hdet : N.det = M.det) :
    ∃ s : SectorUnitary, (s : SectorMatrix).det = 1 ∧ (s : SectorMatrix) * M = N := by
  let A := (sectorColumnGram M)⁻¹ * M.conjTranspose
  have hAM : A * M = 1 := by
    show ((sectorColumnGram M)⁻¹ * M.conjTranspose) * M = 1
    rw [Matrix.mul_assoc]; exact Matrix.nonsing_inv_mul _ hUnit
  have hMA : M * A = 1 := mul_eq_one_comm.mp hAM
  have hU : (N * A).conjTranspose * (N * A) = 1 := by
    calc (N * A).conjTranspose * (N * A)
        = A.conjTranspose * (N.conjTranspose * N) * A := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = A.conjTranspose * (M.conjTranspose * M) * A := by rw [show N.conjTranspose * N = sectorColumnGram N from rfl, ← hG]; rfl
      _ = (M * A).conjTranspose * (M * A) := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hMA, Matrix.conjTranspose_one, Matrix.one_mul]
  exact ⟨⟨N * A, Matrix.mem_unitaryGroup_iff'.mpr hU⟩,
    by change (N * A).det = 1; rw [Matrix.det_mul, hdet, ← Matrix.det_mul, hMA, Matrix.det_one],
    by change N * A * M = N; rw [Matrix.mul_assoc, hAM, Matrix.mul_one]⟩

private lemma su3_maps_sector_hidden (s : SectorUnitary) (hs : (s : SectorMatrix).det = 1) (z : Albert) :
    (sectorLeftSU3Automorphism s hs).equiv z =
      complexProjection z + hiddenAlbert ((s : SectorMatrix) * hiddenMatrix z) := by
  have hH : (sectorLeftSU3Automorphism s hs).equiv (hiddenAlbert (hiddenMatrix z)) =
      hiddenAlbert ((s : SectorMatrix) * hiddenMatrix z) := by
    have hc : complexProjection ((sectorLeftSU3Automorphism s hs).equiv (hiddenAlbert (hiddenMatrix z))) = 0 :=
      complexProjection_zero_of_perp _ fun v hv => by
        have hvs := (complexSector_mem_iff v).mp hv
        rw [← sectorLeftSU3_fixes_complex s hs v hvs, (sectorLeftSU3Automorphism s hs).inner_map,
          ← complexProjection_eq_self v hvs]
        exact complex_hidden_orthogonal _ _
    have hm : hiddenMatrix ((sectorLeftSU3Automorphism s hs).equiv (hiddenAlbert (hiddenMatrix z))) =
        (s : SectorMatrix) * hiddenMatrix z := by rw [sectorLeftSU3_hidden s hs, hiddenMatrix_hiddenAlbert]
    have hd := complex_hidden_decomposition ((sectorLeftSU3Automorphism s hs).equiv (hiddenAlbert (hiddenMatrix z)))
    rw [hc, hm, zero_add] at hd; exact hd.symm
  conv_lhs => rw [← complex_hidden_decomposition z]
  rw [map_add, sectorLeftSU3_fixes_complex s hs _ ((complexSector_mem_iff _).mp (complexProjection_mem z)), hH]

def PBox : Set Triple :=
  {T : Triple | ∀ i j : Fin 3, |(ledger54 T).2.1 i j - 1 / 3| < 1 / 50}

theorem isOpen_PBox : IsOpen PBox := by
  have hset : PBox = ⋂ r : Fin 3 × Fin 3, {T : Triple | |(ledger54 T).2.1 r.1 r.2 - 1 / 3| < 1 / 50} := by
    ext T; simp [PBox]
  rw [hset]
  refine isOpen_iInter_of_finite fun r => isOpen_lt ?_ continuous_const
  exact ((((continuous_apply r.2).comp ((continuous_apply r.1).comp
    (continuous_fst.comp continuous_snd))).comp continuous_ledger54).sub continuous_const).abs

theorem flatBaseTriple_mem_PBox : flatBaseTriple ∈ PBox := fun i j => by
  have h : (ledger54 flatBaseTriple).2.1 i j = 1 / 3 :=
    uniformLedger_pair_overlap flatFrameP flatFrameQ flatFrameR flatFrameR_frame flat_uniform i j
  rw [h]; norm_num

theorem nearby_core (T S : Triple)
    (hT : ∀ a : Fin 3, Frame (T a)) (hS : ∀ a : Fin 3, Frame (S a))
    (hbox : T ∈ PBox) (hL : ledger54 T = ledger54 S) (hTne : phiOf T ≠ 0) :
    phiOf T ^ 2 = phiOf S ^ 2 ∧
      (phiOf T = phiOf S → ∃ k : CompactAutomorphism, mapAtoms k S = T) := by
  obtain ⟨g, g', a, b, hgp, hgp', hqq, hcy, h01, h12, hapos, hbpos, hsig⟩ :=
    nearby_pair_normalization (T 0) (T 1) (S 0) (S 1) (hT 0) (hT 1) (hS 0) (hS 1) hbox
      (fun i j => congrArg (fun L : Ledger54 => L.2.1 i j) hL)
  have hQsame : (fun i => g.equiv (T 1 i)) = fun i => g'.equiv (S 1 i) := funext hqq
  have hQframe := g'.map_frame (S 1) (hS 1)
  have hrTframe := g.map_frame (T 2) (hT 2); have hrSframe := g'.map_frame (S 2) (hS 2)
  have hQsec (j : Fin 3) : InComplexSector (g'.equiv (S 1 j)) :=
    (complexSector_mem_iff _).mp (frame_in_complexSector _ hQframe hcy j)
  have hatom (k : Fin 3) : complexProjection (g.equiv (T 2 k)) = complexProjection (g'.equiv (S 2 k)) := by
    let E := complexProjection (g.equiv (T 2 k) - g'.equiv (S 2 k))
    have hR (i : Fin 3) : inner (flatFrameP i) E = 0 := by
      rw [← inner_sector_complexProjection (flatFrameP_inComplexSector i), inner_sub_right]
      have e1 : inner (flatFrameP i) (g.equiv (T 2 k)) = inner (T 0 i) (T 2 k) := by
        rw [← hgp i]; exact g.inner_map _ _
      have e2 : inner (flatFrameP i) (g'.equiv (S 2 k)) = inner (S 0 i) (S 2 k) := by
        rw [← hgp' i]; exact g'.inner_map _ _
      have hRL : inner (T 2 k) (T 0 i) = inner (S 2 k) (S 0 i) :=
        congrArg (fun L : Ledger54 => L.2.2.2 k i) hL
      rw [e1, e2, inner_comm (T 0 i), inner_comm (S 0 i), hRL, sub_self]
    have hCE (i j : Fin 3) : inner (jordan (flatFrameP i) (g'.equiv (S 1 j))) E = 0 := by
      rw [← inner_sector_complexProjection
        (complexSector_jordan _ _ (flatFrameP_inComplexSector i) (hQsec j)), inner_sub_right]
      have e1 : inner (jordan (flatFrameP i) (g'.equiv (S 1 j))) (g.equiv (T 2 k)) =
          ledger (T 0) (T 1) (T 2) i j k := by
        rw [← hqq j, ← hgp i, ← g.map_jordan, g.inner_map]; rfl
      have e2 : inner (jordan (flatFrameP i) (g'.equiv (S 1 j))) (g'.equiv (S 2 k)) =
          ledger (S 0) (S 1) (S 2) i j k := by
        rw [← hgp' i, ← g'.map_jordan, g'.inner_map]; rfl
      have hCL : ledger (T 0) (T 1) (T 2) i j k = ledger (S 0) (S 1) (S 2) i j k :=
        congrArg (fun L : Ledger54 => L.1 i j k) hL
      rw [e1, e2, hCL, sub_self]
    have hzero : E = 0 := sector_slot_recovery hcy ((complexSector_mem_iff _).mp (complexProjection_mem _))
      h01 h12 hapos hbpos hsig
      (by simpa [inner_flatFrameP] using hR 2) (by simpa [inner_flatFrameP] using hR 1)
      (by simpa [inner_flatFrameP] using hR 0)
      (fun i => by change inner (jordan (flatFrameP i) (g'.equiv (S 1 2) - g'.equiv (S 1 0))) E = 0
                   rw [jordan_sub_right, inner_sub_left, hCE i 2, hCE i 0, sub_self])
      (fun i => by rw [frame_encoder_square _ hQframe, jordan_add_right, inner_add_left,
        hCE i 2, hCE i 0, add_zero])
    exact sub_eq_zero.mp (by rwa [← complexProjection_sub])
  let zT := encoder fun k => g.equiv (T 2 k); let zS := encoder fun k => g'.equiv (S 2 k)
  have hSigma : complexProjection zT = complexProjection zS := by
    change complexProjection (g.equiv (T 2 2) - g.equiv (T 2 0)) =
      complexProjection (g'.equiv (S 2 2) - g'.equiv (S 2 0))
    rw [complexProjection_sub, complexProjection_sub, hatom 2, hatom 0]
  have hTheta : complexProjection (jordan zT zT) = complexProjection (jordan zS zS) := by
    rw [frame_encoder_square _ hrTframe, frame_encoder_square _ hrSframe,
      complexProjection_add, complexProjection_add, hatom 2, hatom 0]
  obtain ⟨hGram, hdetre⟩ := gram_and_det_re_eq zT zS hSigma hTheta
    (by rw [frame_encoder_cubicNorm _ hrTframe, frame_encoder_cubicNorm _ hrSframe])
  have hnorm : Complex.normSq (hiddenMatrix zT).det = Complex.normSq (hiddenMatrix zS).det := by
    have hdetN (M : Matrix (Fin 3) (Fin 3) ℂ) : Complex.normSq M.det = (sectorColumnGram M).det.re := by
      show Complex.normSq M.det = (M.conjTranspose * M).det.re
      rw [Matrix.det_mul, Matrix.det_conjTranspose]; simp [Complex.mul_re, Complex.normSq_apply]
    rw [hdetN, hdetN, hGram]
  have hdetim : (hiddenMatrix zT).det.im ^ 2 = (hiddenMatrix zS).det.im ^ 2 := by
    rw [Complex.normSq_apply, Complex.normSq_apply, hdetre] at hnorm; nlinarith
  have hphiF (z : Albert) : phi flatXN (encoder fun i => g'.equiv (S 1 i)) z =
      4 * a * b * (complexPart (encoder fun i => g'.equiv (S 1 i)).o02).im * (hiddenMatrix z).det.im := by
    rw [phi_of_diagonal_complex flatXN _ z ⟨rfl, rfl, rfl⟩ hcy, h01, h12]
    have him : ((a : ℂ) * (b : ℂ) * star (complexPart (encoder fun i => g'.equiv (S 1 i)).o02)).im =
        -(a * b * (complexPart (encoder fun i => g'.equiv (S 1 i)).o02).im) := by
      simp [Complex.mul_re, Complex.mul_im]
    change 2 * (1 - 0) * (0 - -1) * (-1 - 1) * ((a : ℂ) * (b : ℂ) * _).im * _ = _
    rw [him]; ring
  have hphiT : phiOf T = 4 * a * b * (complexPart (encoder fun i => g'.equiv (S 1 i)).o02).im * (hiddenMatrix zT).det.im := by
    rw [phiOf_apply, ← g.phi_map, ← g.encoder_map (T 0), ← g.encoder_map (T 1), ← g.encoder_map (T 2),
      congrArg encoder (funext hgp), flatFrameP_encoder, hQsame]; exact hphiF zT
  have hphiS : phiOf S = 4 * a * b * (complexPart (encoder fun i => g'.equiv (S 1 i)).o02).im * (hiddenMatrix zS).det.im := by
    rw [phiOf_apply, ← g'.phi_map, ← g'.encoder_map (S 0), ← g'.encoder_map (S 1), ← g'.encoder_map (S 2),
      congrArg encoder (funext hgp'), flatFrameP_encoder]; exact hphiF zS
  refine ⟨by rw [hphiT, hphiS]; linear_combination (4 * a * b * (complexPart (encoder fun i => g'.equiv (S 1 i)).o02).im) ^ 2 * hdetim,
    fun hsame => ?_⟩
  have hcoef : 4 * a * b * (complexPart (encoder fun i => g'.equiv (S 1 i)).o02).im ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hapos)) (ne_of_gt hbpos)) hsig
  rw [hphiT, hphiS] at hsame
  have hdeteq : (hiddenMatrix zT).det = (hiddenMatrix zS).det :=
    Complex.ext hdetre (mul_left_cancel₀ hcoef hsame)
  have hUnit : IsUnit (sectorColumnGram (hiddenMatrix zT)).det := isUnit_iff_ne_zero.mpr fun hz => by
    have h0 : Complex.normSq (hiddenMatrix zT).det = 0 := by
      have : Complex.normSq (hiddenMatrix zT).det = (sectorColumnGram (hiddenMatrix zT)).det.re := by
        show _ = ((hiddenMatrix zT).conjTranspose * hiddenMatrix zT).det.re
        rw [Matrix.det_mul, Matrix.det_conjTranspose]; simp [Complex.mul_re, Complex.normSq_apply]
      rw [this, hz]; rfl
    have himz : (hiddenMatrix zT).det.im = 0 := by rw [Complex.normSq_eq_zero.mp h0]; rfl
    exact hTne (by rw [hphiT, himz, mul_zero])
  obtain ⟨s, hs, hsM⟩ := su3_transport_general (hiddenMatrix zT) (hiddenMatrix zS) hGram hUnit hdeteq.symm
  have hmap : (sectorLeftSU3Automorphism s hs).equiv zT = zS := by
    rw [su3_maps_sector_hidden s hs, hsM, hSigma]; exact complex_hidden_decomposition _
  have hatoms := frame_eq_of_enc _ _ hrTframe hrSframe (sectorLeftSU3Automorphism s hs) hmap
  let K := g'.symm.comp ((sectorLeftSU3Automorphism s hs).comp g)
  have hKT (c i : Fin 3) : K.equiv (T c i) = S c i := by
    rw [CompactAutomorphism.comp_apply, CompactAutomorphism.comp_apply]
    match c with
    | 0 => rw [hgp i, sectorLeftSU3_fixes_complex s hs _ (flatFrameP_inComplexSector i), ← hgp' i]; exact g'.equiv.symm_apply_apply _
    | 1 => rw [hqq i, sectorLeftSU3_fixes_complex s hs _ (hQsec i)]; exact g'.equiv.symm_apply_apply _
    | 2 => rw [hatoms i]; exact g'.equiv.symm_apply_apply _
  exact ⟨K.symm, funext fun c => funext fun i => by
    change K.equiv.symm (S c i) = T c i; rw [← hKT c i]; exact K.equiv.symm_apply_apply _⟩

end
end Glennie.Compact.PairNormNearby
