module

public import Glennie.Compact.NativeDictionary
public import Glennie.Theorems.CubicNorm
public import Glennie.Theorems.ProjectorFrame
public import Glennie.Theorems.ComplexSectorSpan
public import Glennie.UnitShifts
public import Glennie.BasicLaws

@[expose] public section

namespace Glennie.Compact.FlatBase

open Glennie.Compact.NativeDictionary

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def flatScale : ℝ := 1 / Real.sqrt 3

theorem flatScale_sq : flatScale ^ 2 = 1 / 3 := by
  dsimp [flatScale]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

def flatXN : Albert := ⟨1, 0, -1, 0, 0, 0⟩
def flatY1 : Albert := ⟨0, 0, 0, octScalar 1, -octI, octScalar 1⟩

theorem flatXN_eq : flatXN = (-1 : ℝ) • witnessX := by
  apply Albert.ext <;>
    simp only [Albert.smul_d0, Albert.smul_d1, Albert.smul_d2, Albert.smul_o01, Albert.smul_o02,
      Albert.smul_o12, flatXN, witnessX, smul_zero] <;> norm_num

private lemma phi_witnessX_flatY1_witnessZ : phi witnessX flatY1 witnessZ = 4 := by
  have hdx : IsDiagonal witnessX := ⟨rfl, rfl, rfl⟩
  have hcy : InComplexSector flatY1 := by
    simp [InComplexSector, OctInComplex, flatY1, octScalar, octI, quatI]
  rw [phi_of_diagonal_complex witnessX flatY1 witnessZ hdx hcy]
  have hdet : (hiddenMatrix witnessZ).det.im = 1 := by
    simp [hiddenMatrix, hiddenColumn, witnessZ, Matrix.det_fin_three, octJL, octL, octK, quatJ, quatK,
      Complex.mul_re, Complex.mul_im]
  have htri : (complexPart flatY1.o01 * complexPart flatY1.o12 * star (complexPart flatY1.o02)).im = 1 := by
    simp [flatY1, complexPart, octScalar, octI, quatI, Complex.star_def, Complex.mul_re, Complex.mul_im]
  rw [hdet, htri]; norm_num [witnessX]

def reverseFrame (p : Fin 3 → Albert) : Fin 3 → Albert := ![p 2, p 1, p 0]

theorem reverseFrame_reverseFrame (p : Fin 3 → Albert) : reverseFrame (reverseFrame p) = p := by
  funext i; fin_cases i <;> rfl

theorem projectorFrame_neg_one_smul (x : Albert) :
    projectorFrame ((-1 : ℝ) • x) = reverseFrame (projectorFrame x) := by
  have hxx : jordan ((-1 : ℝ) • x) ((-1 : ℝ) • x) = jordan x x := by
    rw [jordan_smul_left, jordan_smul_right, smul_smul]; norm_num
  funext i; fin_cases i
  · change (1 / 2 : ℝ) • (jordan _ _ - (-1 : ℝ) • x) = (1 / 2 : ℝ) • (jordan x x + x)
    rw [hxx]; module
  · change (1 : Albert) - jordan _ _ = 1 - jordan x x; rw [hxx]
  · change (1 / 2 : ℝ) • (jordan _ _ + (-1 : ℝ) • x) = (1 / 2 : ℝ) • (jordan x x - x)
    rw [hxx]; module

def flatFrameP : Fin 3 → Albert := projectorFrame flatXN
def flatFrameQ : Fin 3 → Albert := projectorFrame (flatScale • flatY1)
def flatFrameR : Fin 3 → Albert := projectorFrame (flatScale • witnessZ)
def flatFramePRev : Fin 3 → Albert := projectorFrame witnessX

theorem flatFramePRev_eq_reverse : flatFramePRev = reverseFrame flatFrameP := by
  change projectorFrame witnessX = reverseFrame (projectorFrame flatXN)
  rw [flatXN_eq, projectorFrame_neg_one_smul, reverseFrame_reverseFrame]

private lemma flat_invariants :
    (trace flatXN = 0 ∧ trace witnessX = 0 ∧ trace flatY1 = 0 ∧ trace witnessZ = 0) ∧
    (inner flatXN flatXN = 2 ∧ inner witnessX witnessX = 2 ∧
      inner flatY1 flatY1 = 6 ∧ inner witnessZ witnessZ = 6) ∧
    (newtonCubicNorm flatXN = 0 ∧ newtonCubicNorm witnessX = 0 ∧
      newtonCubicNorm flatY1 = 0 ∧ newtonCubicNorm witnessZ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [trace, flatXN, witnessX, flatY1, witnessZ]
  · norm_num [inner_self_coordinates, flatXN, witnessX, flatY1, witnessZ, octNormSq,
      Quaternion.normSq_def', octScalar, octI, octJL, octL, octK, quatI, quatJ, quatK]
  · norm_num [newtonCubicNorm_coordinates, flatXN, witnessX, flatY1, witnessZ, octNormSq,
      Quaternion.normSq_def', octScalar, octI, octJL, octL, octK, quatI, quatJ, quatK,
      octMul, octConj, octRe, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]
    all_goals (try norm_num [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat])

theorem flatFrameP_frame : Frame flatFrameP :=
  projectorFrame_is_frame flatXN flat_invariants.1.1 flat_invariants.2.1.1 flat_invariants.2.2.1

theorem flatFramePRev_frame : Frame flatFramePRev :=
  projectorFrame_is_frame witnessX flat_invariants.1.2.1 flat_invariants.2.1.2.1 flat_invariants.2.2.2.1

theorem flatFrameQ_frame : Frame flatFrameQ :=
  projectorFrame_is_frame _ (by rw [trace_smul, flat_invariants.1.2.2.1, mul_zero])
    (by rw [inner_smul_left, inner_smul_right, flat_invariants.2.1.2.2.1]; linear_combination 6 * flatScale_sq)
    (by rw [newtonCubicNorm_smul, flat_invariants.2.2.2.2.1, mul_zero])

theorem flatFrameR_frame : Frame flatFrameR :=
  projectorFrame_is_frame _ (by rw [trace_smul, flat_invariants.1.2.2.2, mul_zero])
    (by rw [inner_smul_left, inner_smul_right, flat_invariants.2.1.2.2.2]; linear_combination 6 * flatScale_sq)
    (by rw [newtonCubicNorm_smul, flat_invariants.2.2.2.2.2, mul_zero])

theorem flatFrameP_encoder : encoder flatFrameP = flatXN := projectorFrame_encoder _
theorem flatFramePRev_encoder : encoder flatFramePRev = witnessX := projectorFrame_encoder _
theorem flatFrameQ_encoder : encoder flatFrameQ = flatScale • flatY1 := projectorFrame_encoder _
theorem flatFrameR_encoder : encoder flatFrameR = flatScale • witnessZ := projectorFrame_encoder _

theorem flat_phi :
    phi (encoder flatFrameP) (encoder flatFrameQ) (encoder flatFrameR) = -4 / 27 := by
  rw [flatFrameP_encoder, flatFrameQ_encoder, flatFrameR_encoder, flatXN_eq,
    phi_smul_first, phi_smul_second, phi_smul_third, phi_witnessX_flatY1_witnessZ]
  calc _ = -4 * (flatScale ^ 2) ^ 3 := by ring
    _ = -4 / 27 := by rw [flatScale_sq]; norm_num

theorem flatRev_phi :
    phi (encoder flatFramePRev) (encoder flatFrameQ) (encoder flatFrameR) = 4 / 27 := by
  rw [flatFramePRev_encoder, flatFrameQ_encoder, flatFrameR_encoder,
    phi_smul_second, phi_smul_third, phi_witnessX_flatY1_witnessZ]
  calc _ = 4 * (flatScale ^ 2) ^ 3 := by ring
    _ = 4 / 27 := by rw [flatScale_sq]; norm_num

theorem flat_uniform : UniformLedger flatFrameP flatFrameQ flatFrameR := by
  have hPsec : ∀ i, InComplexSector (flatFrameP i) := fun i =>
    (complexSector_mem_iff _).mp (frame_in_complexSector flatFrameP flatFrameP_frame
      (by rw [flatFrameP_encoder]; simp [InComplexSector, OctInComplex, flatXN]) i)
  have hQsec : ∀ j, InComplexSector (flatFrameQ j) := fun j =>
    (complexSector_mem_iff _).mp (frame_in_complexSector flatFrameQ flatFrameQ_frame
      (by rw [flatFrameQ_encoder]; simp [InComplexSector, OctInComplex, flatY1, octScalar, octI, quatI]) j)
  have hRcp0 : complexProjection witnessZ = 0 := by
    ext <;> simp [complexProjection, complexOct, complexPart, witnessZ, octJL, octL, octK, quatJ, quatK]
  have hRcp2 : complexProjection (jordan witnessZ witnessZ) = (2 : ℝ) • (1 : Albert) := by
    ext <;> norm_num [complexProjection, complexOct, complexPart, witnessZ, unit, octScalar,
      jordan_d0, jordan_d1, jordan_d2, jordan_o01, jordan_o02, jordan_o12, octNormSq,
      Quaternion.normSq_def', octMul, octConj, octJL, octL, octK, quatJ, quatK,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    all_goals (try norm_num [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat])
  have hRcp (k : Fin 3) : complexProjection (flatFrameR k) = (1 / 3 : ℝ) • (1 : Albert) := by
    have hsq : complexProjection (jordan (flatScale • witnessZ) (flatScale • witnessZ)) =
        (2 / 3 : ℝ) • (1 : Albert) := by
      rw [jordan_smul_left, jordan_smul_right, smul_smul, ← pow_two, flatScale_sq,
        complexProjection_smul, hRcp2, smul_smul]; norm_num
    fin_cases k
    · change complexProjection ((1 / 2 : ℝ) • (jordan _ _ - flatScale • witnessZ)) = _
      rw [complexProjection_smul, complexProjection_sub, complexProjection_smul, hsq, hRcp0,
        smul_zero, sub_zero, smul_smul]; norm_num
    · change complexProjection ((1 : Albert) - jordan _ _) = _
      rw [complexProjection_sub, complexProjection_unit, hsq]; module
    · change complexProjection ((1 / 2 : ℝ) • (jordan _ _ + flatScale • witnessZ)) = _
      rw [complexProjection_smul, complexProjection_add, complexProjection_smul, hsq, hRcp0,
        smul_zero, add_zero, smul_smul]; norm_num
  have hJXX : jordan flatXN flatXN = diagonalAlbert 1 0 1 := by
    ext <;> simp [jordan_d0, jordan_d1, jordan_d2, jordan_o01, jordan_o02, jordan_o12,
      flatXN, diagonalAlbert, octNormSq, Quaternion.normSq_def', octMul, octConj]
  have hY2d : (jordan flatY1 flatY1).d0 = 2 ∧ (jordan flatY1 flatY1).d1 = 2 ∧
      (jordan flatY1 flatY1).d2 = 2 := by
    norm_num [jordan_d0, jordan_d1, jordan_d2, flatY1, octNormSq, Quaternion.normSq_def',
      octScalar, octI, quatI]
  have hQd (j : Fin 3) : (flatFrameQ j).d0 = 1 / 3 ∧ (flatFrameQ j).d1 = 1 / 3 ∧
      (flatFrameQ j).d2 = 1 / 3 := by
    let Y := flatScale • flatY1
    have hY0 : Y.d0 = 0 := by simp [Y, flatY1]
    have hY1 : Y.d1 = 0 := by simp [Y, flatY1]
    have hY2 : Y.d2 = 0 := by simp [Y, flatY1]
    have hsq : jordan Y Y = (1 / 3 : ℝ) • jordan flatY1 flatY1 := by
      simp only [Y, jordan_smul_left, jordan_smul_right, smul_smul, ← pow_two, flatScale_sq]
    have hS0 : (jordan Y Y).d0 = 2 / 3 := by rw [hsq, Albert.smul_d0, hY2d.1]; norm_num
    have hS1 : (jordan Y Y).d1 = 2 / 3 := by rw [hsq, Albert.smul_d1, hY2d.2.1]; norm_num
    have hS2 : (jordan Y Y).d2 = 2 / 3 := by rw [hsq, Albert.smul_d2, hY2d.2.2]; norm_num
    match j with
    | 0 => exact ⟨by change ((1 / 2 : ℝ) • (jordan Y Y - Y)).d0 = _; simp [hS0, hY0]; norm_num,
                  by change ((1 / 2 : ℝ) • (jordan Y Y - Y)).d1 = _; simp [hS1, hY1]; norm_num,
                  by change ((1 / 2 : ℝ) • (jordan Y Y - Y)).d2 = _; simp [hS2, hY2]; norm_num⟩
    | 1 => exact ⟨by change ((1 : Albert) - jordan Y Y).d0 = _; simp [hS0]; norm_num,
                  by change ((1 : Albert) - jordan Y Y).d1 = _; simp [hS1]; norm_num,
                  by change ((1 : Albert) - jordan Y Y).d2 = _; simp [hS2]; norm_num⟩
    | 2 => exact ⟨by change ((1 / 2 : ℝ) • (jordan Y Y + Y)).d0 = _; simp [hS0, hY0]; norm_num,
                  by change ((1 / 2 : ℝ) • (jordan Y Y + Y)).d1 = _; simp [hS1, hY1]; norm_num,
                  by change ((1 / 2 : ℝ) • (jordan Y Y + Y)).d2 = _; simp [hS2, hY2]; norm_num⟩
  have hPQ (i j : Fin 3) : inner (flatFrameP i) (flatFrameQ j) = 1 / 3 := by
    have hPi : flatFrameP 0 = diagonalAlbert 0 0 1 ∧ flatFrameP 1 = diagonalAlbert 0 1 0 ∧
        flatFrameP 2 = diagonalAlbert 1 0 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (change _ = diagonalAlbert _ _ _; simp only [flatFrameP, projectorFrame, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hJXX]; ext <;> simp [diagonalAlbert, flatXN] <;> norm_num)
    match i with
    | 0 => rw [hPi.1]; simp [inner_coordinates, diagonalAlbert, octDot_coordinates, (hQd j).2.2]
    | 1 => rw [hPi.2.1]; simp [inner_coordinates, diagonalAlbert, octDot_coordinates, (hQd j).2.1]
    | 2 => rw [hPi.2.2]; simp [inner_coordinates, diagonalAlbert, octDot_coordinates, (hQd j).1]
  intro i j k
  change inner (jordan (flatFrameP i) (flatFrameQ j)) (flatFrameR k) = 1 / 9
  have hv : InComplexSector (jordan (flatFrameP i) (flatFrameQ j)) :=
    complexSector_jordan _ _ (hPsec i) (hQsec j)
  conv_lhs => rw [← complex_hidden_decomposition (flatFrameR k)]
  rw [inner_add_right, ← complexProjection_eq_self _ hv, complex_hidden_orthogonal, add_zero,
    complexProjection_eq_self _ hv, hRcp k, inner_smul_right, inner, jordan_unit_right]
  change (1 / 3 : ℝ) * inner (flatFrameP i) (flatFrameQ j) = 1 / 9
  rw [hPQ i j]; norm_num

theorem flatRev_uniform : UniformLedger flatFramePRev flatFrameQ flatFrameR := by
  rw [flatFramePRev_eq_reverse]; intro i j k
  match i with
  | 0 => exact flat_uniform 2 j k
  | 1 => exact flat_uniform 1 j k
  | 2 => exact flat_uniform 0 j k

theorem uniform_pair_blocks (p q r : Fin 3 → Albert) (hp : Frame p) (hq : Frame q)
    (hr : Frame r) (hu : UniformLedger p q r) (i j : Fin 3) :
    inner (p i) (q j) = 1 / 3 ∧ inner (q i) (r j) = 1 / 3 ∧ inner (r i) (p j) = 1 / 3 :=
  ⟨uniformLedger_pair_overlap p q r hr hu i j,
    uniformLedger_pair_overlap q r p hp (uniformLedger_cyclic p q r hu) i j,
    uniformLedger_pair_overlap r p q hq
      (uniformLedger_cyclic q r p (uniformLedger_cyclic p q r hu)) i j⟩

end
end Glennie.Compact.FlatBase
