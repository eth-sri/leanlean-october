/- Rank-20 nonsingularity of the flat-base Jacobian, proved directly via polymorphic
   `AlbR` evaluation and division-free Gaussian elimination mod 13. -/
module

public import Glennie.Compact.FlatBase
public import Glennie.Compact.Rank20Reduction

@[expose] public section

namespace Glennie.Compact.NativeFlatRank20

open Glennie Glennie.Compact.FlatBase Glennie.Compact.FlowFamily
open Glennie.Compact.NativeDictionary Glennie.Compact.Rank20Certificate

noncomputable section
set_option autoImplicit false

section Poly
variable (R : Type*) [CommRing R]

private def flat6R (s : R) : Fin 3 → Fin 3 → AlbR R :=
  ![![(0, 0, 6, oZero, oZero, oZero),
      (0, 6, 0, oZero, oZero, oZero),
      (6, 0, 0, oZero, oZero, oZero)],
    ![(2, 2, 2, ((-s, -1, 0, 0), qZero), ((1, s, 0, 0), qZero), ((-s, -1, 0, 0), qZero)),
      (2, 2, 2, ((0, 2, 0, 0), qZero), ((-2, 0, 0, 0), qZero), ((0, 2, 0, 0), qZero)),
      (2, 2, 2, ((s, -1, 0, 0), qZero), ((1, -s, 0, 0), qZero), ((s, -1, 0, 0), qZero))],
    ![(2, 2, 2, (qZero, (0, 0, -s, 1)), (qZero, (s, 1, 0, 0)), ((0, 0, -1, s), qZero)),
      (2, 2, 2, (qZero, (0, 0, 0, -2)), (qZero, (0, -2, 0, 0)), ((0, 0, 2, 0), qZero)),
      (2, 2, 2, (qZero, (0, 0, s, 1)), (qZero, (-s, 1, 0, 0)), ((0, 0, -1, -s), qZero))]]

private def extUnitR (m : Fin 27) : AlbR R :=
  let u : Fin 27 → R := fun i => if i = m then 1 else 0
  let a : Fin 26 → R := fun i => u i.succ
  (u 0 + a 0 + a 1, u 0 - a 0 + a 1, u 0 - 2 * a 1,
   ((a 2, a 3, -a 12, -a 13), (-a 18, -a 19, -a 24, a 25)),
   ((a 4, a 5, a 10, a 11), (a 16, a 17, a 22, -a 23)),
   ((a 6, a 7, -a 8, -a 9), (-a 14, -a 15, -a 20, a 21)))

/-- Fast `j2 (1, -1, 0, 0, 0, 0) x`. -/
private def j2U1 (x : AlbR R) : AlbR R :=
  (2 * x.1, -2 * x.2.1, 0, oZero, x.2.2.2.2.1, oSmul (-1) x.2.2.2.2.2)

/-- Fast `aTr (j2 x y) = 2 * inner x y`. -/
private def in2 (x y : AlbR R) : R :=
  2 * (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 +
    2 * (oDot x.2.2.2.1 y.2.2.2.1 + oDot x.2.2.2.2.1 y.2.2.2.2.1 + oDot x.2.2.2.2.2 y.2.2.2.2.2))

private def innerDer4U1 (b x : AlbR R) : AlbR R :=
  aSub (j2U1 R (j2 b x)) (j2 b (j2U1 R x))

private def jacR (s : R) : Matrix (Fin 20) (Fin 20) R := fun r n =>
  let i := (rowIndex r).1; let j := (rowIndex r).2.1; let l := (rowIndex r).2.2
  let d := innerDer4U1 R (extUnitR R (partnerIndex n))
  if contextIndex n = 0 then
    in2 R (d (flat6R R s 0 i)) (j2 (flat6R R s 1 j) (flat6R R s 2 l))
  else
    in2 R (d (flat6R R s 1 j)) (j2 (flat6R R s 0 i) (flat6R R s 2 l))

end Poly

private theorem mapA_flat6R {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (s : R)
    (a i : Fin 3) : mapA g (flat6R R s a i) = flat6R S (g s) a i := by
  fin_cases a <;> fin_cases i <;>
    simp [flat6R, mapA, mapO, mapQ, oZero, qZero, map_neg, map_ofNat]

private theorem mapA_extUnitR {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (m : Fin 27) :
    mapA g (extUnitR R m) = extUnitR S m := by
  have hu (i : Fin 27) : g (if i = m then (1 : R) else 0) = if i = m then (1 : S) else 0 := by
    split_ifs <;> simp
  simp only [extUnitR, mapA, mapO, mapQ, map_add, map_sub, map_neg, map_mul, map_ofNat, hu]

private theorem mapA_j2U1 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (x : AlbR R) :
    mapA g (j2U1 R x) = j2U1 S (mapA g x) := by
  simp [j2U1, mapA, mapO, mapQ, oZero, qZero, oSmul, qSmul, map_neg, map_mul, map_ofNat]

private theorem map_in2 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (x y : AlbR R) :
    g (in2 R x y) = in2 S (mapA g x) (mapA g y) := by
  simp [in2, mapA, mapO, mapQ, oDot, qDot, map_add, map_mul, map_ofNat]

private theorem map_jacR {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (s : R) :
    (jacR R s).map g = jacR S (g s) := by
  ext r n
  simp only [Matrix.map_apply, jacR]
  split_ifs <;>
    simp only [map_in2, mapA_j2, innerDer4U1, mapA_sub, mapA_j2U1, mapA_flat6R, mapA_extUnitR]

private def sq3 : Z3 := ⟨0, 1⟩

private theorem liftR_sq3_div : liftR sq3 = 3 * flatScale := by
  have hsq : liftR sq3 = Real.sqrt 3 := by simp [liftR, liftZ3, sq3]
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [hsq, flatScale]; field_simp [h3]
  exact Real.sq_sqrt (by norm_num)

set_option maxHeartbeats 600000 in
private theorem liftA_flat6Z3 (a i : Fin 3) :
    liftA liftR (flat6R Z3 sq3 a i) = (6 : ℝ) • (![flatFrameP, flatFrameQ, flatFrameR] a i) := by
  have hs : flatScale * flatScale = 1 / 3 := by simpa [sq] using flatScale_sq
  have hP2 : jordan flatXN flatXN = ⟨1, 0, 1, 0, 0, 0⟩ := by
    ext <;> simp [flatXN, jordan_d0, jordan_d1, jordan_d2, jordan_o01, jordan_o02, jordan_o12,
      octNormSq, Quaternion.normSq_def', octMul, octConj]
  have hQ2 : jordan flatY1 flatY1 =
      ⟨2, 2, 2, (⟨0, -1, 0, 0⟩, 0), (⟨1, 0, 0, 0⟩, 0), (⟨0, -1, 0, 0⟩, 0)⟩ := by
    ext <;> simp [flatY1, octScalar, octI, quatI, jordan_d0, jordan_d1, jordan_d2,
      jordan_o01, jordan_o02, jordan_o12, octNormSq, Quaternion.normSq_def', octMul, octConj] <;>
      norm_num
  have hR2 : jordan witnessZ witnessZ =
      ⟨2, 2, 2, (0, ⟨0, 0, 0, 1⟩), (0, ⟨0, 1, 0, 0⟩), (⟨0, 0, -1, 0⟩, 0)⟩ := by
    ext <;> simp [witnessZ, octJL, octL, octK, quatJ, quatK, jordan_d0, jordan_d1, jordan_d2,
      jordan_o01, jordan_o02, jordan_o12, octNormSq, Quaternion.normSq_def', octMul, octConj] <;>
      norm_num
  have hQs : jordan (flatScale • flatY1) (flatScale • flatY1) = (1 / 3 : ℝ) • jordan flatY1 flatY1 := by
    rw [jordan_smul_left, jordan_smul_right, smul_smul, hs]
  have hRs : jordan (flatScale • witnessZ) (flatScale • witnessZ) = (1 / 3 : ℝ) • jordan witnessZ witnessZ := by
    rw [jordan_smul_left, jordan_smul_right, smul_smul, hs]
  fin_cases a <;> fin_cases i <;>
    simp only [flat6R, flatFrameP, flatFrameQ, flatFrameR, projectorFrame, hP2, hQs, hRs, hQ2, hR2] <;>
    ext <;>
    simp [liftA, liftO, liftQ, oZero, qZero, liftR_sq3_div, map_ofNat,
      flatXN, flatY1, witnessZ, octScalar, octI, octK, octL, octJL, quatI, quatJ, quatK] <;>
    ring

private theorem liftA_extUnitZ3 (m : Fin 27) :
    liftA liftR (extUnitR Z3 m) = extDecode (extUnit m) := by
  have h1 (i : Fin 27) : liftR (if i = m then (1 : Z3) else 0) = extUnit m i := by
    simp only [extUnit]; split_ifs <;> simp
  have h2 : liftR (if (2 : Fin 27) = m then (2 : Z3) else 0) = 2 * extUnit m 2 := by
    simp only [extUnit]; split_ifs <;> simp [map_ofNat]
  ext <;> simp [liftA, liftO, liftQ, extUnitR, extDecode, extDecode0, extTail, h1, h2,
    map_add, map_sub, map_neg] <;> ring

private theorem liftA_j2U1 (x : AlbR Z3) :
    liftA liftR (j2U1 Z3 x) = (2 : ℝ) • jordan (extDecode (extUnit 1)) (liftA liftR x) := by
  have hu1 : extDecode (extUnit 1) = ⟨1, -1, 0, 0, 0, 0⟩ := by
    ext <;> simp [extDecode, extDecode0, extTail, extUnit]
  rw [hu1]
  ext <;> simp [j2U1, liftA, liftO, liftQ, oZero, qZero, oSmul, qSmul,
    jordan_d0, jordan_d1, jordan_d2, jordan_o01, jordan_o02, jordan_o12,
    octDot_coordinates, octMul, octConj, map_neg, map_mul, map_ofNat]

private theorem lift_in2 (x y : AlbR Z3) :
    liftR (in2 Z3 x y) = 2 * inner (liftA liftR x) (liftA liftR y) := by
  simp [in2, liftA, liftO, liftQ, oDot, qDot, inner_coordinates, octDot_coordinates,
    map_add, map_mul, map_ofNat]; ring

private theorem liftR_jacZ3 (r n : Fin 20) :
    liftR (jacR Z3 sq3 r n) = 3456 * jacobianEntry ![flatFrameP, flatFrameQ, flatFrameR] r n := by
  have hctx : contextIndex n = 0 ∨ contextIndex n = 1 := by fin_cases n <;> simp [contextIndex]
  have hdir (x : AlbR Z3) :
      liftA liftR (innerDer4U1 Z3 (extUnitR Z3 (partnerIndex n)) x) =
        (4 : ℝ) • direction n (liftA liftR x) := by
    rw [innerDer4U1, liftA_sub, liftA_j2U1, liftA_j2, liftA_j2, liftA_j2U1, liftA_extUnitZ3,
      jordan_smul_right, jordan_smul_right, smul_smul, smul_smul, ← smul_sub]
    norm_num
    rw [direction, Glennie.Compact.innerDerLinear_apply, Glennie.Compact.innerDer]
  have hAssoc (a b c : Albert) : trace (jordan (jordan a b) c) = inner a (jordan b c) :=
    inner_jordan_associative a b c
  rcases hctx with h0 | h1
  · have hjeq : jacobianEntry ![flatFrameP, flatFrameQ, flatFrameR] r n =
        inner (direction n (![flatFrameP, flatFrameQ, flatFrameR] 0 (rowIndex r).1))
          (jordan (![flatFrameP, flatFrameQ, flatFrameR] 1 (rowIndex r).2.1)
            (![flatFrameP, flatFrameQ, flatFrameR] 2 (rowIndex r).2.2)) := by
      simp only [jacobianEntry, atomTangent, h0, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, jordan_zero_left, jordan_zero_right, add_zero,
        hAssoc]
    simp only [jacR, h0, ↓reduceIte, lift_in2, liftA_j2, hdir, liftA_flat6Z3,
      map_smul, jordan_smul_left, jordan_smul_right, inner_smul_left, inner_smul_right, hjeq]
    ring
  · have hjeq : jacobianEntry ![flatFrameP, flatFrameQ, flatFrameR] r n =
        inner (direction n (![flatFrameP, flatFrameQ, flatFrameR] 1 (rowIndex r).2.1))
          (jordan (![flatFrameP, flatFrameQ, flatFrameR] 0 (rowIndex r).1)
            (![flatFrameP, flatFrameQ, flatFrameR] 2 (rowIndex r).2.2)) := by
      simp only [jacobianEntry, atomTangent, h1, show (0 : Fin 3) ≠ 1 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, jordan_zero_left, jordan_zero_right,
        zero_add, add_zero]
      rw [jordan_comm (![flatFrameP, flatFrameQ, flatFrameR] 0 _), hAssoc]
    simp only [jacR, h1, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, lift_in2, liftA_j2, hdir,
      liftA_flat6Z3, map_smul, jordan_smul_left, jordan_smul_right, inner_smul_left,
      inner_smul_right, hjeq]
    ring

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private def phi13 : Z3 →+* ZMod 13 := liftZ3 (4 : ZMod 13) (by decide)

/-- Precomputed 20x20 matrix over `ZMod 13` so each tangent & pair is evaluated once. -/
private def jac13Rows : List (List (ZMod 13)) :=
  let f := flat6R (ZMod 13) 4
  let d0 : List (List (AlbR (ZMod 13))) :=
    List.ofFn fun n : Fin 20 => List.ofFn fun i : Fin 3 =>
      innerDer4U1 (ZMod 13) (extUnitR (ZMod 13) (partnerIndex n)) (f 0 i)
  let d1 : List (List (AlbR (ZMod 13))) :=
    List.ofFn fun n : Fin 20 => List.ofFn fun j : Fin 3 =>
      innerDer4U1 (ZMod 13) (extUnitR (ZMod 13) (partnerIndex n)) (f 1 j)
  let p12 : List (List (AlbR (ZMod 13))) :=
    List.ofFn fun j : Fin 3 => List.ofFn fun l : Fin 3 => j2 (f 1 j) (f 2 l)
  let p02 : List (List (AlbR (ZMod 13))) :=
    List.ofFn fun i : Fin 3 => List.ofFn fun l : Fin 3 => j2 (f 0 i) (f 2 l)
  List.ofFn fun r : Fin 20 => List.ofFn fun n : Fin 20 =>
    let i := (rowIndex r).1; let j := (rowIndex r).2.1; let l := (rowIndex r).2.2
    if contextIndex n = 0 then
      in2 (ZMod 13) ((d0.getD n.1 []).getD i.1 aZero) ((p12.getD j.1 []).getD l.1 aZero)
    else
      in2 (ZMod 13) ((d1.getD n.1 []).getD j.1 aZero) ((p02.getD i.1 []).getD l.1 aZero)

private theorem jac13Rows_eq :
    jac13Rows = List.ofFn fun r : Fin 20 => List.ofFn fun n : Fin 20 => jacR (ZMod 13) 4 r n := by
  dsimp only [jac13Rows]
  refine congrArg List.ofFn (funext fun r => congrArg List.ofFn (funext fun n => ?_))
  have hget {α : Type} {k : ℕ} (g : Fin k → α) (x : Fin k) (d : α) :
      (List.ofFn g).getD x.1 d = g x := by simp [List.getD_eq_getElem?_getD]
  simp only [jacR]; split_ifs <;> simp only [hget]

set_option maxHeartbeats 1000000 in
private theorem det_jacZ3_ne_zero : (jacR Z3 sq3).det ≠ 0 := by
  intro h
  have h1 : (jacR (ZMod 13) 4).det = 0 := by
    have hphi : phi13 sq3 = 4 := by simp [phi13, liftZ3, sq3]
    rw [← hphi, ← map_jacR phi13 sq3, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  have hg : gaussNonzero 20 jac13Rows = true := by decide +kernel
  rw [jac13Rows_eq] at hg
  exact det_ne_zero_of_gauss_matrix _ hg h1

theorem native_rank20_strict_with_inverse :
    ∃ e : (Fin 20 → ℝ) ≃L[ℝ] (Fin 20 → ℝ),
      (e : (Fin 20 → ℝ) →L[ℝ] (Fin 20 → ℝ)) =
        rowLedgerDeriv ![flatFrameP, flatFrameQ, flatFrameR] ∧
      HasStrictFDerivAt (rowLedger ![flatFrameP, flatFrameQ, flatFrameR])
        (e : (Fin 20 → ℝ) →L[ℝ] (Fin 20 → ℝ)) 0 ∧
      (∀ x : Fin 20 → ℝ,
        e.symm (rowLedgerDeriv ![flatFrameP, flatFrameQ, flatFrameR] x) = x) ∧
      (∀ y : Fin 20 → ℝ,
        rowLedgerDeriv ![flatFrameP, flatFrameQ, flatFrameR] (e.symm y) = y) := by
  have hdet : (Matrix.of (jacobianEntry ![flatFrameP, flatFrameQ, flatFrameR])).det ≠ 0 := by
    have hmat : (jacR Z3 sq3).map liftR =
        (3456 : ℝ) • Matrix.of (jacobianEntry ![flatFrameP, flatFrameQ, flatFrameR]) := by
      ext r n; simpa [smul_eq_mul] using liftR_jacZ3 r n
    have hl : ((jacR Z3 sq3).map liftR).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact fun h0 => det_jacZ3_ne_zero (liftR_injective (h0.trans (map_zero liftR).symm))
    rw [hmat, Matrix.det_smul] at hl
    exact right_ne_zero_of_mul hl
  obtain ⟨e, he⟩ := Glennie.Compact.Rank20.exists_equiv_of_det_ne_zero
    ![flatFrameP, flatFrameQ, flatFrameR] hdet
  refine ⟨e, he, Glennie.Compact.Rank20.hasStrictFDerivAt_rowLedger_of_equiv _ e he, ?_, ?_⟩
  · intro x; rw [← he]; exact e.symm_apply_apply x
  · intro y; rw [← he]; exact e.apply_symm_apply y

end
end Glennie.Compact.NativeFlatRank20
