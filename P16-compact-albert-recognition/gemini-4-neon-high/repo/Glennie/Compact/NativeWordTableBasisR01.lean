/- Actual native basis realized by the selected 27 Jordan words, verified via
   integer `AlbR` evaluation and division-free Gaussian elimination mod 101. -/
module
public import Glennie.Compact.NativeWordCoordinateBridgeR01
public import Glennie.Compact.Rank20Certificate
public import Glennie.Native.AlgebraLaws
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace Glennie.Compact.NativeWordTableR01
noncomputable section
open Module Glennie Glennie.Compact.Rank20Certificate
open scoped BigOperators Matrix
set_option autoImplicit false

def eval2 : Word → AlbR ℤ
  | .unit => (1, 1, 1, oZero, oZero, oZero)
  | .mark 0 => (-1, 0, 1, oZero, oZero, oZero)
  | .mark 1 => (0, 0, 0, ((1, 0, 0, 0), qZero), ((0, 1, 0, 0), qZero), ((1, 0, 0, 0), qZero))
  | .mark 2 => (0, 0, 0, (qZero, (0, 0, 1, 0)), (qZero, (-1, 0, 0, 0)), ((0, 0, 0, -1), qZero))
  | .mul u v => j2 (eval2 u) (eval2 v)

def depth : Word → ℕ
  | .unit => 0
  | .mark _ => 0
  | .mul u v => depth u + depth v + 1

private theorem liftA_eval2 (w : Word) :
    liftA (Int.castRingHom ℝ) (eval2 w) = ((2 : ℝ) ^ depth w) • nativeEval w := by
  induction w with
  | unit => ext <;> simp [eval2, depth, liftA, liftO, liftQ, oZero, qZero, nativeEval, eval]
  | mark i =>
    fin_cases i <;>
      ext <;>
      simp [eval2, depth, liftA, liftO, liftQ, oZero, qZero, nativeEval, eval, marks,
        witnessX, witnessY, witnessZ, octScalar, octI, octK, octL, octJL, quatI, quatJ, quatK]
  | mul u v ihu ihv =>
    simp only [eval2, liftA_j2, ihu, ihv, depth, nativeEval, eval,
      jordan_smul_left, jordan_smul_right, smul_smul]
    congr 1; ring

def wordMatZ : Matrix (Fin 27) (Fin 27) ℤ := fun i j => coordsR (eval2 (words j)) i

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private theorem wordMatZ_det_ne_zero : wordMatZ.det ≠ 0 := by
  intro h
  have h1 : (wordMatZ.map (Int.castRingHom (ZMod 101))).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  exact det_ne_zero_of_gauss_matrix _ (by decide +kernel) h1

def wordMatR : Matrix (Fin 27) (Fin 27) ℝ := wordMatZ.map (Int.castRingHom ℝ)

private theorem wordMatR_isUnit : IsUnit wordMatR.det := by
  rw [isUnit_iff_ne_zero, show wordMatR.det = (wordMatZ.det : ℝ) from by
    simpa [wordMatR] using ((Int.castRingHom ℝ).map_det wordMatZ).symm]
  exact_mod_cast wordMatZ_det_ne_zero

def wordSynth : (Fin 27 → ℝ) ≃ₗ[ℝ] (Fin 27 → ℝ) where
  toFun c := wordMatR *ᵥ fun j => c j / (2 : ℝ) ^ depth (words j)
  invFun v := fun j => (2 : ℝ) ^ depth (words j) * (wordMatR⁻¹ *ᵥ v) j
  map_add' x y := by
    change wordMatR *ᵥ (fun j => (x j + y j) / (2 : ℝ) ^ depth (words j)) =
      (wordMatR *ᵥ fun j => x j / (2 : ℝ) ^ depth (words j)) +
      (wordMatR *ᵥ fun j => y j / (2 : ℝ) ^ depth (words j))
    rw [← Matrix.mulVec_add]; congr 1; funext j; simp [Pi.add_apply]; ring
  map_smul' r x := by
    change wordMatR *ᵥ (fun j => (r * x j) / (2 : ℝ) ^ depth (words j)) =
      r • (wordMatR *ᵥ fun j => x j / (2 : ℝ) ^ depth (words j))
    rw [← Matrix.mulVec_smul]; congr 1; funext j; simp [Pi.smul_apply]; ring
  left_inv c := by
    funext j
    dsimp only
    have hinv := Matrix.nonsing_inv_mul wordMatR wordMatR_isUnit
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have h2 : (2 : ℝ) ^ depth (words j) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  right_inv v := by
    dsimp only
    have hinv := Matrix.mul_nonsing_inv wordMatR wordMatR_isUnit
    have heq : (fun j => ((2 : ℝ) ^ depth (words j) * (wordMatR⁻¹ *ᵥ v) j) /
        (2 : ℝ) ^ depth (words j)) = wordMatR⁻¹ *ᵥ v := by
      funext j; have h2 : (2 : ℝ) ^ depth (words j) ≠ 0 := pow_ne_zero _ (by norm_num); field_simp
    rw [heq, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

def wordBasis : Basis (Fin 27) ℝ Albert :=
  Basis.ofEquivFun (coord27.trans wordSynth.symm)

theorem wordBasis_eq_nativeWords (i : Fin 27) : wordBasis i = nativeWords i := by
  apply coord27.injective
  have hb : wordBasis i = (coord27.trans wordSynth.symm).symm (Pi.single i 1) :=
    congrFun (Basis.coe_ofEquivFun _) i
  rw [hb]
  change coord27 (coord27.symm (wordSynth (Pi.single i 1))) = _
  rw [coord27.apply_symm_apply]
  ext k
  change (wordMatR *ᵥ fun j => (Pi.single i (1 : ℝ) : Fin 27 → ℝ) j / (2 : ℝ) ^ depth (words j)) k = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    have hc : wordMatR k i = coord27 (((2 : ℝ) ^ depth (words i)) • nativeWords i) k := by
      rw [show wordMatR k i = (Int.castRingHom ℝ) (coordsR (eval2 (words i)) k) from rfl,
        ← coord27_liftA, liftA_eval2]; rfl
    rw [hc, map_smul, Pi.smul_apply, smul_eq_mul]
    have h2 : (2 : ℝ) ^ depth (words i) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem nativeWords_linearIndependent : LinearIndependent ℝ nativeWords := by
  rw [show nativeWords = wordBasis from (funext wordBasis_eq_nativeWords).symm]
  exact wordBasis.linearIndependent

theorem nativeWords_span : Submodule.span ℝ (Set.range nativeWords) = ⊤ := by
  rw [show nativeWords = wordBasis from (funext wordBasis_eq_nativeWords).symm]
  exact wordBasis.span_eq

end
end Glennie.Compact.NativeWordTableR01
