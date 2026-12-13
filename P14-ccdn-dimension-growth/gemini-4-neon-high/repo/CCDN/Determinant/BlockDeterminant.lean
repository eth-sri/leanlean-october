/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FreeModule.PID
import CCDN.ForMathlib.Matrix

@[expose] public section

open Matrix Module Finset

theorem Matrix.det_mul_eq_sum_det_submatrix {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]
    {m : ℕ} (A : Matrix (Fin m) ι R) (B : Matrix ι (Fin m) R) :
    (A * B).det = ∑ c : Fin m ↪o ι, (A.submatrix id c).det * (B.submatrix c id).det := by
  let b := Pi.basisFun R ι
  let eb := b.exteriorPower m
  have hdual (x y : ι → R) : b.toDual x y = x ⬝ᵥ y := by
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]
    simp only [map_smul, Basis.toDual_apply_left, Pi.basisFun_repr, smul_eq_mul, dotProduct, b]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hpair (x y : ⋀[R]^m (ι → R)) :
      exteriorPower.pairingDual R (ι → R) m (exteriorPower.map m b.toDual x) y =
        ∑ s, eb.repr x s * eb.repr y s := by
    conv_lhs => rw [← eb.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun s _ => congrArg (_ * ·) ?_
    rw [exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
      show b.toDual ∘ b = b.coord from funext (Basis.coe_toDual_self b), exteriorPower.basis_repr_apply]; rfl
  have hlhs : (A * B).det = exteriorPower.pairingDual R (ι → R) m
      (exteriorPower.map m b.toDual (exteriorPower.ιMulti R m A.row)) (exteriorPower.ιMulti R m Bᵀ.row) := by
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti, ← det_transpose (A * B)]
    congr 1; ext i j; simp [mul_apply, hdual, dotProduct]
  rw [hlhs, hpair, ← Equiv.sum_comp Set.powersetCard.ofFinEmbEquiv]
  refine sum_congr rfl fun c _ => ?_
  have hrep (M : Matrix (Fin m) ι R) :
      eb.repr (exteriorPower.ιMulti R m M.row) (Set.powersetCard.ofFinEmbEquiv c) = (M.submatrix id c).det := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
    congr 1; ext i j; simp [b, Equiv.symm_apply_apply]
  rw [hrep A, hrep Bᵀ, ← det_transpose (B.submatrix c id), transpose_submatrix]

noncomputable def Int.Matrix.minorGcd {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
    (A : Matrix (Fin m) ι ℤ) : ℤ :=
  (univ : Finset (Fin m ↪o ι)).gcd fun c => (A.submatrix id c).det

lemma Int.Matrix.minorGcd_nonneg {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
    (A : Matrix (Fin m) ι ℤ) : 0 ≤ minorGcd A := by
  rw [minorGcd, ← Finset.normalize_gcd, ← Int.abs_eq_normalize]; exact abs_nonneg _

lemma Int.Matrix.det_mul_transpose_ne_zero_of_linearIndependent_row {ι : Type*} [Fintype ι] {m : ℕ}
    (A : Matrix (Fin m) ι ℤ) (h : LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row) :
    (A * Aᵀ).det ≠ 0 := fun h0 => by
  let AQ := A.map ((↑) : ℤ → ℚ)
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.mpr (show (AQ * AQᵀ).det = 0 by
    have := congrArg (Int.castRingHom ℚ) h0
    rw [RingHom.map_det, map_zero] at this
    exact (congrArg det (Matrix.ext fun i j => by simp [AQ, mul_apply])).symm.trans this)
  have hdot : (AQᵀ *ᵥ v) ⬝ᵥ (AQᵀ *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hAv, zero_dotProduct]
  have hATv : AQᵀ *ᵥ v = 0 := funext fun j => mul_self_eq_zero.mp <|
    (sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg ((AQᵀ *ᵥ v) k)).mp hdot j (mem_univ j)
  exact hv <| funext <| Fintype.linearIndependent_iff.mp h v <| funext fun j => by
    simpa [AQ, mulVec, dotProduct, mul_comm] using congrFun hATv j

theorem Int.Matrix.one_le_minorGcd {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
    {A : Matrix (Fin m) ι ℤ} (h : LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row) :
    1 ≤ minorGcd A := by
  have := minorGcd_nonneg A; by_contra hlt; have h0 : minorGcd A = 0 := by omega
  apply det_mul_transpose_ne_zero_of_linearIndependent_row A h
  rw [det_mul_eq_sum_det_submatrix]
  exact sum_eq_zero fun c _ => by
    have hc : (A.submatrix id c).det = 0 := zero_dvd_iff.mp (h0 ▸ gcd_dvd (mem_univ c))
    simp [hc]

theorem Int.Matrix.minorGcd_sq_mul_det_kernel_gram {s k N : ℕ} (hN : s + k = N)
    (A : Matrix (Fin s) (Fin N) ℤ) (B : Matrix (Fin N) (Fin k) ℤ)
    (hA : LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row)
    (hAB : A * B = 0)
    (hker : ∀ v : Fin N → ℤ, A *ᵥ v = 0 → ∃ w : Fin k → ℤ, B *ᵥ w = v) :
    (minorGcd A) ^ 2 * (Bᵀ * B).det = (A * Aᵀ).det := by
  classical
  let L := LinearMap.range Aᵀ.mulVecLin
  have hLspan : L = Submodule.span ℤ (Set.range A.row) := range_mulVecLin _
  have hAint : LinearIndependent ℤ A.row := Fintype.linearIndependent_iff.mpr fun g hg i =>
    Int.cast_injective <| Fintype.linearIndependent_iff.mp hA (fun i => (g i : ℚ))
      (funext fun j => by simpa [Finset.sum_apply] using congrArg ((↑) : ℤ → ℚ) (congrFun hg j)) i
  obtain ⟨r, snf⟩ := L.smithNormalForm (Pi.basisFun ℤ (Fin N))
  have hrs : r = s := by
    have h1 := finrank_eq_card_basis snf.bN
    have h2 := finrank_eq_card_basis ((Basis.span hAint).map (LinearEquiv.ofEq _ _ hLspan.symm))
    simp only [Fintype.card_fin] at h1 h2; omega
  subst r
  have hcard : Fintype.card {x : Fin N // x ∉ Set.range snf.f} = k := by
    have := Fintype.card_subtype_compl (· ∈ Set.range snf.f)
    rw [Fintype.card_fin, Set.card_range_of_injective snf.f.injective, Fintype.card_fin] at this; omega
  let e : Fin s ⊕ Fin k ≃ Fin N :=
    (Equiv.sumCongr (Equiv.ofInjective snf.f snf.f.injective) (Fintype.equivFinOfCardEq hcard).symm).trans
      (Equiv.Set.sumCompl (Set.range snf.f))
  let bQ := snf.bM.reindex e.symm
  let Q : Matrix (Fin s ⊕ Fin k) (Fin N) ℤ := fun i j => bQ i j
  let Qinv : Matrix (Fin N) (Fin s ⊕ Fin k) ℤ := fun j i => bQ.repr (Pi.single j 1) i
  have hQQinv : Q * Qinv = 1 := Matrix.ext fun i l => by
    have hsum : ∑ j : Fin N, bQ i j • Pi.single j (1 : ℤ) = bQ i := funext fun t => by simp [Finset.sum_apply, Pi.single_apply]
    have h1 : (Q * Qinv) i l = bQ.repr (∑ j, bQ i j • Pi.single j (1 : ℤ)) l := by
      show ∑ j, bQ i j * bQ.repr (Pi.single j 1) l = _
      rw [map_sum]; simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [h1, hsum]; simp [one_apply, Finsupp.single_apply]
  have hQinvQ : Qinv * Q = 1 := Matrix.ext fun j₁ j₂ => by
    have h1 : (Qinv * Q) j₁ j₂ = (∑ i, bQ.repr (Pi.single j₁ 1) i • bQ i) j₂ := by
      show ∑ i, bQ.repr (Pi.single j₁ 1) i * bQ i j₂ = _; simp [Finset.sum_apply]
    rw [h1, bQ.sum_repr]; simp [one_apply, Pi.single_apply, eq_comm]
  let A₀ : Matrix (Fin s) (Fin N) ℤ := fun i => Q (Sum.inl i)
  let C₀ : Matrix (Fin k) (Fin N) ℤ := fun l => Q (Sum.inr l)
  let D₀ : Matrix (Fin N) (Fin s) ℤ := fun j i => Qinv j (Sum.inl i)
  let B₀ : Matrix (Fin N) (Fin k) ℤ := fun j l => Qinv j (Sum.inr l)
  have hA₀D₀ : A₀ * D₀ = 1 := Matrix.ext fun i l => (congrFun (congrFun hQQinv (.inl i)) (.inl l)).trans (by simp [one_apply])
  have hA₀B₀ : A₀ * B₀ = 0 := Matrix.ext fun i l => (congrFun (congrFun hQQinv (.inl i)) (.inr l)).trans (by simp)
  have hC₀B₀ : C₀ * B₀ = 1 := Matrix.ext fun i l => (congrFun (congrFun hQQinv (.inr i)) (.inr l)).trans (by simp [one_apply])
  have hsplit : D₀ * A₀ + B₀ * C₀ = 1 := Matrix.ext fun j₁ j₂ => by
    have := congrFun (congrFun hQinvQ j₁) j₂; rwa [mul_apply, Fintype.sum_sum_type] at this
  have hAB₀ : A * B₀ = 0 := Matrix.ext fun i l => by
    have hiL : A.row i ∈ L := hLspan ▸ Submodule.subset_span ⟨i, rfl⟩
    change A.row i ⬝ᵥ B₀.col l = 0
    rw [show A.row i = ∑ t, snf.bN.repr ⟨A.row i, hiL⟩ t • (snf.bN t : Fin N → ℤ) by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val (snf.bN.sum_repr ⟨A.row i, hiL⟩).symm,
      sum_dotProduct]
    refine sum_eq_zero fun t _ => ?_
    rw [smul_dotProduct, snf.snf t, smul_dotProduct,
      show snf.bM (snf.f t) = A₀.row t from funext fun j => by simp [A₀, Q, bQ, e]; rfl,
      show A₀.row t ⬝ᵥ B₀.col l = 0 from congrFun (congrFun hA₀B₀ t) l]; simp
  let U := A * D₀
  have hAU : A = U * A₀ := by
    rw [← Matrix.mul_one A, ← hsplit, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB₀, Matrix.zero_mul, add_zero]
  have hgcdA₀ : minorGcd A₀ = 1 := Int.eq_one_of_dvd_one (minorGcd_nonneg A₀) <| by
    have h1 : (A₀ * D₀).det = 1 := by rw [hA₀D₀, det_one]
    rw [← h1, det_mul_eq_sum_det_submatrix]
    exact dvd_sum fun c _ => dvd_mul_of_dvd_left (gcd_dvd (mem_univ c))
  have hgcdA : minorGcd A = |U.det| := by
    rw [minorGcd, show (fun c : Fin s ↪o Fin N => (A.submatrix id c).det) =
      fun (c : Fin s ↪o Fin N) => U.det * (A₀.submatrix id c).det from funext fun c => by rw [hAU]; exact det_mul U (A₀.submatrix id c),
      Finset.gcd_mul_left, ← minorGcd, hgcdA₀, mul_one, ← Int.abs_eq_normalize]
  have hUdet : U.det ≠ 0 := fun h0 => by have := one_le_minorGcd hA; rw [hgcdA, h0, abs_zero] at this; omega
  have hA₀B : A₀ * B = 0 := Matrix.ext fun i j => by
    have hadj := congrArg (U.adjugate * ·) (show U * (A₀ * B) = 0 by rw [← Matrix.mul_assoc, ← hAU, hAB])
    rw [← Matrix.mul_assoc, adjugate_mul, smul_mul, Matrix.one_mul, Matrix.mul_zero] at hadj
    exact (mul_eq_zero.mp (congrFun (congrFun hadj i) j)).resolve_left hUdet
  let V := C₀ * B
  have hBV : B = B₀ * V := by
    rw [← Matrix.one_mul B, ← hsplit, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hA₀B, Matrix.mul_zero, zero_add]
  choose Wcol hWcol using fun l => hker (B₀.col l) (funext fun i => congrFun (congrFun hAB₀ i) l)
  let W : Matrix (Fin k) (Fin k) ℤ := fun i j => Wcol j i
  have hVW : V * W = 1 := by
    rw [← Matrix.one_mul (V * W), ← hC₀B₀]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B₀ V W, ← hBV, show B * W = B₀ from Matrix.ext fun i j => congrFun (hWcol j) i, hC₀B₀]
  have hsq1 {a b : ℤ} (h : a * b = 1) : a ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨b, h⟩) with rfl | rfl <;> decide
  have hVsq : V.det ^ 2 = 1 := hsq1 (by rw [← det_mul, hVW, det_one])
  let M : Matrix (Fin s ⊕ Fin k) (Fin N) ℤ := Sum.elim A₀ B₀ᵀ
  let M' := M.submatrix id e
  let Qinv' := Qinv.submatrix e id
  have hQinv_sq : Qinv'.det ^ 2 = 1 := hsq1 <| by
    rw [mul_comm, ← det_mul, show Q.submatrix id e * Qinv' = 1 from Matrix.ext fun i j =>
      (Equiv.sum_comp e (fun t => Q i t * Qinv t j)).trans (congrFun (congrFun hQQinv i) j), det_one]
  have hMMt : M' * M'ᵀ = fromBlocks (A₀ * A₀ᵀ) 0 0 (B₀ᵀ * B₀) := Matrix.ext fun i j => by
    rw [show (M' * M'ᵀ) i j = ∑ t, M i t * M j t from Equiv.sum_comp e (fun t => M i t * M j t)]
    cases i <;> cases j
    · rfl
    · exact congrFun (congrFun hA₀B₀ _) _
    · exact (sum_congr rfl fun _ _ => mul_comm _ _).trans (congrFun (congrFun hA₀B₀ _) _)
    · rfl
  have hMQinv : M' * Qinv' = fromBlocks 1 0 (B₀ᵀ * D₀) (B₀ᵀ * B₀) := Matrix.ext fun i j => by
    rw [show (M' * Qinv') i j = ∑ t, M i t * Qinv t j from Equiv.sum_comp e (fun t => M i t * Qinv t j)]
    cases i <;> cases j
    · exact congrFun (congrFun hA₀D₀ _) _
    · exact congrFun (congrFun hA₀B₀ _) _
    · rfl
    · rfl
  have hB₀_ne : (B₀ᵀ * B₀).det ≠ 0 := fun h0 => by
    rw [det_mul_eq_sum_det_submatrix] at h0
    have h1 : (C₀ * B₀).det = 1 := by rw [hC₀B₀, det_one]
    rw [det_mul_eq_sum_det_submatrix] at h1
    have hzero (c : Fin k ↪o Fin N) : (B₀.submatrix c id).det = 0 := by
      have hc := (sum_eq_zero_iff_of_nonneg fun c' _ => by
        rw [← det_transpose (B₀.submatrix c' id), transpose_submatrix, ← sq]; exact sq_nonneg _).mp h0 c (mem_univ c)
      rw [← det_transpose (B₀.submatrix c id), transpose_submatrix, ← sq] at hc
      rw [← det_transpose (B₀.submatrix c id), transpose_submatrix]
      exact sq_eq_zero_iff.mp hc
    simp [hzero] at h1
  have hgram_eq : (B₀ᵀ * B₀).det = (A₀ * A₀ᵀ).det := mul_right_cancel₀ hB₀_ne <| by
    have hMsq : M'.det ^ 2 = (A₀ * A₀ᵀ).det * (B₀ᵀ * B₀).det := by
      calc M'.det ^ 2 = M'.det * M'ᵀ.det := by rw [det_transpose, sq]
        _ = (M' * M'ᵀ).det := (det_mul M' M'ᵀ).symm
        _ = _ := by rw [hMMt, det_fromBlocks_zero₁₂]
    have hMQ : (M' * Qinv').det = (B₀ᵀ * B₀).det := by rw [hMQinv, det_fromBlocks_zero₁₂, det_one, one_mul]
    calc (B₀ᵀ * B₀).det * (B₀ᵀ * B₀).det = (M' * Qinv').det ^ 2 := by rw [hMQ, sq]
      _ = _ := by rw [det_mul, mul_pow, hQinv_sq, mul_one, hMsq]
  have hAeq : (U * (A₀ * A₀ᵀ) * Uᵀ).det = (A * Aᵀ).det := by
    rw [show U * (A₀ * A₀ᵀ) * Uᵀ = (U * A₀) * (U * A₀)ᵀ by rw [transpose_mul U A₀]; simp only [Matrix.mul_assoc], ← hAU]
  have hBeq : (Bᵀ * B).det = V.det ^ 2 * (B₀ᵀ * B₀).det := by
    rw [hBV, transpose_mul, show Vᵀ * B₀ᵀ * (B₀ * V) = Vᵀ * (B₀ᵀ * B₀) * V by simp only [Matrix.mul_assoc],
      det_mul, det_mul, det_transpose]; ring
  rw [hgcdA, sq_abs, hBeq, hVsq, one_mul, hgram_eq, ← hAeq, det_mul, det_mul, det_transpose]; ring

namespace CCDN
noncomputable section

private def partitionRowEquiv {c s : ℕ} (label : Fin s → Fin c) :
    (Σ i : Fin c, Fin (Fintype.card {j : Fin s // label j = i})) ≃ Fin s :=
  (Equiv.sigmaCongrRight fun i => (Fintype.equivFin {j : Fin s // label j = i}).symm).trans (Equiv.sigmaFiberEquiv label)

def residueRows {c s : ℕ} (label : Fin s → Fin c) (i : Fin c) :
    Fin (Fintype.card {j : Fin s // label j = i}) → Fin s :=
  fun j => ((Fintype.equivFin {j : Fin s // label j = i}).symm j).val

lemma residueRows_label {c s : ℕ} (label : Fin s → Fin c) (i : Fin c)
    (j : Fin (Fintype.card {j : Fin s // label j = i})) :
    label (residueRows label i j) = i :=
  ((Fintype.equivFin {j : Fin s // label j = i}).symm j).property

lemma sum_residue_class_sizes {c s : ℕ} (label : Fin s → Fin c) :
    (∑ i : Fin c, Fintype.card {j : Fin s // label j = i}) = s := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr (partitionRowEquiv label)

theorem residue_prime_powers_dvd_minorGcd {c s N : ℕ}
    (A : Matrix (Fin s) (Fin N) ℤ) (label : Fin s → Fin c)
    (p : ℤ) (e : Fin c → ℕ)
    (he : ∀ i, ∀ j : Fin (Fintype.card {j : Fin s // label j = i}) → Fin N,
      p ^ e i ∣ (A.submatrix (residueRows label i) j).det) :
    p ^ (∑ i, e i) ∣ Int.Matrix.minorGcd A := by
  classical
  have hcol {k m : ℕ} (M : Matrix (Fin k) (Fin m) ℤ) :
      ∃ (B : Matrix (Fin k) (Fin k) ℤ) (R : Matrix (Fin k) (Fin m) ℤ) (C : Matrix (Fin m) (Fin k) ℤ),
        M = B * R ∧ B = M * C := by
    let L := LinearMap.range M.mulVecLin
    obtain ⟨r, snf⟩ := L.smithNormalForm (Pi.basisFun ℤ (Fin k))
    let T : (Fin k → ℤ) →ₗ[ℤ] L :=
      { toFun := fun x => snf.bN.equivFun.symm fun i => snf.bM.repr x (snf.f i)
        map_add' := fun x y => by rw [← map_add]; congr 1; ext i; exact congrArg (· (snf.f i)) (snf.bM.repr.map_add x y)
        map_smul' := fun a x => by rw [← map_smul]; congr 1; ext i; exact congrArg (· (snf.f i)) (snf.bM.repr.map_smul a x) }
    have hT : Function.Surjective T := fun y =>
      ⟨∑ i, snf.bN.repr y i • snf.bM (snf.f i), snf.bN.equivFun.symm_apply_eq.mpr <| funext fun j => by
        simp only [map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply, Finsupp.single_apply,
          snf.f.injective.eq_iff, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]⟩
    let B := LinearMap.toMatrix' (L.subtype.comp T)
    have hB (x) : B *ᵥ x = (T x : Fin k → ℤ) := LinearMap.toMatrix'_mulVec _ x
    choose R hR using fun j : Fin m => show ∃ x : Fin k → ℤ, B *ᵥ x = M.col j by
      obtain ⟨x, hx⟩ := hT ⟨M.col j, by rw [show L = LinearMap.range M.mulVecLin from rfl, range_mulVecLin]; exact Submodule.subset_span ⟨j, rfl⟩⟩
      exact ⟨x, (hB x).trans (congrArg Subtype.val hx)⟩
    choose C hC using fun j : Fin k => show ∃ x, M *ᵥ x = B.col j by
      rw [show B.col j = (T (Pi.single j 1) : Fin k → ℤ) by simpa using hB (Pi.single j 1)]; exact (T (Pi.single j 1)).property
    exact ⟨B, fun i j => R j i, fun i j => C j i, Matrix.ext fun i j => (congrFun (hR j) i).symm,
      Matrix.ext fun i j => (congrFun (hC j) i).symm⟩
  rw [← prod_pow_eq_pow_sum]
  refine dvd_gcd fun col _ => ?_
  let eqv := partitionRowEquiv label
  rw [← det_submatrix_equiv_self eqv]
  let A' := (A.submatrix id col).submatrix eqv eqv
  let ef := Fintype.equivFin (Σ i : Fin c, Fin (Fintype.card {j : Fin s // label j = i}))
  choose B R C hR hC using fun i => hcol (A'.submatrix (fun j => ⟨i, j⟩) ef.symm)
  let Q : Matrix (Σ i : Fin c, Fin (Fintype.card {j : Fin s // label j = i}))
      (Σ i : Fin c, Fin (Fintype.card {j : Fin s // label j = i})) ℤ := fun i j => R i.1 i.2 (ef j)
  have hfac : blockDiagonal' B * Q = A' := Matrix.ext fun ⟨i, j⟩ l => by
    rw [mul_apply, Fintype.sum_sigma, sum_eq_single i]
    · simpa [Q, mul_apply] using (congrArg (fun m => m j (ef l)) (hR i)).symm
    · intro k _ hki; exact sum_eq_zero fun t _ => by rw [blockDiagonal'_apply_ne B j t hki.symm, zero_mul]
    · simp
  change _ ∣ A'.det
  rw [← hfac, det_mul, det_blockDiagonal']
  exact dvd_mul_of_dvd_left (prod_dvd_prod_of_dvd _ _ fun i _ => by
    rw [hC i, det_mul_eq_sum_det_submatrix]
    exact dvd_sum fun col' _ => dvd_mul_of_dvd_left (he i (col ∘ eqv ∘ ef.symm ∘ col')) _) _

end
end CCDN
