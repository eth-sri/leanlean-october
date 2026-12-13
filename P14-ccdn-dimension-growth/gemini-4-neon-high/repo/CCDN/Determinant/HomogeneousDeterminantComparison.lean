/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.BlockDeterminant
public import CCDN.Algebra.HomogeneousMonomials
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import CCDN.Algebra.HomogeneousEvaluation
import CCDN.Algebra.HomogeneousRankDichotomy
import CCDN.Algebra.RowSelection
import CCDN.Determinant.GramDeterminant
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

namespace CCDN
noncomputable section
open MvPolynomial Matrix Finset

private lemma eq_polynomialOfCoefficients_of_isHomogeneous {n M : ℕ}
    {p : MvPolynomial (Fin (n + 1)) ℤ} (hp : p.IsHomogeneous M) :
    p = polynomialOfCoefficients (homogeneousMonomials n M)
      (fun j => p.coeff (homogeneousMonomials n M j)) := by
  ext m
  rw [polynomialOfCoefficients, coeff_sum]
  by_cases hm : m.degree = M
  · obtain ⟨j, hj⟩ := homogeneousMonomials_surjective n M m hm
    rw [Finset.sum_eq_single j (fun k _ hkj => by
      simp [coeff_monomial]; intro h; exact (hkj (homogeneousMonomials_injective n M (h.trans hj.symm))).elim) (by simp)]
    simp [hj]
  · rw [show p.coeff m = 0 by by_contra hne; exact hm (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hp hne)]
    exact (Finset.sum_eq_zero fun k _ => by simp [coeff_monomial]; intro h; exact (hm (h ▸ homogeneousMonomials_degree n M k)).elim).symm

theorem homogeneous_no_auxiliary_gram_duality {n d M t : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hdM : d ≤ M)
    (points : Fin t → (Fin (n + 1) → ℤ)) (hzero : ∀ i, eval (points i) f = 0)
    (hrel : ∀ g : MvPolynomial (Fin (n + 1)) ℤ, g.IsHomogeneous M →
      (∀ i, eval (points i) g = 0) → f ∣ g) :
    ∃ (s : ℕ) (a : Fin s → Fin t), Function.Injective a ∧ s < (n + M).choose M ∧
      s + (n + (M - d)).choose (M - d) = (n + M).choose M ∧
      LinearIndependent ℚ
        ((evaluationMatrix (homogeneousMonomials n M) (points ∘ a)).map ((↑) : ℤ → ℚ)).row ∧
      let A := evaluationMatrix (homogeneousMonomials n M) (points ∘ a)
      let B : Matrix (Fin ((n + M).choose M)) (Fin ((n + (M - d)).choose (M - d))) ℤ :=
        fun i j => (f * monomial (homogeneousMonomials n (M - d) j) 1).coeff
          (homogeneousMonomials n M i)
      (Int.Matrix.minorGcd A) ^ 2 * (Bᵀ * B).det = (A * Aᵀ).det := by
  classical
  obtain ⟨s, a, ha, hli, hspan, hs⟩ := homogeneous_independent_evaluation_rows f hf hf0 hdM points hzero
  have hr := integer_homogeneous_evaluation_rank_eq f hf hf0 hdM points hzero hrel
  rw [show ((evaluationMatrix (homogeneousMonomials n M) points).map ((↑) : ℤ → ℚ)).rank = s by
    rw [Matrix.rank_eq_finrank_span_row, ← hspan, ← Matrix.rank_eq_finrank_span_row,
      hli.rank_matrix, Fintype.card_fin]] at hr
  let mon := homogeneousMonomials n M
  let mon' := homogeneousMonomials n (M - d)
  let A := evaluationMatrix mon (points ∘ a)
  let B : Matrix (Fin ((n + M).choose M)) (Fin ((n + (M - d)).choose (M - d))) ℤ :=
    fun i j => (f * monomial (mon' j) 1).coeff (mon i)
  have hAB : A * B = 0 := Matrix.ext fun i j => by
    have hhom : (f * monomial (mon' j) 1).IsHomogeneous M := by
      simpa [Nat.add_sub_of_le hdM] using hf.mul (isHomogeneous_monomial (1 : ℤ) (homogeneousMonomials_degree n (M - d) j))
    have hev : eval (points (a i)) (f * monomial (mon' j) 1) = 0 := by rw [map_mul, hzero (a i), zero_mul]
    rw [eq_polynomialOfCoefficients_of_isHomogeneous hhom, polynomialOfCoefficients, map_sum] at hev
    simpa [Matrix.mul_apply, A, evaluationMatrix, eval_monomial, mul_comm] using hev
  have hker : ∀ v : Fin ((n + M).choose M) → ℤ, A *ᵥ v = 0 →
      ∃ w : Fin ((n + (M - d)).choose (M - d)) → ℤ, B *ᵥ w = v := fun v hAv => by
    let g := polynomialOfCoefficients mon v
    have hghom : g.IsHomogeneous M := polynomialOfCoefficients_homogeneous n M v
    obtain ⟨q, hq⟩ := hrel g hghom fun i =>
      vanishes_of_evaluation_row_mem_span mon (points ∘ a) v hAv (points i)
        (by rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩)
    let q' := homogeneousComponent (M - d) q
    have hq' : g = f * q' := by
      ext e
      have hhom : (f * q').IsHomogeneous M := by
        simpa [Nat.add_sub_of_le hdM] using hf.mul (homogeneousComponent_isHomogeneous (M - d) q)
      by_cases he : e.degree = M
      · rw [hq, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        by_cases hfa : f.coeff ab.1 = 0
        · simp [hfa]
        · have had : ab.1.degree = d := by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hf hfa
          have hbd : ab.2.degree = M - d := by
            have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hab)
            rw [map_add, had, he] at this; omega
          simp [q', coeff_homogeneousComponent, hbd]
      · have h0 {p : MvPolynomial (Fin (n + 1)) ℤ} (hp : p.IsHomogeneous M) : p.coeff e = 0 := by
          by_contra hc; exact he (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hp hc)
        rw [h0 hghom, h0 hhom]
    refine ⟨fun j => q'.coeff (mon' j), funext fun i => ?_⟩
    have hgv : g.coeff (mon i) = v i := coefficient_polynomialOfCoefficients mon (homogeneousMonomials_injective n M) v i
    rw [← hgv, hq']
    conv_rhs => rw [eq_polynomialOfCoefficients_of_isHomogeneous (p := q') (homogeneousComponent_isHomogeneous (M - d) q)]
    rw [polynomialOfCoefficients, Finset.mul_sum, coeff_sum]
    simp only [Matrix.mulVec, dotProduct, B]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show monomial (mon' j) (q'.coeff (mon' j)) = C (q'.coeff (mon' j)) * monomial (mon' j) 1 by
      rw [C_mul_monomial, mul_one], ← mul_assoc, mul_comm f (C _), mul_assoc, coeff_C_mul, mul_comm]
  exact ⟨s, a, ha, hs, hr, hli, Int.Matrix.minorGcd_sq_mul_det_kernel_gram hr A B hli hAB hker⟩

lemma evaluation_log_gram_le {n N s M : ℕ} (hN : 0 < N)
    (mon : Fin N → (Fin n →₀ ℕ)) (points : Fin s → Fin n → ℤ)
    {B : ℝ} (hB : 1 ≤ B) (hp : ∀ i, InBox (points i) B)
    (hdeg : ∀ j, (mon j).degree ≤ M)
    (hG : 0 < (((evaluationMatrix mon points * (evaluationMatrix mon points)ᵀ).det : ℤ) : ℝ)) :
    Real.log (((evaluationMatrix mon points * (evaluationMatrix mon points)ᵀ).det : ℤ) : ℝ) / 2 ≤
      Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log N + s * M * Real.log B := by
  let A := evaluationMatrix mon points
  have he : (((A * Aᵀ).det : ℤ) : ℝ) = ((A.map ((↑) : ℤ → ℝ)) * (A.map ((↑) : ℤ → ℝ))ᵀ).det := by
    change (Int.castRingHom ℝ) (A * Aᵀ).det = _
    rw [RingHom.map_det]; congr 1; ext i j; simp [Matrix.mul_apply]
  have hbound : (((A * Aᵀ).det : ℤ) : ℝ) ≤ (s.factorial : ℝ) * ((N : ℝ) * (B ^ M) ^ 2) ^ s := by
    rw [← abs_of_pos hG, he]; exact evaluation_gram_det_le mon points hB hp hdeg
  have hlog := Real.log_le_log hG hbound
  have hB0 : 0 < B := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hfact : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  rw [Real.log_mul hfact.ne' (by positivity), Real.log_pow, Real.log_mul hN0.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog; nlinarith

theorem homogeneous_no_auxiliary_box_comparison {n d M t : ℕ}
    (order : MonomialOrder (Fin (n + 1)))
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hdM : d ≤ M)
    (points : Fin t → (Fin (n + 1) → ℤ)) (hzero : ∀ i, eval (points i) f = 0)
    {B : ℝ} (hB : 1 ≤ B) (hp : ∀ i, InBox (points i) B)
    (hrel : ∀ g : MvPolynomial (Fin (n + 1)) ℤ, g.IsHomogeneous M →
      (∀ i, eval (points i) g = 0) → f ∣ g) :
    ∃ (s : ℕ) (a : Fin s → Fin t), Function.Injective a ∧ s < (n + M).choose M ∧
      s + (n + (M - d)).choose (M - d) = (n + M).choose M ∧
      LinearIndependent ℚ
        ((evaluationMatrix (homogeneousMonomials n M) (points ∘ a)).map ((↑) : ℤ → ℚ)).row ∧
      Real.log (Int.Matrix.minorGcd
        (evaluationMatrix (homogeneousMonomials n M) (points ∘ a)) : ℝ) ≤
        Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log ((n + M).choose M) +
          s * M * Real.log B -
          (((n + M).choose M : ℝ) - s) * Real.log |((order.leadingCoeff f : ℤ) : ℝ)| := by
  classical
  obtain ⟨s, a, ha, hs, hr, hli, hgram⟩ :=
    homogeneous_no_auxiliary_gram_duality f hf hf0 hdM points hzero hrel
  let k := (n + (M - d)).choose (M - d)
  let N := (n + M).choose M
  let mon := homogeneousMonomials n M
  let mon' := homogeneousMonomials n (M - d)
  let A := evaluationMatrix mon (points ∘ a)
  let Bm : Matrix (Fin N) (Fin k) ℤ := fun i j => (f * monomial (mon' j) 1).coeff (mon i)
  change (Int.Matrix.minorGcd A) ^ 2 * (Bmᵀ * Bm).det = (A * Aᵀ).det at hgram
  have hdegf : (order.degree f).degree = d := by
    simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hf (order.leadingCoeff_ne_zero_iff.mpr hf0)
  choose idx hidx using fun j : Fin k => homogeneousMonomials_surjective n M (order.degree f + mon' j)
    (by rw [map_add, hdegf, homogeneousMonomials_degree]; omega)
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h =>
    homogeneousMonomials_injective n (M - d) (add_left_cancel ((hidx j₁).symm.trans ((congrArg mon h).trans (hidx j₂))))
  let eτ := Tuple.sort idx
  let c : Fin k ↪o Fin N := OrderEmbedding.ofStrictMono (idx ∘ eτ)
    ((Tuple.monotone_sort idx).strictMono_of_injective (hidx_inj.comp eτ.injective))
  let synFn : Fin k → order.syn := fun j => order.toSyn (mon' j)
  let eσ := Tuple.sort synFn
  have hσ_strict : StrictMono (synFn ∘ eσ) :=
    (Tuple.monotone_sort synFn).strictMono_of_injective
      ((order.toSyn.injective.comp (homogeneousMonomials_injective n (M - d))).comp eσ.injective)
  let T : Matrix (Fin k) (Fin k) ℤ := (Bm.submatrix idx id).submatrix eσ eσ
  have hTtri : T.BlockTriangular id := fun i j hij => by
    show (f * monomial (mon' (eσ j)) 1).coeff (mon (idx (eσ i))) = 0
    dsimp only [mon]; rw [hidx (eσ i)]; by_contra hne
    have hle := order.le_degree (mem_support_iff.mpr hne)
    rw [order.degree_mul hf0 (by simp), MonomialOrder.degree_monomial] at hle
    simp only [one_ne_zero, ↓reduceIte, map_add] at hle
    exact not_lt_of_ge hle (by have := hσ_strict hij; dsimp [synFn] at this; gcongr)
  have hTdet : T.det = (order.leadingCoeff f) ^ k := by
    rw [Matrix.det_of_isUpperTriangular hTtri]
    have hdiag (x : Fin k) : T x x = order.leadingCoeff f := by
      show (f * monomial (mon' (eσ x)) 1).coeff (mon (idx (eσ x))) = order.leadingCoeff f
      simp [mon, hidx, mul_comm f, coeff_monomial_mul', MonomialOrder.leadingCoeff]
    simp [hdiag]
  have hBc_det_sq : (Bm.submatrix c id).det ^ 2 = (order.leadingCoeff f) ^ (2 * k) := by
    have hdet : (Bm.submatrix c id).det = (Equiv.Perm.sign eτ : ℤ) * T.det := by
      rw [Matrix.det_submatrix_equiv_self eσ]
      simpa [c, Units.smul_def] using Matrix.det_permute eτ (Bm.submatrix idx id)
    have hsign : ((Equiv.Perm.sign eτ : ℤ) ^ 2) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign eτ) with h | h <;> (rw [h]; norm_num)
    rw [hdet, mul_pow, hsign, one_mul, hTdet, ← pow_mul, mul_comm]
  have hBge : (order.leadingCoeff f) ^ (2 * k) ≤ (Bmᵀ * Bm).det := by
    rw [Matrix.det_mul_eq_sum_det_submatrix, ← hBc_det_sq]
    have hterm (c' : Fin k ↪o Fin N) : (Bmᵀ.submatrix id c').det * (Bm.submatrix c' id).det = (Bm.submatrix c' id).det ^ 2 := by
      rw [← Matrix.det_transpose (Bm.submatrix c' id), Matrix.transpose_submatrix, sq]
    simp_rw [hterm]
    exact Finset.single_le_sum (f := fun c' : Fin k ↪o Fin N => (Bm.submatrix c' id).det ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ c)
  have hmainZ : ((Int.Matrix.minorGcd A) * |order.leadingCoeff f| ^ k) ^ 2 ≤ (A * Aᵀ).det := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul, ← hgram]
    exact mul_le_mul_of_nonneg_left hBge (sq_nonneg _)
  have hDpos : (0 : ℝ) < (Int.Matrix.minorGcd A : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (Int.Matrix.one_le_minorGcd hli)
  have hLpos : (0 : ℝ) < |((order.leadingCoeff f : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast order.leadingCoeff_ne_zero_iff.mpr hf0)
  have hmainR : ((Int.Matrix.minorGcd A : ℝ) * |((order.leadingCoeff f : ℤ) : ℝ)| ^ k) ^ 2 ≤
      (((A * Aᵀ).det : ℤ) : ℝ) := by exact_mod_cast hmainZ
  have hGpos : (0 : ℝ) < (((A * Aᵀ).det : ℤ) : ℝ) := lt_of_lt_of_le (by positivity) hmainR
  have hlog := Real.log_le_log (by positivity) hmainR
  rw [Real.log_pow, Real.log_mul hDpos.ne' (by positivity), Real.log_pow] at hlog
  have harch : Real.log (((A * Aᵀ).det : ℤ) : ℝ) / 2 ≤
      Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log N + s * M * Real.log B :=
    evaluation_log_gram_le (by omega : 0 < N) mon (points ∘ a) hB
      (fun i j => hp (a i) j) (fun j => (homogeneousMonomials_degree n M j).le) hGpos
  have hk_eq : ((N : ℝ) - s) = (k : ℝ) := by linarith [show (s : ℝ) + k = N by exact_mod_cast hr]
  refine ⟨s, a, ha, hs, hr, hli, ?_⟩
  change Real.log (Int.Matrix.minorGcd A : ℝ) ≤
    Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log N + s * M * Real.log B -
      ((N : ℝ) - s) * Real.log |((order.leadingCoeff f : ℤ) : ℝ)|
  rw [hk_eq, Real.log_abs]; norm_num at hlog; linarith

end
end CCDN
