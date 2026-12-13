/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.BlockDeterminant
public import CCDN.Algebra.HomogeneousMonomials
public import CCDN.AuxiliaryPolynomial.Nonmultiple
public import CCDN.Height.IntegerCoefficientHeight
import CCDN.Determinant.HomogeneousDeterminantComparison

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Matrix Finset

theorem projective_coefficient_height_dichotomy {n d : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
    {B : ℝ} (hB : 1 ≤ B) :
    Real.log (integerCoefficientHeight f : ℝ) ≤
      ((n + d).choose d : ℝ) * Real.log ((n + d).choose d) +
        ((n + d).choose d : ℝ) * d * Real.log B ∨
    ∃ g, IsProjectiveAuxiliary f g d B := by
  classical
  let S := projectivePoints (projectiveZeroLocus (map (Int.castRingHom ℚ) f)) B
  let e := (Fintype.equivFin S).symm
  let z : Fin (Fintype.card S) → IntPoint (n + 1) := fun i => primitiveProjectiveRep (e i).val
  have hz (i) : eval (z i) f = 0 :=
    (mem_integer_projectiveZeroLocus hf _).mp (mem_projectivePoints.mp (e i).property).2
  have hbox (i j) : |(z i j : ℝ)| ≤ B :=
    (primitiveProjectiveRep_bound _ j).trans (mem_projectivePoints.mp (e i).property).1
  by_cases hrel : ∀ g : MvPolynomial (Fin (n + 1)) ℤ, g.IsHomogeneous d → (∀ i, eval (z i) g = 0) → f ∣ g
  · left
    obtain ⟨s, a, _, hs, hr, hi, hgram⟩ := homogeneous_no_auxiliary_gram_duality f hf hf0 le_rfl z hz hrel
    let N := (n + d).choose d
    let mon := homogeneousMonomials n d
    let A := evaluationMatrix mon (z ∘ a)
    let j0 : Fin ((n + (d - d)).choose (d - d)) := ⟨0, by simp⟩
    have hmon0 : homogeneousMonomials n (d - d) j0 = 0 := by
      have hdeg : (homogeneousMonomials n (d - d) j0).degree = 0 :=
        (homogeneousMonomials_degree n (d - d) j0).trans (Nat.sub_self d)
      ext k; rw [Finsupp.degree_eq_sum] at hdeg; exact Finset.sum_eq_zero_iff.mp hdeg k (mem_univ k)
    let B : Matrix (Fin N) (Fin ((n + (d - d)).choose (d - d))) ℤ :=
      fun i j => (f * monomial (homogeneousMonomials n (d - d) j) 1).coeff (mon i)
    have hBdet : (Bᵀ * B).det = ∑ i : Fin N, (f.coeff (mon i)) ^ 2 := by
      let : Unique (Fin ((n + (d - d)).choose (d - d))) := ⟨⟨j0⟩, fun x => Fin.ext (by have := x.isLt; simp at this; omega)⟩
      rw [Matrix.det_unique, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => by show B i j0 * B i j0 = _; simp [B, hmon0, sq]
    have hD1 : 1 ≤ Int.Matrix.minorGcd A := Int.Matrix.one_le_minorGcd hi
    have hH1 : (1 : ℝ) ≤ integerCoefficientHeight f := by exact_mod_cast integerCoefficientHeight_pos f hf0
    have hHsq : (integerCoefficientHeight f : ℝ) ^ 2 ≤ (((A * Aᵀ).det : ℤ) : ℝ) := by
      have hGnn : (0 : ℝ) ≤ (((A * Aᵀ).det : ℤ) : ℝ) := by
        have : (0 : ℤ) ≤ (A * Aᵀ).det := hgram ▸ mul_nonneg (sq_nonneg _)
          (hBdet ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact_mod_cast this
      have hle : (integerCoefficientHeight f : ℝ) ≤ Real.sqrt (((A * Aᵀ).det : ℤ) : ℝ) :=
        integerCoefficientHeight_le f (Real.sqrt_nonneg _) fun m => by
          by_cases hm : m.degree = d
          · obtain ⟨i, hi'⟩ := homogeneousMonomials_surjective n d m hm
            have hsqZ : f.coeff m ^ 2 ≤ (A * Aᵀ).det := by
              rw [← hgram, hBdet]
              have h1 : (1 : ℤ) ≤ Int.Matrix.minorGcd A ^ 2 := by nlinarith
              have h2 : f.coeff m ^ 2 ≤ ∑ k : Fin N, f.coeff (mon k) ^ 2 :=
                hi' ▸ Finset.single_le_sum (f := fun k : Fin N => f.coeff (mon k) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
              nlinarith [sq_nonneg (f.coeff m)]
            have hsqR : |(f.coeff m : ℝ)| ^ 2 ≤ (((A * Aᵀ).det : ℤ) : ℝ) := by rw [sq_abs]; exact_mod_cast hsqZ
            simpa only [Real.sqrt_sq (abs_nonneg _)] using Real.sqrt_le_sqrt hsqR
          · have h0 : f.coeff m = 0 := by_contra fun h => hm (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hf h)
            simp [h0]
      simpa only [Real.sq_sqrt hGnn] using pow_le_pow_left₀ (by linarith) hle 2
    have hGram : (0 : ℝ) < (((A * Aᵀ).det : ℤ) : ℝ) := lt_of_lt_of_le (by positivity) hHsq
    have hcomp : Real.log (integerCoefficientHeight f : ℝ) ≤ Real.log (((A * Aᵀ).det : ℤ) : ℝ) / 2 := by
      have := Real.log_le_log (by positivity) hHsq; rw [Real.log_pow] at this; norm_num at this; linarith
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le s) hs
    have harch := evaluation_log_gram_le hN mon (z ∘ a) hB (fun i j => hbox (a i) j)
      (fun j => (homogeneousMonomials_degree n d j).le) hGram
    have hlogfact : Real.log (s.factorial : ℝ) ≤ (s : ℝ) * Real.log (N : ℝ) := by
      simpa only [Real.log_pow] using Real.log_le_log (by exact_mod_cast Nat.factorial_pos s)
        (by exact_mod_cast (Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left hs.le s) : (s.factorial : ℝ) ≤ (N : ℝ) ^ s)
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hlogB := Real.log_nonneg hB
    have hsN : (s : ℝ) ≤ N := by exact_mod_cast hs.le
    nlinarith only [hcomp, harch, hlogfact,
      mul_le_mul_of_nonneg_right hsN hlogN,
      mul_le_mul_of_nonneg_right hsN (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hlogB)]
  · right
    push Not at hrel
    obtain ⟨g, hgh, hgz, hgnd⟩ := hrel
    refine ⟨g, fun h => hgnd (by rw [h]; exact dvd_zero _), hgh, fun x hxB hxf => ?_, hgnd⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨x, mem_projectivePoints.mpr ⟨hxB, hxf⟩⟩
    exact (mem_integer_projectiveZeroLocus hgh x).mpr (by simpa [z, hi] using hgz i)

end
end CCDN
