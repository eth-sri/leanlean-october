/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousMonomials
public import CCDN.Hilbert.HomogeneousHilbert
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import CCDN.Algebra.HomogeneousEvaluation
import CCDN.ForMathlib.MvPolynomial

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Matrix

def homogeneousCoefficientMap (K : Type*) [Field K] (n M : ℕ) :
    MvPolynomial (Fin (n + 1)) K →ₗ[K] (Fin ((n + M).choose M) → K) :=
  LinearMap.pi fun j => lcoeff K (homogeneousMonomials n M j)

def homogeneousEvaluationMatrix (K : Type*) [Field K] (n M : ℕ) {t : ℕ}
    (points : Fin t → (Fin (n + 1) → K)) : Matrix (Fin t) (Fin ((n + M).choose M)) K :=
  fun i j => (homogeneousMonomials n M j).prod fun k e => points i k ^ e

lemma homogeneous_evaluation_mulVec {K : Type*} [Field K] {n M t : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous M)
    (points : Fin t → (Fin (n + 1) → K)) (i : Fin t) :
    (homogeneousEvaluationMatrix K n M points *ᵥ homogeneousCoefficientMap K n M f) i = eval (points i) f := by
  conv_rhs => rw [homogeneous_eq_sum_coeff f hf]
  simp [homogeneousEvaluationMatrix, homogeneousCoefficientMap, mulVec, dotProduct, eval_monomial, mul_comm]

lemma homogeneousEvaluationMatrix_intCast {n M t : ℕ} (points : Fin t → (Fin (n + 1) → ℤ)) :
    homogeneousEvaluationMatrix ℚ n M (fun i j => (points i j : ℚ)) =
      (evaluationMatrix (homogeneousMonomials n M) points).map ((↑) : ℤ → ℚ) := by
  ext i j; simp [homogeneousEvaluationMatrix, evaluationMatrix]

theorem integer_homogeneous_evaluation_rank_eq {n d M t : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hdM : d ≤ M)
    (points : Fin t → Fin (n + 1) → ℤ) (hzero : ∀ i, eval (points i) f = 0)
    (hrel : ∀ g : MvPolynomial (Fin (n + 1)) ℤ, g.IsHomogeneous M → (∀ i, eval (points i) g = 0) → f ∣ g) :
    ((evaluationMatrix (homogeneousMonomials n M) points).map ((↑) : ℤ → ℚ)).rank +
      (n + (M - d)).choose (M - d) = (n + M).choose M := by
  classical
  let fQ := map (Int.castRingHom ℚ) f
  let ptsQ : Fin t → Fin (n + 1) → ℚ := fun i j => (points i j : ℚ)
  have hfQ : fQ ≠ 0 := fun h => hf0 ((map_injective (Int.castRingHom ℚ) Int.cast_injective) (by simpa [fQ] using h))
  have hzQ (i : Fin t) : eval (ptsQ i) fQ = 0 := by
    have h := congrArg (Int.castRingHom ℚ) (hzero i); rw [map_eval, map_zero] at h; exact h
  have hrelQ (g : MvPolynomial (Fin (n + 1)) ℚ) (hg : g.IsHomogeneous M) (hg0 : ∀ i, eval (ptsQ i) g = 0) : fQ ∣ g := by
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
      (fun j => g.coeff (homogeneousMonomials n M j))
    choose v hv using hb
    let u := polynomialOfCoefficients (homogeneousMonomials n M) v
    have he : map (Int.castRingHom ℚ) u = C (b.val : ℚ) * g := by
      rw [homogeneous_eq_sum_coeff g hg, Finset.mul_sum]
      simp only [u, polynomialOfCoefficients, map_sum, map_monomial, C_mul_monomial]
      congr 1; funext j; congr 1; simpa [Algebra.smul_def] using hv j
    have huv (i : Fin t) : eval (points i) u = 0 := Int.cast_injective (α := ℚ) (by
      have hh := congrArg (eval (ptsQ i)) he; rw [eval_mul, hg0 i, mul_zero] at hh
      change (Int.castRingHom ℚ) (eval (points i) u) = 0; rw [map_eval]; exact hh)
    obtain ⟨w, hw⟩ := hrel u (polynomialOfCoefficients_homogeneous n M v) huv
    have hbq : (b.val : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
    refine ⟨C ((b.val : ℚ)⁻¹) * map (Int.castRingHom ℚ) w, ?_⟩
    have hm : C (b.val : ℚ) * g = fQ * map (Int.castRingHom ℚ) w := by rw [← he, hw, map_mul]
    calc g = C ((b.val : ℚ)⁻¹) * (C (b.val : ℚ) * g) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hbq, C_1, one_mul]
      _ = _ := by rw [hm]; ring
  let U := homogeneousMultiples fQ d M
  let φ := homogeneousCoefficientMap ℚ n M
  have hker : (homogeneousEvaluationMatrix ℚ n M ptsQ).mulVecLin.ker = U.map φ := by
    ext v; constructor
    · intro hv
      let g : MvPolynomial (Fin (n + 1)) ℚ := ∑ j, monomial (homogeneousMonomials n M j) (v j)
      have hg : g.IsHomogeneous M := IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_monomial _ (homogeneousMonomials_degree n M j)
      have hφg : φ g = v := by ext j; simp [φ, homogeneousCoefficientMap, g, coeff_monomial, (homogeneousMonomials_injective n M).eq_iff]
      obtain ⟨u, hu⟩ := hrelQ g hg fun i => by
        rw [← homogeneous_evaluation_mulVec g hg]
        simpa only [← hφg, Matrix.mulVecLin_apply, Pi.zero_apply] using congrFun (LinearMap.mem_ker.mp hv) i
      exact Submodule.mem_map.mpr ⟨g, Submodule.mem_map.mpr ⟨u, homogeneous_multiplier (hf.map _) hfQ (hu ▸ hg) hdM, hu.symm⟩, hφg⟩
    · rintro hv
      obtain ⟨_, hg, rfl⟩ := Submodule.mem_map.mp hv
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hg
      have hhom : (fQ * u).IsHomogeneous M := by simpa only [Nat.add_sub_of_le hdM] using (hf.map _).mul hu
      refine LinearMap.mem_ker.mpr (funext fun i => ?_)
      rw [Matrix.mulVecLin_apply, LinearMap.mulLeft_apply, homogeneous_evaluation_mulVec _ hhom]
      simp only [eval_mul, hzQ i, zero_mul, Pi.zero_apply]
  have hhom : ∀ u ∈ U, u.IsHomogeneous M := fun u hu => by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu
    simpa only [Nat.add_sub_of_le hdM, LinearMap.mulLeft_apply] using (hf.map _).mul hw
  have hinj : Function.Injective (φ.domRestrict U) := fun u v huv => Subtype.ext (by
    rw [homogeneous_eq_sum_coeff u.val (hhom _ u.property), homogeneous_eq_sum_coeff v.val (hhom _ v.property)]
    simp only [show ∀ j, u.val.coeff (homogeneousMonomials n M j) = v.val.coeff (homogeneousMonomials n M j) from fun j => congrFun huv j])
  have hdim := LinearMap.finrank_range_of_inj hinj
  rw [LinearMap.range_domRestrict, homogeneousMultiples_finrank fQ hfQ, finrank_homogeneousSubmodule_fin] at hdim
  have h := (homogeneousEvaluationMatrix ℚ n M ptsQ).mulVecLin.finrank_range_add_finrank_ker
  rw [hker, hdim, homogeneousEvaluationMatrix_intCast] at h
  simpa only [Matrix.rank, Module.finrank_pi, Module.finrank_self, mul_one, Fintype.card_fin] using h

lemma ternary_homogeneous_dimension (M : ℕ) : 2 * (2 + M).choose M = (M + 2) * (M + 1) := by
  have h := Nat.add_one_mul_choose_eq (M + 1) 1
  simp only [Nat.choose_one_right] at h; rw [← Nat.choose_symm_add]
  simpa only [show M + 1 + 1 = M + 2 by omega, show 1 + 1 = 2 from rfl, Nat.add_comm 2 M, Nat.mul_comm] using h.symm

lemma plane_homogeneous_rank_identity {s d M : ℕ} (hdM : d ≤ M)
    (hr : s + (2 + (M - d)).choose (M - d) = (2 + M).choose M) : 2 * s + d ^ 2 = d * (2 * M + 3) := by
  have := ternary_homogeneous_dimension M; have := ternary_homogeneous_dimension (M - d)
  have : M - d + d = M := Nat.sub_add_cancel hdM; nlinarith

lemma plane_homogeneous_rank_bounds {s d M : ℕ} (hd : 0 < d) (hdM : d ≤ M)
    (hr : s + (2 + (M - d)).choose (M - d) = (2 + M).choose M) :
    0 < s ∧ d * M ≤ 2 * s ∧ s ≤ d * (M + 1) := by
  have := plane_homogeneous_rank_identity hdM hr
  have : d ^ 2 ≤ d * M := by nlinarith
  have : d ≤ d ^ 2 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end
end CCDN
