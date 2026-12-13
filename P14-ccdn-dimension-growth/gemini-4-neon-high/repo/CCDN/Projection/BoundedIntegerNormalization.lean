/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IntegerLinearForms
public import CCDN.Hilbert.FilteredHilbertPolynomial
public import CCDN.Hilbert.LinearProjectionFiltration
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import CCDN.Algebra.IntegerPolynomialAvoidance
import CCDN.AuxiliaryPolynomial.HypersurfaceAffineCoordinates
import CCDN.AuxiliaryPolynomial.HypersurfacePositioning
import CCDN.ForMathlib.MvPolynomial
import CCDN.Hilbert.FullDimension
import CCDN.Noether.GenericPlaneStretch
import CCDN.Projection.HilbertLowDegreeEquation
import CCDN.Projection.IntegralProjectionHilbert
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Constructive bounded linear Noether normalization with coefficient bound n! (d+1)^n. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def integerNormalizationHeight (n d : ℕ) : ℕ := n.factorial * (d + 1) ^ n

private def finEliminationMatrix {n : ℕ} (b : Option (Fin n) → ℤ) : Fin n → Fin (n + 1) → ℤ :=
  fun i => Fin.cases (-b (some i)) (fun j => if j = i then b none else 0)

private lemma exists_fin_integer_elimination_step {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℚ)) [I.IsPrime] (d : ℕ)
    (hdimdeg : HasProjectiveDimensionDegree I m d) (hcodim : m < n) :
    ∃ (c : Fin n → Fin (n + 1) → ℤ) (e : ℕ),
      (∀ i j, |c i j| ≤ d + 1) ∧ 0 < e ∧ e ≤ d ∧
      let ψ := projectionCoordinateMap I (fun i => integerLinearForm (c i))
      ψ.IsIntegral ∧ (RingHom.ker ψ).IsPrime ∧ HasProjectiveDimensionDegree (RingHom.ker ψ) m e := by
  obtain ⟨f, hf, hfi, hfd⟩ := exists_mem_ideal_degree_le_multiplicity I d hdimdeg
    (by simpa only [Fintype.card_fin] using Nat.add_lt_add_right hcodim 1)
  let e0 := renameEquiv ℚ (finSuccEquiv n)
  let F := e0 f
  have hF : F ≠ 0 := fun h => hf (e0.injective (h.trans (map_zero _).symm))
  have hFdeg : F.totalDegree = f.totalDegree := totalDegree_renameEquiv (finSuccEquiv n) f
  let P := X none * homogeneousComponent F.totalDegree F
  have hPd : P.totalDegree ≤ F.totalDegree + 1 :=
    (totalDegree_mul _ _).trans (by
      rw [totalDegree_X]; have := (homogeneousComponent_isHomogeneous F.totalDegree F).totalDegree_le; omega)
  obtain ⟨b, hbound, hval⟩ := exists_integer_grid_eval_ne_zero_of_totalDegree P
    (mul_ne_zero (X_ne_zero none) (homogeneousComponent_totalDegree_ne_zero hF)) _ hPd
  obtain ⟨hbQ, hdir⟩ := mul_ne_zero_iff.mp (by simpa only [P, eval_mul, eval_X] using hval :
    (b none : ℚ) * eval (fun i => (b i : ℚ)) (homogeneousComponent F.totalDegree F) ≠ 0)
  let e1 := hypersurfaceAffineCoordinates 0 (fun i => (b i : ℚ)) hbQ
  let E := e0.trans (e1.trans (optionEquivLeft ℚ (Fin n)))
  let K := I.map (E : MvPolynomial (Fin (n + 1)) ℚ →+* Polynomial (MvPolynomial (Fin n) ℚ))
  have hKmem : optionEquivLeft ℚ (Fin n) (normalizedHypersurfaceCoordinates 0 (fun i => (b i : ℚ)) hbQ F) ∈ K := by
    have hE : (E : MvPolynomial (Fin (n + 1)) ℚ →+* Polynomial (MvPolynomial (Fin n) ℚ)) =
        (optionEquivLeft ℚ (Fin n)).toRingHom.comp (e1.toRingHom.comp e0.toRingHom) := RingHom.ext fun _ => rfl
    dsimp only [K]; rw [hE, ← Ideal.map_map, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hfi)))
  let φ := (Ideal.Quotient.mkₐ (MvPolynomial (Fin n) ℚ) K).comp
    (Algebra.ofId (MvPolynomial (Fin n) ℚ) (Polynomial (MvPolynomial (Fin n) ℚ)))
  have hφ : φ.IsIntegral := (normalizedHypersurfaceCoordinates_monic 0 _ hbQ F hdir).quotient_isIntegral hKmem
  let ψ : (Polynomial (MvPolynomial (Fin n) ℚ) ⧸ K) ≃ₐ[ℚ] (MvPolynomial (Fin (n + 1)) ℚ ⧸ I) :=
    (Ideal.quotientEquivAlg I K E rfl).symm
  let sc := variableScaleEquiv ℚ (Fin n) (b none : ℚ) hbQ
  have hint_mid := RingHom.IsIntegral.trans (R := MvPolynomial (Fin n) ℚ)
    (S := Polynomial (MvPolynomial (Fin n) ℚ) ⧸ K) (T := MvPolynomial (Fin (n + 1)) ℚ ⧸ I)
    φ.toRingHom ψ.toRingEquiv.toRingHom hφ (RingHom.isIntegral_of_surjective _ ψ.surjective)
  have hint_comp := RingHom.IsIntegral.trans sc.toRingEquiv.toRingHom _
    (RingHom.isIntegral_of_surjective _ sc.surjective) hint_mid
  change ((ψ.toAlgHom.comp (φ.restrictScalars ℚ)).comp sc.toAlgHom).IsIntegral at hint_comp
  let c := finEliminationMatrix b
  have heq : (ψ.toAlgHom.comp (φ.restrictScalars ℚ)).comp sc.toAlgHom =
      projectionCoordinateMap I (fun i => integerLinearForm (c i)) := by
    ext i
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
      projectionCoordinateMap, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
    rw [show sc (X i) = C (b none : ℚ) * X i from variableScaleEquiv_X _ hbQ i]
    change ψ (Ideal.Quotient.mk K (Polynomial.C (C (b none : ℚ) * X i))) = Ideal.Quotient.mk I _
    dsimp only [ψ]; rw [Ideal.quotientEquivAlg_symm, Ideal.quotientEquivAlg_mk]
    congr 1
    have he1 : e1.symm (X (some i)) = X (some i) - C ((b (some i) : ℚ) / b none) * X none := by
      simp [e1, hypersurfaceAffineCoordinates, directionCoordinates, directionCoordinatesInv,
        div_eq_mul_inv, map_mul, mul_assoc]
    have hmul : (b none : ℚ) * ((b (some i) : ℚ) / b none) = b (some i) := by field_simp
    have hform : integerLinearForm (c i) = C (b none : ℚ) * X i.succ - C (b (some i) : ℚ) * X 0 := by
      rw [integerLinearForm, linearForm, Fin.sum_univ_succ]
      simp [c, finEliminationMatrix, apply_ite, ite_mul, sub_eq_add_neg, add_comm]
    rw [hform]
    simp [E, e0, renameEquiv_symm, he1, mul_sub, ← mul_assoc]
    simpa only [map_mul, map_intCast] using congrArg (C (σ := Fin (n + 1))) hmul
  have hint : (projectionCoordinateMap I (fun i => integerLinearForm (c i))).IsIntegral := heq ▸ hint_comp
  have hc : ∀ i j, |c i j| ≤ d + 1 := fun i j => by
    have hb (k) : 0 ≤ b k ∧ b k ≤ d + 1 :=
      ⟨(hbound k).1, (hbound k).2.trans (by rw [hFdeg]; exact_mod_cast Nat.add_le_add_right hfd 1)⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa only [c, finEliminationMatrix, Fin.cases_zero, abs_neg, abs_of_nonneg (hb (some i)).1] using (hb (some i)).2
    · by_cases he : k = i
      · simpa only [c, finEliminationMatrix, Fin.cases_succ, he, ite_true, abs_of_nonneg (hb none).1] using (hb none).2
      · simp only [c, finEliminationMatrix, Fin.cases_succ, ite_eq_right he, abs_zero]; positivity
  obtain ⟨e, he, hed, hker⟩ := integral_linear_projection_dimension_degree I
    (fun i => integerLinearForm (c i)) (fun i => linearForm_totalDegree_le _) hint hdimdeg
  exact ⟨c, e, hc, he, hed, hint, RingHom.ker_isPrime _, hker⟩

theorem exists_bounded_integer_normalization (m k : ℕ)
    (I : Ideal (MvPolynomial (Fin (m + 1 + k)) ℚ)) [I.IsPrime] (d : ℕ)
    (hdimdeg : HasProjectiveDimensionDegree I m d) :
    ∃ a : Fin (m + 1) → Fin (m + 1 + k) → ℤ,
      (∀ i j, |a i j| ≤ integerNormalizationHeight (m + 1 + k) d) ∧
      (projectionCoordinateMap I (fun i => integerLinearForm (a i))).IsIntegral ∧
      Function.Injective (projectionCoordinateMap I (fun i => integerLinearForm (a i))) := by
  induction k generalizing d with
  | zero =>
    let a : Fin (m + 1) → Fin (m + 1) → ℤ := fun i j => if j = i then 1 else 0
    have heq : projectionCoordinateMap I (fun i => integerLinearForm (a i)) = Ideal.Quotient.mkₐ ℚ I := by
      ext i; simp [projectionCoordinateMap, a, integerLinearForm_identity]
    have hI0 : I = ⊥ := ideal_eq_bot_of_full_hilbert_dimension I (Ideal.IsPrime.ne_top ‹I.IsPrime›)
      (by simpa only [Fintype.card_fin] using hdimdeg.natDegree_eq)
    refine ⟨a, fun i j => ?_, heq ▸ RingHom.isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℚ I), ?_⟩
    · by_cases he : j = i
      · have hH : 1 ≤ integerNormalizationHeight (m + 1) d :=
          Nat.succ_le_of_lt (by unfold integerNormalizationHeight; positivity)
        simpa [a, he] using (show (1 : ℤ) ≤ integerNormalizationHeight (m + 1) d by exact_mod_cast hH)
      · simp only [a, ite_eq_right he, abs_zero]; exact Nat.cast_nonneg _
    · rw [heq]
      exact (RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk I)).mpr (by rw [Ideal.mk_ker]; exact hI0)
  | succ k ih =>
    obtain ⟨c, e, hc, _, hed, hintc, hprime, hdimdegJ⟩ :=
      exists_fin_integer_elimination_step (n := m + 1 + k) (m := m) I d hdimdeg (by omega)
    let ψ := projectionCoordinateMap I (fun i => integerLinearForm (c i))
    let J := RingHom.ker ψ
    have : J.IsPrime := hprime
    obtain ⟨a, ha, hinta, hinja⟩ := ih J e hdimdegJ
    let a' : Fin (m + 1) → Fin (m + 1 + (k + 1)) → ℤ := fun i j => ∑ t, a i t * c t j
    let ψa := projectionCoordinateMap J (fun i => integerLinearForm (a i))
    let φ := Ideal.kerLiftAlg ψ
    have heq : φ.comp ψa = projectionCoordinateMap I (fun i => integerLinearForm (a' i)) := by
      ext i
      simp only [AlgHom.comp_apply, ψa, projectionCoordinateMap, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      change (Ideal.Quotient.mk I) (aeval (fun t => integerLinearForm (c t)) (integerLinearForm (a i))) = _
      rw [integerLinearForm_comp]; rfl
    refine ⟨a', fun i j => ?_, ?_, heq ▸ (Ideal.kerLiftAlg_injective ψ).comp hinja⟩
    · have hbound := integerLinearForm_matrix_height (a i) c
        (integerNormalizationHeight (m + 1 + k) e) (d + 1) (ha i) (fun i j => by exact_mod_cast hc i j) j
      simp only [Fintype.card_fin] at hbound
      refine hbound.trans ?_
      have hmono : integerNormalizationHeight (m + 1 + k) e ≤ integerNormalizationHeight (m + 1 + k) d := by
        unfold integerNormalizationHeight; gcongr
      have hstep : (m + 1 + k) * integerNormalizationHeight (m + 1 + k) d * (d + 1) ≤
          integerNormalizationHeight (m + 1 + k + 1) d := by
        unfold integerNormalizationHeight; rw [Nat.factorial_succ, pow_succ]
        nlinarith [Nat.zero_le ((m + 1 + k).factorial * (d + 1) ^ (m + 1 + k) * (d + 1))]
      exact_mod_cast (Nat.mul_le_mul_right (d + 1) (Nat.mul_le_mul_left (m + 1 + k) hmono)).trans hstep
    · exact heq ▸ RingHom.IsIntegral.trans ψa.toRingHom φ.toRingHom hinta hintc.kerLift

end
end CCDN
