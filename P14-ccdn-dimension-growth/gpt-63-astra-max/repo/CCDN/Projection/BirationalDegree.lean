/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public import CCDN.Projection.Reduction
import CCDN.Height.PrimitivePairReconstruction
import CCDN.Hilbert.PolynomialComparison

/-! In a birational projection clear a finite family of denominators once.
The reduction property then gives a comparison of Hilbert functions up to a shift. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Submodule
open scoped Pointwise

variable {n r : ℕ}

private lemma clear_span {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra ℚ A] [Algebra ℚ F] (ψ : CoordinatePolynomial r →ₐ[ℚ] A)
    (φ : A →ₐ[ℚ] F) (hi : Function.Injective φ)
    (h : IntermediateField.adjoin ℚ (Set.range fun i => φ (ψ (X i))) = ⊤)
    (M : Submodule ℚ A) (hm : M.FG) :
    ∃ (c : A) (D : ℕ), c ≠ 0 ∧ ℚ ∙ c ≤ generators ψ ^ D ∧
      (ℚ ∙ c) * M ≤ generators ψ ^ D := by
  induction M,hm using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨p,q,hq,he⟩ := adjoin_top_polynomial_fraction _ h (φ x)
    have hv : aeval (fun i => φ (ψ (X i))) = φ.comp ψ := by ext; simp
    rw [hv, AlgHom.comp_apply] at hq
    rw [hv, AlgHom.comp_apply, AlgHom.comp_apply, eq_div_iff hq, mul_comm, ← map_mul] at he
    refine ⟨ψ q,p.totalDegree + q.totalDegree,fun hz => hq (by simp [hz]), ?_, ?_⟩
    · rw [span_singleton_le_iff_mem, power_generators]
      exact ⟨q,(mem_restrictTotalDegree ..).mpr (by omega),rfl⟩
    · rw [span_mul_span, Set.singleton_mul_singleton, span_singleton_le_iff_mem,
        hi he, power_generators]
      exact ⟨p,(mem_restrictTotalDegree ..).mpr (by omega),rfl⟩
  | sup P Q _ _ hp hq =>
    obtain ⟨b,i,hb,bi,hp⟩ := hp
    obtain ⟨c,j,hc,cj,hq⟩ := hq
    refine ⟨b*c,i+j,mul_ne_zero hb hc,?_⟩
    rw [← Set.singleton_mul_singleton, ← span_mul_span, Submodule.mul_sup, _root_.pow_add]
    refine ⟨mul_le_mul' bi cj, sup_le ?_ ?_⟩
    · rw [mul_right_comm]; exact mul_le_mul' hp cj
    · rw [mul_assoc]; exact mul_le_mul' bi hq

private theorem filteredHilbertPolynomial_leadingCoeff_le_of_shift
    {K L σ τ : Type*} [Field K] [Field L] [Fintype σ] [Fintype τ]
    [LinearOrder σ] [LinearOrder τ]
    (I : Ideal (MvPolynomial σ K)) (J : Ideal (MvPolynomial τ L))
    (hI : I ≠ ⊤) (hJ : J ≠ ⊤)
    (hd : (filteredHilbertPolynomial I).natDegree = (filteredHilbertPolynomial J).natDegree)
    (D : ℕ)
    (hle : ∀ N, Module.finrank K (filteredCoordinateSpace I N) ≤
      Module.finrank L (filteredCoordinateSpace J (D + N))) :
    (filteredHilbertPolynomial I).leadingCoeff ≤
      (filteredHilbertPolynomial J).leadingCoeff := by
  let Q := (filteredHilbertPolynomial J).comp (Polynomial.X + Polynomial.C (D : ℚ))
  have hQdeg : Q.natDegree = (filteredHilbertPolynomial J).natDegree := by
    simp only [Q, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hQlc : Q.leadingCoeff = (filteredHilbertPolynomial J).leadingCoeff := by
    dsimp only [Q]
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  have hh := polynomial_leadingCoeff_le_of_eventual_nat_eval_le
    (filteredHilbertPolynomial I) Q (filteredHilbertPolynomial_leadingCoeff_pos I hI)
    (by rw [hQlc]; exact filteredHilbertPolynomial_leadingCoeff_pos J hJ)
    (hd.trans hQdeg.symm) (by
      obtain ⟨M, hM⟩ := filteredHilbertPolynomial_spec I
      obtain ⟨N, hN⟩ := filteredHilbertPolynomial_spec J
      refine ⟨max M N, fun n hn => ?_⟩
      rw [hM n ((le_max_left _ _).trans hn)]
      simp only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [show (n : ℚ) + D = ((D + n : ℕ) : ℚ) by push_cast; ring,
        hN (D + n) (by omega)]
      exact_mod_cast hle n)
  simp_all

theorem Reduces.leadingCoeff {D : ℕ} {I : Ideal (CoordinatePolynomial n)} [I.IsPrime]
    {F : Type*} [Field F] [Algebra ℚ F] (φ : (CoordinatePolynomial n ⧸ I) →ₐ[ℚ] F)
    (hi : Function.Injective φ) {a : Fin r → CoordinatePolynomial n}
    (h : Reduces I a D) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (hfield : IntermediateField.adjoin ℚ (Set.range fun i => φ ((Ideal.Quotient.mk I) (a i))) = ⊤) :
    (filteredHilbertPolynomial (RingHom.ker (projectionCoordinateMap I a))).leadingCoeff =
    (filteredHilbertPolynomial I).leadingCoeff := by
  let ψ := projectionCoordinateMap I a
  have hj := RingHom.ker_ne_top ψ
  have hI := Ideal.IsPrime.ne_top ‹I.IsPrime›
  obtain ⟨c,T,hc,_,hcT⟩ := clear_span ψ φ hi
    (by simpa [ψ,projectionCoordinateMap] using hfield) (filteredCoordinateSpace I D)
    ((fg_iff_finiteDimensional _).mpr inferInstance)
  refine le_antisymm (filteredHilbertPolynomial_leadingCoeff_le _ _ hj hI (h.dim ha)
    (linear_projection_filtered_finrank_le I a ha))
    (filteredHilbertPolynomial_leadingCoeff_le_of_shift _ _ hI hj (h.dim ha).symm T fun N => ?_)
  rw [← power_generators_rank, (Submodule.equivMapOfInjective (LinearMap.mulLeft ℚ c)
    (fun _ _ he => mul_left_cancel₀ hc he) _).finrank_eq]
  have : Module.Finite ℚ ↥(generators ψ ^ (T + N)) := by rw [power_generators]; infer_instance
  apply finrank_mono
  refine le_trans (b := (ℚ ∙ c) * filteredCoordinateSpace I N) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩; exact mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩
  apply (mul_le_mul' le_rfl (h N)).trans
  exact (mul_left_comm (ℚ ∙ c) (generators ψ ^ N) (filteredCoordinateSpace I D)).le.trans
    ((mul_le_mul' le_rfl hcT).trans (by rw [Nat.add_comm, _root_.pow_add]))

end
end CCDN
