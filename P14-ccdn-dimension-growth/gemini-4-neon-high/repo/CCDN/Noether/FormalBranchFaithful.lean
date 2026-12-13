/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.PowerSeries.Basic
import CCDN.Algebra.SectionImageRank
import CCDN.ForMathlib.PowerSeries
import CCDN.Hilbert.PlaneHilbert
import CCDN.Noether.FormalPlaneBranch
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_faithful_formal_plane_branch {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (hf : Irreducible f) (z : Fin 2 → K) (j : Fin 2)
    (hz : eval z f = 0) (hj : eval z (pderiv j f) ≠ 0) :
    ∃ ψ : MvPolynomial (Fin 2) K →ₐ[K] PowerSeries K,
      (∀ h, PowerSeries.constantCoeff (ψ h) = eval z h) ∧
      ψ (X j.rev - C (z j.rev)) = PowerSeries.X ∧
      ∀ h, ψ h = 0 ↔ f ∣ h := by
  obtain ⟨g, hg, _⟩ := exists_unique_formal_plane_branch f z j hz hj
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] PowerSeries K :=
    MvPolynomial.aeval fun k => if k = j then g else PowerSeries.X + PowerSeries.C (z j.rev)
  have hψ : ψ f = 0 := by simpa only [ψ, MvPolynomial.aeval_def, PowerSeries.algebraMap_eq] using hg.2
  have hparam : ψ (X j.rev - C (z j.rev)) = PowerSeries.X := by fin_cases j <;> simp [ψ, PowerSeries.algebraMap_eq]
  have hconst (h : MvPolynomial (Fin 2) K) : PowerSeries.constantCoeff (ψ h) = eval z h :=
    RingHom.congr_fun (show PowerSeries.constantCoeff.comp ψ.toRingHom = eval z from
      MvPolynomial.ringHom_ext (fun c => by simp [ψ, PowerSeries.algebraMap_eq]) fun k => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ, aeval_X]
        by_cases hk : k = j
        · subst k; simp [hg.1]
        · simp only [ite_eq_right hk, map_add, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_add]
          simpa only [ite_eq_right hk, MvPolynomial.eval_X] using congrFun (plane_coordinate_cases z j) k) h
  refine ⟨ψ, hconst, hparam, fun h => ⟨fun hh => ?_, fun ⟨q, hq⟩ => by rw [hq, map_mul, hψ, zero_mul]⟩⟩
  by_contra hnd
  let p : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {f}
  have : p.IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  let φ : (MvPolynomial (Fin 2) K ⧸ p) →ₐ[K] PowerSeries K :=
    Ideal.Quotient.liftₐ p ψ fun l hl => by obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hl; rw [map_mul, hψ, zero_mul]
  let N := f.totalDegree * h.totalDegree + 1
  have hi : LinearIndependent K (fun i : Fin N => φ ((Ideal.Quotient.mk p) ((X j.rev - C (z j.rev)) ^ i.val))) := by
    have he : (fun i : Fin N => φ ((Ideal.Quotient.mk p) ((X j.rev - C (z j.rev)) ^ i.val))) =
        (fun i : Fin N => (PowerSeries.X : PowerSeries K) ^ i.val) :=
      funext fun i => by change ψ _ = _; rw [map_pow, hparam]
    rw [he]
    exact PowerSeries.linearIndependent_of_order_injective _ Fin.val Fin.val_injective (fun i => PowerSeries.order_X_pow i.val)
  have hrank := section_image_rank_le p f.totalDegree
    ⟨f.totalDegree, (f.totalDegree : ℤ) - f.totalDegree.choose 2, fun M hM => principal_plane_hilbert_function f hf.ne_zero hM⟩
    φ (fun i : Fin N => (X j.rev - C (z j.rev)) ^ i.val) hi h
    (by simpa only [p, Ideal.mem_span_singleton] using hnd) h.totalDegree le_rfl hh
  rw [Fintype.card_fin] at hrank; dsimp only [N] at hrank; omega

end
end CCDN
