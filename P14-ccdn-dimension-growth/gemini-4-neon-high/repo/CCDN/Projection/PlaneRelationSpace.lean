/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! Every relation of degree at most that of the image equation is a scalar multiple. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma eq_scalar_mul_of_dvd_of_totalDegree_le {K σ : Type*} [Field K]
    (f g : MvPolynomial σ K) (hf : f ≠ 0) (hdiv : f ∣ g)
    (hdeg : g.totalDegree ≤ f.totalDegree) : ∃ c : K, g = c • f := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : q ≠ 0 := fun hz => hg (by rw [hq, hz, mul_zero])
  have hqd : q.totalDegree = 0 := by have := totalDegree_mul_of_isDomain hf hq0; rw [← hq] at this; omega
  refine ⟨q.coeff 0, ?_⟩
  rw [hq, mul_comm, Algebra.smul_def, algebraMap_eq, ← totalDegree_eq_zero_iff_eq_C.mp hqd]

theorem plane_projection_relation_space {K τ : Type*} [Field K]
    (I : Ideal (MvPolynomial τ K)) (a : Fin 2 → MvPolynomial τ K)
    (f : MvPolynomial (Fin 2) K) (hf : f ≠ 0)
    (hker : ∀ g, aeval a g ∈ I ↔ f ∣ g)
    (g : MvPolynomial (Fin 2) K) (hg : g.totalDegree ≤ f.totalDegree)
    (hzero : aeval a g ∈ I) : ∃ c : K, g = c • f :=
  eq_scalar_mul_of_dvd_of_totalDegree_le f g hf ((hker g).mp hzero) hg

end
end CCDN
