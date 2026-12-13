/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.CharZeroOrGT
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import CCDN.Determinant.PlaneSingularities
import CCDN.ForMathlib.MvPolynomialDerivative
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Nullstellensatz

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_hypersurface_point_eval_ne_zero
    {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    (f g : MvPolynomial σ K) (hf : Irreducible f) (hg : ¬ f ∣ g) :
    ∃ z : σ → K, eval z f = 0 ∧ eval z g ≠ 0 := by
  classical
  let I : Ideal (MvPolynomial σ K) := Ideal.span {f}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  by_contra! h
  refine hg (Ideal.mem_span_singleton.mp ?_)
  change g ∈ I; rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) I]
  exact fun z hz => h z (hz f (Ideal.subset_span (Set.mem_singleton f)))

theorem exists_smooth_hypersurface_point_of_degree_lt_char
    {K σ : Type*} [Field K] [IsAlgClosed K] [Fintype σ]
    (f : MvPolynomial σ K) (hf : Irreducible f)
    (hpos : 0 < f.totalDegree) (hchar : CharZeroOrGT K f.totalDegree) :
    ∃ (z : σ → K) (j : σ), eval z f = 0 ∧ eval z (pderiv j f) ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_pderiv_ne_zero hpos hchar
  obtain ⟨z, hz, hd⟩ := exists_hypersurface_point_eval_ne_zero f (pderiv j f) hf (not_dvd_pderiv_of_pderiv_ne_zero hf.ne_zero hj)
  exact ⟨z, j, hz, hd⟩

end
end CCDN
