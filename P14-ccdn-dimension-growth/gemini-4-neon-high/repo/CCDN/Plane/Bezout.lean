/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Height.Box
public import CCDN.Hilbert.AffineCurveDegree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.Algebra.PolynomialSection
import CCDN.Hilbert.PlaneHilbert
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Sharp bounds for distinct points in proper polynomial sections. -/

@[expose] public section
namespace CCDN
noncomputable section

theorem plane_common_zeros_card_le {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (f g : MvPolynomial (Fin 2) K) (hf : Irreducible f) (hfg : ¬ f ∣ g)
    (z : ι → Fin 2 → K) (hz : Function.Injective z)
    (hzf : ∀ i, MvPolynomial.eval (z i) f = 0) (hzg : ∀ i, MvPolynomial.eval (z i) g = 0) :
    Fintype.card ι ≤ f.totalDegree * g.totalDegree := by
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {f}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  refine polynomial_section_card_le_degree I f.totalDegree
    ⟨f.totalDegree, (f.totalDegree : ℤ) - f.totalDegree.choose 2, fun _ hN => principal_plane_hilbert_function f hf.ne_zero hN⟩
    g (by simpa only [I, Ideal.mem_span_singleton] using hfg) g.totalDegree le_rfl z hz (fun i h hh => ?_) hzg
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hh; rw [MvPolynomial.eval_mul, hzf, zero_mul]

theorem count_curve_section_le {n d : ℕ} (I : Ideal (CoordinatePolynomial n))
    [I.IsPrime] (hd : HasAffineCurveDegree I d) (g : CoordinatePolynomial n) (hg : g ∉ I) (B : ℝ) :
    count (idealZeroLocus I ∩ zeroLocus g) B ≤ d * g.totalDegree := by
  classical
  let S := integralPoints (idealZeroLocus I ∩ zeroLocus g) B
  simpa only [Fintype.card_coe, S, count] using
    polynomial_section_card_le_degree I d hd g hg g.totalDegree le_rfl (fun x : S => rationalPoint x.1)
      (fun _ _ h => Subtype.ext (funext fun j => Int.cast_injective (congrFun h j)))
      (fun i => (mem_integralPoints.mp i.2).2.1) (fun i => (mem_integralPoints.mp i.2).2.2)

end
end CCDN
