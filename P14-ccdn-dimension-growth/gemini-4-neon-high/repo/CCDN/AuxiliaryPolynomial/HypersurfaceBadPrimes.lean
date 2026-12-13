/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.HypersurfaceBadReduction
public import CCDN.Plane.FiniteFieldConstants
import CCDN.AuxiliaryPolynomial.UniversalPlaneBadReduction

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma ne_zero_of_irreducible_map {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} {f : MvPolynomial σ R} (h : Irreducible (map φ f)) : f ≠ 0 := by
  rintro rfl; exact h.ne_zero (map_zero _)

abbrev HasGoodReduction {σ : Type*} (f : MvPolynomial σ ℤ) (p : ℕ) [Fact p.Prime] : Prop :=
  map (Int.castRingHom (ZMod p)) f ≠ 0 ∧
    Irreducible (map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
      (map (Int.castRingHom (ZMod p)) f))

theorem finite_hypersurface_bad_primes
    {L σ : Type*} [Field L] [CharZero L] [IsAlgClosed L] [Fintype σ]
    (f : MvPolynomial (Option σ) ℤ)
    (hf : Irreducible (MvPolynomial.map (Int.castRingHom L) f))
    (hpos : 0 < f.totalDegree) :
    {p : ℕ | stepanovThreshold f.totalDegree < p ∧ HypersurfaceBadReduction f p}.Finite := by
  obtain ⟨rows, cols, e, he, hdiv⟩ := exists_integer_hypersurface_bad_prime_witness f hf hpos
  let D := |(universalPlaneBadWitness f rows cols).coeff e|
  refine D.natAbs.primeFactors.finite_toSet.subset fun p hp => Nat.mem_primeFactors.mpr
    ⟨hp.2.choose, ?_, Int.natAbs_ne_zero.mpr (abs_pos.mpr he).ne'⟩
  obtain ⟨hpp, hbad⟩ := hp.2
  let : Fact p.Prime := ⟨hpp⟩
  have hlt : f.totalDegree < p := by
    have := Nat.le_mul_self f.totalDegree
    have := Nat.le_mul_self (f.totalDegree * f.totalDegree)
    have : 27 * f.totalDegree ^ 4 < p := hp.1
    nlinarith
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr ((dvd_abs _ _).mpr (hdiv p hlt hbad))

end
end CCDN
