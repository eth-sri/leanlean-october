/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.BivariateTotalDegree
import CCDN.ForMathlib.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! Finite bad-prime sets for plane equations, with coefficient-height
charge bounds and irreducible good reductions. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- A multivariate polynomial over a field whose image under a field homomorphism is irreducible
is itself irreducible. -/
lemma mvPolynomial_irreducible_of_field_map
    {F K σ : Type*} [Field F] [Field K] (φ : F →+* K)
    (f : MvPolynomial σ F) (hf : Irreducible (MvPolynomial.map φ f)) : Irreducible f := by
  have hunit (q : MvPolynomial σ F) (hq : IsUnit (MvPolynomial.map φ q)) : IsUnit q := by
    obtain ⟨hc, hd⟩ := MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hq
    have he :=
      MvPolynomial.totalDegree_map_of_injective φ.injective q
    apply MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
    refine ⟨isUnit_iff_ne_zero.mpr ?_, he ▸ hd⟩
    intro hz
    apply hc.ne_zero
    rw [MvPolynomial.coeff_map, hz, map_zero]
  refine ⟨fun h => hf.not_isUnit (h.map (MvPolynomial.map φ)), ?_⟩
  intro g h he
  have hh := hf.isUnit_or_isUnit (by rw [he, map_mul])
  grind

end
end CCDN
