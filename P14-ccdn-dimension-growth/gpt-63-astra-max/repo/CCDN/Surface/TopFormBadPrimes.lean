/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
import CCDN.ForMathlib.MvPolynomial
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeCoordinates
public import CCDN.Height.PrimitiveIntegerPolynomial
import CCDN.Algebra.PrimitiveNormalization
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.Surface.TopFormIrreducibility

/-! Bad reduction of an affine equation is contained in bad reduction of
 its top homogeneous form. This includes degree loss in the defined predicate. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- An absolutely irreducible integral polynomial has positive total degree. -/
lemma absolute_integer_polynomial_totalDegree_pos {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : AbsolutelyIrreducible f) :
    0 < f.totalDegree := by
  rw [← totalDegree_map_of_injective (Int.castRingHom (AlgebraicClosure ℚ)).injective_int f]
  exact totalDegree_pos_of_ne_zero_of_not_isUnit hf.ne_zero hf.not_isUnit

/-- If the top form has good geometric reduction, the original affine
 equation keeps its degree and has good geometric reduction as well. -/
theorem hypersurfaceBadReduction_imp_top_homogeneousComponent {σ : Type*}
    (f : MvPolynomial σ ℤ) (p : ℕ) :
    HypersurfaceBadReduction f p →
      HypersurfaceBadReduction (homogeneousComponent f.totalDegree f) p := by
  intro hbad
  let : Fact p.Prime := ⟨hbad.1⟩
  by_contra hgood
  have hir : Irreducible (map (Int.castRingHom (AlgebraicClosure (ZMod p)))
      (homogeneousComponent f.totalDegree f)) := by
    by_contra h
    exact hgood ⟨hbad.1, Or.inr h⟩
  obtain ⟨hdegree, hfull⟩ := map_degree_and_irreducible_of_top_irreducible _ f hir
  exact hbad.2.elim (fun h => h hdegree) (fun h => h hfull)

/-- Absolute irreducibility of the highest homogeneous component implies
 absolute irreducibility of the original integer equation. -/
theorem absolute_irreducible_of_top_homogeneousComponent_irreducible {σ : Type*}
    (f : MvPolynomial σ ℤ)
    (hir : HasAbsIrreducibleTopForm f) :
    AbsolutelyIrreducible f :=
  (map_degree_and_irreducible_of_top_irreducible _ f hir).2

/-- Removing nonzero integer content preserves absolute irreducibility of
 the top homogeneous form, along with the affine degree. -/
theorem absolute_top_irreducible_of_integer_scalar_factor {σ : Type*}
    {f g : MvPolynomial σ ℤ} {c : ℤ} (hc : c ≠ 0) (he : f = C c * g)
    (hir : HasAbsIrreducibleTopForm f) :
    g.totalDegree = f.totalDegree ∧
      HasAbsIrreducibleTopForm g := by
  have hf : f ≠ 0 := by
    intro hz
    exact hir.ne_zero (by rw [hz, map_zero, map_zero])
  have hdegree := integer_scalar_factor_degree hf hc he
  refine ⟨hdegree, ?_⟩
  have htop : homogeneousComponent f.totalDegree f =
      C c * homogeneousComponent g.totalDegree g := by
    calc
      _ = homogeneousComponent f.totalDegree (C c * g) := congrArg (homogeneousComponent _) he
      _ = C c * homogeneousComponent f.totalDegree g := homogeneousComponent_C_mul _ _ _
      _ = _ := by rw [hdegree]
  dsimp only [HasAbsIrreducibleTopForm, AbsolutelyIrreducible] at hir
  rw [htop, map_mul, map_C] at hir
  have hcK : (Int.castRingHom (AlgebraicClosure ℚ)) c ≠ 0 := by simp_all
  exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr hcK).map C)).mp hir

end
end CCDN
