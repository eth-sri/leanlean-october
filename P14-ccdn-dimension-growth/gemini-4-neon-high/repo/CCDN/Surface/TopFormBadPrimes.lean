/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeFactor
public import CCDN.Height.PrimitiveIntegerPolynomial
import CCDN.Algebra.PrimitiveNormalization
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.AuxiliaryPolynomial.UnscaledHypersurfaceBadPrimes
import CCDN.Surface.TopFormIrreducibility

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem absolute_irreducible_of_top_homogeneousComponent_irreducible {σ : Type*}
    (f : MvPolynomial σ ℤ) (hir : HasAbsIrreducibleTopForm f) :
    AbsolutelyIrreducible f :=
  (map_degree_and_irreducible_of_top_irreducible _ f hir).2

theorem hypersurfaceBadPrimeFactor_le_top_homogeneousComponent {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hir : HasAbsIrreducibleTopForm f) :
    hypersurfaceBadPrimeFactor f ≤
      hypersurfaceBadPrimeFactor (homogeneousComponent f.totalDegree f) := by
  have htop : homogeneousComponent f.totalDegree f ≠ 0 := fun hz => hir.ne_zero (by rw [hz, map_zero])
  apply hypersurfaceBadPrimeFactor_mono_of_badReduction_imp
  · exact ((homogeneousComponent_isHomogeneous _ _).totalDegree htop).symm
  · exact fun _ => hir
  · intro p hbad
    let : Fact p.Prime := ⟨hbad.1⟩
    by_contra hgood
    have hirp : Irreducible (map (Int.castRingHom (AlgebraicClosure (ZMod p)))
        (homogeneousComponent f.totalDegree f)) := by
      by_contra h; exact hgood ⟨hbad.1, Or.inr h⟩
    obtain ⟨hd, hfull⟩ := map_degree_and_irreducible_of_top_irreducible _ f hirp
    exact hbad.2.elim (· hd) (· hfull)

theorem PrimitiveIntegerPolynomial.irreducible_of_absolute_top {σ : Type*}
    {f : MvPolynomial σ ℤ} (hprim : PrimitiveIntegerPolynomial f)
    (hir : HasAbsIrreducibleTopForm f) : Irreducible f :=
  hprim.irreducible_of_rational_map
    (rational_irreducible_of_charZero_map f (absolute_irreducible_of_top_homogeneousComponent_irreducible f hir))

theorem absolute_top_irreducible_of_integer_scalar_factor {σ : Type*}
    {f g : MvPolynomial σ ℤ} {c : ℤ} (hc : c ≠ 0) (he : f = C c * g)
    (hir : HasAbsIrreducibleTopForm f) :
    g.totalDegree = f.totalDegree ∧ HasAbsIrreducibleTopForm g := by
  have hdeg := integer_scalar_factor_degree (fun hz => hir.ne_zero (by rw [hz, map_zero, map_zero])) hc he
  refine ⟨hdeg, ?_⟩
  have htop : homogeneousComponent f.totalDegree f = C c * homogeneousComponent g.totalDegree g := by
    calc _ = homogeneousComponent f.totalDegree (C c * g) := congrArg _ he
      _ = C c * homogeneousComponent f.totalDegree g := homogeneousComponent_C_mul _ _ _
      _ = _ := by rw [hdeg]
  dsimp only [HasAbsIrreducibleTopForm, AbsolutelyIrreducible] at hir
  rw [htop, map_mul, map_C] at hir
  exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (by simpa using hc)).map C)).mp hir

end
end CCDN
