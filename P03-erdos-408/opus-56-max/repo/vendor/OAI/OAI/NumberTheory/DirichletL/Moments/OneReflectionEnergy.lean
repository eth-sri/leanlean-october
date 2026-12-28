module

public import OAI.NumberTheory.DirichletL.Moments.ReflectedUniformPair
public import OAI.NumberTheory.DirichletL.Moments.TwistedReflection

public section

namespace OAI

open scoped ComplexConjugate

namespace SevenEighths.CenteredMomentOneReflectionEnergy

open HeckeFamily CenteredMomentComparisonReflection

lemma polynomial_inverse_plain (χ) (W) (X) (hX : 0<X) :
    HeckeDyadic.polynomial χ.inverse false W X 0 0=
      conj (HeckeDyadic.polynomial χ false (fun x=>conj (W x)) X 0 0) := by
  rw [polynomial_plain _ _ _ hX,polynomial_plain _ _ _ hX,map_mul,map_inv₀,
    Complex.conj_ofReal,Complex.conj_tsum]
  congr 1
  apply tsum_congr
  intro I
  rw [map_mul,idealCoeff_inverse_conj,Complex.conj_conj]
