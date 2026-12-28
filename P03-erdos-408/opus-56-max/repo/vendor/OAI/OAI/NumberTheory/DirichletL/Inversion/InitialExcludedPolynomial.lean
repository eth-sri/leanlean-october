module

public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedSource
public import OAI.NumberTheory.DirichletL.Inversion.InitialRawDictionary
public import OAI.NumberTheory.DirichletL.Hecke.ModulusRefinement

public section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseInitialExcludedPolynomial

open HeckeFamily HeckeDyadic UniqueFactorizationMonoid

local notation "O"=>HeckeFamily.O

theorem prime_product_squarefree (S:Finset (Ideal O))(hS:∀P∈S,Prime P):
    Squarefree (∏P∈S,P) := by
  apply (squarefree_iff_nodup_normalizedFactors (Finset.prod_ne_zero_iff.mpr (fun P hP=>(hS P hP).ne_zero))).mpr
  rw [show normalizedFactors (∏P∈S,P)=S.val by simpa using normalizedFactors_prod_of_prime (m:=S.val) (fun P hP=>hS P hP)]
  exact S.nodup

section
variable (χ : Character)

theorem deleted_coefficient_product(S)
    (hS:∀P∈S,Prime P)(I):
    idealCoeff (χ.excludePrimes S hS) I=
      if IsCoprime I (∏P∈S,P) then idealCoeff χ I else 0 := by
  rw [idealCoeff_excludePrimes,IsCoprime.prod_right_iff]
  congr 1

theorem polynomial_all_ideals(W)(X σ t):
    polynomial χ true W X σ t= X ^(-(1/2:ℂ))*
      ∑'I:Ideal O, moebius I *idealCoeff χ I*
        (W (I.absNorm /X)* (I.absNorm /X:ℝ) ^(-shift σ t)) := by
  unfold polynomial
  congr 1
  let f:Ideal O→ℂ:=fun I=>(moebius I:ℂ)*idealCoeff χ I*
    (W (I.absNorm/X)*(I.absNorm/X)^(-shift σ t))
  calc
    _=_:=by
      apply tsum_congr
      intro I
      simp only [summand,coefficient,ite_true,HeckeDyadic.norm,f]
      ring
    _=_:= tsum_subtype_eq_of_support_subset (by
            intro I hi hz
            subst I
            exact hi (by grind))

end

theorem scale_normalization (X n)(hX:0<X)(hn:0<n):
    n ^(-(1/2:ℂ))* (X/n:ℝ) ^(-(1/2:ℂ))=(X:ℂ)^(-(1/2:ℂ)) := by
  rw [←Complex.mul_cpow_ofReal_nonneg hn.le (div_pos hX hn).le,
    ←Complex.ofReal_mul,mul_div_cancel₀ _ hn.ne']
