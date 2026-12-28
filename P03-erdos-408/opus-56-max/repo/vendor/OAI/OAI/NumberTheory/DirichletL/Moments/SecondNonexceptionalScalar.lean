module

public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalFamily
public import OAI.NumberTheory.DirichletL.Moments.SecondPhysicalCost
public import OAI.NumberTheory.DirichletL.Moments.SourceBlockWindows

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondNonexceptionalScalar

open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondPhysicalBlock CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit CenteredMomentSectorLocalization CenteredMomentSecondRadicalBudget CenteredMomentSourceBlockWindows CenteredMomentSourceDyadicShell

local notation "O" => HeckeFamily.O

lemma scalar_cancel (K G V U c d x y h q M)
    (hc:0<c)(hd:0<d)(hx:0<x)(hy:0<y)(hU:0<U)(hq:0≤q) :
    K/(Real.sqrt c*Real.sqrt d*Real.sqrt x*Real.sqrt y) *(G/U)/Real.sqrt (c*d)*
      (M*U*V*h)/(1+q)=M*(K*G*V/(c*d) *h/(x*y))/(1+q)*Real.sqrt (x*y) := by
  rw [Real.sqrt_mul hc.le,Real.sqrt_mul hx.le]
  grind

variable (η : Character)

def childEnvelope(C D:Ideal O)(U)(n:Fin 4→ℤ) :=
  fixedFactor *η.modulus.absNorm*(∏P∈U,P.val).absNorm*
    (Ideal.span {nonunitFrequencyGenerator C D U}).absNorm*dyadicScale (n 1)

theorem actual_residual_sqrt_cap(t)(S:Finset (Ideal O))(β:Ideal O→ℂ)
    (C D:Ideal O)(hC:Supported C)(hD:Supported D)(U)
    (R)(rows:Finset O)(W)(K)(n)
    (Hsource)(hsource:∀I,β I≠0→(I.absNorm:ℝ)≤Hsource)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    Real.sqrt (dyadicScale (n 2)*dyadicScale (n 3))≤
      4*Hsource/Real.sqrt ((C.absNorm:ℝ)*D.absNorm) := by
  obtain ⟨I,J,hI,hJ,hwi,hwj⟩:=physicalBlock_column_witnesses η t S β C D hC hD U R rows W K n hne
  have hH:0≤Hsource:=by grind
  have hc:0<C.absNorm:=by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC.1)
  have hh:=Real.sqrt_le_sqrt (mul_le_mul ((residual_window_bounds C I hC.1 0 Hsource (n 2) (Nat.cast_nonneg _) (hsource _ hI) hwi).2) ((residual_window_bounds D J hD.1 0 Hsource (n 3) (Nat.cast_nonneg _) (hsource _ hJ) hwj).2) (dyadicScale_pos _).le (by positivity))
  rwa [show 4*Hsource/C.absNorm *(4*Hsource/D.absNorm)= (4*Hsource)^2/(C.absNorm*D.absNorm) by ring,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (by positivity)] at hh
