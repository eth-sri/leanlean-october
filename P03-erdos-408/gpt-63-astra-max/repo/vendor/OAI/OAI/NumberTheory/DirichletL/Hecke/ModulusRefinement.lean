module

public import OAI.NumberTheory.DirichletL.Hecke.FiniteDeletion

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeFamily
open scoped Classical Topology ComplexConjugate
open Complex

section
variable (χ : Character)

theorem idealCoeff_inverse_conj (J : Ideal O) :
    idealCoeff χ.inverse J=conj (idealCoeff χ J) := by
  let := Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  by_cases hJ : J=0
  · grind
  have hg := ConcretePrimeRowBridge.idealGenerator_ne_zero J hJ
  rw [←ConcretePrimeRowBridge.span_idealGenerator J,
    idealCoeff_span χ.inverse hg,idealCoeff_span χ hg]
  exact MulChar.star_apply' χ.residue _ |>.symm

theorem idealTerm_inverse_conj (s : ℂ) (J : Ideal O) :
    idealTerm χ.inverse s J=conj (idealTerm χ (conj s) J) := by
  by_cases hJ : J=0
  · subst J
    simp only [idealTerm,map_zero,zero_div]
  have hN : (0 : ℝ)<J.absNorm := by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hJ
  have hpow := Complex.cpow_conj (𝒩 J : ℂ) (conj s)
    <| by rw [Complex.arg_ofReal_of_nonneg hN.le]; exact Real.pi_ne_zero.symm
  simp only [conj_ofReal, conj_conj] at hpow
  unfold idealTerm
  rw [idealCoeff_inverse_conj,map_div₀]
  congr 1

theorem LFunction_inverse_conj (hχ : χ.residue≠1) (s : ℂ) :
    LFunction χ.inverse s=conj (LFunction χ <| conj s) := by
  have hA := LFunction_entire_nonprincipal χ.inverse <| by
    change χ.residue⁻¹≠1
    simpa only [ne_eq,inv_eq_one] using hχ
  have hB : Differentiable ℂ fun z => conj <| LFunction χ <| conj z := by
    intro z
    simpa only [Function.comp_def,conj_conj] using
      LFunction_entire_nonprincipal χ hχ (conj z) |>.conj_conj
  exact congr_fun (by
    apply Complex.analyticOnNhd_univ_iff_differentiable.mpr hA |>.eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hB) (z₀ := (2 : ℂ))
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds (by norm_num : (1 : ℝ)<(2 : ℂ).re)] with z hz
    rw [LFunction_eq_ideal_tsum χ.inverse hz,LFunction_eq_ideal_tsum χ <| by simpa using hz,conj_tsum]
    exact tsum_congr <| idealTerm_inverse_conj χ z) s

end

local instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K

variable (η : Character)

section
variable (M : Ideal O) (hM : M ≠ ⊥) (hle : M ≤ η.modulus)

def Character.refineModulus : Character :=
  Character.ofResidue M hM (ResidueCharacter.inflate hle η.residue)
    <| ResidueCharacter.inflate_global_units hle η.residue η.unit_trivial

theorem elementCoeff_refineModulus (n : O) :
    elementCoeff (η.refineModulus M hM hle) n =
      if IsUnit <| Ideal.Quotient.mk M n then elementCoeff η n else 0 :=
  ResidueCharacter.inflate_mk hle η.residue n

theorem idealCoeff_refineModulus (I : Ideal O) :
    idealCoeff (η.refineModulus M hM hle) I =
      if IsCoprime I M then idealCoeff η I else 0 :=
  IdealCharacter.ofResidue_source_mask M η.modulus _ _ _ _
    (ResidueCharacter.inflate_mk hle η.residue) I

end

theorem idealCoeff_source_mask (I : Ideal O) :
    idealCoeff η I = if IsCoprime I η.modulus then idealCoeff η I else 0 := by
  apply IdealCharacter.ofResidue_source_mask η.modulus η.modulus η.residue η.residue
    η.unit_trivial η.unit_trivial _ I
  intro n
  split_ifs with hn
  · rfl
  · exact MulChar.map_nonunit _ hn

variable (S : Finset <| Ideal O) (hS : ∀ P ∈ S, Prime P)

def Character.excludePrimes : Character :=
  η.refineModulus (η.modulus * ∏ P ∈ S, P)
    (mul_ne_zero η.modulus_ne_bot <| Finset.prod_ne_zero_iff.mpr fun P hP => hS P hP |>.ne_zero)
    Ideal.mul_le_left

theorem idealCoeff_excludePrimes (I : Ideal O) :
    idealCoeff (η.excludePrimes S hS) I =
      if ∀ P ∈ S, IsCoprime I P then idealCoeff η I else 0 := by
  rw [Character.excludePrimes, idealCoeff_refineModulus, IsCoprime.mul_right_iff,
    IsCoprime.prod_right_iff]
  by_cases hη : IsCoprime I η.modulus
  · simp only [hη, true_and]
  · simp [hη, show idealCoeff η I = 0 by simpa only [hη, ite_false] using idealCoeff_source_mask η I]

theorem excludePrimes_mask (I : Ideal O) :
    idealCoeff (η.excludePrimes S hS) I =
      if IsCoprime I (η.excludePrimes S hS).modulus then idealCoeff η I else 0 :=
  idealCoeff_refineModulus η _ _ _ I

end OAI.SevenEighths.HeckeFamily
