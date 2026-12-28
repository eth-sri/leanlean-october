module

public import OAI.NumberTheory.DirichletL.Hecke.IdealOperations
public import OAI.NumberTheory.DirichletL.Hecke.Euler

public section

namespace OAI

open Complex

open scoped ComplexConjugate

namespace SevenEighths.HeckeFamily

variable (χ : Character)

theorem idealCoeff_inverse_conj (J) :
    idealCoeff χ.inverse J=conj (idealCoeff χ J) := by
  let : Finite (O ⧸ χ.modulus) := Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  by_cases hJ : J=0
  · grind
  have hg := ConcretePrimeRowBridge.idealGenerator_ne_zero J hJ
  rw [←ConcretePrimeRowBridge.span_idealGenerator J,
    idealCoeff_span χ.inverse hg,idealCoeff_span χ hg]
  exact (MulChar.star_apply' χ.residue _).symm

theorem LFunction_inverse_conj (hχ : χ.residue≠1) (s) :
    LFunction χ.inverse s=conj (LFunction χ (conj s)) := by
  have he : LFunction χ.inverse= fun z => conj (LFunction χ (conj z)) := by
    apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr (LFunction_entire_nonprincipal χ.inverse (by
            change χ.residue⁻¹≠1
            simpa only [ne_eq,inv_eq_one] using hχ))).eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr (by
          intro z
          simpa only [Function.comp_def,conj_conj] using
            (LFunction_entire_nonprincipal χ hχ (conj z)).conj_conj)) (z₀ := 2)
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds (by norm_num)] with z hz
    rw [LFunction_eq_ideal_tsum χ.inverse hz,LFunction_eq_ideal_tsum χ (by simpa using hz),conj_tsum]
    exact tsum_congr (by
        intro J
        by_cases hJ : J=0
        · subst J
          simp only [idealTerm,map_zero,zero_div]
        have hN : (0 : ℝ)<J.absNorm := by
          exact_mod_cast Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hJ)
        have hpow := Complex.cpow_conj ((J.absNorm : ℝ) : ℂ) (conj z)
          (by rw [Complex.arg_ofReal_of_nonneg hN.le]; exact Real.pi_ne_zero.symm)
        simp only [conj_ofReal, conj_conj] at hpow
        unfold idealTerm
        rw [idealCoeff_inverse_conj,map_div₀]
        congr 1)
  grind
