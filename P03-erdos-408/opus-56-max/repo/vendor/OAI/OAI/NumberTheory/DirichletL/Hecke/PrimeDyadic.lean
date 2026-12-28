module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicMellin
public import OAI.NumberTheory.DirichletL.Hecke.LogDerivative

@[expose] public noncomputable section

namespace OAI

open Set

namespace SevenEighths.HeckePrimeDyadic

open HeckeFamily HeckeDyadic

private instance : Countable O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable

private instance : Countable (Ideal O) := ConcretePrimeRowBridge.idealGenerator_injective.countable

variable (χ : Character)

def coefficient (I : Ideal O)  :=
  IdealMangoldt.value I * idealCoeff χ I

def series (s)  := -deriv (LFunction χ) s / LFunction χ s

theorem series_eq_tsum {s } (hs : 1 < s.re) :
    series χ s = ∑' I : NonzeroIdeal, coefficient χ I.val * norm I ^(-s) := by
  change -deriv (LFunction χ) s / LFunction χ s = _
  rw [← IdealLogDerivative.coeff_LSeries_eq_neg_logDeriv_of_eq _ (idealCoeff_norm_le_one χ)
      (LFunction χ) (fun _ hz => LFunction_eq_series χ hz) s hs]
  change LSeries (IdealLogDerivative.coeff (idealCoeff χ)) s = _
  rw [← IdealLogDerivative.mangoldt_series_eq_LSeries _ (idealCoeff_norm_le_one χ) s hs, ← show ∑' I : NonzeroIdeal, IdealMangoldt.value I.val * IdealEuler.weighted (idealCoeff χ) s I.val = ∑' I : Ideal O, IdealMangoldt.value I * IdealEuler.weighted (idealCoeff χ) s I by
      apply tsum_subtype_eq_of_support_subset (s := {I : Ideal O | I ≠ 0})
        (f := fun I => IdealMangoldt.value I * IdealEuler.weighted (idealCoeff χ) s I)
      intro I hI hi
      subst I
      exact hI (by
        grind)]
  apply tsum_congr
  intro I
  simp only [coefficient, IdealEuler.weighted, IdealEuler.normWeight,
    MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, CubicEisenstein.fullIdealWeight]
  rw [ite_eq_right_iff.mpr (fun h => (I.property h).elim)]
  simp only [HeckeDyadic.norm, Complex.ofReal_natCast, mul_assoc]

def twistedCoefficient (σ freq : ℝ) (I : NonzeroIdeal)  :=
  coefficient χ I.val * norm I ^(-shift σ freq)

variable (W : ℝ → ℂ) (D σ freq : ℝ)

def summand (I : NonzeroIdeal)  :=
  coefficient χ I.val * W (norm I/D) * (norm I/D : ℝ) ^(-shift σ freq)

def polynomial  :=
  D ^(-(1/2 : ℂ)) * ∑' I : NonzeroIdeal, summand χ W D σ freq I
