module

public import OAI.NumberTheory.DirichletL.Hecke.ReciprocalBound

@[expose] public noncomputable section

namespace OAI

open Set

namespace SevenEighths.HeckeDyadic

open HeckeFamily

abbrev NonzeroIdeal := UnrestrictedIdealReindex.NonzeroIdeal

private instance : Countable O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable

instance : Countable (Ideal O) := ConcretePrimeRowBridge.idealGenerator_injective.countable

section
variable (I : NonzeroIdeal)

def norm : ℝ := I.val.absNorm

theorem norm_pos : 0 < norm I := by
  unfold norm
  exact_mod_cast Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr I.property)

end

section
variable (χ : Character) (inverse : Bool)

section
variable (I : Ideal O)

def coefficient  :=
  if inverse then UniqueFactorizationMonoid.moebius I *idealCoeff χ I else idealCoeff χ I

theorem coefficient_norm_le :
    ‖coefficient χ inverse I‖ ≤ 1 := by
  cases inverse
  · exact idealCoeff_norm_le_one χ I
  · change ‖ UniqueFactorizationMonoid.moebius I *idealCoeff χ I‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (CubicEisenstein.norm_ideal_moebius_le_one I)).trans
      (idealCoeff_norm_le_one χ I)

end

@[simp] theorem coefficient_zero : coefficient χ inverse 0 = 0 := by
  cases inverse
  · exact idealCoeff_zero χ
  · change UniqueFactorizationMonoid.moebius 0 *idealCoeff χ 0 = 0
    grind

end

section
variable (σ ω : ℝ)

def shift  := σ - ω *Complex.I

@[simp] theorem shift_re : (shift σ ω).re = σ := by simp [shift]

end

variable (χ : Character) (inverse : Bool)

section
variable (W : ℝ → ℂ) (D σ ω : ℝ)

def summand (I)  :=
  coefficient χ inverse I.val * W (norm I/D) * (norm I/D : ℝ) ^(-shift σ ω)

def polynomial  :=
  D ^(-(1/2 : ℂ)) * ∑' I : NonzeroIdeal, summand χ inverse W D σ ω I

end

def series (s)  :=
  if inverse then HeckeReciprocal.reciprocal χ s else LFunction χ s

theorem series_eq_tsum {s } (hs : 1 < s.re) :
    series χ inverse s =
      ∑' I : NonzeroIdeal, coefficient χ inverse I.val * norm I ^(-s) := by
  rw [show ∑' I : NonzeroIdeal, coefficient χ inverse I.val * (norm I : ℂ)^(-s) = ∑' I : Ideal O, coefficient χ inverse I * CubicEisenstein.fullIdealWeight s I by
      rw [← show ∑' I : NonzeroIdeal, coefficient χ inverse I.val * CubicEisenstein.fullIdealWeight s I.val = ∑' I : Ideal O, coefficient χ inverse I * CubicEisenstein.fullIdealWeight s I by
          apply tsum_subtype_eq_of_support_subset
            (s := {I : Ideal O | I ≠ 0})
            (f := fun I => coefficient χ inverse I * CubicEisenstein.fullIdealWeight s I)
          intro I hI hi
          subst I
          exact hI (by
            grind [coefficient_zero])]
      apply tsum_congr
      intro I
      rw [CubicEisenstein.fullIdealWeight, ite_eq_right I.property]
      simp only [norm, Complex.ofReal_natCast]]
  cases inverse
  · exact LFunction_eq_series χ hs
  · change HeckeReciprocal.reciprocal χ s = _
    rw [HeckeReciprocal.reciprocal_eq_inv χ (by
        intro h
        norm_num [h] at hs) (by
        intro h
        norm_num [h] at hs), LFunction_eq_series χ hs,
      ← IdealEuler.inverseSeries_eq_inv _ (idealCoeff_norm_le_one χ) s hs]
    apply tsum_congr
    intro I
    simp only [coefficient,  ite_true, IdealEuler.weighted,
      IdealEuler.normWeight, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    ring
