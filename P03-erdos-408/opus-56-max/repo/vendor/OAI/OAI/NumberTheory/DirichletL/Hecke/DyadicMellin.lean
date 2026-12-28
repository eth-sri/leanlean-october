module

public import OAI.NumberTheory.DirichletL.Hecke.Dyadic
public import OAI.NumberTheory.DirichletL.Hecke.StripActual

@[expose] public noncomputable section

namespace OAI

open MeasureTheory Set

open scoped ContDiff

namespace SevenEighths.HeckeDyadic

open HeckeFamily

private instance : Countable O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable

private instance : Countable (Ideal O) := ConcretePrimeRowBridge.idealGenerator_injective.countable

variable (χ : Character) (inverse : Bool)

def twistedCoefficient (σ freq) (I)  :=
  coefficient χ inverse I.val * norm I ^(-shift σ freq)

theorem polynomial_mellin (W)
    (a b) (ha : 0 < a) (hWs : Function.support W ⊆ Icc a b)
    (hW : ContDiff ℝ ∞ W) (D c σ freq : ℝ) (hD : 0 < D) (hc : 1 < c+σ) :
    polynomial χ inverse W D σ freq = 1/(2*Real.pi) *∫ t : ℝ,
      mellin W (c +t*Complex.I) *
        D ^(c +t*Complex.I +shift σ freq- 1/2) *
          series χ inverse (c +t*Complex.I +shift σ freq) := by
  rw [show polynomial χ inverse W D σ freq = (D : ℂ)^(shift σ freq-(1/2 : ℂ)) * ∑' I : NonzeroIdeal, twistedCoefficient χ inverse σ freq I * W (norm I/D) by
      have he (I : NonzeroIdeal) : summand χ inverse W D σ freq I =
          D^ shift σ freq * (twistedCoefficient χ inverse σ freq I * W (norm I/D)) := by
        unfold summand twistedCoefficient
        rw [CompletedGauss.positive_quotient_cpow_neg _ _ (norm_pos I) hD]
        ring
      unfold polynomial
      simp_rw [he]
      rw [tsum_mul_left, ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hD.ne')]
      congr 2
      ring, CompletedGauss.weightedMellin_inversion norm norm_pos
    (twistedCoefficient χ inverse σ freq) c (by
        apply ((CubicEisenstein.fullIdealWeight_summable_norm ((c+σ : ℝ) : ℂ)
              (by simpa using hc)).comp_injective Subtype.val_injective).of_nonneg_of_le (fun I => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_pos I).le _))
        intro I
        have hI : I.val ≠ 0 := I.property
        change ‖twistedCoefficient χ inverse σ freq I‖* norm I ^(-c) ≤
          ‖CubicEisenstein.fullIdealWeight ((c+σ : ℝ) : ℂ) I.val‖
        rw [CubicEisenstein.fullIdealWeight, ite_eq_right hI]
        change ‖twistedCoefficient χ inverse σ freq I‖* norm I ^(-c) ≤
          ‖(norm I : ℂ)^(-((c+σ : ℝ) : ℂ))‖
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos I)]
        simp only [Complex.neg_re, Complex.ofReal_re]
        unfold twistedCoefficient
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos I), Complex.neg_re, shift_re]
        calc
          _ = _ := by
            rw [mul_assoc, ← Real.rpow_add (norm_pos I)]
            congr 2
            ring
          _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg (norm_pos I).le _)
            (coefficient_norm_le χ inverse I.val))
    W a b ha hWs hW D hD]
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [show ∑' I : NonzeroIdeal, twistedCoefficient χ inverse σ freq I*(norm I : ℂ)^(-(↑c + ↑t * Complex.I)) = series χ inverse (↑c + ↑t * Complex.I +shift σ freq) by
      rw [series_eq_tsum χ inverse (by simpa using hc)]
      apply tsum_congr
      intro I
      unfold twistedCoefficient
      rw [mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (norm_pos I).ne')]
      congr 2
      ring]
  have he : (D : ℂ)^(shift σ freq- 1/2)*D^(c+t*Complex.I) =
      D^(c+t*Complex.I +shift σ freq- 1/2) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hD.ne')]
    congr 1
    ring
  grind
