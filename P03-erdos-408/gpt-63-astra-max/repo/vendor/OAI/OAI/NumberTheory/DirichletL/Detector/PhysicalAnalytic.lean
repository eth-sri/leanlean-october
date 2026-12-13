module

public import OAI.NumberTheory.DirichletL.Detector.Physical
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeRow
open scoped Classical
open MeasureTheory ActualEisensteinCubic CubicEisenstein

theorem fullIdealWeight_norm_eq_of_re (s t : ℂ) (h : s.re = t.re) (I : EisIdeal) :
    ‖fullIdealWeight s I‖ = ‖fullIdealWeight t I‖ := by
  by_cases hI : I = 0
  · simp [hI, fullIdealWeight]
  · exact norm_fullIdealWeight s ⟨I, hI⟩ |>.trans
      <| (by rw [h] : _ = _).trans (norm_fullIdealWeight t ⟨I, hI⟩).symm

theorem fullIdealWeight_continuous (I : EisIdeal) : Continuous (fullIdealWeight · I) := by
  by_cases hI : I = 0
  · simp only [hI, fullIdealWeight]
    exact continuous_const
  · have hn : (Ideal.absNorm I : ℂ) ≠ 0 := by
      exact_mod_cast Ideal.absNorm_ne_zero_iff I |>.mpr
        <| Ring.HasFiniteQuotients.finiteQuotient hI
    simp only [fullIdealWeight, ite_eq_right hI]
    exact continuous_id.neg.const_cpow <| Or.inl hn

def rowMajorant (σ : ℝ) (p : EisIdeal × EisIdeal) : ℝ :=
  2 * (‖fullIdealWeight (σ : ℂ) p.1‖ * ‖fullIdealWeight (3 * (σ : ℂ)) p.2‖)

theorem rowMajorant_summable (σ : ℝ) (hσ : 1 < σ) : Summable <| rowMajorant σ := by
  exact fullIdealWeight_summable_norm (σ : ℂ) hσ |>.mul_of_nonneg
    (fullIdealWeight_summable_norm (3 * (σ : ℂ)) <| by norm_num; linarith)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) |>.mul_left 2

section
variable (S : EisIdeals) (D : EisIdeal) (Ψ : Eis →* ℂ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1)
include hΨ

theorem spectralSummand_vertical_bound (σ y : ℝ) (p : EisIdeal × EisIdeal) :
    ‖spectralSummand S D Ψ ((σ : ℂ) + y * Complex.I) p.1 p.2‖ ≤ rowMajorant σ p := by
  have h1 : ((σ : ℂ) + y * Complex.I).re = (σ : ℂ).re := by simp
  have h3 : (3 * ((σ : ℂ) + y * Complex.I)).re = (3 * (σ : ℂ)).re := by simp
  simpa only [rowMajorant, fullIdealWeight_norm_eq_of_re _ _ h1,
    fullIdealWeight_norm_eq_of_re _ _ h3] using
    spectralSummand_norm_le S D Ψ hΨ ((σ : ℂ) + y * Complex.I) p.1 p.2

variable (σ : ℝ) (hσ : 1 < σ)
include hσ

theorem spectralRow_continuous_vertical :
    Continuous fun y : ℝ => spectralRow S D Ψ <| (σ : ℂ) + y * Complex.I := by
  apply continuous_tsum _ (rowMajorant_summable σ hσ)
    fun p y => spectralSummand_vertical_bound S D Ψ hΨ σ y p
  intro p
  have hc : Continuous fun y : ℝ => (σ : ℂ) + y * Complex.I := by fun_prop
  exact continuous_const.mul ((fullIdealWeight_continuous p.1).comp hc |>.mul
    (fullIdealWeight_continuous p.2 |>.comp <| continuous_const.mul hc))

theorem spectralRow_vertical_bound (y : ℝ) :
    ‖spectralRow S D Ψ <| (σ : ℂ) + y * Complex.I‖ ≤ ∑' p, rowMajorant σ p := by
  have hs := spectralRow_summable S D Ψ hΨ ((σ : ℂ) + y * Complex.I) <| by simpa using hσ
  exact norm_tsum_le_tsum_norm hs.norm |>.trans
    <| hs.norm.tsum_le_tsum (spectralSummand_vertical_bound S D Ψ hΨ σ y)
      <| rowMajorant_summable σ hσ

end

theorem verticalKernel_norm (Z : ℝ) (hZ : 0 < Z) (σ y : ℝ) :
    ‖(Z : ℂ) ^ ((σ : ℂ) + y * Complex.I) *
      Complex.exp (((σ : ℂ) + y * Complex.I) ^ 2)‖ =
      Z ^ σ * Real.exp (σ ^ 2) * Real.exp (-1 * y ^ 2) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hZ, Complex.norm_exp]
  rw [show (((σ : ℂ) + y * Complex.I) ^ 2).re = σ ^ 2 + -1 * y ^ 2 by
    simp [pow_two, Complex.mul_re, Complex.mul_im]
    ring, Real.exp_add]
  simp <;> ring

theorem spectralRow_vertical_integrable (S : EisIdeals) (D : EisIdeal)
    (Ψ : Eis →* ℂ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1) (σ : ℝ) (hσ : 1 < σ)
    (Z : ℝ) (hZ : 0 < Z) :
    Integrable fun y : ℝ => (Z : ℂ) ^ ((σ : ℂ) + y * Complex.I) *
      Complex.exp (((σ : ℂ) + y * Complex.I) ^ 2) *
      spectralRow S D Ψ ((σ : ℂ) + y * Complex.I) := by
  let B := ∑' p, rowMajorant σ p
  have hg := (integrable_exp_neg_mul_sq (b := 1) (by norm_num)).const_mul
    <| Z ^ σ * Real.exp (σ ^ 2) * B
  have hc : Continuous fun y : ℝ => (σ : ℂ) + y * Complex.I := by fun_prop
  have hk := (hc.const_cpow (Or.inl <| Complex.ofReal_ne_zero.mpr hZ.ne')).mul ((hc.pow 2).cexp)
  apply hg.mono' (hk.mul <| spectralRow_continuous_vertical S D Ψ hΨ σ hσ).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  dsimp only [Pi.mul_apply, Pi.pow_apply]
  rw [norm_mul, verticalKernel_norm Z hZ σ y]
  calc
    _ ≤ (Z ^ σ * Real.exp (σ ^ 2) * Real.exp (-1 * y ^ 2)) * B :=
      mul_le_mul_of_nonneg_left (spectralRow_vertical_bound S D Ψ hΨ σ hσ y)
        <| mul_nonneg (mul_nonneg (Real.rpow_nonneg hZ.le _) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by ring

end OAI.SevenEighths.ProbeRow

namespace OAI.SevenEighths.ProbePhysical
open MeasureTheory ActualEisensteinCubic CanonicalRowCompletion ProbeRow CanonicalQuadraticSieve

section
variable (C : CalibrationData) (a : Eis)

theorem CalibrationData.residueMonoid_norm_le_one :
    ‖C.residueMonoid a‖ ≤ 1 := by
  let :=
    ConcreteTraceCRT.finite_quotient_span C.generator_ne_zero
  let : Fintype <| Eis ⧸ ⟮C.generator⟯ := Fintype.ofFinite _
  apply FiniteRayExpansion.norm_char_le_one

theorem CalibrationData.Xi_norm_le_one :
    ‖C.Xi a‖ ≤ 1 := by
  change ‖C.residueMonoid a * idealRowHom C.generator ⟮a⟯‖ ≤ 1
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (C.residueMonoid_norm_le_one a) |>.trans
    <| idealRowHom_norm _ _

theorem CalibrationData.Xi_norm_one
    (ha : Supported ⟮a⟯) (hcop : IsCoprime C.generator a) :
    ‖C.Xi a‖ = 1 := by
  let : Finite <| Eis ⧸ ⟮C.generator⟯ :=
    ConcreteTraceCRT.finite_quotient_span C.generator_ne_zero
  let : Fintype <| Eis ⧸ ⟮C.generator⟯ := Fintype.ofFinite _
  have hu := CubicEisenstein.isUnit_quotient_span_iff C.generator a |>.mpr hcop
  have hξ : ‖C.residueMonoid a‖ = 1 := by
    exact (FiniteRayExpansion.norm_char_unit C.residue hu.unit)
  have hc : IsCoprime (⟮a⟯ : EisIdeal) ⟮C.generator⟯ :=
    Ideal.isCoprime_span_singleton_iff a C.generator |>.mpr hcop.symm
  have h6 := idealRowHom_sixth_mask C.generator ⟮a⟯ ha
  rw [idealRowHom_argument_pow _ _ _ ha, ite_eq_left hc] at h6
  change ‖C.residueMonoid a * idealRowHom C.generator ⟮a⟯‖ = 1
  rw [norm_mul, hξ, Complex.norm_eq_one_of_pow_eq_one h6 (by decide : (6 : ℕ) ≠ 0), mul_one]

end

theorem physicalRow_integrable (η : HeckeFamily.Character) (C : CalibrationData)
    (D : EisIdeal) (s : Eis) (hs : Supported ⟮s⟯) (m : Eis)
    (Z : ℝ) (hZ : 0 < Z) :
    Integrable fun y : ℝ => (Z : ℂ) ^ ((4 : ℂ) + y * Complex.I) *
      Complex.exp (((4 : ℂ) + y * Complex.I) ^ 2) *
      spectralRow C.excluded D (rowCoefficient η C.Xi s hs m) ((4 : ℂ) + y * Complex.I) := spectralRow_vertical_integrable C.excluded D (rowCoefficient η C.Xi s hs m)
    (rowCoefficient_norm_le_one η C.Xi C.Xi_norm_le_one s hs m)
    4 (by norm_num) Z hZ

end OAI.SevenEighths.ProbePhysical
