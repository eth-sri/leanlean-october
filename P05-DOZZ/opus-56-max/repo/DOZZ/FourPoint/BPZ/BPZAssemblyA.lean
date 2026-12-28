module

public import DOZZ.FourPoint.BPZ.MomentReg
public import DOZZ.FourPoint.Fusion.OneRootedTaylor
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.FourPoint.BPZ.WardDefs
public import DOZZ.FourPoint.BPZ.SoftLimitB
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- An almost sure version of a GMC measure, with finite values, is a GMC measure. -/
theorem bpz_isGMCOf_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr}
    {M N : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (hNfin : ∀ ω, IsFiniteMeasure (N ω))
    (hMN : ∀ᵐ ω ∂P, M ω = N ω) : IsGMCOf P X γ N := by
  obtain ⟨-, Xc, hXc, hconv⟩ := hM
  refine ⟨hNfin, Xc, hXc, fun f => TendstoInMeasure.congr_right ?_ (hconv f)⟩
  filter_upwards [hMN] with ω h
  grind

/-- The reduced function only depends on the almost sure class of the measure. -/
theorem bpz_fourPointT_congr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : Ω → Measure ℂ} (hMN : ∀ᵐ ω ∂P, M ω = N ω) (μ α₀ : ℝ) (z : ℂ) :
    fourPointT P M γ μ α₀ α₁ α₂ α₃ z = fourPointT P N γ μ α₀ α₁ α₂ α₃ z := by
  unfold fourPointT
  have h :  ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α₀, α₁, α₂] ![z, 0, 1] α₃)
      (-fourPointSExp γ α₀ α₁ α₂ α₃) ∂P  =
      ∫⁻ ω, ENNReal.rpow (coulombMass γ (N ω) ![α₀, α₁, α₂] ![z, 0, 1] α₃)
        (-fourPointSExp γ α₀ α₁ α₂ α₃) ∂P :=
    lintegral_congr_ae (hMN.mono fun ω h => by grind)
  grind

/-- Off `0` and `1`, the reduced function is `K E[I^{-s}]`. -/
theorem bpz_fourPointT_eq_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (μ : ℝ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    fourPointT P M γ μ (-χ) α₁ α₂ α₃ z =
      2 * μ ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃) / γ * Real.Gamma (fourPointSExp γ (-χ) α₁ α₂ α₃) *
        ∫ ω, bpzSoftMassReal (γ * χ / 2) 0 (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ^
          (-fourPointSExp γ (-χ) α₁ α₂ α₃) ∂P := by
  rw [fourPointT_eq_bpzMass P X hX hγ hγ2 M hM ..]
  congr 1
  have hmeas : AEStronglyMeasurable (fun ω => bpzSoftMassReal (γ * χ / 2) 0
      (bpzBaseWeight γ χ α₁ α₂ α₃) .. ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃)) P :=
    (((bpz_measurable_softMassReal _ 0 measurable_bpzBaseWeight z).comp hMm).pow_const
      _).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[P] fun ω => bpzSoftMassReal (_ / 2) 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (M ω) z ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃) :=
    Eventually.of_forall fun ω => Real.rpow_nonneg (bpzSoftI_nonneg ..) _
  rw [integral_eq_lintegral_of_nonneg_ae h0 hmeas]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [bpzMass_pos_ae P X hX hγ hγ2 M hM 0 le_rfl zero_le_one z,
    bpzMass_lt_top_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ 0 z hz0 hz1] with ω hpos hfin
  have hI : bpzSoftMassReal (_ / 2) 0 _ .. =
      (bpzMass γ χ α₁ α₂ α₃ 0 ..).toReal := bpzSoftI_eq_toReal 0 (M ω) z
  rw [hI, ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hpos.ne' hfin.ne),
    ENNReal.ofReal_toReal hfin.ne]
  rfl

end DOZZ.Proofs

end
