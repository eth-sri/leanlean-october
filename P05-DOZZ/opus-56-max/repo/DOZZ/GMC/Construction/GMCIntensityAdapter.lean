module

public import DOZZ.GMC.Moments.RegularizedScale
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.Construction.GMCIntensityL1
public import DOZZ.GMC.Moments.InversionKernelLaw
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.SharpMoments.PaleyZygmund
import DOZZ.Statements.GMC.GmcRootedMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.OpenPos
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) {A : Set ℂ} (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hA : MeasurableSet A)
  (hM : IsGMCOf P X γ M)

include hA

theorem integral_indicator_one_toReal {μ : Measure ℂ} :
    ∫ x, A.indicator (fun _ : ℂ => 1) x ∂μ = (μ A).toReal := by
  rw [integral_indicator_const 1 hA, Measure.real_def, smul_eq_mul, mul_one]

include hX hγ hγ2 hM

/-- Uniform `L¹` convergence for the singleton charge and the indicator of a bounded Borel set
implies the bounded-mass hypothesis in the general intensity bridge. -/
theorem equatorGFF_GMC_bounded_mass_l1_of_uniform_L1 {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {R : ℝ} (hAR : A ⊆ Metric.closedBall 0 R) :
    Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal
      |(regularizedGMC P Xc γ r ω A).toReal - (M ω A).toReal| ∂P)
      atTop (𝓝 0) := by
  classical
  let I : Set ℝ := {γ}
  let K  := Metric.closedBall (0 : ℂ) R
  let Mfam : ℝ → Ω → Measure ℂ := fun η =>
    if hη : η ∈ Set.Ioo (0 : ℝ) 2 then Classical.choose ((show ∀ η ∈ Set.Ioo (0 : ℝ) 2, ∃ N ,
      IsGMCOf P X η N by
      intro η hη
      obtain ⟨_, N, _, hN⟩ :=
        equatorGFF_circle_average_GMC_exists P X hX η hη.1 hη.2
      grind) η hη) else 0
  have hMfam : ∀ η ∈ Set.Ioo (0 : ℝ) 2, IsGMCOf P X η (Mfam η) := by
    grind
  have hγI : γ ∈ I := by grind
  let fA  := A.indicator fun _ => (1 : ℝ)
  have hfA : Measurable fA := measurable_const.indicator hA
  have hfBound x : |fA x| ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [fA, hx]
  have hfSupport : ∀ x ∉ K, fA x = 0 := by
    intro x hxK
    by_cases hxA : x ∈ A
    · grind
    simp [fA, hxA]
  have hRegIntegral (r : ℝ) : ∀ᵐ ω ∂P,
      ∫ x, fA x ∂regularizedGMC P Xc γ r ω =
        (regularizedGMC P Xc γ r ω A).toReal := by
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω
    apply integral_indicator_one_toReal <;> assumption
  have hMIntegral ω : ∫ x, fA x ∂_ = (M ω A).toReal := integral_indicator_one_toReal  hA
  have hbound r :
      ∫⁻ ω, ENNReal.ofReal
        |(regularizedGMC P Xc γ r ω A).toReal - (M ω A).toReal| ∂P ≤ (fun r => ⨆ η ∈ I, ⨆ (f : ℂ → ℝ) (_ : Measurable f)
                                                      (_ : ∀ x, |f x| ≤ 1) (_ : ∀ x ∉ K, f x = 0),
                                                      ∫⁻ ω, ENNReal.ofReal
                                                        |∫ x, f x ∂regularizedGMC P Xc η r ω - ∫ x, f x ∂Mfam η ω| ∂P) r := by
    rw [show ∫⁻ ω, ENNReal.ofReal
          _ ∂P =
        ∫⁻ ω, ENNReal.ofReal
          |∫ x, fA x ∂regularizedGMC P Xc γ r ω - ∫ x, fA x ∂Mfam γ ω| ∂P by
        apply lintegral_congr_ae
        filter_upwards [hRegIntegral r,  equatorGFF_GMC_unique_ae   P hX γ hM (hMfam γ ⟨hγ, hγ2⟩) ] with ω hω hωM
        grind]
    refine le_iSup_of_le γ ?_
    refine le_iSup_of_le (show γ ∈ I by assumption) ?_
    refine le_iSup_of_le fA ?_
    simp_all
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      exact equatorGFF_GMC_uniform_L1 (P := P) (X := X) (Xc := Xc) (Mfam := Mfam) (K := K) hX hXc hMfam I (by grind) (by grind) (isCompact_closedBall _ _) 1)
    (fun r => zero_le) hbound

/-- Exact expected GMC mass on every measurable set. -/
theorem equatorGFF_GMC_intensity :
    ∫⁻ ω, M ω A ∂P = gmcReferenceMeasure A := by
  obtain ⟨Xc, hXc, _⟩ := hM.2
  grind [equatorGFF_GMC_intensity_of_bounded_mass_l1, equatorGFF_GMC_bounded_mass_l1_of_uniform_L1]

omit hA

/-- The exact intensity forces the limiting chaos to be nonzero almost surely. -/
theorem equatorGFF_GMC_nontrivial :
    ¬ ∀ᵐ ω ∂P, M ω = 0 := by
  apply  show ∀ (hIntensity : ∀ A : Set ℂ, MeasurableSet A → ∫⁻ ω, M ω A ∂P = gmcReferenceMeasure A), ¬ ∀ᵐ ω ∂P, M ω = 0 by
      intro hIntensity
      intro hzero
      let B  := Metric.ball (0 : ℂ) 1
      have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
      have hmassZero : ∀ᵐ ω ∂P, M ω B = 0 := by
        filter_upwards [hzero] with ω hω
        rw [hω]
        simp
      have hmass : ∫⁻ ω, _ ∂P = 0 := (lintegral_congr_ae hmassZero).trans (by simp)
      exact (show 0 < gmcReferenceMeasure (Metric.ball (0 : ℂ) 1) by
          let B  := Metric.ball (0 : ℂ) 1
          have hvolume : 0 < volume B := Metric.measure_ball_pos volume 0 (by norm_num)
          have hle : volume B ≤ gmcReferenceMeasure B := by
            rw [gmcReferenceMeasure, withDensity_apply _ Metric.isOpen_ball.measurableSet]
            exact Eq.trans_le (by simp) (setLIntegral_mono (s := B) (f := fun _ : ℂ => (1 : ℝ≥0∞))
                    (g := fun x => ENNReal.ofReal _)
                    (by fun_prop [normPlus])
                    fun x hx => by
                     simp [show normPlus x = 1 by simp [normPlus, max_eq_left (show ‖x‖ < 1 by simpa [B] using hx).le]])
          grind).ne' (by grind) 
  grind [equatorGFF_GMC_intensity]

end DOZZ.Proofs
