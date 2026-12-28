module

public import DOZZ.GMC.Moments.InversionCutoff
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.WeightedCutoff.UniformGamma
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {w : BoundedContinuousFunction ℂ ℝ}
  (hw : ∀ z, 0 ≤ w z)

include hw

theorem weightedTotal_eq_integral {μ : Measure ℂ} (hμ : IsFiniteMeasure μ) :
    ((μ.withDensity  fun z => ENNReal.ofReal (w z) ) Set.univ).toReal =
      ∫ z, w z ∂μ := by
  let W (z : ℂ) := ENNReal.ofReal (w z)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hconst : ∫ z, (1 : BoundedContinuousFunction ℂ ℝ) z ∂μ.withDensity W =
      ((μ.withDensity W) Set.univ).toReal := by
    rw [← Measure.real_def]
    simp
  have hInt := integral_withDensity_eq_integral_toReal_smul hW hWlt (1 : BoundedContinuousFunction ℂ ℝ)
  aesop
where
  hWlt : ∀ᵐ z ∂μ, ENNReal.ofReal _ < ∞ := ae_of_all _  fun z => ENNReal.ofReal_lt_top

include hX hXc

/-- A fixed nonnegative bounded-continuous weight gives convergence of the weighted total
cutoff mass for every `IsGMCOf` limit. -/
theorem regularizedGMC_withDensity_univ_mass_tendstoInMeasure {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) :
    TendstoInMeasure P
      (fun r ω => (((regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal (w z))) Set.univ).toReal) atTop
      (fun ω => ((M ω).withDensity
        (fun z => ENNReal.ofReal (w z)) Set.univ).toReal) := by
  obtain ⟨Yc, hYc, hYlim⟩ := hM.2
  have hleft r :
      (fun ω => (((regularizedGMC P Xc γ r ω).withDensity
        fun z => ENNReal.ofReal (w z)) Set.univ).toReal) =ᵐ[P]
        fun ω => ∫ z, w z ∂regularizedGMC P Xc γ r ω := by
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω
    exact weightedTotal_eq_integral hw hω
  exact TendstoInMeasure.congr (fun r => (hleft r).symm) (show (fun ω => ((M ω).withDensity _ Set.univ).toReal) =ᵐ[P]
        fun ω => ∫ z, w z ∂M ω by exact ae_of_all P fun ω => weightedTotal_eq_integral hw (hM.1 ω)).symm (by
      have hcut r :
          (fun ω => ∫ z, w z ∂regularizedGMC P Xc γ r ω) =ᵐ[P]
            fun ω => ∫ z, w z ∂regularizedGMC P Yc γ r ω := by
        filter_upwards [regularizedGMC_ae_eq_of_circleAverage P hX r γ hXc hYc]
          with ω hω
        grind
      exact TendstoInMeasure.congr (fun r => (hcut r).symm)
        (by simp) (hYlim w))

omit hw

theorem equatorGFF_GMC_weighted_cutoff_bound (hγ : 0 < γ) (hγ2 : γ < 2) {T : Set (ℝ × ℝ)} (hT : IsCompact T) (hTadm : ∀ t ∈ T, t.1 < Q γ ∧ 0 < t.2 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1))) {K : Set ℂ} (hK : IsCompact K) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ C , 0 < C ∧ ∀ t ∈ T, ∀ z ∈ K, ∀ δ R ,
      0 < δ → δ ≤ R → R ≤ r₀ →
       ∫⁻ ω,
        ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω) t.2 ∂P  ≤
        ENNReal.ofReal (C * Real.rpow R
          (γ * (Q γ - t.1) * t.2 - γ ^ 2 * t.2 ^ 2 / 2)) := by
  have hΓ2 : {γ} ⊆ Set.Ioo (0 : ℝ) 2 := by
    grind
  have hadm : ∀ g ∈ ({γ} : Set ℝ), ∀ t ∈ T, t.1 < Q g ∧ 0 < t.2 ∧
      t.2 < min (4 / g ^ 2) (2 / g * (Q g - t.1)) := by
    grind
  obtain ⟨C, hC, hbound⟩ := equatorGFF_GMC_weighted_cutoff_bound_uniform_gamma hX isCompact_singleton hXc hΓ2 hT hK hr₀ hadm
  tauto

end DOZZ.Proofs
