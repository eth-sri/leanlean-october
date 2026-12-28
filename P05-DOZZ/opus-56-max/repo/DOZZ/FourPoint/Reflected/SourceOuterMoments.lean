module

public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.GMC.SharpMoments.CutoffConvergence
import DOZZ.GMC.Moments.RhoMoment
public import DOZZ.FourPoint.Reflected.SourceLateralWitness
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.ParetoIncrement
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.FourPoint.Reflected.OuterMassLimit
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.Correlations.Tails.OriginPolarMass
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.FourPoint.Reflected.FullSpatialComparison
public import DOZZ.FourPoint.Reflected.SpatialBoundary
import Mathlib.Tactic
public import DOZZ.FourPoint.Reflected.LeadingRadialMoment
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.FourPoint.Reflected.ChargeShift
public import DOZZ.FourPoint.Reflected.MassFiniteness

@[expose] public noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (s α₁ : ℝ) (hM : IsGMCOf P X γ M)
  (α₂ α₃ : ℝ) (hα₂ : α₂ < Q γ) (z : ℂ) (hα₃ : α₃ < Q γ)

include hX hγ hγ2 hM in
/-- The normalization in the four-point moment gives exactly the shifted structure constant. -/
theorem fusion_normalized_rootedCoefficient {μ : ℝ} (hμ : 0 < μ) (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
    (2 * μ ^ (-p) / γ * Real.Gamma p) *
        (-p * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p) =
       -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re  *
        structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ := by
  dsimp only
  rw [show ∀ (α₁ α₂ α₃ p : ℝ), gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p = (planarGaussConstant (γ ^ 2 / 2) _).re * (∫⁻ ω, rho γ (M ω) (α₁ + γ / 2) α₂ α₃ ^ (-p - 1) ∂P).toReal by
      intro α₁ α₂ α₃ p
      unfold gammaHalfRootedCoefficient
      congr 2
      apply lintegral_congr_ae
      filter_upwards [fusion_gammaHalfRootedMass_eq_ae γ hγ hX hγ2 hM α₁ α₂ α₃,
        gmc_rho_eq_coulombMass_ae γ hX hγ hγ2 hM (α₁ + γ / 2) α₂ α₃]
        with ω hroot hrho
      simp_all]
  unfold structureConstant
  rw [show sExp .. = (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1 by
      unfold sExp
      grind]
  simpa using  by
                rw [Real.Gamma_add_one (div_pos (by linarith) hγ).ne']
                have hm : μ * μ ^ (-( (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ  + 1)) = μ ^ (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ)) := by
                  conv_lhs => lhs; rw [← Real.rpow_one μ]
                  rw [← Real.rpow_add hμ]
                  simp
                grind 

def fusionUnrootedSegment (γ α₁ α₂ α₃ t : ℝ) (z : ℂ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal t * coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ +
    ENNReal.ofReal (1 - t) * coulombMass γ μ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃

/-- The segment inverse power is a measurable functional of its measure. -/
theorem fusionUnrootedSegment_measurable (t : ℝ) :
    Measurable  fun μ  => fusionUnrootedSegment γ α₁ α₂ α₃ t z μ ^ s  :=
  (((fusion_measurable_coulombMass γ α₃).const_mul _).add
    ((fusion_measurable_coulombMass γ α₃).const_mul _)).pow_const s

include hX hγ hγ2 hM

include hα₂ hα₃ in
/-- The coincident zero-insertion mass is positive and finite almost surely. -/
theorem fusion_zeroMass_pos_finite_ae (hα₁ : α₁ < 2 / γ) :
    ∀ᵐ ω ∂P, coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ ≠ 0 ∧
      coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ ≠ ⊤ := by
  filter_upwards [coulomb_mass_pos_finite_ae hX hγ hγ2 hM ![0, 1] (by simp) ![α₁ - γ / 2, α₂] (by
      intro j
      fin_cases j
      · change α₁ - _ < _
        unfold Q
        linarith
      assumption) hα₃,
    gmc_rho_eq_coulombMass_ae γ hX hγ hγ2 hM (α₁ - γ / 2) α₂ α₃,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hω he h0 h1
  have hmass := coulombMass_at_zero_eq_rho γ α₁ (γ / 2) α₂ α₃ h0 h1
  grind

/-- Spatial segment expectations are measurable in interpolation time. -/
theorem fusion_segment_time_expectation_measurable {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable  fun t  => ∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ s).toReal *
       ∫ x, f x ∂M ω  ∂P  := by
  let _  := hX.1
  obtain ⟨N, hN, hfN, he⟩ := equatorGFF_GMC_measurable_version hX hγ hγ2 hM
  rw [show (fun t  => ∫ ω, (fusionUnrootedSegment .. ^ s).toReal *
       ∫ x, f x ∂M ω  ∂P) =
      fun t => ∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (N ω) ^ s).toReal *  ∫ x, f x ∂N ω  ∂P by
      funext t
      apply integral_congr_ae
      filter_upwards [he] with ω h
      grind]
  exact ((((((ENNReal.measurable_ofReal.comp measurable_fst).mul (((fusion_measurable_coulombMass ..).comp hN).comp measurable_snd)).add
           ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_fst)).mul (((fusion_measurable_coulombMass ..).comp hN).comp measurable_snd))).pow_const s).ennreal_toReal).mul
           ((fusion_measurable_real_integral_finite_family hN hfN (hf.comp measurable_snd)).comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

omit hX hγ hγ2 hM

/-- The inner region excludes the radial singularity. -/
def reflected_innerRegion (s : ℝ) : Set ℂ := {x | 0 < ‖x‖ ∧ ‖x‖ < s}

/-- The exterior excludes the fixed insertion roots. -/
def reflected_outerRegion (r : ℝ) : Set ℂ := {x | r < ‖x‖} ∩ ({0, 1} : Set ℂ)ᶜ

/-- Every geometric hypothesis of the full comparison holds on these literal regions. -/
theorem reflected_separated_region_geometry {r : ℝ} (_hs : 0 < s) (hr : 0 < r) (hr1 : r ≤ 1) (hsep : s/r ≤ 1/2) :
    IsOpen (reflected_innerRegion s) ∧ IsOpen (reflected_outerRegion r) ∧
    reflected_innerRegion s ⊆ ({0, 1})ᶜ ∧
    reflected_outerRegion r ⊆ ({0, 1})ᶜ ∧
    reflected_innerRegion s ⊆ Metric.ball 0 r ∧
    reflected_outerRegion r ⊆ (Metric.ball 0 r)ᶜ ∧
    (∀ x ∈ reflected_innerRegion s, ‖x‖ ≤  s/r *r) ∧
    (∀ x ∈ reflected_outerRegion r, r ≤ ‖x‖) ∧
    Metric.closedBall 3 (1/8) ⊆ reflected_outerRegion r := by
  have hsr : s ≤ r/2 := by
    have h := (div_le_iff₀ hr).mp hsep
    linarith
  refine ⟨(isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const), (isOpen_lt continuous_const continuous_norm).inter
          (by simp), ?_, inter_subset_right, ?_, ?_, ?_, fun x hx => hx.1.le, ?_⟩
  · intro x hx
    have hx0  := norm_pos_iff.mp hx.1
    have hx1 : x ≠ 1 := by
      intro hh
      have h := hx.2
      grind [norm_one]
    grind
  · intro x hx
    simpa using hx.2.trans_le (by linarith)
  · intro x hx hh
    have hn : ‖x‖ < r := by simp_all
    exact (not_lt_of_ge hx.1.le) hn
  · intro x hx
    rw [div_mul_cancel₀ s hr.ne']
    exact hx.2.le
  · intro x hx
    have hd : ‖x-(3 : ℂ)‖ ≤ 1/8 := by grind [Metric.mem_closedBall, dist_eq_norm]
    have hn := norm_sub_norm_le (3 : ℂ) x
    rw [norm_sub_rev, show ‖(3 : ℂ)‖ = 3 by norm_num] at hn
    have hxnorm : 1 < ‖x‖ := by linarith
    refine ⟨hr1.trans_lt hxnorm, ?_⟩
    have hx0  := norm_pos_iff.mp (zero_lt_one.trans hxnorm)
    have hx1 : x ≠ 1 := by intro hh; simp [hh] at hxnorm
    grind

include hX hγ hM hα₂ hα₃

/-- The actual retained source mass is positive and finite on one full-measure event. -/
theorem reflected_source_outerMass_positive_finite_ae (hγ₂ : γ < 2) (ξ : ℝ) (hα₁ : α₁ < Q γ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) (hr : ‖z‖^(1-ξ) ≤ 1) :
    ∀ᵐ ω ∂P, 0 < gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ∧
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ < ⊤ := by
  obtain ⟨C, _, hb⟩ := reflected_outerMass_inverse_moment_uniform hX hγ hγ₂ hM 1 (by norm_num) α₁ α₂ α₃
  filter_upwards [ reflected_coulombMass_ae_finite γ hX hγ hγ₂ hM ![z,0,1] (by
         intro i j hij
         fin_cases i <;> fin_cases j <;> simp_all) ![-γ/2,α₁,α₂] (by
         intro i
         fin_cases i
         · change _/2 < _
           unfold Q
           have hinv : 0 < 2/γ := div_pos (by norm_num) hγ
           linarith
         · assumption
         assumption) hα₃ , ae_lt_top' (((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ z ξ).comp_aemeasurable
                                        (equatorGFF_GMC_aemeasurable hX hγ hγ₂ hM)).pow_const _) ((hb z ξ hz hr).trans_lt ENNReal.ofReal_lt_top).ne] with ω hf hi
  constructor
  · apply pos_iff_ne_zero.mpr
    intro he
    simp_all
  · have hle : gammaHalfOuterMass γ α₁ α₂ α₃ _ z ξ ≤
        coulombMass γ (M ω) ![_/2,α₁,α₂] .. := lintegral_mono' Measure.restrict_le_self le_rfl
    grind

end DOZZ.Proofs
