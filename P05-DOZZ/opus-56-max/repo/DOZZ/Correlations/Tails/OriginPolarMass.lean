module

public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.GMC.SharpMoments.MomentRange
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Correlations.Tails.TranslatedPolar
public import DOZZ.Correlations.Tails.TranslatedField
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) {A : TwoSidedPath} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ}
  (hM : IsGMCOf P X γ M) {O : Set ℂ} (ho : IsOpen O) (hb : Bornology.IsBounded O)
  (hn : O.Nonempty)

include hX hγ hγ2 hM ho hb hn

/-- On bounded nonempty open sets, the unweighted chaos mass is positive and finite almost surely. -/
theorem open_mass_pos_finite_ae :
    ∀ᵐ ω ∂P, M ω O ≠ 0 ∧ M ω O ≠ ⊤ := by
  have hm := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM O ho.measurableSet
  have hp : (1 : ℝ) < 4 / γ ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith
  have hi := (equatorGFF_GMC_moment_range hX hγ hγ2 hM 1 ho hb hn).mpr hp
  have hi' := (equatorGFF_GMC_moment_range hX hγ hγ2 hM _ ho hb hn).mpr
    (show (-1 : ℝ) < 4 / γ ^ 2 by linarith)
  filter_upwards [ae_lt_top' (hm.pow_const (1 : ℝ)) hi.ne,
    ae_lt_top' (hm.pow_const (-1 : ℝ)) hi'.ne] with ω h1 h2
  constructor
  · intro hz
    simp_all
  · simpa using h1.ne

/-- Every real power below the bulk threshold is integrable for the real retained mass. -/
theorem open_mass_real_power_integrable {p : ℝ} (hp : p < 4 / γ ^ 2) :
    Integrable (fun ω => (M ω O).toReal ^ p) P := by
  have hm := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM O ho.measurableSet
  refine ⟨(show AEMeasurable _ P by fun_prop).aestronglyMeasurable, ?_⟩
  calc
    _ = ∫⁻ ω, M ω O ^ p ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ open_mass_pos_finite_ae hX hγ hγ2 hM ho hb hn ] with ω hω
      rw [Real.enorm_of_nonneg (by positivity),
        ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hω.1 hω.2), ENNReal.ofReal_toReal hω.2]
    _ < ⊤ :=  (equatorGFF_GMC_moment_range hX hγ hγ2 hM p ho hb hn).mpr hp

omit ho hb hn

/-- Subcritical individual charges give a positive finite Coulomb mass almost surely, independently
of the sign of the Seiberg exponent. -/
theorem coulomb_mass_pos_finite_ae {N : ℕ} (z : Fin N → ℂ) (hz : Function.Injective z) (α : Fin N → ℝ) {αinf : ℝ} (ha : ∀ k, α k < Q γ) (hi : αinf < Q γ) :
    ∀ᵐ ω ∂P, coulombMass γ (M ω) α z αinf ≠ 0 ∧
      coulombMass γ (M ω) α z αinf ≠ ⊤ := by
  have hk0 k : 0 < 2 / γ * (_ - _) := mul_pos (by positivity) (sub_pos.mpr (ha k))
  have e1 : ∀ᶠ t in 𝓝[>] _, t ∈ Ioo 0 (4 / γ ^ 2) := Ioo_mem_nhdsGT (by positivity)
  have e2 : ∀ᶠ t in 𝓝[>] _, t ∈ Ioo 0 (2 / γ * (_ - αinf)) := Ioo_mem_nhdsGT (mul_pos (by positivity) (sub_pos.mpr hi))
  obtain ⟨t, ht⟩ := (e1.and (e2.and (eventually_all.mpr fun k => Ioo_mem_nhdsGT (hk0 k)))).exists
  obtain ⟨hR, hzR⟩ := coulomb_exterior_radius_bounds z
  filter_upwards [ae_lt_top' ((gmc_coulombMass_aemeasurable hX hγ hγ2 hM z α αinf).pow_const t) (coulombMass_moment_lt_top_of_pos hX hγ hγ2 hM z hz α αinf ht.1.1 ht.1.2 (fun k => (ht.2.2 k).2) ht.2.1.2).ne,  gmc_ball_mass_pos_ae hX hγ hγ2 hM (1 + 2 * ∑ j, ‖z j‖ + 1 : ℝ) (1 / 8) (by norm_num) ] with ω hf hp
  constructor
  · exact (lt_of_lt_of_le (by positivity)
      (coulombMass_ge_exterior_ball (M ω) α γ z αinf hR hzR)).ne'
  · intro htop
    simp_all

omit hX hγ hγ2 hM

theorem origin_polar_measure_eq (M : Measure ℂ) :
    translatedPolarMeasure γ 0 A M (fun _ => 1) 0 = lateralProjectedGMC γ A M := by
  unfold translatedPolarMeasure lateralProjectedGMC
  rw [show (fun x : ℂ => ENNReal.ofReal _ *
       if x = 0 then 0 else ENNReal.ofReal
        _ ) =
       fun x : ℂ => ENNReal.ofReal (if ‖x‖ = 0 then 0 else
        Real.exp (-γ * A (-Real.log ‖x‖) + γ * Q γ * |Real.log ‖x‖|))  by
      funext x
      by_cases hx : x = 0
      · simp_all
      simp [translatedLogRadius, ite_eq_right hx]]
  congr 1
  funext x
  simp [translatedLogRadius]

/-- Removing the radial Wick factor identifies the canonical singular mass with its inward
drifted Brownian exponential integral, without changing the insertion at the origin. -/
theorem origin_singular_mass_polar {α : ℝ} {M : Measure ℂ} (hM0 : M {0} = 0) :
    localSingularMass (fun _ : Unit => M) (fun _ => 1) 0 γ α () =
      ∫⁻ t,  if 0 < t then ENNReal.ofReal
        (Real.exp (γ * (A t - (Q γ - α) * t))) else 0 
          ∂lateralProjectedGMC γ A M := by
  rw [localSingularMass_translatedPolar γ α 0 A measurable_const hM0, origin_polar_measure_eq]
  simp

end DOZZ.Proofs
