module

public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.Fusion.RootedCoulombComplex
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.FourPoint.Fusion.MovingRootFiniteness
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Fusion.ExteriorMixedExpectation
public import DOZZ.FourPoint.Reflected.OuterMassLimit
import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.GMC.SharpMoments.SeibergPieces

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {α₁ α₂ α₃ : ℝ}
  (hβ : γ ^ 2 / 2 < γ * α₁) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {z : ℂ}
  (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4)

include hX hγ hγ2 hM hβ hα₁ hα₂ hα₃ hz hz4

/-- The literal local `r₂` spatial integral equals its rooted reference-measure integral. -/
theorem fusion_localR2_rooting {s : ℝ} (hs : s < 0) :
     ∫ ω, (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal *
       ∫ x in Metric.ball 0 (1 / 2),
        (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂M ω  ∂P  =
      ∫ x in Metric.ball 0 (1 / 2),
        (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) *
        (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
          ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let f x := (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ)
  have heq : (fun x : ℂ => (‖B.indicator
      (fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (x - z) ^ 2) x‖ : ℂ)) =
      B.indicator f := by
    funext x
    by_cases hx : x ∈ B
    · grind [Set.indicator_of_mem, fusion_secondKernel_norm, Complex.ofReal_div]
    simp_all
  have hz1 : z ≠ 1 := by
    grind [norm_one]
  have h := (fusion_rooted_coulomb_complex_integral (P := P) (X := X) (γ := γ) (M := M) (α := ![-γ / 2, α₁, α₂]) (αinf := α₃) (f := B.indicator f) hX hγ hγ2 hM (by
      intro j
      fin_cases j
      · change ‖z‖ ≤ 1; linarith
      · simp
      simp) s hs (fusion_coulombMass_finite_ae (P := P) (X := X) (γ := γ) (M := M) (αinf := α₃) hX hγ hγ2 hM ![-γ / 2, α₁, α₂] ![z, 0, 1] (by
           intro i j hij
           fin_cases i <;> fin_cases j <;> simp_all) (by
           intro j
           fin_cases j
           · change _ / 2 < _
             unfold Q
             nlinarith
           · change α₁ < _
             unfold Q
             linarith
           assumption) hα₃) (((Complex.measurable_ofReal.comp
((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
(measurable_const.prodMk measurable_id))).div (by fun_prop)).indicator Metric.isOpen_ball.measurableSet) (heq ▸ (fusion_localSecondKernel_integrable (γ := γ) α₁ α₂ α₃ z (by positivity) hβ (by have h := (lt_div_iff₀ hγ).mp hα₁; nlinarith) hz).norm.ofReal)).2.2.2
  rw [show (fun x  => B.indicator f x *
      (∫⁻ ω, coulombMass γ _
       _ _ α₃ ^ s ∂P).toReal) =
      B.indicator  fun x => f x *
        (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
         ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal  by
      funext x
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx]
      simp_all, integral_indicator  Metric.isOpen_ball.measurableSet , gmcReferenceMeasure_restrict_unit_chart  Metric.isOpen_ball.measurableSet fun x hx => by
     grind [Metric.mem_ball, dist_zero_right]] at h
  simpa only [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] using h

/-- The full pure spatial expectation is the sum of its local and exterior expectations.
The integrability needed for this signed split follows from rooting and the mass bound. -/
theorem fusion_mixedSpatial_expectation_split {p : ℝ} (hp : 0 ≤ p) :
    let I := fun ω => ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ)
    let f := fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ)
    (∫ ω, I ω * (∫ x, f x ∂M ω) ∂P) =
      (∫ ω, I ω * (∫ x in Metric.ball (0 : ℂ) (1 / 2), f x ∂M ω) ∂P) +
      (∫ ω, I ω * (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, f x ∂M ω) ∂P) := by
  intro I f
  let B := Metric.ball (0 : ℂ) (1 / 2)
  have hm := fusion_gammaHalfMass_pos_finite_ae γ hX α₁ hγ α₂ hγ2 α₃ hM hα₁ hα₂ hα₃ hz hz4
  obtain ⟨hfLocal, hiLocal, _, _⟩ := fusion_rooted_coulomb_complex_integral (f := B.indicator f) hX hγ hγ2 hM (by
      intro j
      fin_cases j
      · change ‖z‖ ≤ 1; linarith
      · simp
      · simp) (-p - 1) (by linarith) (hm.mono fun _ h => h.2.lt_top) (((Complex.measurable_ofReal.comp
                              ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
                                (measurable_const.prodMk measurable_id))).div (Complex.measurable_ofReal.comp ((measurable_id.sub_const z).norm.pow_const 2))).indicator Metric.isOpen_ball.measurableSet) (by
      have he : (fun x : ℂ => (‖B.indicator
          (fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (x - z) ^ 2) x‖ : ℂ)) =
          B.indicator f := by
        funext x
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, fusion_secondKernel_norm]
          simp only [f, Complex.ofReal_div]
        · simp only [Set.indicator_of_notMem hx, norm_zero, Complex.ofReal_zero]
      exact he ▸ (fusion_localSecondKernel_integrable α₁ α₂ α₃ z (by positivity) hβ (by
          have h := (lt_div_iff₀ hγ).mp hα₁
          nlinarith) hz).norm.ofReal)
  obtain ⟨C, _, hb⟩ := fusion_exteriorR2_expectation_bound hX hγ hγ2 hM hα₁ hα₂ hα₃ hp
  exact (integral_congr_ae (by
      filter_upwards [hfLocal, hm,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hωL hω hωz hω0 hω1
      rw [← integral_add_compl  Metric.isOpen_ball.measurableSet  (by
          simpa using  ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp hωL).union (show IntegrableOn (fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ)) (Metric.ball (0 : ℂ) (1 / 2))ᶜ (M ω) by
              have h : IntegrableOn (fun x : ℂ => (‖(gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (x - z) ^ 2‖ : ℂ))
                  (Metric.ball (0 : ℂ) (1 / 2))ᶜ (M ω) :=
                (fusion_exteriorSecondKernel_integrable γ α₁ α₂ α₃ hz4 (Eq.mpr (id (congrArg (fun _a => _a < ∞) (Eq.symm (Eq.symm (DOZZ.Proofs.gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z hωz hω0 hω1))))) (Ne.lt_top hω.right))).norm.ofReal
              simpa only [fusion_secondKernel_norm, Complex.ofReal_div] using h) ), mul_add])).trans (integral_add (by simpa only [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] using hiLocal) (hb z hz hz4).1)

end DOZZ.Proofs
