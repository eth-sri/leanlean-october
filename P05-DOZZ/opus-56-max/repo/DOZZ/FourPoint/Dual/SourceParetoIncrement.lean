module

public import DOZZ.FourPoint.Reflected.MaximumParetoLaw
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
public import DOZZ.Brownian.Williams.MaximumGeometry
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Reflected.AnnularLower
public import DOZZ.FourPoint.ReflectedOuter.ZeroMassRelations
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import DOZZ.FourPoint.Dual.SourceRadialMoments
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.FourPoint.Reflected.SourceRadialMoments
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Distr} {P : Measure Ω} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ₂ : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {Xc : Ω → ℂ → ℝ → ℝ}
  (hc : IsCircleAverage P X Xc) (hγ : 0 < γ) {α₁ α₂ α₃ ξ h : ℝ} (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ)
  {p : ℝ} {W : Measure BrownianPath} (hα₃ : α₃ < Q γ) (hh : 0 ≤ h)
  (hW : IsBrownianReal (fun t p => p t) W) (hp : 0 < p) (hξ : 0 < ξ) (hξ1 : ξ < 1) {z : ℂ}
  (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1)

include hγ

/-- Transporting the signed scalar increment retains its genuine real integral, including
Lean's total integral convention when its parameters are not integrable. -/
theorem dual_reference_maximum_increment {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) {ν : ℝ} (hν : 0 < ν) {A b S : ℝ} :
    (∫ m, ((A+b*S*Real.exp (γ*m))^(-p)-A^(-p)) ∂brownianMaximumReferenceLaw ν) =
      ∫ w, ((A+b*S*w)^(-p)-A^(-p)) ∂paretoMeasure 1 (2*ν/γ) := by
  rw [← show (brownianMaximumReferenceLaw ν).map (fun m => Real.exp (γ*m)) = paretoMeasure 1 (2*ν/γ) by
      rw [← brownianPath_globalMaximum_map hν hB,
        AEMeasurable.map_map_of_aemeasurable (by fun_prop)
          (aemeasurable_driftedBrownianMaximum hν hB)]
      exact reflected_brownian_maximum_pareto_law hγ hB hν,
    integral_map (by fun_prop) (show Measurable  fun w  => (A+b*S*w)^(-p)-A^(-p)  by fun_prop).aestronglyMeasurable]

include hW

/-- Fubini transports the independent maximum in the full signed product expectation.
The two integrability bills are explicit so no total-integral fallback enters the passage. -/
theorem dual_maximum_product_increment_eq_pareto {Λ : Type*} [MeasurableSpace Λ] {R : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {ν : ℝ} (hν : 0 < ν) {A b : Ω → ℝ} {S : Λ → ℝ} (hInt : Integrable (fun v  =>
      (A v.1+b v.1*(Real.exp (γ*v.2.1)*S v.2.2))^(-p)-(A v.1)^(-p))
        (P.prod ((brownianMaximumReferenceLaw ν).prod R))) (hPareto : Integrable (fun v  => ∫ w,
      (A v.1+b v.1*S v.2*w)^(-p)-(A v.1)^(-p) ∂paretoMeasure 1 (2*ν/γ)) (P.prod R)) :
    (∫ v ,
      (A v.1+b v.1*(Real.exp (γ*v.2.1)*S v.2.2))^(-p)-(A v.1)^(-p)
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod R)) =
    ∫ v , (∫ w,
      (A v.1+b v.1*S v.2*w)^(-p)-(A v.1)^(-p) ∂paretoMeasure 1 (2*ν/γ)) ∂P.prod R := by
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  rw [integral_prod _ hInt, integral_prod _ hPareto]
  apply integral_congr_ae
  filter_upwards [hInt.prod_right_ae] with ω hω
  rw [integral_prod_symm _ hω]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [← dual_reference_maximum_increment hγ hW hν]
  grind

include hX hγ₂ hM hc hα₁ hα₂ hα₃ hh hp hξ hξ1 hz0 hz1 hz

/-- The actual source outer mass and likelihood allow Fubini transport of every
independent fixed nonnegative inner mass from the maximum to its Pareto variable. -/
theorem dual_source_fixed_maximum_increment_eq_pareto {S : Ω → ℝ} (hSm : AEMeasurable S P) (hS : ∀ᵐ ω ∂P, 0 ≤ S ω) (hPareto : Integrable (fun v  => ∫ w,
      ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ (Q γ-α₁) h Xc z v.1*S v.2*w)^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
        ∂paretoMeasure 1 (2*(Q γ-α₁)/γ)) (P.prod P)) :
    (∫ v ,
      ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ (Q γ-α₁) h Xc z v.1*(Real.exp (γ*v.2.1)*S v.2.2))^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
        ∂P.prod ((brownianMaximumReferenceLaw (Q γ-α₁)).prod P)) =
    ∫ v , (∫ w,
      ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ (Q γ-α₁) h Xc z v.1*S v.2*w)^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
        ∂paretoMeasure 1 (2*(Q γ-α₁)/γ)) ∂P.prod P := by
  let _  := hX.1
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
  let A ω := (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := dual_radial_scale γ (Q γ-α₁) h Xc z
  exact dual_maximum_product_increment_eq_pareto      (A := A) (b := b) (S := S) hγ hW (sub_pos.mpr hα₁) (dual_negative_increment_integrable (P := P) (p := p) (A := A) (b := b) (S :=  fun v : ℝ × Ω => Real.exp (γ*v.1)*S v.2 ) hp.le ((dual_source_outerMass_positive_finite_ae (P := P)  (M := M) (α₂ := α₂) (α₃ := α₃) γ α₁ z hX hγ hγ₂ hM ξ hα₁ hα₂ hα₃ hz0 hz1 hz (by
                                                                                          simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg z) hz
                                                                                            (sub_nonneg.mpr hξ1.le))).mono
                                                                                            fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne) (ae_of_all _ fun _ => (Real.exp_pos _).le) ((measurePreserving_snd.quasiMeasurePreserving.ae hS).mono
                                                                     fun v => mul_nonneg (by positivity)) ((dual_outerMass_measure_measurable γ α₁ z α₂ α₃ ξ).comp_aemeasurable
                                                                        (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)).ennreal_toReal ((((hc.2.1 0 _).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp) (by fun_prop) (by
                         simpa using (dual_radial_scale_real_expectation (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (h := h) (ξ := ξ)  (Q γ-α₁) hX hγ hγ₂ hM hc 0 α₁ α₂ α₃ p hh hξ hξ1 hp.le hz0 hz).1)) hPareto

omit hW

/-- All random moment and measurability hypotheses of the Pareto product estimate are proved
from the supplied field/chaos and reflection data. Its two scalar factors are the actual leading
charge-shift moment and first-order freezing moment. -/
theorem dual_source_pareto_increment_error (hreflect : Q γ-α₁ < γ/2) {B : Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ} (hData : IsReflectionData P γ α₁ B Z) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := dual_radial_scale γ ν h Xc z
    let S := fun ω => (twoSidedReflectionMass γ B Z ω).toReal
    let E := fun v  => ∫ w,
       (A v.1+b v.1*S v.2*w)^(-p)- A v.1 ^(-p)  ∂paretoMeasure 1 a
    let L := (∫⁻ ω, ENNReal.ofReal ( b ω ^a)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
    let F := (∫⁻ ω, ENNReal.ofReal (b ω)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
    Integrable E (P.prod P) ∧
      |(∫ v, E v ∂P.prod P)- a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        L*(∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal| ≤
       a*p/(1-a) *F*(∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal := by
  let _  := hX.1
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let A ω := (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := dual_radial_scale γ ν h Xc z
  let S ω := (twoSidedReflectionMass γ B Z ω).toReal
  have ha : 0 < a := div_pos (by positivity) hγ
  have ha1 : a < 1 := by
    bound
  have h4 : 1 < 4/γ^2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith only [hγ,hγ₂]
  have hS1 := reflected_reflection_real_moment γ 1 hα₁ hData h4
  have hSa := reflected_reflection_real_moment γ a hα₁ hData (ha1.trans h4)
  have hbp ω : 0 < b ω := by
    dsimp only [b,dual_radial_scale]
    positivity
  obtain ⟨hAp,hF0,hF1⟩ := dual_source_pareto_weights_integrable γ hX hγ hγ₂ α₁ ν hp hM α₂ h α₃ z hz0 hh hξ hα₂ hα₃ hc (sub_pos.mpr hα₁) hξ1 hα₁ hz1 hz
  have hhpareto := reflected_pareto_product_increment_error p a ha hp ha1 hAp (ae_of_all P hbp) ((reflected_reflection_mass_positive_finite_ae γ hγ hγ₂ hα₁ hData).mono
                             fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne) hF0 hF1 hSa.1 (by simpa using hS1.1) ((dual_outerMass_measure_measurable γ α₁ z α₂ α₃ ξ).comp_aemeasurable
       (equatorGFF_GMC_aemeasurable hX hγ hγ₂ hM)).ennreal_toReal ((((hc.2.1 0 _).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp) (twoSidedReflectionMass_aemeasurable_of_lateral γ (conditionedPair_aemeasurable hData.1) hData.2.1).ennreal_toReal
  rw [show  ∫ ω,  A ω ^(-p)*(b ω/A ω)^a ∂P  =
      (∫⁻ ω, ENNReal.ofReal ( b ω ^a)*
        dualOuterMass γ α₁ α₂ α₃ _ z ξ ^(-(p+a)) ∂P).toReal by
      rw [integral_congr_ae (hAp.mono fun ω hω =>
        (reflected_pareto_parameter_weights p a hω (hbp ω).le).1)]
      simpa only [show -(p+a) = -p-a by ring] using (dual_radial_scale_real_expectation ν hX hγ hγ₂ hM hc a α₁ α₂ α₃ _ hh hξ hξ1 (add_pos hp ha).le hz0 hz).2,show  ∫ ω,  A ω ^(-p)*(b ω/A ω) ∂P  =
      (∫⁻ ω, ENNReal.ofReal (b ω)*
        dualOuterMass γ α₁ α₂ α₃ _ z ξ ^(-(p+1)) ∂P).toReal by
      rw [integral_congr_ae (hAp.mono fun ω hω =>
        (reflected_pareto_parameter_weights p a hω (hbp ω).le).2)]
      simpa only [Real.rpow_one,show -(p+1) = -p-1 by ring] using (dual_radial_scale_real_expectation ν hX hγ hγ₂ hM hc 1 α₁ α₂ α₃ (p+1) hh hξ hξ1 (by positivity) hz0 hz).2,hSa.2] at hhpareto
  have hS1eq :  ∫ ω, S ω ∂P  = (∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal := by
    simpa using hS1.2
  grind

end DOZZ.Proofs
