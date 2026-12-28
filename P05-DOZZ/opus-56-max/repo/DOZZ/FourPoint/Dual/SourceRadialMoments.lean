module

public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.FourPoint.Reflected.SourceParetoWeights
import Mathlib.Tactic
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import DOZZ.FourPoint.Dual.OuterInverseGuard
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {γ : ℝ} (ν : ℝ) (A : TwoSidedPath) (T : ℝ≥0)

/-- The actual radial singular mass on the inner punctured disk is the literal lateral
exponential integral. This identity does not assume any independence or chaos law. -/
theorem reflected_inner_radial_polar (α : ℝ) (M : Measure ℂ) :
     ∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)},
      ENNReal.ofReal (‖x‖ ^ (-(γ * α))) ∂M  =
      ∫⁻ s in Ioi T, ENNReal.ofReal
        (Real.exp (γ * (A s - (Q γ - α) * s))) ∂lateralProjectedGMC γ A M := by
  let f (s : ℝ) := if (T : ℝ) < s then
ENNReal.ofReal (Real.exp (γ * α * s)) else 0
  have hi := lateralProjectedGMC_reinsert_lintegral (γ := γ) (f := f) A M (Measurable.ite
                                     (by measurability)
                                      (by fun_prop)  measurable_const)
  have hleft :  ∫⁻ s, lateralForwardWeight γ A s * f s ∂lateralProjectedGMC γ A M  =
      ∫⁻ s in Ioi T, ENNReal.ofReal
        (Real.exp (γ * (A s - (Q γ - α) * s))) ∂lateralProjectedGMC γ A M := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro s
    by_cases hs : T < s
    · rw [indicator_of_mem (show s ∈ Ioi _ from hs)]
      simp only [f, ite_eq_left hs, lateralForwardWeight, abs_of_nonneg (T.coe_nonneg.trans hs.le)]
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
      ring_nf
    simp_all [f]
  have hright :  ∫⁻ x, if x = 0 then 0 else f (-Real.log ‖x‖) ∂M  =
      ∫⁻ x in {x  | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))},
        ENNReal.ofReal (‖x‖ ^ (-(γ * α))) ∂M := by
    have hE : MeasurableSet {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))} :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    rw [← lintegral_indicator hE]
    apply lintegral_congr
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have he : (T : ℝ) < -Real.log ‖x‖ ↔ ‖x‖ < Real.exp (-(T : ℝ)) := by
        rw [← Real.log_lt_iff_lt_exp hxp]
        grind
      by_cases hs : (T : ℝ) < -Real.log ‖x‖
      · rw [indicator_of_mem (show x ∈ {x : ℂ | 0 < ‖x‖ ∧ _ < _}
          from ⟨hxp, he.mp hs⟩)]
        simp only [hx, ite_false, f, ite_eq_left hs]
        rw [Real.rpow_def_of_pos hxp]
        ring_nf
      aesop
  grind

/-- Deterministic radial restart extracts the exact scalar prefactor and translates the actual
lateral measure. The equality is samplewise and retains extended-real integrals. -/
theorem reflected_inner_polar_restart {Z : Measure ℝ} :
     ∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (γ * (A s - ν * s))) ∂Z  =
      ENNReal.ofReal (Real.exp (γ * (A T - ν * T))) *
        ∫⁻ u,  if 0 < u then ENNReal.ofReal (Real.exp
          (γ * (brownianShiftPath T (radialPositiveHalf A) (Real.toNNReal u) - ν * u))) else 0 
            ∂Z.map  fun s => s - (T : ℝ)  := by
  let D := brownianShiftPath T (radialPositiveHalf A)
  rw [lintegral_map (Measurable.ite
(by measurability)
(by fun_prop) measurable_const : Measurable fun u => if 0 < u then ENNReal.ofReal
                          (Real.exp (γ * (D (Real.toNNReal u) - ν * u))) else 0) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro s
  by_cases hs : T < s
  · rw [indicator_of_mem (show s ∈ Ioi _ from hs)]
    have hu  := sub_pos.mpr hs
    have htime : T + (Real.toNNReal (s - T) : ℝ) = s := by
      simp [Real.coe_toNNReal _ hu.le]
    simp only [ite_eq_left hu, show D (Real.toNNReal (s - T)) = A s - A T by
        change A ((T : ℝ) + (Real.toNNReal _ : ℝ)) - A T = _
        grind]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    ring_nf
  aesop

/-- The actual dual restart scale at time `-log |z| + h`. -/
def dual_radial_scale {Ω : Type*} (γ ν h : ℝ)
    (Xc : Ω → ℂ → ℝ → ℝ) (z : ℂ) (ω : Ω) : ℝ :=
  Real.exp (γ * Xc ω 0 (-Real.log ‖z‖ + h) -
    γ * ν * (-Real.log ‖z‖ + h) - 2 * (-Real.log ‖z‖))

/-- The actual radial-weighted inverse moment has an integrable real representative, and
its signed real expectation equals the ENNReal expectation converted to real. -/
theorem dual_radial_scale_real_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ₂ : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc) {h : ℝ} (s α₁ α₂ α₃ : ℝ) {ξ : ℝ} (q : ℝ) (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hq : 0 ≤ q) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) :
    Integrable (fun ω =>  dual_radial_scale γ ν h Xc z ω ^s*
      (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal ^(-q)) P ∧
     ∫ ω,  dual_radial_scale γ ν h Xc z ω ^s*
      (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal ^(-q) ∂P  =
    (∫⁻ ω, ENNReal.ofReal ( dual_radial_scale γ ν h Xc z ω ^s)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P).toReal := by
  have hf : (∫⁻ ω, ENNReal.ofReal ((dual_radial_scale γ ν h Xc z ω)^s)* dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P) < ⊤ := by
      let t := -Real.log ‖z‖
      let m := t+h
      let aTilt := γ*s
      let D := Real.exp (m*aTilt^2/2-s*γ*ν*m-2*s*t)
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hr : ‖z‖ ≤ ‖z‖^(1-ξ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hn hz
          (by linarith : 1-ξ ≤ 1)
      have he ω :  dual_radial_scale γ ν h Xc z ω ^s =
          D*Real.exp (aTilt*Xc ω 0 m-m*aTilt^2/2) := by
        dsimp only [dual_radial_scale,D,m,t,aTilt]
        rw [← Real.exp_mul, ← Real.exp_add]
        ring_nf
      obtain ⟨C, _, hb⟩ := dual_outerMass_inverse_moment_uniform hX hγ hγ₂ hM (α₁+aTilt) α₂ α₃ hq
      have hD : 0 ≤ D := (Real.exp_pos _).le
      simp_rw [he, ENNReal.ofReal_mul hD, mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, dual_outerMass_circle_tilt hX hγ hγ₂ hM hc aTilt m α₁ α₂ α₃ q (by
                                                grind [Real.log_nonpos]) (by positivity) (by
                                                have hsmall : -m ≤ Real.log ‖z‖ := by linarith
                                                have hs : Real.exp (-m) ≤ ‖z‖ := by
                                                  simpa only [Real.exp_log hn] using Real.exp_le_exp.mpr hsmall
                                                linarith)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hb z ξ hz (by simpa using Real.rpow_le_rpow hn.le hz (sub_nonneg.mpr hξ1.le))).trans_lt ENNReal.ofReal_lt_top)
  have hcoord  :=
    (hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable
  have hβ : AEMeasurable (fun ω => dual_radial_scale γ ν h Xc z ω) P := by
    dsimp only [dual_radial_scale]
    fun_prop
  have hm := ((show Measurable (fun x : ℝ => ENNReal.ofReal (x^s)) by fun_prop).comp_aemeasurable hβ).mul (((dual_outerMass_measure_measurable γ α₁ z α₂ α₃ ξ).comp_aemeasurable
                                   (equatorGFF_GMC_aemeasurable hX hγ hγ₂ hM)).pow_const (-q))
  change AEMeasurable (fun ω => ENNReal.ofReal (_^s)*
    dualOuterMass .. ^(-q)) P at hm
  have hβnonneg ω : 0 ≤ dual_radial_scale γ ν h Xc z ω := by
    dsimp only [dual_radial_scale]
    positivity
  have hreal ω :
      (ENNReal.ofReal ((dual_radial_scale γ ν h Xc z ω)^s)*
        dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q)).toReal =
      (dual_radial_scale γ ν h Xc z ω)^s*
        (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal ^(-q) := by
    grind [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal, Real.rpow_nonneg]
  constructor
  · simpa only [hreal] using integrable_toReal_of_lintegral_ne_top hm hf.ne
  · simpa only [hreal] using integral_toReal hm (ae_lt_top' hm hf.ne)

end DOZZ.Proofs
