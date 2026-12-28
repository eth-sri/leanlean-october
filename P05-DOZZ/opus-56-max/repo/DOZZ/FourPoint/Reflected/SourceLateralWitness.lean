module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Fusion.ScaledFactor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
public import DOZZ.FourPoint.TaylorExterior
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import DOZZ.FourPoint.TwoRootedDomination
import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Hypergeom.ODE.ConnectionEulerTransform
public import DOZZ.Hypergeom.ClassificationDiagonalConstraint
public import DOZZ.Hypergeom.ODE.PathContinuation
import Mathlib.Tactic
public import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Brownian.Lateral.ReflectionJointLaw
public import DOZZ.ShiftEquations.Strip.SmallPower
public import DOZZ.Brownian.Lateral.AnnularMeasureLaw
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Brownian.Lateral.LocalIntensity
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.GFFStructure.DiskGreenKernel

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) (α₁ : ℝ) (hγ : 0 < γ) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {z : ℂ}
  (hhi : α₁ < 2 / γ)

/-- The fusion exponent is the scaling degree of the planar integral. -/
theorem fusion_exponent_eq (hγ : γ ≠ 0) :
    γ * (Q γ - α₁) = 2 + γ ^ 2 / 2 - γ * α₁ := by
  unfold Q
  field_simp

include hγ hhi

/-- The Taylor domain supplies the subtracted planar-integral window and `κ < 2`. -/
theorem fusion_taylor_parameters (hlo : γ / 2 < α₁) (hsq : 2 < γ ^ 2) :
    0 < γ ^ 2 / 2 ∧ γ ^ 2 / 2 < γ * α₁ ∧ γ * α₁ < 2 ∧
      γ * α₁ < γ ^ 2 / 2 + 1 ∧ 0 < γ * (Q γ - α₁) ∧
      γ * (Q γ - α₁) < 2 := by
  have hβ : γ * α₁ < 2 := by
    have := (lt_div_iff₀ hγ).mp hhi
    nlinarith
  have hlo' := mul_lt_mul_of_pos_left hlo hγ
  grind [fusion_exponent_eq]

/-- The restricted KRV domain supplies the unsubtracted difference window and `κ < 1`. -/
theorem fusion_difference_parameters (hlo : γ / 2 + 1 / γ < α₁) :
    0 < γ ^ 2 / 2 ∧ γ ^ 2 / 2 + 1 < γ * α₁ ∧ γ * α₁ < 2 ∧
      0 < γ * (Q γ - α₁) ∧ γ * (Q γ - α₁) < 1 := by
  have hβ : γ * α₁ < 2 := by
    have := (lt_div_iff₀ hγ).mp hhi
    nlinarith
  have hlo' := mul_lt_mul_of_pos_left hlo hγ
  rw [show γ * (γ / 2 + 1 / γ) = γ ^ 2 / 2 + 1 by field_simp] at hlo'
  rw [fusion_exponent_eq α₁ hγ.ne']
  exact ⟨by positivity, hlo', hβ, by nlinarith, by linarith⟩

omit hhi

include hX hM in
/-- A finite measurable spatial cover bounds the whole positive Taylor square by its regional
squares. Each expectation uses the same full Coulomb inverse mass. -/
theorem twoRooted_region_cover (hγ2 : γ < 2) (α₂ α₃ p : ℝ) (B : Fin 4 → Set ℂ) (hB : ∀ i, MeasurableSet (B i)) (hcover : ⋃ i, B i = Set.univ) :
    gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p z ≤
      16 * ∑ i : Fin 4, gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z (B i) := by
  let f (x : ℂ) := ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖)
  let A (i : Fin 4) (ω : Ω) := ∫⁻ x in B i, f x ∂M ω
  let I (ω : Ω) := (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃) ^ (-p - 2)
  have hMm := equatorGFF_GMC_aemeasurable hX hγ hγ2 hM
  have hA i : AEMeasurable (A i) P := by
    have hh := (Measure.measurable_lintegral ((show Measurable (fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖)) by
        apply ENNReal.measurable_ofReal.comp
        have hxz  := (measurable_id.sub_const z).norm
        exact (((hxz.pow_const _).mul ((measurable_const.max measurable_norm).pow_const _)).div
          (by fun_prop)).div hxz).indicator (hB i))).comp_aemeasurable hMm
    measurability
  have hpoint ω : I ω * (∫⁻ x, f x ∂M ω) ^ 2 ≤
      16 * ∑ i : Fin 4, (A i ω) ^ 2 * I ω := by
    have hpow := ennreal_finset_sum_rpow_le_card_rpow_sum 2 Finset.univ (by simp) (fun i => A i ω) (by norm_num)
    simp at hpow
    norm_num only at hpow
    exact (mul_le_mul' le_rfl ((pow_le_pow_left' (by
        simpa only [hcover, setLIntegral_univ, tsum_fintype] using (lintegral_iUnion_le (μ := M ω) B f)) 2).trans hpow)).trans_eq (by rw [← Finset.sum_mul]; ring)
  exact (lintegral_mono hpoint).trans_eq (by
          have hm i : AEMeasurable (fun ω => _ * I ω) P := ((hA i).pow_const 2).mul (((fusion_measurable_coulombMass ..).comp_aemeasurable hMm).pow_const _)
          rw [lintegral_const_mul' _ _ (by simp),
            lintegral_finsetSum' Finset.univ fun i _ => hm i]
          rfl)

omit hγ

/-- A diagonal norm-square form has unique coefficients on an open set where
the two holomorphic functions have a nonzero Wronskian. -/
theorem crossing_diagonal_norm_coefficients_unique {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) {A D A' D' : ℝ} (hz : z ∈ U) (hW : f z * deriv g z - deriv f z * g z ≠ 0) (hEq : ∀ w ∈ U, A * ‖f w‖ ^ 2 + D * ‖g w‖ ^ 2 =
      A' * ‖f w‖ ^ 2 + D' * ‖g w‖ ^ 2) : A = A' ∧ D = D' := by
  have hd (a d : ℝ) (w : ℂ) :
      hermitianQuadraticTensor f g (a : ℂ) 0 0 (d : ℂ) w =
        ((a * ‖f w‖ ^ 2 + d * ‖g w‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hermitianQuadraticTensor, zero_mul, add_zero]
    calc
      _ = (a : ℂ) * (f w * star (f w)) + (d : ℂ) * (g w * star (g w)) := by ring
      _ = _ := by
        rw [complex_mul_star_eq_normSq, complex_mul_star_eq_normSq,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        simp
  have hcoeff := hermitianTensor_coefficients_eq_of_eqOn hU hf hg hz A 0 0 D A' 0 0 D' hW (by grind)
  simp_all

/-- In particular, the two real one-channel coefficients in a physical crossing
comparison can be identified without taking a subleading endpoint limit. -/
theorem crossing_one_channel_coefficients_unique {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H) {a b c : ℝ} (A : ℝ) {D : ℝ} (A' D' : ℝ) (hδ : ∀ n : ℤ, c - a - b ≠ n) (he : ∀ z ∈ gaussCutPlane,
      A * ‖gaussGMinus H a b c z‖ ^ 2 + D * ‖gaussGPlus H a b c z‖ ^ 2 =
        A' * ‖gaussGMinus H a b c z‖ ^ 2 + D' * ‖gaussGPlus H a b c z‖ ^ 2) :
    A = A' ∧ D = D' := by
  have hδC (n : ℤ) : c - a - b ≠ (n : ℂ) := by
    intro hn
    apply hδ n
    exact_mod_cast hn
  have hbases := gauss_local_basis_one _ hH _ hδC
  have hmid :  1 / 2  ∈ gaussCutPlane := by norm_num [gaussCutPlane]
  exact crossing_diagonal_norm_coefficients_unique gaussCutPlane_isOpen (hbases.1.analyticOnNhd gaussCutPlane_isOpen) (hbases.2.1.analyticOnNhd gaussCutPlane_isOpen) hmid (by
      rw [(hbases.2.2.1 _ hmid).2.2]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by simpa using hδC 0))
        (by simp))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))) he

include hγ hX hM

/-- One regular source circle witness and its literal lateral measure support the entire
reflection family on the supplied probability space, before choosing the fusion parameter. -/
theorem reflected_regular_source_reflection_family (hγ₂ : γ < 2) :
    ∃ Xc , ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      IsCircleAverage P X Xc ∧
      Measurable (fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) ∧
      IsSourceLateralProjection P X γ M
        (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) ∧
      IsLateralGMCOf P γ (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) ∧
      ∀ α , α < Q γ → IsReflectionData P γ α (B α)
         fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)  := by
  obtain ⟨Xc, hc, hm, hcont, hSource, hL⟩ :=
     show ∃ Xc , IsCircleAverage .. ∧ Measurable _ ∧ (∀ᵐ ω ∂P, Continuous _) ∧ IsSourceLateralProjection .. ∧ IsLateralGMCOf .. by
      obtain ⟨Xc, hc, hm, hcont, hSource, hfin⟩ :=
        equatorGFF_exists_sourceLateralProjection hX γ hγ hγ₂ hM
      exact ⟨Xc, hc, hm, hcont, hSource, hγ, hγ₂, hX.1, lateralProjectedGMC_aemeasurable (γ := γ) (originRadialPath_aemeasurable hc hcont) (equatorGFF_GMC_aemeasurable hX hγ hγ₂ hM) hM.1, hfin,  lateralProjectedGMC_translation_law P X Xc hX hc hm hcont γ hγ hγ₂ M hM , lateralProjectedGMC_reflection_law hc hX hγ hγ₂ hM hcont, fun a b _ => lateralProjectedGMC_interval_intensity hγ hγ₂ hX hc hm hcont hM .., ⟨X,M,hSource⟩⟩ 
  obtain ⟨B,hB⟩ := exists_reflectionData_family hSource hL
  tauto

end DOZZ.Proofs
