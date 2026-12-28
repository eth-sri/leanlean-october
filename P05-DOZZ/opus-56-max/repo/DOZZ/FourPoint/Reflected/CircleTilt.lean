module

public import DOZZ.ShiftEquations.PoleSubtracted.Tilt
public import DOZZ.GMC.Construction.GMCGeneralTiltLimit
public import DOZZ.GMC.Moments.InversionMixedCovariance
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GFFStructure.CirclePotential
import DOZZ.ShiftEquations.Strip.SmallPower
import Mathlib.Tactic
public import DOZZ.ShiftEquations.Mobius.RepinGMC
public import DOZZ.ShiftEquations.Gluing.CoefficientAlgebra
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {m : ℝ} (hm : 0 ≤ m)

/-- The circle of radius `e^{-m}` at the origin, written as a repinning circle. -/
theorem reflected_circleMeasure_origin_repin :
    circleMeasure 0 (-Real.log ‖((Real.exp (-m) : ℝ) : ℂ)‖) = circleMeasure 0 m := by
  grind [Complex.norm_real, Real.norm_eq_abs, Real.exp_pos, Real.log_exp]

include hm

/-- **The potential of the circle at the origin**:
`∫ G(x,u) dσ_{0,e^{-m}}(u) = log |x|_+ - log max(e^{-m}, |x|)`. -/
theorem reflected_repinPotential_origin (x : ℂ) :
    repinPotential (Real.exp (-m)) 0 x =
      Real.log (normPlus x) - Real.log (max (Real.exp (-m)) ‖x‖) := by
  rw [repinPotential_eq 0 (by simp) x, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), zero_sub, norm_neg]
  have hc : repinConst (Real.exp (-m)) 0 = 0 := by
    unfold repinConst
    rw [reflected_circleMeasure_origin_repin]
    have hae : (fun w => Real.log (normPlus w)) =ᵐ[circleMeasure 0 m] fun _ => (0 : ℝ) := by
      filter_upwards [ae_norm_sub_center_circleMeasure ..] with w hw
      rw [sub_zero] at hw
      have hle : ‖w‖ ≤ 1 := by
        simp_all
      simp [normPlus, max_eq_left hle]
    simp [integral_congr_ae hae]
  grind

/-- **Cameron–Martin tilt by the circle average at the origin.** For real `a`, `m ∈ ℕ` and every
measurable functional `H` of the chaos,
`E[e^{a X_m(0) - m a²/2} H(M)] = E[H(e^{γ a Cov(X(·), X_m(0))} M)]`. -/
theorem reflected_lintegral_circleTilt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (a : ℝ) {H : Measure ℂ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2)) * H (M ω) ∂P =
      ∫⁻ ω, H ((M ω).withDensity   fun x  => ENNReal.ofReal (Real.exp (γ * a * (Real.log (normPlus x) - Real.log (max (Real.exp (-m)) ‖x‖))))  ) ∂P := by
  set a' : ℂ := ((Real.exp (-m) : ℝ) : ℂ) with ha'def
  have ha' : a' ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  set L : Ω → ℝ := fun ω => a * Xc ω 0 m with hLdef
  have hVar : gaussianVariance P L = a ^ 2 * m := by
    have h : gaussianVariance P (fun ω => Xc ω 0 m) = m := by
        have _ := circleMeasure_isProbability 0 m
        unfold gaussianVariance
        rw [isCircleAverage_covariance (P := P) (X := X) (Xc := Xc) hX 0 hXc ..]
        simp_rw [(fun u => by
rw [← reflected_repinPotential_origin  hm u, repinPotential, reflected_circleMeasure_origin_repin] : ∀ u, ∫ v, gffKernel .. ∂circleMeasure 0 m =
            Real.log _ - Real.log _)]
        have hae : (fun u  => Real.log (normPlus u) - Real.log (max (Real.exp (-m)) ‖u‖))
            =ᵐ[circleMeasure 0 m] fun _ => m := by
          filter_upwards [ae_norm_sub_center_circleMeasure ..] with u hu
          rw [sub_zero] at hu
          simp_all [normPlus]
        simp [integral_congr_ae hae]
    grind [gaussianVariance, gaussianCovariance, integral_const_mul]
  obtain ⟨B, hB⟩ := exists_abs_repinPotential_le (a := a') 0 ha'
  set c : BoundedContinuousFunction ℂ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => a * repinPotential a' 0 x) (continuous_const.mul (continuous_repinPotential (a := a') 0 ha'))
    (|a| * B) (fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      bound) with hcdef
  have hcx x : c x = a * _ := rfl
  have htilt := equatorGFF_GMC_tilt      (L := L) (c := c) (H := fun _ => H) hX hXc hM (IsGaussianL2Limit.const_mul a (isCircleAverage_isGaussianL2Limit (P := P) (X := X) (Xc := Xc) hX hXc 0 m)) hγ hγ2 (by
      simp_rw [show ∀ r x, gaussianCovariance P (fun ω => Xc ω x r) L =
      a * repinPotentialAvg a' 0 r x by
          intro r x
          have h := isCircleAverage_covariance (P := P) (X := X) (Xc := Xc) hX x hXc r 0 m
          rw [← reflected_circleMeasure_origin_repin (m := m)] at h
          simp only [gaussianCovariance] at h ⊢
          rw [show repinPotentialAvg a' 0 r x =
              ∫ u, ∫ v, _ ∂_ ∂_ from rfl,
            ← h, ← integral_const_mul]
          grind]
      have hu := tendstoUniformly_repinPotential  0 ha'
      rw [Metric.tendstoUniformly_iff] at hu ⊢
      intro ε hε
      filter_upwards [hu (ε / (|a| + 1)) (by positivity)] with r hr x
      have h1 := hr x
      rw [Real.dist_eq] at h1 ⊢
      rw [hcx, ← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)).trans_lt (by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              linarith)) (hH.comp measurable_snd)
  grind [reflected_repinPotential_origin]

end DOZZ.Proofs
