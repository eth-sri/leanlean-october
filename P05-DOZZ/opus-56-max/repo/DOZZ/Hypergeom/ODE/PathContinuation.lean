module

public import DOZZ.Hypergeom.ODE.ConnectionAnalyticContinuation
public import DOZZ.Hypergeom.ODE.PathLift
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Normed.Module.Connected
public import DOZZ.Hypergeom.ODE.LiftUniqueness
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public noncomputable section

open Filter Polynomial FormalMultilinearSeries
open scoped Topology

namespace DOZZ.Proofs

variable {H : ℂ → ℂ → ℂ → ℂ → ℂ} (a : ℂ) (hH : IsGaussHypergeometricFamily H) {f : ℂ → ℂ} (b : ℂ)
  {g : ℂ → ℂ} {c : ℂ} (z : ℂ) (hz : ‖z‖ < 1)

/-- The Wronskian of two holomorphic Gauss solutions satisfies Abel's identity. -/
theorem gauss_pair_wronskian_abel (hf : AnalyticOnNhd ℂ f gaussCutPlane) (hg : AnalyticOnNhd ℂ g gaussCutPlane) (hfeq : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0) (hgeq : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0) :
    ∀ z ∈ gaussCutPlane,
      z * (1 - z) * deriv (fun w => f w * deriv g w - deriv f w * g w) z +
        (c - (a + b + 1) * z) *
          (f z * deriv g z - deriv f z * g z) = 0 := by
  intro z hz
  rw [(show ∀ z ∈ gaussCutPlane,
      deriv _ z = f z * deriv (deriv g) z - deriv (deriv f) z * g z by
      intro z hz
      rw [show (fun w => f w * deriv g w - deriv f w * g w) =
          f * deriv g - deriv f * g by rfl, (((hf z hz).differentiableAt.hasDerivAt.mul
                                  (hg.deriv z hz).differentiableAt.hasDerivAt).sub ((hf.deriv z hz).differentiableAt.hasDerivAt.mul
                                           (hg z hz).differentiableAt.hasDerivAt)).deriv]
      ring) z hz]
  have hfeq := hfeq z hz
  have hgeq := hgeq z hz
  dsimp [gaussHolomorphicOperator] at hfeq hgeq
  grind

/-- On the principal cut plane, any solution is the unique constant linear combination of two
holomorphic solutions whose Wronskian never vanishes. -/
theorem gauss_two_solution_span_unique (hfDiff : DifferentiableOn ℂ f gaussCutPlane) (hgDiff : DifferentiableOn ℂ g gaussCutPlane) (hfeq : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0) (hgeq : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0) (hWne : ∀ z ∈ gaussCutPlane,
      f z * deriv g z - deriv f z * g z ≠ 0) {y : ℂ → ℂ} (hyDiff : DifferentiableOn ℂ y gaussCutPlane) (hyeq : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c y z = 0) :
    ∃! v : ℂ × ℂ, ∀ z ∈ gaussCutPlane,
      y z = v.1 * f z + v.2 * g z := by
  let W : ℂ → ℂ := fun z => f z * deriv g z - deriv f z * g z
  let A : ℂ → ℂ := fun z => y z * deriv g z - deriv y z * g z
  let B : ℂ → ℂ := fun z => f z * deriv y z - deriv f z * y z
  let α : ℂ → ℂ := fun z => A z / W z
  let β : ℂ → ℂ := fun z => B z / W z
  have hfAnalytic  :=
    hfDiff.analyticOnNhd gaussCutPlane_isOpen
  have hgAnalytic  :=
    hgDiff.analyticOnNhd gaussCutPlane_isOpen
  have hyAnalytic  :=
    hyDiff.analyticOnNhd gaussCutPlane_isOpen
  have hf₁  := hfAnalytic.deriv
  have hg₁  := hgAnalytic.deriv
  have hy₁  := hyAnalytic.deriv
  have hWanalytic : AnalyticOnNhd ℂ W gaussCutPlane := by
    fun_prop
  have hAanalytic : AnalyticOnNhd ℂ A gaussCutPlane := by
    fun_prop
  have hBanalytic : AnalyticOnNhd ℂ B gaussCutPlane := by
    fun_prop
  have hWabel : ∀ z ∈ gaussCutPlane,
      z * (1 - z) * deriv W z +
        (c - (a + b + 1) * z) * W z = 0 := by
    grind [gauss_pair_wronskian_abel]
  have hAabel : ∀ z ∈ gaussCutPlane,
      z * (1 - z) * deriv A z +
        (c - (a + b + 1) * z) * A z = 0 := by
    grind [gauss_pair_wronskian_abel]
  have hBabel : ∀ z ∈ gaussCutPlane,
      z * (1 - z) * deriv B z +
        (c - (a + b + 1) * z) * B z = 0 := by
    grind [gauss_pair_wronskian_abel]
  have hWdiff  := hWanalytic.differentiableOn
  have hAdiff  := hAanalytic.differentiableOn
  have hBdiff  := hBanalytic.differentiableOn
  have hcutPre : IsPreconnected gaussCutPlane := by
    rw [isPreconnected_iff_preconnectedSpace]
    infer_instance
  have hmid :  1 / 2  ∈ gaussCutPlane := by norm_num [gaussCutPlane]
  have hαconst : ∀ z _, α z = _ := fun z hz => gaussCutPlane_isOpen.is_const_of_deriv_eq_zero
                                                                 hcutPre (by fun_prop) (by
      intro z hz
      have hquot := ((hAanalytic z hz).differentiableAt.hasDerivAt.div (hWanalytic z hz).differentiableAt.hasDerivAt (hWne z hz)).deriv
      have hreg := gaussCutPlane_subset_regularPlane hz
      have hden  :=
        mul_ne_zero hreg.1 (sub_ne_zero.mpr (Ne.symm hreg.2))
      have hnum : deriv A z * W z - A z * deriv W z = 0 := by
        grind
      change deriv (A / W) z = 0
      grind) hz hmid
  have hβconst : ∀ z _, β z = _ := fun z hz => gaussCutPlane_isOpen.is_const_of_deriv_eq_zero
                                                                 hcutPre (by fun_prop) (by
      intro z hz
      have hquot := ((hBanalytic z hz).differentiableAt.hasDerivAt.div (hWanalytic z hz).differentiableAt.hasDerivAt (hWne z hz)).deriv
      have hreg := gaussCutPlane_subset_regularPlane hz
      have hden  :=
        mul_ne_zero hreg.1 (sub_ne_zero.mpr (Ne.symm hreg.2))
      have hnum : deriv B z * W z - B z * deriv W z = 0 := by
        grind
      change deriv (B / W) z = 0
      grind) hz hmid
  have hdecompose : ∀ z ∈ gaussCutPlane,
      y z = α z * f z + β z * g z := by
    grind
  let v  := (α (1 / 2), β (1 / 2))
  refine ⟨v, by grind, ?_⟩
  intro v' hv'
  have hmidValue  := hv' _ hmid
  have hFAt  := (hfAnalytic _ hmid).differentiableAt
  have hGAt  := (hgAnalytic _ hmid).differentiableAt
  have hlinearDeriv r s :
      deriv (fun z => r * f z + s * g z) (1 / 2) =
        r * deriv f (1 / 2) + s * deriv g (1 / 2) := by
    simp_all
  have hmidDeriv r s
      (hvalues : ∀ z ∈ gaussCutPlane, y z = r * f z + s * g z) :
      deriv y (1 / 2) = r * deriv f (1 / 2) + s * deriv g (1 / 2) := by
    have hEqOn : gaussCutPlane.EqOn .. := hvalues
    have hderiv := hEqOn.deriv gaussCutPlane_isOpen hmid
    grind
  have hE1 : (v'.1 - v.1) * deriv f (1 / 2) +
      (v'.2 - v.2) * deriv g (1 / 2) = 0 := by
    calc
      _ =  v'.1 * deriv f (1 / 2) + v'.2 * deriv g (1 / 2)  -
          (v.1 * deriv f (1 / 2) + v.2 * deriv g (1 / 2)) := by ring
      _ = deriv y (1 / 2) - deriv y (1 / 2) := by
        grind
      _ = 0 := by ring
  grind

include hH

/-- The zero-end local basis, including its Wronskian and global spanning property. -/
theorem gauss_local_basis_zero (hc : ∀ n : ℤ, c ≠ n) :
    DifferentiableOn ℂ (gaussFMinus H a b c) gaussCutPlane ∧
    DifferentiableOn ℂ (gaussFPlus H a b c) gaussCutPlane ∧
    (∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c (gaussFMinus H a b c) z = 0 ∧
      gaussHolomorphicOperator a b c (gaussFPlus H a b c) z = 0 ∧
      gaussFMinus H a b c z * deriv (gaussFPlus H a b c) z -
        deriv (gaussFMinus H a b c) z * gaussFPlus H a b c z =
          (1 - c) * z ^ (-c) * (1 - z) ^ (c - a - b - 1)) ∧
     ∀ y , DifferentiableOn ℂ y gaussCutPlane →
      (∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c y z = 0) →
      ∃! v : ℂ × ℂ, ∀ z ∈ gaussCutPlane,
        y z = v.1 * gaussFMinus H a b c z + v.2 * gaussFPlus H a b c z  := by
  have hFminusDiff := gaussFMinus_differentiableOn_cutPlane hH a b c hc
  have hFplusDiff := gaussFPlus_differentiableOn_cutPlane hH a b c hc
  have hFminusEq : ∀ z _, gaussHolomorphicOperator a b c (gaussFMinus H a b c) z = 0 := gauss_family_holomorphicOperator_eq_zero hH a b c (by
                  intro n heq
                  apply hc (-n)
                  exact heq.trans (by simp))
  have hFplusEq := gaussFPlus_holomorphicOperator_eq_zero hH a b c hc
  have hW := gaussFPlus_wronskian_identity hH a b c hc
  refine ⟨hFminusDiff, hFplusDiff, ?_, ?_⟩
  · grind
  · intro y hyDiff hyEq
    refine gauss_two_solution_span_unique a b hFminusDiff hFplusDiff hFminusEq hFplusEq ?_ hyDiff hyEq
    intro z hz
    have hzreg := gaussCutPlane_subset_regularPlane hz
    have hpowz : z ^ (-c) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hzreg.1)
    have hpoww : (1 - z) ^ (c - a - b - 1) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by
        intro he
        apply hzreg.2
        grind))
    have hcoeff :  1 - c  ≠ 0 := by
      intro he
      apply hc 1
      grind
    grind

/-- The one-end local basis, including its Wronskian and global spanning property. -/
theorem gauss_local_basis_one (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    DifferentiableOn ℂ (gaussGMinus H a b c) gaussCutPlane ∧
    DifferentiableOn ℂ (gaussGPlus H a b c) gaussCutPlane ∧
    (∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c (gaussGMinus H a b c) z = 0 ∧
      gaussHolomorphicOperator a b c (gaussGPlus H a b c) z = 0 ∧
      gaussGMinus H a b c z * deriv (gaussGPlus H a b c) z -
        deriv (gaussGMinus H a b c) z * gaussGPlus H a b c z =
          -(c - a - b) * z ^ (-c) * (1 - z) ^ (c - a - b - 1)) ∧
     ∀ y , DifferentiableOn ℂ y gaussCutPlane →
      (∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c y z = 0) →
      ∃! v : ℂ × ℂ, ∀ z ∈ gaussCutPlane,
        y z = v.1 * gaussGMinus H a b c z + v.2 * gaussGPlus H a b c z  := by
  have hGminusDiff : DifferentiableOn ℂ (gaussGMinus H a b c) gaussCutPlane := (hH a b _
              (one_add_a_add_b_sub_c_ne_nat_neg _ _ _ hδ)).1.comp (by fun_prop) one_sub_gaussCutPlane_subset_gaussSlitPlane
  have hGplusDiff := gaussGPlus_differentiableOn_cutPlane hH a b c hδ
  have hGminusEq := gaussGMinus_holomorphicOperator_eq_zero hH a b c hδ
  have hGplusEq := gaussGPlus_holomorphicOperator_eq_zero hH a b c hδ
  have hW := gaussGPlus_wronskian_identity hH a b c hδ
  refine ⟨hGminusDiff, hGplusDiff, ?_, ?_⟩
  · grind
  · intro y hyDiff hyEq
    refine gauss_two_solution_span_unique a b hGminusDiff hGplusDiff hGminusEq hGplusEq ?_ hyDiff hyEq
    intro z hz
    have hzreg := gaussCutPlane_subset_regularPlane hz
    have hpowz : z ^ (-c) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hzreg.1)
    have hpoww : (1 - z) ^ (c - a - b - 1) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by
        intro he
        apply hzreg.2
        grind))
    have hcoeff : -(c - a - b) ≠ 0 := by
      intro he
      apply hδ 0
      grind
    grind

omit hH

theorem ordinaryHypergeometricSeries_coeff' (n : ℕ) :
    (ordinaryHypergeometricSeries ℂ a b c).coeff n =
      ordinaryHypergeometricCoefficient a b c n := by
  change ordinaryHypergeometricSeries ℂ a b c n (fun _ => (1 : ℂ)) = _
  rw [ordinaryHypergeometricSeries_apply_eq]
  simp

include hH hz

/-- The spatial derivative of any characterized family is the shifted-series value on the unit
disk. This uses only its ordinary-series characterization and is independent of the chosen
global continuation. -/
theorem IsGaussHypergeometricFamily.hasDerivAt_unitDisk (hc : ∀ n : ℕ, c ≠ -n) :
    HasDerivAt (H a b c)
      (a * b / c * H (a + 1) (b + 1) (c + 1) z) z := by
  have hseries : HasDerivAt (ordinaryHypergeometric a b c) (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) z := by
      let S := ordinaryHypergeometricSeries ℂ a b c
      have hrad := ordinaryHypergeometricSeries_one_le_radius a b c hc
      have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
        simpa [enorm_eq_nnnorm] using
          (ENNReal.coe_lt_coe.mpr (by assumption))
      have hpower : HasFPowerSeriesOnBall (ordinaryHypergeometric a b c) S 0 1 := S.hasFPowerSeriesOnBall (by positivity) |>.mono (by norm_num) (by assumption)
      let evalOne : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ 1
      have hprimeFun : HasFPowerSeriesOnBall
          (fun w => evalOne (fderiv ℂ ..))
          (evalOne.compFormalMultilinearSeries S.derivSeries) 0 1 := evalOne.comp_hasFPowerSeriesOnBall hpower.fderiv
      rw [show (fun w => evalOne _) =
          deriv _ by rfl] at hprimeFun
      have hseriesEq : gaussFirstDerivativeSeries a b c = (a * b / c) • ordinaryHypergeometricSeries ℂ (a + 1) (b + 1) (c + 1) := by
          apply FormalMultilinearSeries.ext
          intro n
          apply ContinuousMultilinearMap.ext_ring
          change (gaussFirstDerivativeSeries a b c).coeff n =
            (_ • ordinaryHypergeometricSeries ℂ _ _ (c + 1)).coeff n
          rw [gaussSeriesCoeff_smul', gaussFirstDerivativeSeries_coeff,
            ordinaryHypergeometricSeries_coeff']
          simp
          rw [show ((n + 1 : ℂ) * ordinaryHypergeometricCoefficient a b c _) = (a * b / c) * ordinaryHypergeometricCoefficient _ (b + 1) (c + 1) n by
              have hc0 : c ≠ 0 := by simpa using hc 0
              have hcShift (k : ℕ) : c + 1 ≠ -k := by
                intro h
                apply hc (k + 1)
                grind
              have hcp1  :=
                ordinaryHypergeometric_pochhammer_denominator_ne_zero _ n hcShift
              have hfact0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
              have hshift x :
                  (ascPochhammer ℂ (n + 1)).eval x =
                    x * (ascPochhammer ℂ n).eval (x + 1) := by
                simp [ascPochhammer_succ_left]
              simp only [ordinaryHypergeometricCoefficient]
              rw [show (n + 1).factorial = (n + 1 : ℂ) * (n.factorial : ℂ) by exact_mod_cast Nat.factorial_succ n, hshift a, hshift b, hshift c]
              field_simp]
      have hderivValue : deriv (ordinaryHypergeometric a b c) z =
          a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z := by
        calc
          _ =
              (gaussFirstDerivativeSeries a b c).sum z := by simpa using (show HasFPowerSeriesOnBall (deriv (ordinaryHypergeometric a b c))
          (gaussFirstDerivativeSeries a b c) 0 1 by assumption).sum hz'
          _ = ((a * b / c) •
              ordinaryHypergeometricSeries ℂ (a + 1) (b + 1) (c + 1)).sum z := by
            grind
          _ = _ := by
            rw [← FormalMultilinearSeries.const_smul_sum_apply]
            rfl
      have hresult := (hpower.analyticAt_of_mem hz' |>.differentiableAt).hasDerivAt
      grind
  have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by
    simp_all
  rw [← (hH _ _ _ (by
       intro n heq
       apply hc (n + 1)
       grind)).2 z hz] at hseries
  exact hseries.congr_of_eventuallyEq (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hzball] with w hw
      have hwnorm : ‖w‖ < 1 := by
        simp_all
      exact (hH a b c hc).2 w hwnorm)

end DOZZ.Proofs

section

open Set

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open Set

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open Set

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open Set

namespace DOZZ.Proofs

end DOZZ.Proofs

end
