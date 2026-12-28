module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import DOZZ.Upsilon.ZeroStructure
import DOZZ.Upsilon.FullShifts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
public import DOZZ.Upsilon.IntegralHolomorphy

@[expose] public noncomputable section

open Complex Filter MeasureTheory Set Topology

namespace DOZZ.Proofs

def jointToComplex (p : (ℝ × ℂ) × ℝ) : (ℂ × ℂ) × ℂ :=
  (((p.1.1 : ℂ), p.1.2), (p.2 : ℂ))

def jointComplexNumerator (q : (ℂ × ℂ) × ℂ) : ℂ :=
  let w := q.1.1 / 4 + q.1.1⁻¹ - q.1.2
  w ^ 2 * Complex.exp (-q.2) *
      (Complex.sinh (q.2 * q.1.1 / 4) * Complex.sinh (q.2 / q.1.1)) -
    Complex.sinh (w * (q.2 / 2)) ^ 2

def jointCanceledNumerator (p : (ℝ × ℂ) × ℝ) : ℂ :=
  jointComplexNumerator (jointToComplex p)

theorem jointCanceledNumerator_contDiffOn :
    ContDiffOn ℝ 3 jointCanceledNumerator {p | 0 < p.1.1} := by
  intro p hp
  have hp0 : p.1.1 ≠ 0 := ne_of_gt hp
  have hγcast : ContDiffAt ℝ 3 (fun x : _ => (x.1.1 : ℂ)) p := ContDiffAt.comp p Complex.ofRealCLM.contDiff.contDiffAt (by fun_prop)
  have htcast : ContDiffAt ℝ 3 (fun x : _ => (x.2 : ℂ)) p := ContDiffAt.comp p Complex.ofRealCLM.contDiff.contDiffAt (by fun_prop)
  have hmap : ContDiffAt ℝ 3 jointToComplex p := by
    change ContDiffAt ℝ 3
      (fun x : _ => (_, _)) p
    fun_prop
  have hq0 : (jointToComplex p).1.1 ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    assumption
  have hnumAt  :=
    (show ContDiffAt ℂ 3 jointComplexNumerator _ by
      unfold jointComplexNumerator
      fun_prop).restrict_scalars ℝ
  have hAt : ContDiffAt ℝ 3 jointCanceledNumerator p := by
    change ContDiffAt ℝ 3 (jointComplexNumerator ∘ jointToComplex) p
    fun_prop
  fun_prop

def jointThirdDerivative (q : (ℝ × ℂ) × ℝ) : ℂ :=
  iteratedFDeriv ℝ 3 jointCanceledNumerator q (fun _ : Fin 3 => ((0 : ℝ × ℂ), (1 : ℝ)))

variable {γ γ₀ : ℝ} {q : (ℝ × ℂ) × ℝ} {U : ℂ → ℂ} (hγ : 0 < γ) {z₀ : ℂ} (hγ2 : γ < 2)
  (hU : IsUpsilon γ U) (hq : 0 < q.1.1) {z : ℂ} (hγ₀ : 0 < γ₀) (n : ℕ)

include hq

theorem jointCanceledNumerator_contDiffAt : ContDiffAt ℝ 3 jointCanceledNumerator q := jointCanceledNumerator_contDiffOn.contDiffAt ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hq)

theorem jointThirdDerivative_eq_iteratedDeriv :
    jointThirdDerivative q =
      iteratedDeriv 3 (fun t  => jointCanceledNumerator (q.1, t)) q.2 := by
  let line (t : ℝ) := (q.1, t)
  let v  := ((0 : ℝ × ℂ), (1 : ℝ))
  have hlineD : deriv line = fun _ => v := by
    funext t
    exact ((hasDerivAt_const t q.1).prodMk (hasDerivAt_id t)).deriv
  have hline2 : iteratedDeriv 2 line q.2 = 0 := by
    rw [iteratedDeriv_succ]
    simp_all
  have hline3 : iteratedDeriv 3 line q.2 = 0 := by
    simp_all [iteratedDeriv_succ]
  have hcomp := iteratedDeriv_vcomp_three
    (hg :=  by exact jointCanceledNumerator_contDiffAt hq )
    (hf := (by fun_prop : ContDiffAt ℝ 3 line q.2))
  rw [hline2, hline3] at hcomp
  simp only [line, hlineD] at hcomp
  rw [show iteratedFDeriv ℝ 2 jointCanceledNumerator q _ = 0 by
      apply ContinuousMultilinearMap.map_coord_zero _ 0
      simp, show iteratedFDeriv ℝ 2 jointCanceledNumerator q _ = 0 by
      apply ContinuousMultilinearMap.map_coord_zero _ 1
      simp] at hcomp
  grind [jointThirdDerivative, Function.comp_def]

omit hq

theorem jointThirdDerivative_continuousOn :
    ContinuousOn jointThirdDerivative {p  | 0 < p.1.1} := (show Continuous  fun f : ContinuousMultilinearMap ℝ
                                                                     (fun _ : Fin 3 => (ℝ × ℂ) × ℝ) ℂ =>
                                                                     f fun _ : Fin 3 => ((0 : ℝ × ℂ), (1 : ℝ))  by fun_prop).comp_continuousOn (ContinuousOn.continuousOn_iteratedFDeriv jointCanceledNumerator_contDiffOn
                                                                                                  (isOpen_lt continuous_const (by fun_prop)) (by norm_num))

def jointNumeratorAt (γ : ℝ) (z : ℂ) : ℝ → ℂ :=
  fun t => jointCanceledNumerator ((γ, z), t)

def jointNumeratorComplexAt (γ : ℝ) (z : ℂ) : ℂ → ℂ :=
  fun t => jointComplexNumerator (((γ : ℂ), z), t)

theorem jointNumeratorAt_eq_complex_restrict :
    jointNumeratorAt γ z = fun t : ℝ => jointNumeratorComplexAt γ z t := by
  rfl

def jointNumeratorComplexAtDerivative (γ : ℝ) (z t : ℂ) : ℂ :=
  let w := (γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z
  w ^ 2 * Complex.exp (-t) *
      ((γ : ℂ) / 4 * Complex.cosh (t * (γ : ℂ) / 4) *
          Complex.sinh (t / (γ : ℂ)) +
        (γ : ℂ)⁻¹ * Complex.sinh (t * (γ : ℂ) / 4) *
          Complex.cosh (t / (γ : ℂ)) -
        Complex.sinh (t * (γ : ℂ) / 4) * Complex.sinh (t / (γ : ℂ))) -
    w * Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2))

theorem jointNumeratorComplexAt_deriv_eq :
    deriv (jointNumeratorComplexAt γ z) = jointNumeratorComplexAtDerivative γ z := by
  funext t
  change deriv (fun t : ℂ =>
    ((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) ^ 2 * Complex.exp (-t) *
        (Complex.sinh (t * (γ : ℂ) / 4) * Complex.sinh (t / (γ : ℂ))) -
      Complex.sinh (((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) * (t / 2)) ^ 2) t = _
  simp (disch := fun_prop) [jointNumeratorComplexAtDerivative]
  ring_nf

include hγ₀ in
theorem exists_jointNumerator_taylor_bound :
    ∃ C , 0 ≤ C ∧ ∀ γ z t,
      γ ∈ Set.Icc (γ₀ / 2) (γ₀ + 1) → ‖z - z₀‖ ≤ 1 → t ∈ Set.Icc 0 1 →
      ‖jointNumeratorAt γ z t‖ ≤ C * t ^ 3 := by
  obtain ⟨M, hM⟩ := (show ∃ M , ∀ (γ : ℝ) (z : ℂ) (t : ℝ), γ ∈ Set.Icc _ _ → ‖z - z₀‖ ≤ 1 → t ∈ Set.Icc 0 1 → ‖iteratedDeriv 3 (fun s : ℝ => jointCanceledNumerator ((γ, z), s)) t‖ ≤ M by
      obtain ⟨M, hM⟩ := (show IsCompact ((Set.Icc (γ₀ / 2) (γ₀ + 1) ×ˢ Metric.closedBall z₀ 1) ×ˢ Set.Icc 0 1 : Set ((ℝ × ℂ) × ℝ)) by exact (isCompact_Icc.prod (isCompact_closedBall ..)).prod isCompact_Icc).exists_bound_of_continuousOn
        (jointThirdDerivative_continuousOn.mono (by grind))
      refine ⟨M, ?_⟩
      intro γ z t hγ hz ht
      have hM' := hM ((γ, z), t) (⟨⟨hγ, Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hz)⟩, ht⟩)
      grind [jointThirdDerivative_eq_iteratedDeriv])
  have hMnonneg : 0 ≤ M := (norm_nonneg _).trans (hM γ₀ z₀ 0 (by grind) (by norm_num) (by norm_num))
  refine ⟨M, hMnonneg, ?_⟩
  intro γ z t hγ hz ht
  have hγpos : 0 < γ := lt_of_lt_of_le (by positivity) hγ.1
  let f := jointNumeratorAt γ z
  have hfCont : ContDiffOn ℝ 3 f (Set.Icc 0 1) := by
    intro y hy
    have hcomp := ContDiffAt.comp y (jointCanceledNumerator_contDiffAt (q := ((γ, z), y)) hγpos) (by fun_prop)
    change ContDiffAt ℝ 3 f y at hcomp
    fun_prop
  have hTaylor := taylor_mean_remainder_bound   
     (x := t) (n := 2) (by norm_num) hfCont ht (by
      intro y hy
      have hcomp := ContDiffAt.comp y (jointCanceledNumerator_contDiffAt (q := ((γ, z), y)) hγpos) (by fun_prop)
      change ContDiffAt ℝ 3 f y at hcomp
      rw [iteratedDerivWithin_eq_iteratedDeriv
           (uniqueDiffOn_Icc (by positivity))
           hcomp hy]
      bound)
  rw [show taylorWithinEval (jointNumeratorAt γ z) 2 (Set.Icc 0 1) .. = 0 by
      let f := jointNumeratorAt γ z
      have hf0 : f 0 = 0 := by
        simp [f, jointNumeratorAt, jointCanceledNumerator,
          jointComplexNumerator, jointToComplex]
      have hF  := (show ContDiff ℂ 3 (jointNumeratorComplexAt γ z) by
          change ContDiff ℂ 3 fun t : ℂ =>
           ((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) ^ 2 * Complex.exp (-t) *
               (Complex.sinh (t * (γ : ℂ) / 4) * Complex.sinh (t / (γ : ℂ))) -
             Complex.sinh (((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) * (t / 2)) ^ 2
          fun_prop).differentiable
                                                              (by norm_num)
      have hfderiv0 : deriv f 0 = 0 := by
        change deriv (jointNumeratorAt γ z) 0 = 0
        simp [jointNumeratorAt_eq_complex_restrict, deriv_real_restrict _ hF, jointNumeratorComplexAt_deriv_eq, jointNumeratorComplexAtDerivative]
      have hftwo : iteratedDeriv 2 f 0 = 0 := by
        change iteratedDeriv 2 (fun t : ℝ => jointNumeratorComplexAt γ z (t : ℂ)) 0 = 0
        rw [iteratedDeriv_succ, show iteratedDeriv 1 _ =
            deriv (fun t : ℝ => jointNumeratorComplexAt γ z (t : ℂ)) by simp, deriv_real_restrict _ hF]
        calc
          deriv (fun t : ℝ => deriv (jointNumeratorComplexAt γ z) (t : ℂ)) 0 = iteratedDeriv 2 (jointNumeratorComplexAt γ z) 0 := ((show Differentiable ℂ (deriv (jointNumeratorComplexAt γ z)) by fun_prop) (0 : ℂ)).hasDerivAt.comp_ofReal.deriv.trans (by
                rw [iteratedDeriv_succ]
                simp)
          _ = 0 := (by
            rw [iteratedDeriv_succ, show iteratedDeriv 1 _ =
                deriv (jointNumeratorComplexAt γ z) by simp, jointNumeratorComplexAt_deriv_eq]
            change deriv (fun t : ℂ =>
              (_ / 4 + _ - z) ^ 2 * _ *
                  (_ / 4 * Complex.cosh (_ / 4) *
                      _ +
                    _ * Complex.sinh (_ / 4) *
                      _ -
                    Complex.sinh (_ / 4) * _) -
                ((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) *
                  Complex.sinh (((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) * (t / 2)) *
                  Complex.cosh (((γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z) * (t / 2))) 0 = 0
            simp (disch := fun_prop)
            have hγC  := Complex.ofReal_ne_zero.mpr hγpos.ne'
            grind)
      have hfAt : ContDiffAt ℝ 3 f 0 := ContDiffAt.comp 0 (jointCanceledNumerator_contDiffAt (q := ((γ, z), (0 : ℝ))) hγpos) (by fun_prop)
      have h1 : iteratedDerivWithin 1 f (Set.Icc 0 1) 0 = 0 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv
          (uniqueDiffOn_Icc (by positivity))
          (hfAt.of_le (by norm_num)) (by simp)]
        simp_all
      have h2 : iteratedDerivWithin 2 f (Set.Icc 0 1) 0 = 0 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv
          (uniqueDiffOn_Icc (by positivity))
          (hfAt.of_le (by norm_num)) (by simp)]
        assumption
      aesop] at hTaylor
  norm_num at hTaylor
  have hnonneg : 0 ≤ M * t ^ 3 := mul_nonneg hMnonneg (pow_nonneg ht.1 _)
  linarith

include hγ in
theorem upsilonLogIntegrand_norm_le_jointTaylor {C t : ℝ} (hC : 0 ≤ C) (hN : ‖jointNumeratorAt γ z t‖ ≤ C * t ^ 3) (ht : 0 < t) :
    ‖upsilonLogIntegrand γ z t‖ ≤ 4 * C := by
  have hDen  := realDenom_pos hγ ht
  have hDLower := realDenom_ge_quadratic hγ ht
  have hDt : t ^ 3 / 4 ≤ realDenom γ t * t := by
    nlinarith
  have hDtPos  := mul_pos hDen ht
  rw [show upsilonLogIntegrand .. = jointNumeratorAt γ z t / ( realDenom γ t  * t) by
      rw [upsilonLogIntegrand, show ∀ (z : ℂ) (t : ℝ), jointNumeratorAt γ z t = (Q γ / 2 - z) ^ 2 * Real.exp (-t) * (Real.sinh (t * γ / 4) * Real.sinh (t / γ)) - Complex.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 by
          intro z t
          simp only [jointNumeratorAt, jointCanceledNumerator, jointToComplex,
            jointComplexNumerator]
          rw [show (γ : ℂ) / 4 + (γ : ℂ)⁻¹ - z = (Q γ / 2 : ℝ) - z by
              have hqR : Q γ / 2 = γ / 4 + γ⁻¹ := by
                unfold Q
                ring
              simp_all]
          simp]
      have hD  :=
        Complex.ofReal_ne_zero.mpr (realDenom_pos hγ ht).ne'
      have hRD :  realDenom γ t  =
           Real.sinh (t * γ / 4)  * (Real.sinh (t / γ) : ℂ) := by
        simp [realDenom]
      grind, norm_div, show ‖(realDenom .. : ℂ) * (t : ℂ)‖ = realDenom γ t * t by
      simp [abs_of_pos hDen, abs_of_pos ht]]
  exact (div_le_div_of_nonneg_right hN (le_of_lt hDtPos)).trans ((div_le_iff₀ hDtPos).2 <| by
nlinarith)

def jointTailLower (γ₀ : ℝ) : ℝ :=
  ((1 - Real.exp (-2 * (γ₀ / 2 / 4))) / 2) *
    ((1 - Real.exp (-2 * (1 / (γ₀ + 1)))) / 2)

include hγ₀ in
theorem jointTailLower_pos :
    0 < jointTailLower γ₀ := by
  have hb : 0 < 1 / (γ₀ + 1) := by positivity
  have h₁ : -2 * (γ₀ / 2 / 4) < 0 := by linarith
  have h₂ : -2 * (1 / (γ₀ + 1)) < 0 := by linarith
  have he₁  := Real.exp_lt_one_iff.mpr h₁
  have he₂  := Real.exp_lt_one_iff.mpr h₂
  unfold jointTailLower
  positivity

def jointStripMargin (γ₀ : ℝ) (z₀ : ℂ) : ℝ :=
  min (z₀.re / 4) ((Q γ₀ - z₀.re) / 4)

def jointWBound (γ₀ : ℝ) (z₀ : ℂ) : ℝ :=
  (γ₀ + 1) / 4 + 2 / γ₀ + ‖z₀‖ + 1

def jointMajorant (γ₀ : ℝ) (z₀ : ℂ) (C : ℝ) (t : ℝ) : ℝ :=
  (4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2) * Real.exp (-t) +
    (jointTailLower γ₀)⁻¹ * Real.exp (-jointStripMargin γ₀ z₀ * t)

include hγ₀ in
theorem upsilonLog_continuousAt_joint (hz₀ : 0 < z₀.re) (hzQ₀ : z₀.re < Q γ₀) :
    ContinuousAt (Function.uncurry upsilonLog) (γ₀, z₀) := by
  let gap := Q γ₀ - z₀.re
  have hγ₀ne  := hγ₀.ne'
  have hQcont : ContinuousAt (Q) γ₀ := by
    fun_prop [Q]
  obtain ⟨δQ, hδQ, hQδ⟩ := Metric.continuousAt_iff.mp hQcont
    (gap / 8) (by positivity)
  let ρz := min (z₀.re / 4) (min (gap / 8) 1)
  have hρz : 0 < ρz := by
    positivity
  let ε := min (δQ / 2) (min (γ₀ / 2) ρz)
  have hεδQ : ε ≤ δQ / 2 := by grind
  have hεγ : ε ≤ γ₀ / 2 := by
    grind
  have hερ : ε ≤ ρz := by
    grind
  have hρz₀ : ρz ≤ z₀.re / 4 := by grind
  have hρgap : ρz ≤ gap / 8 := by
    grind
  have hρone : ρz ≤ 1 := by
    grind
  obtain ⟨C, hC, hTaylor⟩ :=
    exists_jointNumerator_taylor_bound   hγ₀
  let B  := jointMajorant γ₀ z₀ C
  have hNear : ∀ᶠ p  in 𝓝 (γ₀, z₀), dist p (γ₀, z₀) < ε :=
    Metric.ball_mem_nhds _ (by positivity)
  let F : ℝ × ℂ → ℝ → ℂ := fun p => upsilonLogIntegrand p.1 p.2
  have hBound : ∀ᶠ p  in 𝓝 (γ₀, z₀),
      ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖F p t‖ ≤ B t := by
    filter_upwards [hNear] with p hp
    have hpdist : max (dist p.1 γ₀) (dist p.2 z₀) < ε := by
      assumption
    have hγdist  := (max_lt_iff.mp hpdist).1
    have hγabs : |p.1 - γ₀| < ε := by
      assumption
    have hγmem : p.1 ∈ Set.Icc (γ₀ / 2) (γ₀ + 1) := by
      grind
    have hQclose : |Q p.1 - Q γ₀| < gap / 8 := by
      bound
    have hznorm : ‖p.2 - z₀‖ < ρz := by
      grind [dist_eq_norm]
    have hzball  := hznorm.le.trans hρone
    have hzreclose : |p.2.re - z₀.re| < ρz := by
      have hRe := Complex.abs_re_le_norm (p.2 - z₀)
      simpa using lt_of_le_of_lt hRe hznorm
    have hleft : jointStripMargin γ₀ z₀ < p.2.re := by
      grind [jointStripMargin]
    have hright : jointStripMargin γ₀ z₀ < Q p.1 - p.2.re := by
      grind [jointStripMargin]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hγpos : 0 < (p.1) := lt_of_lt_of_le (by positivity) hγmem.1
    have hη : 0 < jointStripMargin γ₀ z₀ := by
      unfold jointStripMargin
      positivity
    have hzpos : 0 < (p.2).re := by linarith
    have hzQ : (p.2).re < Q (p.1) := by linarith
    by_cases ht1 : t ≤ 1
    · have hN := hTaylor (p.1) (p.2) t hγmem hzball ⟨le_of_lt ht, ht1⟩
      have hsmall := upsilonLogIntegrand_norm_le_jointTaylor hγpos hC hN ht
      have hExp : 1 ≤ Real.exp (1 - t) := by
        simp_all
      have hExpEq : Real.exp (1 - t) = Real.exp 1 * Real.exp (-t) := by
        rw [← Real.exp_add]
        rfl
      have hsmallBound : 4 * C ≤ (4 * C * Real.exp 1) * Real.exp (-t) := by
        nlinarith
      have hsum : (4 * C * Real.exp 1) * Real.exp (-t) ≤
          jointMajorant γ₀ z₀ C t := by
        unfold jointMajorant
        have hmain := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _) : 4 * C * Real.exp 1 ≤
            4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2) (Real.exp_nonneg (-t))
        have htail : 0 ≤ (jointTailLower γ₀)⁻¹ *
            Real.exp (-jointStripMargin γ₀ z₀ * t) := mul_nonneg (le_of_lt (inv_pos.mpr (jointTailLower_pos hγ₀)))
                                                  (Real.exp_nonneg _)
        linarith
      linarith
    · have ht1'  := le_of_not_ge ht1
      have hQmax : Q (p.1) ≤ (γ₀ + 1) / 2 + 4 / γ₀ := by
          have hinv₁  :=
            one_div_le_one_div_of_le (by positivity) hγmem.1
          have hinv : 1 / (p.1) ≤ 2 / γ₀ := by
            linarith
          have hinv2 : 2 / (p.1) ≤ 4 / γ₀ := by
            grind
          have hγhalf : (p.1) / 2 ≤ (γ₀ + 1) / 2 :=
            div_le_div_of_nonneg_right hγmem.2 (by norm_num)
          unfold Q
          linarith
      have hW : ‖(Q (p.1) / 2 : ℂ) - (p.2)‖ ≤ jointWBound γ₀ z₀ := by
        have hzNorm : ‖(p.2)‖ ≤ ‖z₀‖ + 1 := by
          calc
            ‖(p.2)‖ ≤ ‖(p.2) - z₀‖ + ‖z₀‖ := Eq.trans_le (by simp) (norm_add_le _ _)
            _ ≤ ‖z₀‖ + 1 := by linarith
        have hQpos : 0 < Q (p.1) := by linarith
        have hQhalf' : Q (p.1) / 2 ≤ (γ₀ + 1) / 4 + 2 / γ₀ := by
          grind
        have hnormQ : ‖(Q (p.1) / 2 : ℂ)‖ = Q (p.1) / 2 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
          norm_num
        grind [jointWBound, norm_sub_le]
      have hw2 : ‖(Q (p.1) / 2) - (p.2)‖ ^ 2 ≤ jointWBound γ₀ z₀ ^ 2 := by
        gcongr
      have hκpos  := jointTailLower_pos hγ₀
      let η := jointStripMargin γ₀ z₀
      have habsη : |Q (p.1) / 2 - (p.2).re| < Q (p.1) / 2 - η := by
        grind
      have hδ : jointStripMargin γ₀ z₀ ≤ Q (p.1) / 2 - |Q (p.1) / 2 - (p.2).re| := by
        linarith
      have hExp : Real.exp (-(Q (p.1) / 2 - |Q (p.1) / 2 - (p.2).re|) * t) ≤
          Real.exp (-jointStripMargin γ₀ z₀ * t) := by
        gcongr
      have hsecond  :=
        mul_le_mul ((inv_le_inv₀ (tailConst_pos hγpos) hκpos).2 (by
          have hb : 0 < 1 / (γ₀ + 1) := by positivity
          have hinv  :=
            one_div_le_one_div_of_le (by positivity) hγmem.2
          have he₁ : Real.exp (-2 * ((p.1) / 4)) ≤ Real.exp (-2 * (γ₀ / 2 / 4)) :=
            Real.exp_le_exp.mpr (by grind)
          have he₂ : Real.exp (-2 * (1 / (p.1))) ≤ Real.exp (-2 * (1 / (γ₀ + 1))) :=
            Real.exp_le_exp.mpr (by linarith)
          have h₂ : 0 ≤ (1 - Real.exp (-2 * (1 / (γ₀ + 1)))) / 2 := by
            have he : Real.exp (-2 * (1 / (γ₀ + 1))) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
            positivity
          have h₁' : (1 - Real.exp (-2 * (γ₀ / 2 / 4))) / 2 ≤
              (1 - Real.exp (-2 * ((p.1) / 4))) / 2 := by
            linarith
          have h₁actual  :=
            le_trans (by
              have he : Real.exp (-2 * (γ₀ / 2 / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
              positivity) h₁'
          unfold jointTailLower tailConst
          gcongr)) hExp (Real.exp_nonneg _)
          (by positivity)
      calc
        ‖upsilonLogIntegrand (p.1) (p.2) t‖ ≤
            ‖(Q (p.1) / 2 : ℂ) - (p.2)‖ ^ 2 * Real.exp (-t) +
              (tailConst (p.1))⁻¹ *
                Real.exp (-(Q (p.1) / 2 - |Q (p.1) / 2 - (p.2).re|) * t) := (upsilonLogIntegrand_norm_le_tail hγpos (p.2) hzpos hzQ ht1')
        _ ≤ jointMajorant γ₀ z₀ C t := by
          unfold jointMajorant
          have hcoeff : jointWBound γ₀ z₀ ^ 2 ≤
              4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2 :=
            le_add_of_nonneg_left (by positivity)
          bound
  have hCont : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ContinuousAt (fun p  => F p t) (γ₀, z₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := ht
    let w : ℝ × ℂ → ℂ := fun p => Q p.1 / 2 - p.2
    let D : ℝ × ℂ → ℂ := fun p =>
      (Real.sinh (t * p.1 / 4)) * (Real.sinh (t / p.1))
    have hDne : D (γ₀, z₀) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
                              (Complex.ofReal_ne_zero.mpr (by positivity))
    fun_prop [upsilonLogIntegrand]
  exact continuousAt_of_dominated (by
      filter_upwards with p
      exact (upsilonLogIntegrand_aestronglyMeasurable p.1 p.2).restrict) hBound (by
      have hmajor₁ : Integrable (fun t  =>
          (4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2) * Real.exp (-t))
          (volume.restrict (Set.Ioi 0)) := by
        simpa using
          (exp_neg_integrableOn_Ioi 0 (b := 1) (by norm_num)).const_mul
            (4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2)
      have hmajor₂ : Integrable (fun t  =>
          (jointTailLower γ₀)⁻¹ * Real.exp (-jointStripMargin γ₀ z₀ * t))
          (volume.restrict (Set.Ioi 0)) := by
        simpa using
          (exp_neg_integrableOn_Ioi 0  (by
            unfold jointStripMargin
            positivity)).const_mul
            ((jointTailLower γ₀)⁻¹)
      change Integrable (fun t : ℝ =>
          (4 * C * Real.exp 1 + jointWBound γ₀ z₀ ^ 2) * Real.exp (-t) +
            (jointTailLower γ₀)⁻¹ * Real.exp (-jointStripMargin γ₀ z₀ * t))
        (volume.restrict (Set.Ioi 0))
      fun_prop) hCont

def jointShiftN (γ : ℝ) (n : ℕ) : ℂ :=
  ((n : ℝ) * (γ / 2) : ℂ)

def jointShiftFactor (γ : ℝ) (w : ℂ) : ℂ :=
  ((γ / 2 : ℝ) : ℂ) ^ ((γ : ℂ) * w - 1) *
    Complex.Gamma (1 - (γ / 2 : ℝ) * w) *
      (Complex.Gamma ((γ / 2 : ℝ) * w))⁻¹

def jointShiftChain (γ : ℝ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | n + 1, w => jointShiftFactor γ w *
      jointShiftChain γ n (w + (γ / 2 : ℝ))

theorem jointShiftN_re :
    (jointShiftN γ n).re = n * (γ / 2) := by
  simp [jointShiftN]

theorem jointShiftN_succ :
    jointShiftN γ (n + 1) = jointShiftN γ n + (γ / 2 : ℝ) := by
  simp [jointShiftN]
  ring

include hγ

theorem exists_shift_into_strip {x : ℝ} (hxQ : x < Q γ) :
    ∃ n : ℕ, 0 < x + n * (γ / 2) ∧ x + n * (γ / 2) < Q γ := by
  have hbQ : γ / 2 < Q γ := by
    unfold Q
    simp_all
  by_cases hx : 0 < x
  · exact ⟨0, by simpa, by linarith⟩
  · let y := -x / (γ / 2)
    have hy0 : 0 ≤ y := by bound
    let n :=  Nat.floor y  + 1
    have hfloor  := Nat.floor_le hy0
    have hfloorlt  := Nat.lt_floor_add_one y
    have hnlt : y < n := by grind
    have hne : y * (γ / 2) = -x := by
      grind
    have hnle : n ≤ y + 1 := by
      grind
    have hupp : x + n * (γ / 2) ≤ γ / 2 := by
      nlinarith
    exact ⟨n, by nlinarith, by linarith⟩

include hγ2 hU in
theorem IsUpsilon.eq_shiftChain (w : ℂ) (hfinal : 0 < (w + jointShiftN γ n).re ∧ (w + jointShiftN γ n).re < Q γ) :
    U w = jointShiftChain γ n w * U (w + jointShiftN γ n) := by
  induction n generalizing w with
  | zero => simp [jointShiftN, jointShiftChain]
  | succ n ih =>
      have hfinalEq : w + jointShiftN γ (n + 1) =
           w + (γ / 2 : ℝ)  + jointShiftN γ n := by
        rw [jointShiftN_succ]
        abel
      have hfinalRe : (w + jointShiftN γ (n + 1)).re =
          w.re + (n + 1) * (γ / 2) := by
        simp [jointShiftN_re]
      have hstepLen : γ / 2 ≤ (n + 1) * (γ / 2) := by
        nlinarith
      have hQb : Q γ - γ / 2 = 2 / γ := by unfold Q; ring
      have hrec := IsUpsilon.shift_b_reciprocal hγ hγ2 hU w (by linarith)
      simp_all [jointShiftChain, jointShiftFactor, mul_assoc]

omit hγ

include hγ₀ in
theorem jointShiftChain_continuousAt {w₀ : ℂ} (hstep : ∀ j , j < n → (w₀ + jointShiftN γ₀ j).re < 2 / γ₀) :
    ContinuousAt (fun p  => jointShiftChain p.1 n p.2) (γ₀, w₀) := by
  induction n generalizing w₀ with
  | zero => exact continuousAt_const
  | succ n ih =>
      have hstep' j : j < n →
          ((w₀ + (γ₀ / 2 : ℝ)) + jointShiftN γ₀ j).re < 2 / γ₀ := by
        grind [jointShiftN_succ]
      have hfactor : ContinuousAt (fun p : ℝ × ℂ => jointShiftFactor p.1 p.2) (γ₀, w₀) := by
          let b : ℝ × ℂ → ℂ := fun p => (p.1 / 2 : ℝ)
          let γC (p : ℝ × ℂ) := p.1
          let arg₁ (p : ℝ × ℂ) := 1 - b p * p.2
          let arg₂ : ℝ × ℂ → ℂ := fun p => b p * p.2
          let exponent : ℝ × ℂ → ℂ := fun p => γC p * p.2 - 1
          have hpow : ContinuousAt (fun p => _ ^ exponent p) _ :=
            (show ContinuousAt b (γ₀, w₀) by fun_prop).cpow (by fun_prop) (by
              rw [Complex.mem_slitPlane_iff]
              left
              simp [b]
              positivity)
          have hscale : (γ₀ / 2) * w₀.re < 1 := by
            have hmul := mul_lt_mul_of_pos_left (by simpa [jointShiftN] using hstep 0 (by omega)) (by positivity)
            grind
          have harg₁re : 0 < (arg₁ (γ₀, w₀)).re := by
            simp only [arg₁, Complex.sub_re, Complex.one_re, show (b (γ₀, w₀) * w₀).re = (γ₀ / 2) * w₀.re by simp [b]]
            linarith
          have harg₁ : ContinuousAt arg₁ (γ₀, w₀) := by fun_prop
          have hGamma  :=
            (Complex.continuousAt_Gamma _ (by
               intro m hm
               apply Complex.Gamma_ne_zero_of_re_pos harg₁re
               grind)).comp harg₁
          have hInv  :=
            (Complex.differentiable_one_div_Gamma (arg₂ (γ₀, w₀))).continuousAt.comp (by fun_prop)
          change ContinuousAt (fun p => b p ^ exponent p * Complex.Gamma (arg₁ p) *
            (Complex.Gamma (arg₂ p))⁻¹) _
          fun_prop
      fun_prop [jointShiftChain]

def jointChartArg (reflect : Bool) (p : ℝ × ℂ) : ℂ :=
  if reflect then (Q p.1 : ℂ) - p.2 else p.2

def jointShiftChart (reflect : Bool) (n : ℕ)
    (p : ℝ × ℂ) : ℂ :=
  jointShiftChain p.1 n (jointChartArg reflect p) *
    Complex.exp (upsilonLog p.1 (jointChartArg reflect p + jointShiftN p.1 n))

theorem jointChartArg_continuousAt (reflect : Bool) (hγ₀ : γ₀ ≠ 0) :
    ContinuousAt (jointChartArg reflect) (γ₀, z₀) := by
  cases reflect
  · change ContinuousAt (fun p : ℝ × ℂ => p.2) _
    fun_prop
  · have hQ : ContinuousAt (fun p  => (Q p.1)) (γ₀, z₀) := by
      fun_prop [Q]
    change ContinuousAt (fun p : ℝ × ℂ => _ - p.2) _
    fun_prop

include hγ₀ in
theorem jointShiftChart_continuousAt (reflect : Bool) (hfinal : 0 < (jointChartArg reflect (γ₀, z₀) + jointShiftN γ₀ n).re ∧
      (jointChartArg reflect (γ₀, z₀) + jointShiftN γ₀ n).re < Q γ₀) :
    ContinuousAt (jointShiftChart reflect n) (γ₀, z₀) := by
  let w₀ := jointChartArg reflect (γ₀, z₀)
  let v₀ := w₀ + jointShiftN γ₀ n
  have hArg : ContinuousAt _ (γ₀, z₀) :=
    jointChartArg_continuousAt reflect hγ₀.ne'
  have hN : ContinuousAt (fun p  => jointShiftN p.1 n) (γ₀, z₀) := by
    dsimp [jointShiftN]
    fun_prop
  have hChainOuter  :=
    jointShiftChain_continuousAt hγ₀ n (by
      intro j hj
      have hjn : j + 1 ≤ (n : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hj)
      have hmon : (j : ℝ) * (γ₀ / 2) + γ₀ / 2 ≤ (n : ℝ) * (γ₀ / 2) := by
        nlinarith
      have hfinalRe : v₀.re = w₀.re + n * (γ₀ / 2) := by
        simp [v₀, jointShiftN_re]
      rw [show (w₀ + jointShiftN ..).re =
          w₀.re + j * (γ₀ / 2) by simp [jointShiftN_re]]
      grind [Q])
  have hLogOuter  :=
    upsilonLog_continuousAt_joint hγ₀ hfinal.1 hfinal.2
  change ContinuousAt (fun p : _ =>
    _ *
      _)
    _
  fun_prop

include hγ hγ2 hU in
theorem IsUpsilon.eq_jointShiftChart {reflect : Bool} (hfinal : 0 < (jointChartArg reflect (γ, z) + jointShiftN γ n).re ∧
      (jointChartArg reflect (γ, z) + jointShiftN γ n).re < Q γ) :
    U z = jointShiftChart reflect n (γ, z) := by
  cases reflect with
  | false =>
      have hchain := IsUpsilon.eq_shiftChain hγ hγ2 hU n z (by assumption)
      have hstrip := hU.2 (z + jointShiftN ..) hfinal.1 hfinal.2
      aesop
  | true =>
      let w :=  Q γ  - z
      have hreflect  := (_root_.DOZZ.Proofs.IsUpsilon.reflect hγ hγ2 hU z).symm
      have hchain := IsUpsilon.eq_shiftChain hγ hγ2 hU n w (by
        assumption)
      have hstrip := hU.2 (w + jointShiftN ..) hfinal.1 hfinal.2
      aesop

/-- Joint continuity of `Υ_{γ/2}(z)` in `(γ, z)` (see the continuity arguments in [KRV, §10.6] and
[KRV, §11]). -/
theorem IsUpsilon.continuousOn_uncurry {U : ℝ → ℂ → ℂ}
    (hU : ∀ γ ∈ Ioo 0 2, IsUpsilon γ (U γ)) :
    ContinuousOn (Function.uncurry U) (Ioo 0 2 ×ˢ univ) := by
  intro p hp
  rcases hp with ⟨hγp, _⟩
  rcases hγp with ⟨hγlo, hγhi⟩
  let γ₀ := p.1
  let z₀ := p.2
  have hγ₀2 : γ₀ < 2 := hγhi
  have hγ₀ne  := hγlo.ne'
  let reflect := if z₀.re < Q γ₀ then false else true
  have hxQ : (jointChartArg reflect p).re < Q γ₀ := by
    by_cases h : z₀.re < Q γ₀
    · grind [jointChartArg]
    · have hQpos : 0 < Q γ₀ := by
        unfold Q
        positivity
      simp only [reflect, h, jointChartArg, γ₀, ite_false, ite_true, Complex.sub_re, Complex.ofReal_re]
      linarith
  obtain ⟨n, hfinal0, hfinalQ⟩ := exists_shift_into_strip hγlo hxQ
  let W (q : ℝ × ℂ) := jointChartArg reflect q + jointShiftN q.1 n
  have hWcont : ContinuousAt W p := by
    have hA := jointChartArg_continuousAt (γ₀ := γ₀) (z₀ := z₀) reflect hγ₀ne
    fun_prop [jointShiftN]
  have hWre  :=
    ContinuousAt.comp   
      Complex.continuous_re.continuousAt hWcont
  have hGapcont  :=
    (show ContinuousAt (fun q  => Q q.1) p by fun_prop [Q]).sub hWre
  have hnear : ∀ᶠ q  in 𝓝 p,
      0 < q.1 ∧ q.1 < 2 ∧ 0 < (W q).re ∧ (W q).re < Q q.1 := by
    have hlo  :=
      continuousAt_fst.eventually (isOpen_Ioi.mem_nhds hγlo)
    have hhi  :=
      continuousAt_fst.eventually (isOpen_Iio.mem_nhds (show γ₀ ∈ _ from hγ₀2))
    have hWlo  :=
      hWre.eventually (isOpen_Ioi.mem_nhds (by simpa [W, jointShiftN_re] using hfinal0))
    have hWhi  :=
      hGapcont.eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr (by
        simpa [W, jointShiftN_re] using hfinalQ)))
    simp_all
  have hchart0 := jointShiftChart_continuousAt hγlo n reflect (by
    simpa [jointShiftN_re] using And.intro hfinal0 hfinalQ)
  have heq : Function.uncurry U =ᶠ[𝓝 p] jointShiftChart reflect n := by
    filter_upwards [hnear] with q hq
    grind [IsUpsilon.eq_jointShiftChart]
  have hAt  := hchart0.congr_of_eventuallyEq heq
  fun_prop

end DOZZ.Proofs
