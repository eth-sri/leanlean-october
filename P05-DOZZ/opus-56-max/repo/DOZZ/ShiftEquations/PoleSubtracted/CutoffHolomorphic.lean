module

public import DOZZ.ShiftEquations.PoleSubtracted.CutoffGood
public import DOZZ.ShiftEquations.Strip.CoulombBounds
import DOZZ.ShiftEquations.PoleSubtracted.Masses
public import DOZZ.Statements.Complex.ComplexPolydisc
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow

@[expose] public section

section

open MeasureTheory Filter Topology Set Metric

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The half-plane `{Re z > -2η - δ}`. -/
def cutoffHalfPlane (η δ : ℝ) : Set ℂ := {z | -2 * η - δ < z.re}

theorem isOpen_cutoffHalfPlane (η δ : ℝ) : IsOpen (cutoffHalfPlane η δ) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Local data of a point of the half-plane: a disk, its real range and bounds. -/
theorem cutoff_disk_bounds {γ : ℝ} (hγ : 0 < γ) {z₀ ζ : ℂ} {r : ℝ}
    (hζ : ζ ∈ closedBall z₀ r) :
    ζ.re ∈ Icc (z₀.re - r) (z₀.re + r) ∧ |ζ.im| ≤ |z₀.im| + r ∧
      ‖1 - ζ / γ‖ ≤ 1 + (‖z₀‖ + r) / γ := by
  have hd : ‖ζ - z₀‖ ≤ r := by grind [mem_closedBall, dist_eq_norm]
  have hre : |ζ.re - z₀.re| ≤ r := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hd
  have him : |ζ.im - z₀.im| ≤ r := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hd
  refine ⟨⟨by grind, by grind⟩,
    ?_, ?_⟩
  · grind
  · have hζn : ‖ζ‖ ≤ ‖z₀‖ + r := by
      calc _ ≤ ‖z₀‖ + ‖ζ - z₀‖ := Eq.trans_le (by ring_nf) (norm_add_le _ _)
        _ ≤ ‖z₀‖ + r := by linarith
    exact ((norm_sub_le ..).trans_eq (by rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ])).trans (by gcongr)

/-- **Holomorphy of the cutoff family** on the half-plane, with integrable sections. -/
theorem differentiableOn_cutoffFamily (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {m n : ℕ} (hnm : n ≤ m) :
    DifferentiableOn ℂ (cutoffFamily P Xc M γ η m n) (cutoffHalfPlane η δ) ∧
      ∀ z ∈ cutoffHalfPlane η δ, Integrable (cutoffIntegrand Xc M γ η m n z) P := by
  have hgood := ae_cutoffGood P X hX γ hγ hγ2 M hM hW
  have hmeas : ∀ z ∈ cutoffHalfPlane η δ,
      _ := fun z _ =>
    (show AEStronglyMeasurable (cutoffIntegrand Xc M γ η m n z) P by
      have hB := aemeasurable_baseMassReal P X hX γ hγ hγ2 M hM η n
      have hL := aemeasurable_localMassReal P X hX γ hγ hγ2 M hM η
      have hXm : AEMeasurable _ P :=
        (measurable_circleAverage_origin hXc m).aemeasurable
      fun_prop [cutoffIntegrand])
  have hdom : ∀ z ∈ cutoffHalfPlane η δ, ∃ r > 0, closedBall z r ⊆ cutoffHalfPlane η δ ∧
      ∃ g , Integrable g P ∧ ∀ᵐ ω ∂P, ∀ ζ ∈ closedBall z r,
        ‖cutoffIntegrand Xc M γ η m n ζ ω‖ ≤ g ω := by
    intro z₀ hz₀
    have hz₀' : -2 * η - δ < z₀.re := hz₀
    set r : ℝ := (z₀.re + 2 * η + δ) / 2 with hr
    refine ⟨r, by linarith, fun ζ hζ => ?_, ?_⟩
    · have := (cutoff_disk_bounds hγ hζ).1.1
      change -2 * η - δ < ζ.re
      linarith
    set a₁ : ℝ := z₀.re - r
    set a₂ : ℝ := z₀.re + r
    set K : ℝ := Real.exp _ * (1 + (‖z₀‖ + r) / γ)
    refine ⟨fun ω => K * ((baseMassReal M γ η n ω - localMassReal M γ η ω) *
        cutoffWeight γ _ _ _ a₁ +
      (baseMassReal M γ η n ω - localMassReal M γ η ω) *
        cutoffWeight γ _ _ _ a₂), ((integrable_cutoffDomination P X hX γ hγ hγ2 M hM Xc hXc hW (by linarith) hnm).add
                                                                                    (integrable_cutoffDomination P X hX γ hγ hγ2 M hM Xc hXc hW (by linarith) hnm)).const_mul K, ?_⟩
    · filter_upwards [hgood] with ω hω ζ hζ
      obtain ⟨hre, him, hw⟩ := cutoff_disk_bounds hγ hζ
      refine (show ‖cutoffIntegrand ..‖ ≤ Real.exp (m * (|z₀.im| + r) ^ 2 / 2) * (1 + (‖z₀‖ + r) / γ) * ((baseMassReal .. - localMassReal ..) * (cutoffWeight .. + cutoffWeight ..)) by
          have hL := hω.localMassReal_pos
          have hLB := (hω.localMassReal_le hγ n)
          set B := baseMassReal M γ η ..
          set L := localMassReal ..
          have hB : 0 < B := hL.trans_le hLB
          refine (show ‖cutoffIntegrand ..‖ ≤ Real.exp _ * ‖1 - ζ / γ‖ * (Real.exp (ζ.re * Xc .. - m * ζ.re ^ 2 / 2) * ((baseMassReal .. - localMassReal ..) * (baseMassReal .. ^ (-ζ.re / γ) + localMassReal .. ^ (-ζ.re / γ)))) by
              set B := baseMassReal M γ η ..
              set L := localMassReal ..
              have hpow := norm_ofReal_cpow_sub_ofReal_cpow_le (w := 1 - ζ / γ) hL hLB
              rw [re_one_sub_div, show 1 - ζ.re / γ - 1 = -ζ.re / γ by ring] at hpow
              unfold cutoffIntegrand
              rw [norm_mul, show ‖Complex.exp _‖ =
                  Real.exp (m * ζ.im ^ 2 / 2) * Real.exp (ζ.re * Xc .. - m * ζ.re ^ 2 / 2) by
                  rw [Complex.norm_exp, re_cutoffExponent, ← Real.exp_add]
                  ring_nf]
              exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)).trans ?_
          have hgauss : Real.exp (ζ.re * Xc ω 0 m - m * ζ.re ^ 2 / 2) ≤ Real.exp (ζ.re * Xc ω 0 m) := by
            apply Real.exp_le_exp.2
            have : (0 : ℝ) ≤ m * ζ.re ^ 2 / 2 := by positivity
            linarith
          have hweight : cutoffWeight γ (Xc ω 0 m) B L (ζ.re) ≤ cutoffWeight γ (Xc ω 0 m) B L (z₀.re - r) + cutoffWeight γ (Xc ω 0 m) B L (z₀.re + r) := by
              have key C : 0 < C → ∀ b : ℝ,
                  Real.exp (b * (Xc ω 0 m)) * C ^ (-b / γ) = Real.exp (b * ((Xc ω 0 m) - Real.log C / γ)) := by
                intro hC b
                rw [Real.rpow_def_of_pos hC, ← Real.exp_add]
                ring_nf
              have h1 := exp_mul_le_add_of_mem_Icc hre ((Xc ω 0 m) - Real.log B / γ)
              have h2 := exp_mul_le_add_of_mem_Icc hre ((Xc ω 0 m) - Real.log L / γ)
              unfold cutoffWeight
              grind
          have hW0  := hw
          calc _
              ≤ _ := by
                apply mul_le_mul (mul_le_mul (by
                    apply Real.exp_le_exp.2
                    have : ζ.im ^ 2 ≤ (|z₀.im| + r) ^ 2 := by
                      rw [← sq_abs ζ.im]
                      gcongr
                    gcongr) hW0 (norm_nonneg _) (by positivity)) (((mul_le_mul_of_nonneg_right hgauss (by positivity)).trans_eq (by
                                                                             unfold cutoffWeight
                                                                             ring)).trans (mul_le_mul_of_nonneg_left hweight (sub_nonneg.2 hLB)))
                  (by positivity)
                exact mul_nonneg (by positivity) ((norm_nonneg _).trans hW0)).trans (le_of_eq ?_)
      ring
  exact ⟨by
      have hU  := (isOpen_cutoffHalfPlane η δ)
      have hdiff : ∀ᵐ ω ∂P, DifferentiableOn ℂ (fun z => (cutoffIntegrand Xc M γ η m n) z ω) (cutoffHalfPlane η δ) := (by
               filter_upwards [hgood] with ω hω
               exact (show Differentiable ℂ _ by
                   intro z
                   apply DifferentiableAt.mul
                   · fun_prop
                   · apply DifferentiableAt.sub
                     · exact (differentiableAt_const _).sub (by fun_prop) |>.const_cpow
                         (Or.inl (Complex.ofReal_ne_zero.2 (hω.localMassReal_pos.trans_le (hω.localMassReal_le hγ n)).ne'))
                     · exact (differentiableAt_const _).sub (by fun_prop) |>.const_cpow
                         (Or.inl (Complex.ofReal_ne_zero.2 hω.localMassReal_pos.ne'))).differentiableOn)
      intro z₀ hz₀
      obtain ⟨r, hr, hrU, g, hg, hbound⟩ := hdom z₀ hz₀
      have hhalf  := half_pos hr
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le   
     (ball_mem_nhds z₀ hhalf)
    (eventually_of_mem (hU.mem_nhds hz₀) hmeas)
    (integrable_of_locally_dominated hmeas hdom z₀ hz₀)
    (aestronglyMeasurable_deriv_of_ae_differentiableAt hr
       (fun z hz => hmeas z (hrU (ball_subset_closedBall hz)))
       (hdiff.mono fun ω hω => hω.differentiableAt (hU.mem_nhds hz₀))) (by
     filter_upwards [hdiff, hbound] with ω hω hωg ζ hζ
     have hsub : closedBall ζ (r / 2) ⊆ closedBall z₀ r :=
       closedBall_subset_closedBall' (by grind [mem_ball])
     exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hhalf
       (hω.diffContOnCl_ball (hsub.trans hrU))
       fun w hw => hωg w (hsub (sphere_subset_closedBall hw))) (hg.div_const _) (by
     filter_upwards [hdiff] with ω hω ζ hζ
     exact (hω.differentiableAt (hU.mem_nhds ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hrU) hζ))).hasDerivAt)).2.differentiableAt.differentiableWithinAt, integrable_of_locally_dominated hmeas hdom⟩

end DOZZ.Proofs

end
