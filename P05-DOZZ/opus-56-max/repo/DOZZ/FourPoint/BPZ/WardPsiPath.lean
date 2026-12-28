module

public import DOZZ.FourPoint.BPZ.WardPsiKernel
import DOZZ.FourPoint.BPZ.WardDeroot
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.GMC.FieldGaussianCommonScalar

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The rooted mixed mass as a real number. -/
def bpzRootedMixedReal (γ r : ℝ) (ρ k₁ k₂ : ℂ → ℝ) (x : ℂ)
    (m₁ m₂ : Measure ℂ) : ℝ :=
  ∫ y, ρ y * k₁ y * bpzCutRootKernel γ r x y ∂m₁ +
    ∫ y, (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y ∂m₂

/-- The root derivative of the rooted mixed mass. -/
def bpzRootedMixedDeriv (γ r : ℝ) (ρ k₁ k₂ : ℂ → ℝ) (x : ℂ)
    (m₁ m₂ : Measure ℂ) : ℂ →L[ℝ] ℝ :=
  ∫ y, (ρ y * k₁ y * (bpzCutRootKernel γ r x y * γ ^ 2)) • bpzLamDeriv r (x - y) ∂m₁ +
    ∫ y, ((1 - ρ y) * k₂ y * (bpzLimRootKernel γ r x y * γ ^ 2)) •
      bpzTruncLogDeriv r (x - y) ∂m₂

variable (γ r : ℝ) (x : ℂ)

theorem measurable_bpzLamDeriv : Measurable (bpzLamDeriv r) := by
  rw [show bpzLamDeriv r = fun w => (2 * Real.pi)⁻¹ • ∫ θ in Set.Ioc 0 (2 * Real.pi),
      bpzTruncLogDeriv .. by
      funext w
      rw [bpzLamDeriv, intervalIntegral.integral_of_le (by positivity)]]
  exact (StronglyMeasurable.integral_prod_right' 
           ((measurable_bpzTruncLogDeriv r).comp (measurable_fst.add (measurable_const.mul
              (Complex.measurable_exp.comp (Complex.measurable_ofReal.comp measurable_snd |>.mul
                measurable_const))))).stronglyMeasurable).measurable.const_smul  (2 * Real.pi)⁻¹

theorem continuous_bpzCutRootKernel_snd :
    Continuous (bpzCutRootKernel γ r x) := Real.continuous_exp.comp (continuous_const.mul
                                       (((continuous_bpzLam r).comp (continuous_const.sub continuous_id)).add
                                         (continuous_bpzPin r)))

theorem continuous_bpzLimRootKernel_snd :
    Continuous (bpzLimRootKernel γ r x) := by
  refine Real.continuous_exp.comp (continuous_const.mul
    (((continuous_bpzTruncLog r).comp (continuous_const.sub continuous_id)).add ?_))
  exact Real.continuousOn_log.comp_continuous bpz_continuous_normPlus
    fun y => (bpz_normPlus_pos y).ne'

theorem bpzCutRootKernel_le (y : ℂ) :
    bpzCutRootKernel γ r x y ≤ Real.exp (γ ^ 2 * r) * Real.exp (γ ^ 2 * bpzPin r y) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := bpzLam_le (w := x - y) r
  nlinarith

/-- The rooted mixed mass is differentiable at a root that is not an atom of the cutoff measure
and is separated from the limit region. -/
theorem hasFDerivAt_bpzRootedMixedReal {δ : ℝ} {ρ k₁ k₂ : ℂ → ℝ} {m₁ m₂ : Measure ℂ} {x₀ : ℂ} (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hk₂ : Measurable k₂) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∀ y, ρ y ≤ 1) (hk₁0 : ∀ y, 0 ≤ k₁ y) (hk₂0 : ∀ y, 0 ≤ k₂ y) (hI₁ : Integrable (fun y => ρ y * k₁ y * Real.exp (γ ^ 2 * bpzPin r y)) m₁) (hI₂ : Integrable (fun y => (1 - ρ y) * k₂ y) m₂) (hatom : m₁ {x₀} = 0) (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ) (hsep : ∀ y, ρ y < 1 → 2 * δ ≤ ‖x₀ - y‖) :
    HasFDerivAt (fun x => bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂)
      (bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ m₁ m₂) x₀ :=
  (show HasFDerivAt (fun x => ∫ y, ρ y * k₁ y * bpzCutRootKernel γ r x y ∂m₁) (∫ y, (ρ y * k₁ y * (bpzCutRootKernel γ r x₀ y * γ ^ 2)) • bpzLamDeriv r (x₀ - y) ∂m₁) x₀ by
      set C : ℝ := γ ^ 2 * Real.exp (γ ^ 2 * r) * Real.exp r with hC
      have hC0 : 0 ≤ C := by positivity
      have hw y : 0 ≤ _ * k₁ y := mul_nonneg (hρ0 y) (hk₁0 y)
      have hmeasF x : Measurable fun y => _ * _ * bpzCutRootKernel γ r x y := (hρm.mul hk₁).mul (continuous_bpzCutRootKernel_snd γ r x).measurable
      have hmeasF' : Measurable fun y =>
          (_ * _ * (_ * γ ^ 2)) • bpzLamDeriv r (x₀ - y) :=
        ((hρm.mul hk₁).mul ((continuous_bpzCutRootKernel_snd γ r x₀).measurable.mul_const _)).smul
          ((measurable_bpzLamDeriv r).comp (measurable_const.sub measurable_id))
      have hnot : ∀ᵐ y ∂m₁, y ≠ x₀ := by
        apply ae_iff.mpr; simpa using hatom
      have hmain := hasFDerivAt_integral_of_dominated_loc_of_lip  
     
    
         Filter.univ_mem
        (Eventually.of_forall fun x => (hmeasF x).aestronglyMeasurable) (by
          refine (hI₁.mul_const (Real.exp (γ ^ 2 * r))).mono' (hmeasF x₀).aestronglyMeasurable
            (Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw y) (bpzCutRootKernel_pos γ r x₀ y).le)]
          exact (mul_le_mul_of_nonneg_left (bpzCutRootKernel_le γ r x₀ y) (hw y)).trans_eq (by ring))
        hmeasF'.aestronglyMeasurable
        (Eventually.of_forall fun y => by
          refine LipschitzOnWith.of_dist_le_mul fun x _ x' _ => ?_
          rw [Real.dist_eq, dist_eq_norm, Real.coe_nnabs,
            abs_of_nonneg (mul_nonneg (mul_nonneg (hw y) (Real.exp_pos _).le) hC0), ← mul_sub, abs_mul, abs_of_nonneg (hw y)]
          exact (mul_le_mul_of_nonneg_left (show |bpzCutRootKernel γ r x y - bpzCutRootKernel γ r x' y| ≤ γ ^ 2 * Real.exp (γ ^ 2 * r) * Real.exp (γ ^ 2 * bpzPin r y) * Real.exp r * ‖x - x'‖ by
              set a := γ ^ 2 * (bpzLam r (x - y) + bpzPin r y)
              set b := γ ^ 2 * (bpzLam r _ + bpzPin r y)
              have hmax : max a b ≤ γ ^ 2 * r + γ ^ 2 * bpzPin r y := by
                have h1 := bpzLam_le (w := x - y) r
                have h2 := bpzLam_le (w := x' - y) r
                apply max_le <;> nlinarith
              have hab : |a - b| ≤ γ ^ 2 * (Real.exp r * ‖x - x'‖) := by
                have h := abs_bpzLam_sub_le (w := x - y) r (x' - y)
                rw [show x - y - (x' - y) = x - x' by ring] at h
                rw [show a - b = γ ^ 2 * (bpzLam r (x - y) - bpzLam r (x' - y)) by ring, abs_mul, abs_of_nonneg (sq_nonneg γ)]
                gcongr
              calc _ ≤ Real.exp (γ ^ 2 * r + γ ^ 2 * bpzPin r y) * (γ ^ 2 * (Real.exp r * ‖x - x'‖)) := (bpz_abs_exp_sub_exp_le a b).trans (by gcongr)
                _ = _ := by rw [Real.exp_add]; ring) (hw y)).trans_eq (by ring))
        (hI₁.mul_const C)
        (by
          filter_upwards [hnot] with y hy
          have h := (show HasFDerivAt (fun x' => bpzCutRootKernel γ r x' y) ((bpzCutRootKernel γ r x₀ y * γ ^ 2) • bpzLamDeriv r (x₀ - y)) x₀ by
              have hxy := hy.symm
              unfold bpzCutRootKernel
              convert (((show HasFDerivAt (fun x' => bpzLam r (x' - y)) (bpzLamDeriv r (x₀ - y)) x₀ by exact (hasFDerivAt_bpzLam r (sub_ne_zero.mpr hxy)).comp x₀ ((hasFDerivAt_id x₀).sub_const y)).add_const _).const_mul _).exp using 1
              rw [smul_smul]).const_mul (ρ y * k₁ y)
          simpa [smul_smul] using h)
      grind).add
    (by
      set R : ℝ := ‖x₀‖ + δ with hR
      set B : ℝ := (1 + (1 + R) / δ) ^ (γ ^ 2) with hB
      have hw y : 0 ≤ (1 - ρ y) * _ := mul_nonneg (by grind) (hk₂0 y)
      have hball : ∀ x ∈ Metric.ball x₀ δ, ∀ y, ρ y < 1 → ‖x‖ ≤ R ∧ δ ≤ ‖x - y‖ := by
        intro x hx y hy
        rw [Metric.mem_ball, dist_eq_norm] at hx
        refine ⟨?_, ?_⟩
        · have := norm_le_norm_add_norm_sub' x x₀
          linarith
        · have h1 := hsep y hy
          have h2 := norm_sub_norm_le (x₀ - y) (x₀ - x)
          rw [show x₀ - y - (x₀ - x) = x - y by ring, norm_sub_rev x₀ x] at h2
          linarith
      have hmeasF x : Measurable fun y => (1 - _) * _ * bpzLimRootKernel γ r x y := ((measurable_const.sub hρm).mul hk₂).mul
               (continuous_bpzLimRootKernel_snd γ r x).measurable
      have hmeasF' : Measurable fun y => ((1 - _) * _ * (_ * γ ^ 2)) •
          bpzTruncLogDeriv r (x₀ - y) :=
        (((measurable_const.sub hρm).mul hk₂).mul
          ((continuous_bpzLimRootKernel_snd γ r x₀).measurable.mul_const _)).smul
          ((measurable_bpzTruncLogDeriv r).comp (measurable_const.sub measurable_id))
      have hint₀ : Integrable (fun y => (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x₀ y) m₂ := by
        refine (hI₂.mul_const B).mono' (hmeasF x₀).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw y) (bpzLimRootKernel_pos γ r x₀ y).le)]
        rcases lt_or_eq_of_le (hρ1 y) with hy | hy
        · grind [mul_le_mul_of_nonneg_left, bpzLimRootKernel_le]
        simp_all
      have hmain := hasFDerivAt_integral_of_dominated_loc_of_lip 
     
    
    
        (bound := fun y => (1 - ρ y) * k₂ y * (B * (γ ^ 2 / δ))) (Metric.ball_mem_nhds x₀ hδ)
        (Eventually.of_forall fun x => (hmeasF x).aestronglyMeasurable) hint₀
        hmeasF'.aestronglyMeasurable
        (Eventually.of_forall fun y => by
          refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_
          rw [Real.dist_eq, dist_eq_norm, Real.coe_nnabs,
            abs_of_nonneg (mul_nonneg (hw y) (by positivity)), ← mul_sub, abs_mul, abs_of_nonneg (hw y)]
          rcases lt_or_eq_of_le (hρ1 y) with hy | hy
          · obtain ⟨hxR, hxy⟩ := hball x hx y hy
            obtain ⟨hx'R, hx'y⟩ := hball x' hx' y hy
            exact (mul_le_mul_of_nonneg_left
                    (show |bpzLimRootKernel γ r x y - bpzLimRootKernel γ r x' y| ≤ (1 + (1 + R) / δ) ^ (γ ^ 2) * (γ ^ 2 / δ) * ‖x - x'‖ by
                set a := γ ^ 2 * (bpzTruncLog r _ + Real.log _)
                set b := γ ^ 2 * (bpzTruncLog r _ + Real.log _)
                have hka : Real.exp a = bpzLimRootKernel γ r x y := rfl
                have hkb : Real.exp b = bpzLimRootKernel γ r x' y := rfl
                have hab : |a - b| ≤ γ ^ 2 / δ * ‖x - x'‖ := by
                  rw [show a - b = γ ^ 2 * (Real.log ‖x' - y‖ - Real.log _) by
                      simp only [a, b, bpzTruncLog_eq_of_le r (le_trans hδr hxy),
                        bpzTruncLog_eq_of_le r (le_trans hδr hx'y)]
                      ring, abs_mul, abs_of_nonneg (sq_nonneg γ), abs_sub_comm]
                  calc _ ≤ γ ^ 2 * (‖x - x'‖ / δ) := by
                        gcongr
                        exact (CirclePotential.abs_log_sub_log_le hδ hxy hx'y).trans (div_le_div_of_nonneg_right (by
                            have := abs_norm_sub_norm_le (x - y) (x' - y)
                            simp_all) hδ.le)
                    _ = _ := by ring
                exact (Eq.trans_le (by rfl) (bpz_abs_exp_sub_exp_le a b)).trans ((mul_le_mul (by
                    rcases le_total a b with h | h
                    · rw [max_eq_right h, hkb]; exact bpzLimRootKernel_le γ r _ _ hδ hδr hx'R hx'y
                    grind [bpzLimRootKernel_le]) hab (abs_nonneg _) (Real.rpow_nonneg (by
                   positivity) _)).trans_eq (by ring))) (hw y)).trans_eq (by ring)
          simp_all)
        (hI₂.mul_const _)
        (Eventually.of_forall fun y => by
          rcases lt_or_eq_of_le (hρ1 y) with hy | hy
          · have hne : ‖x₀ - y‖ ≠ Real.exp (-r) := by
              grind
            have h := (show HasFDerivAt (fun x' => bpzLimRootKernel γ r x' y) ((bpzLimRootKernel γ r x₀ y * γ ^ 2) • bpzTruncLogDeriv r (x₀ - y)) x₀ by
                unfold bpzLimRootKernel
                convert (((show HasFDerivAt _ _ x₀ by simpa [Function.comp_def] using (hasFDerivAt_bpzTruncLog r _ hne).comp x₀ ((hasFDerivAt_id x₀).sub_const y)).add_const _).const_mul _).exp using 1
                rw [smul_smul]).const_mul ((1 - ρ y) * k₂ y)
            simpa [smul_smul] using h
          · simp only [hy, sub_self, zero_mul, zero_smul]
            exact hasFDerivAt_const 0 x₀)
      grind)

end DOZZ.Proofs
