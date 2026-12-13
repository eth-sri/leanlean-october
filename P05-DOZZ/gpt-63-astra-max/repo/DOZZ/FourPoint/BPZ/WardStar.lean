/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WardPsiKernel
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # The pathwise root derivative of the rooted mixed mass

For fixed measures, the rooted mixed mass is differentiable in its root at every point kept at
distance `2δ` from the limit region, provided the cutoff measure has no atom at the root. The
derivative is the integral of the kernel derivatives. -/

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

theorem measurable_bpzLamDeriv (r : ℝ) : Measurable (bpzLamDeriv r) := by
  have heq : bpzLamDeriv r = fun w => (2 * Real.pi)⁻¹ • ∫ θ in Set.Ioc 0 (2 * Real.pi),
      bpzTruncLogDeriv r (w + Real.exp (-r) * Complex.exp (θ * Complex.I)) := by
    funext w
    rw [bpzLamDeriv, intervalIntegral.integral_of_le (by positivity)]
  exact heq ▸ (StronglyMeasurable.integral_prod_right'
    ((measurable_bpzTruncLogDeriv r).comp (measurable_fst.add (measurable_const.mul
      (Complex.measurable_exp.comp (Complex.measurable_ofReal.comp measurable_snd |>.mul
        measurable_const))))).stronglyMeasurable).measurable.const_smul ((2 * Real.pi)⁻¹)

theorem continuous_bpzCutRootKernel_snd (γ r : ℝ) (x : ℂ) :
    Continuous (bpzCutRootKernel γ r x) := by
  exact Real.continuous_exp.comp (continuous_const.mul
    (((continuous_bpzLam r).comp (continuous_const.sub continuous_id)).add
      (continuous_bpzPin r)))

theorem continuous_bpzLimRootKernel_snd (γ r : ℝ) (x : ℂ) :
    Continuous (bpzLimRootKernel γ r x) := by
  refine Real.continuous_exp.comp (continuous_const.mul
    (((continuous_bpzTruncLog r).comp (continuous_const.sub continuous_id)).add ?_))
  exact Real.continuousOn_log.comp_continuous bpz_continuous_normPlus
    fun y => (bpz_normPlus_pos y).ne'

theorem bpzCutRootKernel_le (γ r : ℝ) (x y : ℂ) :
    bpzCutRootKernel γ r x y ≤ Real.exp (γ ^ 2 * r) * Real.exp (γ ^ 2 * bpzPin r y) := by
  unfold bpzCutRootKernel
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := bpzLam_le r (x - y)
  nlinarith

/-- The cutoff part of the rooted mixed mass is differentiable at a non-atom. -/
theorem hasFDerivAt_bpz_cut_part {γ r : ℝ} {ρ k₁ : ℂ → ℝ} {m₁ : Measure ℂ} {x₀ : ℂ}
    (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hρ0 : ∀ y, 0 ≤ ρ y) (hk₁0 : ∀ y, 0 ≤ k₁ y)
    (hI₁ : Integrable (fun y => ρ y * k₁ y * Real.exp (γ ^ 2 * bpzPin r y)) m₁)
    (hatom : m₁ {x₀} = 0) :
    HasFDerivAt (fun x => ∫ y, ρ y * k₁ y * bpzCutRootKernel γ r x y ∂m₁)
      (∫ y, (ρ y * k₁ y * (bpzCutRootKernel γ r x₀ y * γ ^ 2)) • bpzLamDeriv r (x₀ - y) ∂m₁)
      x₀ := by
  set C : ℝ := γ ^ 2 * Real.exp (γ ^ 2 * r) * Real.exp r with hC
  have hw : ∀ y, 0 ≤ ρ y * k₁ y := fun y => mul_nonneg (hρ0 y) (hk₁0 y)
  have hmeasF : ∀ x, Measurable fun y => ρ y * k₁ y * bpzCutRootKernel γ r x y :=
    fun x => (hρm.mul hk₁).mul (continuous_bpzCutRootKernel_snd γ r x).measurable
  have hint₀ : Integrable (fun y => ρ y * k₁ y * bpzCutRootKernel γ r x₀ y) m₁ := by
    refine (hI₁.mul_const (Real.exp (γ ^ 2 * r))).mono' (hmeasF x₀).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw y) (bpzCutRootKernel_pos γ r x₀ y).le)]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (bpzCutRootKernel_le γ r x₀ y) (hw y)) ?_
    ring
  have hnot : ∀ᵐ y ∂m₁, y ≠ x₀ := by
    apply ae_iff.mpr; simpa using hatom
  have hmain := hasFDerivAt_integral_of_dominated_loc_of_lip (μ := m₁) (s := Set.univ)
    (x₀ := x₀) (F := fun x y => ρ y * k₁ y * bpzCutRootKernel γ r x y)
    (F' := fun y => (ρ y * k₁ y * (bpzCutRootKernel γ r x₀ y * γ ^ 2)) •
      bpzLamDeriv r (x₀ - y))
    (bound := fun y => ρ y * k₁ y * Real.exp (γ ^ 2 * bpzPin r y) * C) Filter.univ_mem
    (Eventually.of_forall fun x => (hmeasF x).aestronglyMeasurable) hint₀
    (((hρm.mul hk₁).mul ((continuous_bpzCutRootKernel_snd γ r x₀).measurable.mul_const _)).smul
      ((measurable_bpzLamDeriv r).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      refine LipschitzOnWith.of_dist_le_mul fun x _ x' _ => ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_nnabs,
        abs_of_nonneg (mul_nonneg (mul_nonneg (hw y) (Real.exp_pos _).le) (by positivity)),
        ← mul_sub, abs_mul, abs_of_nonneg (hw y)]
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (abs_bpzCutRootKernel_sub_le γ r x x' y) (hw y)) ?_
      ring)
    (hI₁.mul_const C)
    (by
      filter_upwards [hnot] with y hy
      simpa [smul_smul, mul_assoc] using (hasFDerivAt_bpzCutRootKernel γ r hy.symm).const_mul (ρ y * k₁ y))
  exact hmain.2

/-- The limit part of the rooted mixed mass is differentiable at a root separated from the
limit region. -/
theorem hasFDerivAt_bpz_lim_part {γ r δ : ℝ} {ρ k₂ : ℂ → ℝ} {m₂ : Measure ℂ} {x₀ : ℂ}
    (hρm : Measurable ρ) (hk₂ : Measurable k₂) (hρ1 : ∀ y, ρ y ≤ 1) (hk₂0 : ∀ y, 0 ≤ k₂ y)
    (hI₂ : Integrable (fun y => (1 - ρ y) * k₂ y) m₂)
    (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ) (hsep : ∀ y, ρ y < 1 → 2 * δ ≤ ‖x₀ - y‖) :
    HasFDerivAt (fun x => ∫ y, (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y ∂m₂)
      (∫ y, ((1 - ρ y) * k₂ y * (bpzLimRootKernel γ r x₀ y * γ ^ 2)) •
        bpzTruncLogDeriv r (x₀ - y) ∂m₂) x₀ := by
  set R : ℝ := ‖x₀‖ + δ with hR
  set B : ℝ := (1 + (1 + R) / δ) ^ (γ ^ 2) with hB
  have hw : ∀ y, 0 ≤ (1 - ρ y) * k₂ y := fun y => mul_nonneg (by linarith [hρ1 y]) (hk₂0 y)
  have hball : ∀ x ∈ Metric.ball x₀ δ, ∀ y, ρ y < 1 → ‖x‖ ≤ R ∧ δ ≤ ‖x - y‖ := by
    intro x hx y hy
    rw [Metric.mem_ball, dist_eq_norm] at hx
    refine ⟨?_, ?_⟩
    · have := norm_le_norm_add_norm_sub' x x₀
      linarith
    · have h1 := hsep y hy
      have h2 := norm_sub_norm_le (x₀ - y) (x₀ - x)
      conv at h2 => rhs; rhs; equals x - y => ring
      rw [norm_sub_rev x₀ x] at h2
      linarith
  have hmeasF : ∀ x, Measurable fun y => (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y :=
    fun x => ((measurable_const.sub hρm).mul hk₂).mul
      (continuous_bpzLimRootKernel_snd γ r x).measurable
  have hint₀ : Integrable (fun y => (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x₀ y) m₂ := by
    refine (hI₂.mul_const B).mono' (hmeasF x₀).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw y) (bpzLimRootKernel_pos γ r x₀ y).le)]
    rcases lt_or_eq_of_le (hρ1 y) with hy | hy
    · have hb := hball x₀ (Metric.mem_ball_self hδ) y hy
      exact mul_le_mul_of_nonneg_left (bpzLimRootKernel_le γ r hδ hδr hb.1 hb.2) (hw y)
    · simp [hy]
  have hmain := hasFDerivAt_integral_of_dominated_loc_of_lip (μ := m₂)
    (s := Metric.ball x₀ δ) (x₀ := x₀)
    (F := fun x y => (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y)
    (F' := fun y => ((1 - ρ y) * k₂ y * (bpzLimRootKernel γ r x₀ y * γ ^ 2)) •
      bpzTruncLogDeriv r (x₀ - y))
    (bound := fun y => (1 - ρ y) * k₂ y * (B * (γ ^ 2 / δ))) (Metric.ball_mem_nhds x₀ hδ)
    (Eventually.of_forall fun x => (hmeasF x).aestronglyMeasurable) hint₀
    ((((measurable_const.sub hρm).mul hk₂).mul
      ((continuous_bpzLimRootKernel_snd γ r x₀).measurable.mul_const _)).smul
      ((measurable_bpzTruncLogDeriv r).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_nnabs,
        abs_of_nonneg (mul_nonneg (hw y) (by positivity)), ← mul_sub, abs_mul,
        abs_of_nonneg (hw y)]
      rcases lt_or_eq_of_le (hρ1 y) with hy | hy
      · obtain ⟨hxR, hxy⟩ := hball x hx y hy
        obtain ⟨hx'R, hx'y⟩ := hball x' hx' y hy
        refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
          (abs_bpzLimRootKernel_sub_le γ r hδ hδr hxR hx'R hxy hx'y) (hw y)) ?_
        ring
      · simp [hy])
    (hI₂.mul_const _)
    (Eventually.of_forall fun y => by
      rcases lt_or_eq_of_le (hρ1 y) with hy | hy
      · simpa [smul_smul, mul_assoc] using (hasFDerivAt_bpzLimRootKernel γ r (by
          have := hsep y hy
          linarith)).const_mul ((1 - ρ y) * k₂ y)
      · simp only [hy, sub_self, zero_mul, zero_smul]
        exact hasFDerivAt_const 0 x₀)
  exact hmain.2

end DOZZ.Proofs

section

/-! # Ratio bounds and the root derivative of the rooted moment

On a ball kept at distance `δ` from the limit region the rooted mixed mass is comparable to its
value at the center and Lipschitz with a constant proportional to that value. This bounds the
difference quotients of its negative powers by an integrable multiple of the negative power at
the center, which differentiates the rooted moment `E[J_x^{-q}]` in every direction. -/

open MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

theorem bpz_ratio_lipschitz' {a b c L δ ε ε' η : ℝ} (hL : 0 ≤ L) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h1 : |Real.log a - Real.log c| ≤ L * ε) (h2 : |Real.log b - Real.log c| ≤ L * ε')
    (h3 : |Real.log a - Real.log b| ≤ L * η) (hε : ε ≤ δ) (hε' : ε' ≤ δ) :
    |a - b| ≤ L * Real.exp (L * δ) * c * η := by
  have h := bpz_abs_exp_sub_exp_le (Real.log a) (Real.log b)
  rw [Real.exp_log ha, Real.exp_log hb] at h
  refine le_trans h ?_
  refine le_of_le_of_eq (b := (Real.exp (L * δ) * c) * (L * η)) ?_ ?_
  · exact mul_le_mul (by
      rw [← Real.exp_log hc, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      apply max_le
      · have := le_abs_self (Real.log a - Real.log c)
        linarith only [this, h1, mul_le_mul_of_nonneg_left hε hL]
      · have := le_abs_self (Real.log b - Real.log c)
        linarith only [this, h2, mul_le_mul_of_nonneg_left hε' hL]) h3 (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hc.le)
  ring

theorem bpz_ratio_lower' {a c L δ ε : ℝ} (hL : 0 ≤ L) (ha : 0 < a) (hc : 0 < c)
    (h1 : |Real.log a - Real.log c| ≤ L * ε) (hε : ε ≤ δ) : Real.exp (-(L * δ)) * c ≤ a := by
  rw [← Real.exp_log ha, ← Real.exp_log hc, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := neg_abs_le (Real.log a - Real.log c)
  linarith only [this, h1, mul_le_mul_of_nonneg_left hε hL]

section Ratio

variable {γ r δ : ℝ} {ρ k₁ k₂ : ℂ → ℝ} {x₀ : ℂ}

/-- The common log-Lipschitz constant of the two kernels on a separated ball. -/
def bpzKernelLip (γ r δ : ℝ) : ℝ := max (γ ^ 2 * Real.exp r) (γ ^ 2 / δ)

theorem bpzKernelLip_nonneg : 0 ≤ bpzKernelLip γ r δ :=
  le_max_of_le_left (by positivity)

theorem bpz_sep_ball (hsep : ∀ y, ρ y < 1 → 2 * δ ≤ ‖x₀ - y‖) {x : ℂ}
    (hx : x ∈ Metric.ball x₀ δ) {y : ℂ} (hy : ρ y < 1) : δ ≤ ‖x - y‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h1 := hsep y hy
  have h2 := norm_sub_norm_le (x₀ - y) (x₀ - x)
  conv at h2 => rhs; rhs; equals x - y => ring
  rw [norm_sub_rev x₀ x] at h2
  linarith

/-- The cutoff kernel's log-Lipschitz bound with the common constant. -/
theorem bpz_cut_log_le (x x' y : ℂ) :
    |Real.log (bpzCutRootKernel γ r x y) - Real.log (bpzCutRootKernel γ r x' y)| ≤
      bpzKernelLip γ r δ * ‖x - x'‖ :=
  (abs_log_bpzCutRootKernel_sub_le γ r y x x').trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- The limit kernel's log-Lipschitz bound with the common constant on a separated ball. -/
theorem bpz_lim_log_le (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ) {x x' y : ℂ}
    (hxy : δ ≤ ‖x - y‖) (hxy' : δ ≤ ‖x' - y‖) :
    |Real.log (bpzLimRootKernel γ r x y) - Real.log (bpzLimRootKernel γ r x' y)| ≤
      bpzKernelLip γ r δ * ‖x - x'‖ :=
  (abs_log_bpzLimRootKernel_sub_le γ r hδ hδr hxy hxy').trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Ratio

section Integrated

variable {γ r δ : ℝ} {ρ k₁ k₂ : ℂ → ℝ} {m₁ m₂ : Measure ℂ} {x₀ : ℂ}

theorem integrable_bpz_cut_part (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hk₁0 : ∀ y, 0 ≤ k₁ y)
    (hI₁ : Integrable (fun y => ρ y * k₁ y * Real.exp (γ ^ 2 * bpzPin r y)) m₁) (x : ℂ) :
    Integrable (fun y => ρ y * k₁ y * bpzCutRootKernel γ r x y) m₁ := by
  refine (hI₁.mul_const (Real.exp (γ ^ 2 * r))).mono'
    ((hρm.mul hk₁).mul (continuous_bpzCutRootKernel_snd γ r x).measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hw := mul_nonneg (hρ0 y) (hk₁0 y)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (bpzCutRootKernel_pos γ r x y).le)]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (bpzCutRootKernel_le γ r x y) hw) ?_
  ring

theorem integrable_bpz_lim_part (hρm : Measurable ρ) (hk₂ : Measurable k₂) (hρ1 : ∀ y, ρ y ≤ 1)
    (hk₂0 : ∀ y, 0 ≤ k₂ y) (hI₂ : Integrable (fun y => (1 - ρ y) * k₂ y) m₂)
    (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ) (hsep : ∀ y, ρ y < 1 → 2 * δ ≤ ‖x₀ - y‖)
    {x : ℂ} (hx : x ∈ Metric.ball x₀ δ) :
    Integrable (fun y => (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y) m₂ := by
  have hxR : ‖x‖ ≤ ‖x₀‖ + δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have := norm_le_norm_add_norm_sub' x x₀
    linarith
  refine (hI₂.mul_const ((1 + (1 + (‖x₀‖ + δ)) / δ) ^ (γ ^ 2))).mono'
    (((measurable_const.sub hρm).mul hk₂).mul
      (continuous_bpzLimRootKernel_snd γ r x).measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hw : 0 ≤ (1 - ρ y) * k₂ y := mul_nonneg (by linarith [hρ1 y]) (hk₂0 y)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (bpzLimRootKernel_pos γ r x y).le)]
  rcases lt_or_eq_of_le (hρ1 y) with hy | hy
  · exact mul_le_mul_of_nonneg_left (bpzLimRootKernel_le γ r hδ hδr hxR
      (bpz_sep_ball hsep hx hy)) hw
  · simp [hy]

/-- Two-sided comparison and Lipschitz bound of the rooted mixed mass on a separated ball. -/
theorem bpzRootedMixedReal_ratio (hρm : Measurable ρ) (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∀ y, ρ y ≤ 1) (hk₁0 : ∀ y, 0 ≤ k₁ y)
    (hk₂0 : ∀ y, 0 ≤ k₂ y)
    (hI₁ : Integrable (fun y => ρ y * k₁ y * Real.exp (γ ^ 2 * bpzPin r y)) m₁)
    (hI₂ : Integrable (fun y => (1 - ρ y) * k₂ y) m₂)
    (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ) (hsep : ∀ y, ρ y < 1 → 2 * δ ≤ ‖x₀ - y‖)
    {x x' : ℂ} (hx : x ∈ Metric.ball x₀ δ) (hx' : x' ∈ Metric.ball x₀ δ) :
    Real.exp (-(bpzKernelLip γ r δ * δ)) * bpzRootedMixedReal γ r ρ k₁ k₂ x₀ m₁ m₂ ≤
        bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂ ∧
      |bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂ - bpzRootedMixedReal γ r ρ k₁ k₂ x' m₁ m₂| ≤
        bpzKernelLip γ r δ * Real.exp (bpzKernelLip γ r δ * δ) *
          bpzRootedMixedReal γ r ρ k₁ k₂ x₀ m₁ m₂ * ‖x - x'‖ := by
  set L := bpzKernelLip γ r δ with hLdef
  have hL : 0 ≤ L := bpzKernelLip_nonneg
  have hx0 : x₀ ∈ Metric.ball x₀ δ := Metric.mem_ball_self hδ
  have hdx := (Metric.mem_ball.mp hx).le
  rw [dist_eq_norm] at hdx
  have hdx' := (Metric.mem_ball.mp hx').le
  rw [dist_eq_norm] at hdx'
  have hc := fun w => integrable_bpz_cut_part hρm hk₁ hρ0 hk₁0 hI₁ (r := r) (γ := γ) w
  have hl := fun w (hw : w ∈ Metric.ball x₀ δ) =>
    integrable_bpz_lim_part (γ := γ) hρm hk₂ hρ1 hk₂0 hI₂ hδ hδr hsep hw
  -- pointwise bounds
  have hcut_low : ∀ y, Real.exp (-(L * δ)) * (ρ y * k₁ y * bpzCutRootKernel γ r x₀ y) ≤
      ρ y * k₁ y * bpzCutRootKernel γ r x y := by
    intro y
    have h := bpz_ratio_lower' hL (bpzCutRootKernel_pos γ r x y) (bpzCutRootKernel_pos γ r x₀ y)
      (bpz_cut_log_le x x₀ y) hdx
    have hw := mul_nonneg (hρ0 y) (hk₁0 y)
    linarith only [mul_le_mul_of_nonneg_left h hw]
  have hcut_lip : ∀ y, |ρ y * k₁ y * bpzCutRootKernel γ r x y -
      ρ y * k₁ y * bpzCutRootKernel γ r x' y| ≤
        L * Real.exp (L * δ) * (ρ y * k₁ y * bpzCutRootKernel γ r x₀ y) * ‖x - x'‖ := by
    intro y
    have h := bpz_ratio_lipschitz' hL (bpzCutRootKernel_pos γ r x y)
      (bpzCutRootKernel_pos γ r x' y) (bpzCutRootKernel_pos γ r x₀ y)
      (bpz_cut_log_le x x₀ y) (bpz_cut_log_le x' x₀ y)
      (bpz_cut_log_le x x' y) hdx hdx'
    have hw := mul_nonneg (hρ0 y) (hk₁0 y)
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left h hw) ?_
    ring
  have hlim_lip : ∀ y, |(1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y -
      (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x' y| ≤
        L * Real.exp (L * δ) * ((1 - ρ y) * k₂ y * bpzLimRootKernel γ r x₀ y) * ‖x - x'‖ := by
    intro y
    rcases lt_or_eq_of_le (hρ1 y) with hy | hy
    · have h := bpz_ratio_lipschitz' hL (bpzLimRootKernel_pos γ r x y)
        (bpzLimRootKernel_pos γ r x' y) (bpzLimRootKernel_pos γ r x₀ y)
        (bpz_lim_log_le hδ hδr (bpz_sep_ball hsep hx hy) (bpz_sep_ball hsep hx0 hy))
        (bpz_lim_log_le hδ hδr (bpz_sep_ball hsep hx' hy) (bpz_sep_ball hsep hx0 hy))
        (bpz_lim_log_le hδ hδr (bpz_sep_ball hsep hx hy) (bpz_sep_ball hsep hx' hy)) hdx hdx'
      have hw : 0 ≤ (1 - ρ y) * k₂ y := mul_nonneg (by linarith) (hk₂0 y)
      rw [← mul_sub, abs_mul, abs_of_nonneg hw]
      nlinarith
    · simp [hy]
  constructor
  · simp [bpzRootedMixedReal, mul_add, ← integral_const_mul]
    refine add_le_add (integral_mono ((hc x₀).const_mul _) (hc x) hcut_low)
      (integral_mono ((hl x₀ hx0).const_mul _) (hl x hx) ?_)
    intro y
    rcases lt_or_eq_of_le (hρ1 y) with hy | hy
    · have h := bpz_ratio_lower' hL (bpzLimRootKernel_pos γ r x y)
        (bpzLimRootKernel_pos γ r x₀ y)
        (bpz_lim_log_le hδ hδr (bpz_sep_ball hsep hx hy) (bpz_sep_ball hsep hx0 hy)) hdx
      have hw : 0 ≤ (1 - ρ y) * k₂ y := mul_nonneg (by linarith) (hk₂0 y)
      linarith only [mul_le_mul_of_nonneg_left h hw]
    · simp [hy]
  · unfold bpzRootedMixedReal
    rw [show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring,
      ← integral_sub (hc x) (hc x'), ← integral_sub (hl x hx) (hl x' hx')]
    trans |∫ y, (ρ y * k₁ y * bpzCutRootKernel γ r x y -
        ρ y * k₁ y * bpzCutRootKernel γ r x' y) ∂m₁| +
      |∫ y, ((1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y -
        (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x' y) ∂m₂|
    · exact abs_add_le _ _
    refine le_of_le_of_eq (b := ∫ y, L * Real.exp (L * δ) * (ρ y * k₁ y * bpzCutRootKernel γ r x₀ y) * ‖x - x'‖ ∂m₁ +
      ∫ y, L * Real.exp (L * δ) * ((1 - ρ y) * k₂ y * bpzLimRootKernel γ r x₀ y) *
        ‖x - x'‖ ∂m₂) ?_ ?_
    · gcongr
      · exact (abs_integral_le_integral_abs).trans (integral_mono ((hc x).sub (hc x')).abs
          (((hc x₀).const_mul _).mul_const _) hcut_lip)
      · exact (abs_integral_le_integral_abs).trans (integral_mono
          ((hl x hx).sub (hl x' hx')).abs (((hl x₀ hx0).const_mul _).mul_const _) hlim_lip)
    rw [integral_mul_const, integral_mul_const, integral_const_mul, integral_const_mul]
    ring

end Integrated

/-- Mean value bound for negative powers. -/
theorem bpz_abs_rpow_neg_sub_le {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 ≤ q) :
    |a ^ (-q) - b ^ (-q)| ≤ q * min a b ^ (-q - 1) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · grind
  rw [min_eq_left hab]
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope _
    _ h (fun t ht => (Real.continuousAt_rpow_const t (-q) (Or.inl (lt_of_lt_of_le ha ht.1).ne')
      ).continuousWithinAt) (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha ht.1).ne'))
  conv_lhs => rhs; equals q * c ^ (-q - 1) * (b - a) =>
    field_simp at hcd
    linarith
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hq (Real.rpow_nonneg (lt_trans ha hc.1).le _))
    (sub_pos.mpr h).le),
    abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
  apply mul_le_mul_of_nonneg_right _ (sub_pos.mpr h).le
  apply mul_le_mul_of_nonneg_left _ hq
  exact Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith)

/-- The line derivative of the rooted moment, for abstract random measures. -/
theorem hasDerivAt_bpz_rooted_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ r δ q : ℝ} {ρ k₁ k₂ : ℂ → ℝ} {m₁ m₂ : Ω → Measure ℂ} {x₀ v : ℂ}
    (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hk₂ : Measurable k₂)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∀ y, ρ y ≤ 1) (hk₁0 : ∀ y, 0 ≤ k₁ y) (hk₂0 : ∀ y, 0 ≤ k₂ y)
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ)
    (hsep : ∀ y, ρ y < 1 → 2 * δ ≤ ‖x₀ - y‖)
    (hI₁ : ∀ᵐ ω ∂P, Integrable (fun y => ρ y * k₁ y * Real.exp (γ ^ 2 * bpzPin r y)) (m₁ ω))
    (hI₂ : ∀ᵐ ω ∂P, Integrable (fun y => (1 - ρ y) * k₂ y) (m₂ ω))
    (hatom : ∀ᵐ ω ∂P, m₁ ω {x₀} = 0)
    (hpos : ∀ᵐ ω ∂P, 0 < bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω))
    (hmeas : ∀ t : ℝ, AEStronglyMeasurable
      (fun ω => bpzRootedMixedReal γ r ρ k₁ k₂ (x₀ + t • v) (m₁ ω) (m₂ ω)) P)
    (hmeasD : AEStronglyMeasurable
      (fun ω => bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω) v) P)
    (hint : Integrable (fun ω => bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω) ^ (-q)) P) :
    HasDerivAt
      (fun t : ℝ => ∫ ω, bpzRootedMixedReal γ r ρ k₁ k₂ (x₀ + t • v) (m₁ ω) (m₂ ω) ^ (-q) ∂P)
      (∫ ω, -q * bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω) ^ (-q - 1) *
        bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω) v ∂P) 0 := by
  set L := bpzKernelLip γ r δ with hLdef
  have hL : 0 ≤ L := bpzKernelLip_nonneg
  set J : ℂ → Ω → ℝ := fun x ω => bpzRootedMixedReal γ r ρ k₁ k₂ x (m₁ ω) (m₂ ω) with hJ
  set ε : ℝ := δ / (‖v‖ + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hball : ∀ t : ℝ, t ∈ Metric.ball 0 ε → x₀ + t • v ∈ Metric.ball x₀ δ := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    refine lt_of_lt_of_eq (b := ε * (‖v‖ + 1)) ?_ ?_
    · rcases eq_or_ne ‖v‖ 0 with hv | hv
      · rw [hv, mul_zero]; positivity
      · linarith only [mul_le_mul_of_nonneg_right ht.le (norm_nonneg v), hε0]
    rw [hε]; field_simp
  set C : ℝ := q * Real.exp (L * δ * (q + 1)) * (L * Real.exp (L * δ)) * ‖v‖ with hC
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg hq (Real.exp_pos _).le)
    (mul_nonneg hL (Real.exp_pos _).le)) (norm_nonneg v)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_lip (μ := P) (x₀ := (0 : ℝ))
    (s := Metric.ball (0 : ℝ) ε)
    (F := fun t ω => J (x₀ + t • v) ω ^ (-q))
    (F' := fun ω => -q * J x₀ ω ^ (-q - 1) * bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω) v)
    (bound := fun ω => C * J x₀ ω ^ (-q)) (Metric.ball_mem_nhds 0 hε0)
    (Eventually.of_forall fun t => by
      have := hmeas t
      exact (this.aemeasurable.pow_const (-q)).aestronglyMeasurable)
    (by simpa using hint)
    (by
      have h1 : AEStronglyMeasurable (fun ω => J x₀ ω ^ (-q - 1)) P := by
        have := hmeas 0
        simp only [zero_smul, add_zero] at this
        exact (this.aemeasurable.pow_const _).aestronglyMeasurable
      fun_prop)
    (by
      filter_upwards [hI₁, hI₂, hpos] with ω hω₁ hω₂ hω₀
      refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
      have hx := hball t ht
      have hx' := hball t' ht'
      obtain ⟨hlow, -⟩ := bpzRootedMixedReal_ratio hρm hk₁ hk₂ hρ0 hρ1 hk₁0 hk₂0 hω₁ hω₂
        hδ hδr hsep hx hx
      obtain ⟨hlow', -⟩ := bpzRootedMixedReal_ratio hρm hk₁ hk₂ hρ0 hρ1 hk₁0 hk₂0 hω₁ hω₂
        hδ hδr hsep hx' hx'
      obtain ⟨-, hlip⟩ := bpzRootedMixedReal_ratio hρm hk₁ hk₂ hρ0 hρ1 hk₁0 hk₂0 hω₁ hω₂
        hδ hδr hsep hx hx'
      have hJ0 : 0 < J x₀ ω := hω₀
      have ha : 0 < J (x₀ + t • v) ω := lt_of_lt_of_le (by positivity) hlow
      have hb : 0 < J (x₀ + t' • v) ω := lt_of_lt_of_le (by positivity) hlow'
      have hmin : Real.exp (-(L * δ)) * J x₀ ω ≤ min (J (x₀ + t • v) ω) (J (x₀ + t' • v) ω) :=
        le_min hlow hlow'
      rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs,
        abs_of_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hJ0.le _))]
      have hmv := bpz_abs_rpow_neg_sub_le ha hb hq
      have hpow : (min (J (x₀ + t • v) ω) (J (x₀ + t' • v) ω)) ^ (-q - 1) ≤
          (Real.exp (-(L * δ)) * J x₀ ω) ^ (-q - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hmin (by linarith)
      conv at hlip => rhs; rhs; equals |t - t'| * ‖v‖ =>
        conv_lhs => arg 1; equals (t - t') • v => rw [sub_smul]; ring
        rw [norm_smul, Real.norm_eq_abs]
      have hJq : J x₀ ω ^ (-q - 1) * J x₀ ω = J x₀ ω ^ (-q) := by
        rw [← Real.rpow_add_one hJ0.ne']
        ring_nf
      refine le_trans hmv ?_
      refine le_of_le_of_eq (b := q * (Real.exp (L * δ * (q + 1)) * J x₀ ω ^ (-q - 1)) *
        (L * Real.exp (L * δ) * J x₀ ω * (|t - t'| * ‖v‖))) ?_ ?_
      · conv_rhs => arg 1; arg 2; equals (Real.exp (-(L * δ)) * J x₀ ω) ^ (-q - 1) =>
          symm
          rw [Real.mul_rpow (Real.exp_pos _).le hJ0.le, ← Real.exp_mul]
          congr 2
          ring
        gcongr
      grind)
    (hint.const_mul C)
    (by
      filter_upwards [hI₁, hI₂, hatom, hpos] with ω hω₁ hω₂ hωa hω₀
      /- The rooted mixed mass is differentiable at a root that is not an atom of the cutoff measure
and is separated from the limit region. -/
      have hJd :
          HasFDerivAt (bpzRootedMixedReal γ r ρ k₁ k₂ · (m₁ ω) (m₂ ω))
            (bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω)) x₀ := (hasFDerivAt_bpz_cut_part hρm hk₁ hρ0 hk₁0 hω₁ hωa).add
        (hasFDerivAt_bpz_lim_part hρm hk₂ hρ1 hk₂0 hω₂ hδ hδr hsep)
      have hline : HasDerivAt (fun t : ℝ => x₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
      have hcomp := hJd.comp_hasDerivAt_of_eq 0 hline (by simp)
      have hne : ((bpzRootedMixedReal γ r ρ k₁ k₂ · (m₁ ω) (m₂ ω)) ∘
          fun t : ℝ => x₀ + t • v) 0 ≠ 0 := by
        simpa using hω₀.ne'
      have hrpow := hcomp.rpow_const (p := -q) (Or.inl hne)
      refine hrpow.congr_deriv ?_
      show (bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω)) v * -q *
          bpzRootedMixedReal γ r ρ k₁ k₂ (x₀ + (0 : ℝ) • v) (m₁ ω) (m₂ ω) ^ (-q - 1) =
        -q * bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω) ^ (-q - 1) *
          (bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω)) v
      rw [zero_smul, add_zero]
      ring)
  exact hmain.2

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Real mixed masses and their tilts

The real mixed mass and the untilted root-derivative functional, their measurability as functions
of the two measures, and the factorization of their tilts at a root. -/

/-- The real mixed mass `∫ ρ k₁ dm₁ + ∫ (1 - ρ) k₂ dm₂`. -/
def bpzMixedReal (ρ k₁ k₂ : ℂ → ℝ) (m₁ m₂ : Measure ℂ) : ℝ :=
  ∫ y, ρ y * k₁ y ∂m₁ + ∫ y, (1 - ρ y) * k₂ y ∂m₂

/-- The untilted root-derivative functional in a real direction `v`. -/
def bpzMixedDerivReal (γ r : ℝ) (ρ k₁ k₂ : ℂ → ℝ) (x v : ℂ)
    (m₁ m₂ : Measure ℂ) : ℝ :=
  ∫ y, ρ y * k₁ y * (γ ^ 2 * bpzLamDeriv r (x - y) v) ∂m₁ +
    ∫ y, (1 - ρ y) * k₂ y * (γ ^ 2 * bpzTruncLogDeriv r (x - y) v) ∂m₂

/-- The Bochner integral of a fixed measurable function is measurable in the measure. -/
theorem measurable_integral_measure {g : ℂ → ℝ} (hg : Measurable g) :
    Measurable (fun m : Measure ℂ => ∫ y, g y ∂m) := by
  set A : Set (Measure ℂ) := {m | ∫⁻ y, ENNReal.ofReal |g y| ∂m < ⊤} with hA
  have hAm : MeasurableSet A :=
    measurableSet_lt (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp hg))) measurable_const
  have heq : (fun m => ∫ y, g y ∂m) = A.indicator (fun m =>
      (∫⁻ y, ENNReal.ofReal (g y) ∂m).toReal - (∫⁻ y, ENNReal.ofReal (-g y) ∂m).toReal) := by
    funext m
    by_cases hm : m ∈ A
    · rw [Set.indicator_of_mem hm]
      have hI : Integrable g m := by
        refine ⟨hg.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        have hm' : ∫⁻ y, ENNReal.ofReal |g y| ∂m < ⊤ := hm
        simpa only [Real.norm_eq_abs] using hm'
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI
    · rw [Set.indicator_of_notMem hm]
      apply integral_undef
      intro hI
      apply hm
      have := hI.2
      rw [hasFiniteIntegral_iff_norm] at this
      assumption
  measurability

theorem measurable_bpzMixedReal {ρ k₁ k₂ : ℂ → ℝ} (hρm : Measurable ρ) (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) :
    Measurable (fun q : Measure ℂ × Measure ℂ => bpzMixedReal ρ k₁ k₂ q.1 q.2) :=
  ((measurable_integral_measure (hρm.mul hk₁)).comp measurable_fst).add
    ((measurable_integral_measure ((measurable_const.sub hρm).mul hk₂)).comp measurable_snd)

theorem measurable_bpzMixedDerivReal {γ r : ℝ} {ρ k₁ k₂ : ℂ → ℝ} (hρm : Measurable ρ)
    (hk₁ : Measurable k₁) (hk₂ : Measurable k₂) (x v : ℂ) :
    Measurable (fun q : Measure ℂ × Measure ℂ => bpzMixedDerivReal γ r ρ k₁ k₂ x v q.1 q.2) := by
  exact ((measurable_integral_measure ((hρm.mul hk₁).mul (measurable_const.mul ((ContinuousLinearMap.apply ℝ ℝ v).continuous
    |>.measurable.comp ((measurable_bpzLamDeriv r).comp (measurable_const.sub measurable_id)))))).comp measurable_fst).add
    ((measurable_integral_measure (((measurable_const.sub hρm).mul hk₂).mul (measurable_const.mul
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
        ((measurable_bpzTruncLogDeriv r).comp (measurable_const.sub measurable_id)))))).comp measurable_snd)

/-- Tilting the real mixed mass at a root factors out the root pinning. -/
theorem bpzMixedReal_tilt (γ r : ℝ) (ρ k₁ k₂ : ℂ → ℝ) (x : ℂ) (m₁ m₂ : Measure ℂ) :
    bpzMixedReal ρ k₁ k₂ (m₁.withDensity (bpzCutRootDensity γ r x))
        (m₂.withDensity (bpzLimRootDensity γ r x)) =
      Real.exp (γ ^ 2 * bpzPin r x) * bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂ := by
  unfold bpzMixedReal bpzRootedMixedReal
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_bpzCutRootDensity γ r x)
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (measurable_bpzLimRootDensity γ r x)
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top), mul_add,
    ← integral_const_mul, ← integral_const_mul]
  congr 1
  · congr 1
    funext y
    simp only [bpzCutRootDensity, bpzCutRootKernel, smul_eq_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    conv_lhs => arg 1; arg 1; equals γ ^ 2 * bpzPin r x + γ ^ 2 * (bpzLam r (x - y) + bpzPin r y) =>
      ring
    rw [Real.exp_add]
    ring
  · congr 1
    funext y
    simp only [bpzLimRootDensity, bpzLimRootKernel, smul_eq_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    conv_lhs => arg 1; arg 1; equals γ ^ 2 * bpzPin r x + γ ^ 2 * (bpzTruncLog r (x - y) + Real.log (normPlus y)) =>
      ring
    rw [Real.exp_add]
    ring

/-- The scalar root derivative of the rooted mixed mass in a direction `v`. -/
def bpzRootedMixedDerivApply (γ r : ℝ) (ρ k₁ k₂ : ℂ → ℝ) (x v : ℂ)
    (m₁ m₂ : Measure ℂ) : ℝ :=
  ∫ y, ρ y * k₁ y * (bpzCutRootKernel γ r x y * γ ^ 2) * bpzLamDeriv r (x - y) v ∂m₁ +
    ∫ y, (1 - ρ y) * k₂ y * (bpzLimRootKernel γ r x y * γ ^ 2) *
      bpzTruncLogDeriv r (x - y) v ∂m₂

/-- Tilting the untilted root-derivative functional factors out the root pinning. -/
theorem bpzMixedDerivReal_tilt (γ r : ℝ) (ρ k₁ k₂ : ℂ → ℝ) (x v : ℂ) (m₁ m₂ : Measure ℂ) :
    bpzMixedDerivReal γ r ρ k₁ k₂ x v (m₁.withDensity (bpzCutRootDensity γ r x))
        (m₂.withDensity (bpzLimRootDensity γ r x)) =
      Real.exp (γ ^ 2 * bpzPin r x) * bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v m₁ m₂ := by
  unfold bpzMixedDerivReal bpzRootedMixedDerivApply
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_bpzCutRootDensity γ r x)
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (measurable_bpzLimRootDensity γ r x)
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top), mul_add,
    ← integral_const_mul, ← integral_const_mul]
  congr 1
  · congr 1
    funext y
    simp only [bpzCutRootDensity, bpzCutRootKernel, smul_eq_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    conv_lhs => arg 1; arg 1; equals γ ^ 2 * bpzPin r x + γ ^ 2 * (bpzLam r (x - y) + bpzPin r y) =>
      ring
    rw [Real.exp_add]
    ring
  · congr 1
    funext y
    simp only [bpzLimRootDensity, bpzLimRootKernel, smul_eq_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    conv_lhs => arg 1; arg 1; equals γ ^ 2 * bpzPin r x + γ ^ 2 * (bpzTruncLog r (x - y) + Real.log (normPlus y)) =>
      ring
    rw [Real.exp_add]
    ring

/-- The operator derivative applied to a direction is the scalar derivative. -/
theorem bpzRootedMixedDeriv_apply {γ r δ : ℝ} {ρ k₁ k₂ : ℂ → ℝ} {m₁ m₂ : Measure ℂ} {x₀ : ℂ}
    (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hk₂ : Measurable k₂) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∀ y, ρ y ≤ 1) (hk₁0 : ∀ y, 0 ≤ k₁ y) (hk₂0 : ∀ y, 0 ≤ k₂ y)
    (hI₁ : Integrable (fun y => ρ y * k₁ y * Real.exp (γ ^ 2 * bpzPin r y)) m₁)
    (hI₂ : Integrable (fun y => (1 - ρ y) * k₂ y) m₂)
    (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ) (hsep : ∀ y, ρ y < 1 → 2 * δ ≤ ‖x₀ - y‖) (v : ℂ) :
    bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ m₁ m₂ v =
      bpzRootedMixedDerivApply γ r ρ k₁ k₂ x₀ v m₁ m₂ := by
  have hcI : Integrable (fun y => (ρ y * k₁ y * (bpzCutRootKernel γ r x₀ y * γ ^ 2)) •
      bpzLamDeriv r (x₀ - y)) m₁ := by
    refine (((integrable_bpz_cut_part (γ := γ) hρm hk₁ hρ0 hk₁0 hI₁ x₀).mul_const (γ ^ 2 * Real.exp r))).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (((hρm.mul hk₁).mul ((continuous_bpzCutRootKernel_snd γ r x₀).measurable.mul_const
        _)).smul ((measurable_bpzLamDeriv r).comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable
    · have hw :=
        mul_nonneg (mul_nonneg (hρ0 y) (hk₁0 y))
          (mul_nonneg (bpzCutRootKernel_pos γ r x₀ y).le (sq_nonneg γ))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (norm_bpzLamDeriv_le_exp r _) hw) ?_
      ring
  have hlI : Integrable (fun y => ((1 - ρ y) * k₂ y * (bpzLimRootKernel γ r x₀ y * γ ^ 2)) •
      bpzTruncLogDeriv r (x₀ - y)) m₂ := by
    refine (((integrable_bpz_lim_part (γ := γ) hρm hk₂ hρ1 hk₂0 hI₂ hδ hδr hsep
      (Metric.mem_ball_self hδ)).mul_const (γ ^ 2 * Real.exp r))).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact ((((measurable_const.sub hρm).mul hk₂).mul
        ((continuous_bpzLimRootKernel_snd γ r x₀).measurable.mul_const _)).smul
          ((measurable_bpzTruncLogDeriv r).comp
            (measurable_const.sub measurable_id))).aestronglyMeasurable
    · have hw : 0 ≤ (1 - ρ y) * k₂ y * (bpzLimRootKernel γ r x₀ y * γ ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith [hρ1 y]) (hk₂0 y))
          (mul_nonneg (bpzLimRootKernel_pos γ r x₀ y).le (sq_nonneg γ))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (norm_bpzTruncLogDeriv_le r _).1 hw) ?_
      ring
  unfold bpzRootedMixedDeriv bpzRootedMixedDerivApply
  rw [add_apply, ContinuousLinearMap.integral_apply hcI,
    ContinuousLinearMap.integral_apply hlI]
  rfl

/-- Parametric integrals against a measurable family of finite measures are jointly
measurable. -/
theorem measurable_integral_finite_family {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : α → Measure ℂ) (hm : Measurable m) (hfin : ∀ a, IsFiniteMeasure (m a))
    (g : β → ℂ → ℝ) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : α × β => ∫ y, g p.2 y ∂m p.1) := by
  set c : α → ℝ≥0∞ := (m · Set.univ + 1) with hc
  have hcm : Measurable c :=
    (Measure.measurable_coe MeasurableSet.univ |>.comp hm).add measurable_const
  have hc0 : ∀ a, c a ≠ 0 := fun a => by simp [hc]
  have hctop : ∀ a, c a ≠ ⊤ := fun a => by
    finiteness
  let κ : ProbabilityTheory.Kernel (α × β) ℂ := ⟨fun p => (c p.1)⁻¹ • m p.1, (by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    exact ((hcm.comp measurable_fst).inv).mul
      ((Measure.measurable_coe hs).comp (hm.comp measurable_fst)))⟩
  have hκfin : ProbabilityTheory.IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun p => ?_⟩⟩
    erw [Measure.smul_apply, smul_eq_mul]
    rw [← ENNReal.inv_mul_cancel (hc0 _) (hctop _)]
    gcongr
    simp [hc]
  have heq : (fun p => ∫ y, g p.2 y ∂m p.1) =
      fun p => (c p.1).toReal * ∫ y, g p.2 y ∂κ p := by
    funext p
    erw [integral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.toReal_mul,
      ENNReal.mul_inv_cancel (hc0 _) (hctop _), ENNReal.toReal_one, one_mul]
  exact heq ▸ (hcm.comp measurable_fst).ennreal_toReal.mul (StronglyMeasurable.integral_kernel_prod_right (κ := κ) (f := fun p y => g p.2 y)
    ((hg.comp (measurable_fst.snd.prodMk measurable_snd)).stronglyMeasurable)).measurable

end DOZZ.Proofs

section

/-! # The screening Ward identity at a circle cutoff

Fix a cutoff function `ρ`, a test function `φ` whose support is kept at distance `2δ` from the
region `{ρ < 1}`, and a real direction `v`. With the cutoff chaos on `{ρ > 0}` and the limit
chaos elsewhere, and the `|x|₊` factors of the weight replaced by the circle-averaged pinning,

  `E[Î^{-q} ∫ ∂_v(φ k̃) |x|₊⁴ e^{γ² q h_r} dM_r] = q E[Î^{-q-1} ∫ φ k₁ Ŷ_v dM_r]`,

where `Ŷ_v` integrates the `v`-derivatives of the two root kernels. The proof roots both sides at
the integration point, which turns them into `∫ ∂_v(φ k̃) Ψ` and `-∫ φ k̃ ∂_v Ψ` for the rooted
moment `Ψ = E[J^{-q}]`, and integrates by parts. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

/-- The deterministic data of the cutoff Ward identity. -/
structure BPZWardData (γ q r δ : ℝ) (ρ kt k₂ φ : ℂ → ℝ) (D : Set ℂ) : Prop where
  γ_pos : 0 < γ
  q_ge : 1 ≤ q
  r_nonneg : 0 ≤ r
  δ_pos : 0 < δ
  δ_r : Real.exp (-r) ≤ δ
  ρ_meas : Measurable ρ
  ρ_nonneg : ∀ y, 0 ≤ ρ y
  ρ_le_one : ∀ y, ρ y ≤ 1
  ρ_bdd : ∃ R : ℝ, ∀ y, R < ‖y‖ → ρ y = 0
  kt_meas : Measurable kt
  kt_nonneg : ∀ y, 0 ≤ kt y
  kt_bdd : ∃ B : ℝ, ∀ y, ρ y ≠ 0 → kt y ≤ B
  k₂_meas : Measurable k₂
  k₂_nonneg : ∀ y, 0 ≤ k₂ y
  f_C1 : ContDiff ℝ 1 (fun x => φ x * kt x)
  φ_compact : HasCompactSupport φ
  kt_pos : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ tsupport φ, c ≤ kt x
  sep : ∀ x ∈ tsupport φ, ∀ y, ρ y < 1 → 2 * δ ≤ ‖x - y‖
  D_meas : MeasurableSet D
  D_rho : ∀ y ∈ D, ρ y = 0
  D_low : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D, c ≤ k₂ y
  D_bdd : ∃ R : ℝ, ∀ y ∈ D, ‖y‖ ≤ R

/-- The cutoff-region weight with the pinning exponent `q`. -/
def bpzWardCutWeight (γ q r : ℝ) (kt : ℂ → ℝ) (y : ℂ) : ℝ :=
  kt y * normPlus y ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r y)

/-- The left weight of the cutoff Ward identity. -/
def bpzWardLeftWeight (γ q r : ℝ) (kt φ : ℂ → ℝ) (v x : ℂ) : ℝ :=
  fderiv ℝ (fun x => φ x * kt x) x v * normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The probabilistic setup of the cutoff Ward identity. -/
structure BPZWardProb (P : Measure Ω) (X : Ω → Distr) (γ : ℝ) (M : Ω → Measure ℂ)
    (Xc : Ω → ℂ → ℝ → ℝ) (ρ k₂ : ℂ → ℝ) (D : Set ℂ) : Prop where
  hX : IsEquatorGFF P X
  γ2 : γ < 2
  hM : IsGMCOf P X γ M
  hMm : Measurable M
  hXc : IsCircleAverage P X Xc
  k₂_int : ∀ᵐ ω ∂P, Integrable (fun y => (1 - ρ y) * k₂ y) (M ω)
  D_neg : ∀ p : ℝ, 0 ≤ p → ∫⁻ ω, M ω D ^ (-p) ∂P < ⊤

section Bounds

variable {γ q r δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}

theorem bpzPin_le_log_normPlus_add (r : ℝ) (y : ℂ) :
    bpzPin r y ≤ Real.log (normPlus y) + Real.exp (-r) := by
  have := abs_bpzPin_sub_le r y
  have := le_abs_self (bpzPin r y - Real.log (normPlus y))
  linarith

theorem measurable_bpzWardCutWeight (hd : BPZWardData γ q r δ ρ kt k₂ φ D) :
    Measurable (bpzWardCutWeight γ q r kt) := by
  exact (hd.kt_meas.mul (bpz_measurable_normPlus.pow_const _)).mul
    (Real.measurable_exp.comp ((continuous_bpzPin r).measurable.const_mul _))

theorem bpzWardCutWeight_nonneg (hd : BPZWardData γ q r δ ρ kt k₂ φ D) (y : ℂ) :
    0 ≤ bpzWardCutWeight γ q r kt y := by
  unfold bpzWardCutWeight
  have := hd.kt_nonneg y
  have := Real.rpow_nonneg (bpz_normPlus_pos y).le 4
  positivity

/-- The cutoff weight is bounded on the cutoff region. -/
theorem bpzWardCutWeight_bdd (hd : BPZWardData γ q r δ ρ kt k₂ φ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ρ y ≠ 0 →
      bpzWardCutWeight γ q r kt y * Real.exp (γ ^ 2 * bpzPin r y) ≤ B := by
  obtain ⟨R, hR⟩ := hd.ρ_bdd
  obtain ⟨Bk, hBk⟩ := hd.kt_bdd
  have hq0 : 0 ≤ q := le_trans zero_le_one hd.q_ge
  refine ⟨max Bk 0 * (max R 0 + 1) ^ (4 : ℝ) *
      Real.exp (γ ^ 2 * (q + 1) * (Real.log (max R 0 + 1) + 1)), by positivity, ?_⟩
  intro y hy
  have hyR : ‖y‖ ≤ R := by
    by_contra h
    exact hy (hR y (lt_of_not_ge h))
  have hnp : normPlus y ≤ max R 0 + 1 := by
    apply max_le
    · have := le_max_right R 0; linarith
    · have := le_max_left R 0; linarith
  unfold bpzWardCutWeight
  rw [mul_assoc (kt y * normPlus y ^ (4 : ℝ)), ← Real.exp_add]
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hexp : Real.exp (γ ^ 2 * q * bpzPin r y + γ ^ 2 * bpzPin r y) ≤
      Real.exp (γ ^ 2 * (q + 1) * (Real.log (max R 0 + 1) + 1)) := by
    apply Real.exp_le_exp.mpr
    have : γ ^ 2 * q * bpzPin r y + γ ^ 2 * bpzPin r y = γ ^ 2 * (q + 1) * bpzPin r y := by ring
    refine this ▸ mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := bpzPin_le_log_normPlus_add r y
    have h2 := Real.log_le_log (bpz_normPlus_pos y) hnp
    have h3 : Real.exp (-r) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith [hd.r_nonneg]
    linarith
  have hkt : kt y ≤ max Bk 0 := le_trans (hBk y hy) (le_max_left _ _)
  have hp4 : normPlus y ^ (4 : ℝ) ≤ (max R 0 + 1) ^ (4 : ℝ) :=
    Real.rpow_le_rpow (bpz_normPlus_pos y).le hnp (by norm_num)
  have hkt0 := hd.kt_nonneg y
  have hn4 : 0 ≤ normPlus y ^ (4 : ℝ) := Real.rpow_nonneg (bpz_normPlus_pos y).le _
  gcongr

end Bounds

section Measurability

/-- Parametric integrals against the cutoff chaos are jointly measurable. -/
theorem measurable_integral_regularizedGMC_param (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (g : ℂ → ℂ → ℝ) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : Ω × ℂ => ∫ y, g p.2 y ∂regularizedGMC P Xc γ r p.1) := by
  let _ : IsProbabilityMeasure P := hX.1
  set dens : Ω → ℂ → ℝ≥0∞ := fun ω y => ENNReal.ofReal
    (Real.exp (γ * Xc ω y r - γ ^ 2 / 2 * ∫ ω', Xc ω' y r ^ 2 ∂P) *
      normPlus y ^ (-4 : ℝ)) with hdens
  have hdm : Measurable (fun p : Ω × ℂ => dens p.1 p.2) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact Real.measurable_exp.comp (((hXc.1 r).const_mul γ).sub
        (((measurable_bpz_circle_variance P Xc hXc.1 r).comp measurable_snd).const_mul _))
    · exact (bpz_measurable_normPlus.comp measurable_snd).pow_const _
  have heq : ∀ p : Ω × ℂ, ∫ y, g p.2 y ∂regularizedGMC P Xc γ r p.1 =
      ∫ y, (dens p.1 y).toReal * g p.2 y := by
    intro p
    change ∫ y, g p.2 y ∂volume.withDensity (dens p.1) = _
    have hd1 : Measurable (dens p.1) :=
      hdm.comp (f := fun y => (p.1, y)) (measurable_const.prodMk measurable_id)
    rw [integral_withDensity_eq_integral_toReal_smul hd1
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
    rfl
  simp_rw [heq]
  exact (StronglyMeasurable.integral_prod_right'
    (((hdm.comp
      (measurable_fst.fst.prodMk measurable_snd)).ennreal_toReal).mul
      (hg.comp
        (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable).measurable

end Measurability

section Measurability2

variable {γ r : ℝ} {ρ k₁ k₂ : ℂ → ℝ}

theorem continuous_bpzCutRootKernel (γ r : ℝ) :
    Continuous (fun p : ℂ × ℂ => bpzCutRootKernel γ r p.1 p.2) := by
  exact Real.continuous_exp.comp (continuous_const.mul
    (((continuous_bpzLam r).comp (continuous_fst.sub continuous_snd)).add
      ((continuous_bpzPin r).comp continuous_snd)))

theorem continuous_bpzLimRootKernel (γ r : ℝ) :
    Continuous (fun p : ℂ × ℂ => bpzLimRootKernel γ r p.1 p.2) := by
  refine Real.continuous_exp.comp (continuous_const.mul
    (((continuous_bpzTruncLog r).comp (continuous_fst.sub continuous_snd)).add ?_))
  exact (Real.continuousOn_log.comp_continuous bpz_continuous_normPlus
    fun y => (bpz_normPlus_pos y).ne').comp continuous_snd

theorem measurable_bpzWard_J (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (M : Ω → Measure ℂ) (hMm : Measurable M) (hMfin : ∀ ω, IsFiniteMeasure (M ω))
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hk₂ : Measurable k₂) :
    Measurable (fun p : Ω × ℂ =>
      bpzRootedMixedReal γ r ρ k₁ k₂ p.2 (regularizedGMC P Xc γ r p.1) (M p.1)) := by
  refine Measurable.add ?_ ?_
  · exact measurable_integral_regularizedGMC_param P X hX Xc hXc γ r
      (fun x y => ρ y * k₁ y * bpzCutRootKernel γ r x y)
      (((hρm.mul hk₁).comp measurable_snd).mul (continuous_bpzCutRootKernel γ r).measurable)
  · exact measurable_integral_finite_family M hMm hMfin
      (fun x y => (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y)
      ((((measurable_const.sub hρm).mul hk₂).comp measurable_snd).mul
        (continuous_bpzLimRootKernel γ r).measurable)

theorem measurable_bpzWard_S (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (M : Ω → Measure ℂ) (hMm : Measurable M) (hMfin : ∀ ω, IsFiniteMeasure (M ω))
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hk₂ : Measurable k₂) (v : ℂ) :
    Measurable (fun p : Ω × ℂ =>
      bpzRootedMixedDerivApply γ r ρ k₁ k₂ p.2 v (regularizedGMC P Xc γ r p.1) (M p.1)) := by
  refine Measurable.add ?_ ?_
  · exact measurable_integral_regularizedGMC_param P X hX Xc hXc γ r
      (fun x y => ρ y * k₁ y * (bpzCutRootKernel γ r x y * γ ^ 2) * bpzLamDeriv r (x - y) v)
      ((((hρm.mul hk₁).comp measurable_snd).mul
        ((continuous_bpzCutRootKernel γ r).measurable.mul_const _)).mul ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
          ((measurable_bpzLamDeriv r).comp (measurable_fst.sub measurable_snd))))
  · exact measurable_integral_finite_family M hMm hMfin
      (fun x y => (1 - ρ y) * k₂ y * (bpzLimRootKernel γ r x y * γ ^ 2) *
        bpzTruncLogDeriv r (x - y) v)
      (((((measurable_const.sub hρm).mul hk₂).comp measurable_snd).mul
        ((continuous_bpzLimRootKernel γ r).measurable.mul_const _)).mul ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
          ((measurable_bpzTruncLogDeriv r).comp (measurable_fst.sub measurable_snd))))

theorem measurable_bpzWard_Yhat (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (M : Ω → Measure ℂ) (hMm : Measurable M) (hMfin : ∀ ω, IsFiniteMeasure (M ω))
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hk₂ : Measurable k₂) (v : ℂ) :
    Measurable (fun p : Ω × ℂ =>
      bpzMixedDerivReal γ r ρ k₁ k₂ p.2 v (regularizedGMC P Xc γ r p.1) (M p.1)) := by
  refine Measurable.add ?_ ?_
  · exact measurable_integral_regularizedGMC_param P X hX Xc hXc γ r
      (fun x y => ρ y * k₁ y * (γ ^ 2 * bpzLamDeriv r (x - y) v))
      (((hρm.mul hk₁).comp measurable_snd).mul (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
        ((measurable_bpzLamDeriv r).comp (measurable_fst.sub measurable_snd))).const_mul _))
  · exact measurable_integral_finite_family M hMm hMfin
      (fun x y => (1 - ρ y) * k₂ y * (γ ^ 2 * bpzTruncLogDeriv r (x - y) v))
      ((((measurable_const.sub hρm).mul hk₂).comp measurable_snd).mul (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
        ((measurable_bpzTruncLogDeriv r).comp (measurable_fst.sub measurable_snd))).const_mul _))

end Measurability2

section Lower

/-- An integral of a nonnegative function dominates its lower bound on a set. -/
theorem bpz_integral_lower_on_set {m : Measure ℂ} {f : ℂ → ℝ} {D : Set ℂ} (hD : MeasurableSet D)
    (hf : Integrable f m) (hf0 : ∀ y, 0 ≤ f y) {c : ℝ} (hc : ∀ y ∈ D, c ≤ f y) :
    c * (m D).toReal ≤ ∫ y, f y ∂m := by
  rcases eq_or_ne (m D) ⊤ with htop | htop
  · rw [htop, ENNReal.toReal_top, mul_zero]
    exact integral_nonneg hf0
  · calc c * (m D).toReal = ∫ _y in D, c ∂m := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ ≤ ∫ y in D, f y ∂m :=
          setIntegral_mono_on (integrableOn_const htop) hf.integrableOn hD hc
      _ ≤ ∫ y, f y ∂m := setIntegral_le_integral hf (Eventually.of_forall hf0)

theorem bpzLimRootKernel_ge (γ r : ℝ) (hr : 0 ≤ r) (x y : ℂ) :
    (1 + ‖x‖ + ‖y‖) ^ (-γ ^ 2) ≤ bpzLimRootKernel γ r x y := by
  unfold bpzLimRootKernel bpzTruncLog
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  have hmax : max (Real.exp (-r)) ‖x - y‖ ≤ 1 + ‖x‖ + ‖y‖ := by
    apply max_le
    · have : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith [norm_nonneg x, norm_nonneg y]
    · have := norm_sub_le x y
      linarith
  have hlog := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)) hmax
  have hnp := Real.log_nonneg (bpz_one_le_normPlus y)
  nlinarith

end Lower

section LowerProb

variable {γ q r δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
variable {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

/-- The mixed mass dominates a multiple of the chaos mass of the far set. -/
theorem bpzWard_mixed_lower (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (k₁ : ℂ → ℝ) (hk₁0 : ∀ y, 0 ≤ k₁ y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, c * (M ω D).toReal ≤
      bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) := by
  obtain ⟨c, hc, hck⟩ := hd.D_low
  refine ⟨c, hc, ?_⟩
  filter_upwards [hp.k₂_int] with ω hint
  have hA : 0 ≤ ∫ y, ρ y * k₁ y ∂regularizedGMC P Xc γ r ω :=
    integral_nonneg fun y => mul_nonneg (hd.ρ_nonneg y) (hk₁0 y)
  have hB := bpz_integral_lower_on_set hd.D_meas hint
    (fun y => mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y))
    (fun y hy => by rw [hd.D_rho y hy, sub_zero, one_mul]; exact hck y hy)
  unfold bpzMixedReal
  linarith

/-- The rooted mixed mass dominates a multiple of the chaos mass of the far set, for roots in a
bounded region where the limit part is integrable. -/
theorem bpzWard_J_lower (hd : BPZWardData γ q r δ ρ kt k₂ φ D) (k₁ : ℂ → ℝ)
    (hk₁0 : ∀ y, 0 ≤ k₁ y) (R' : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m₁ m₂ : Measure ℂ) (x : ℂ), ‖x‖ ≤ R' →
      Integrable (fun y => (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y) m₂ →
      c * (m₂ D).toReal ≤ bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂ := by
  obtain ⟨c, hc, hck⟩ := hd.D_low
  obtain ⟨RD, hRD⟩ := hd.D_bdd
  set R'' : ℝ := max R' 0 with hR''
  set RD' : ℝ := max RD 0
  refine ⟨c * (1 + R'' + RD') ^ (-γ ^ 2), by positivity, ?_⟩
  intro m₁ m₂ x hx hint
  have hA : 0 ≤ ∫ y, ρ y * k₁ y * bpzCutRootKernel γ r x y ∂m₁ :=
    integral_nonneg fun y => mul_nonneg (mul_nonneg (hd.ρ_nonneg y) (hk₁0 y))
      (bpzCutRootKernel_pos γ r x y).le
  have hB := bpz_integral_lower_on_set hd.D_meas hint
    (fun y => mul_nonneg (mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y))
      (bpzLimRootKernel_pos γ r x y).le)
    (fun y hy => by
      rw [hd.D_rho y hy, sub_zero, one_mul]
      have h2 : (1 + R'' + RD') ^ (-γ ^ 2) ≤ (1 + ‖x‖ + ‖y‖) ^ (-γ ^ 2) := by
        apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by nlinarith)
        have := hRD y hy
        have h3 : ‖x‖ ≤ R'' := le_trans hx (le_max_left _ _)
        have h4 : ‖y‖ ≤ RD' := le_trans this (le_max_left _ _)
        linarith
      exact mul_le_mul (hck y hy) (h2.trans (bpzLimRootKernel_ge γ r hd.r_nonneg x y)) (by positivity) (hd.k₂_nonneg y))
  unfold bpzRootedMixedReal
  linarith

end LowerProb

section NegPow

variable {γ : ℝ} {ρ k₂ : ℂ → ℝ} {D : Set ℂ}
variable {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

/-- The far-set chaos mass is almost surely positive. -/
theorem bpzWard_far_mass_pos (hp : BPZWardProb P X γ M Xc ρ k₂ D) (hD : MeasurableSet D) :
    ∀ᵐ ω ∂P, 0 < (M ω D).toReal := by
  have hfin := hp.D_neg 1 zero_le_one
  have hmeas : AEMeasurable (M · D ^ (-(1 : ℝ))) P :=
    ((Measure.measurable_coe hD).comp hp.hMm).aemeasurable.pow_const _
  filter_upwards [ae_lt_top' hmeas hfin.ne] with ω hω
  have hne0 : M ω D ≠ 0 := by
    intro h0
    rw [h0, ENNReal.zero_rpow_of_neg (by norm_num)] at hω
    exact lt_irrefl _ hω
  exact ENNReal.toReal_pos hne0 (by
    have := hp.hM.1 ω
    exact measure_ne_top _ _)

/-- A real random variable dominating a multiple of the far-set mass has all negative moments. -/
theorem bpzWard_integrable_rpow_neg (hp : BPZWardProb P X γ M Xc ρ k₂ D) (hD : MeasurableSet D)
    {Y : Ω → ℝ} (hYm : AEStronglyMeasurable Y P) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ᵐ ω ∂P, c * (M ω D).toReal ≤ Y ω) {p : ℝ} (hp0 : 0 ≤ p) :
    Integrable (Y · ^ (-p)) P := by
  have hg : Integrable (fun ω => (M ω D ^ (-p)).toReal) P :=
    integrable_toReal_of_lintegral_ne_top (((Measure.measurable_coe hD).comp hp.hMm).aemeasurable.pow_const _) (hp.D_neg p hp0).ne
  refine (hg.const_mul (c ^ (-p))).mono' (hYm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [hlow, bpzWard_far_mass_pos hp hD] with ω hω hpos
  have hY : 0 < Y ω := lt_of_lt_of_le (mul_pos hc hpos) hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hY.le _), ← ENNReal.toReal_rpow,
    ← Real.mul_rpow hc.le hpos.le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hc hpos) hω (by linarith)

end NegPow

end DOZZ.Proofs

end
