/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WardLimitKernel

@[expose] public noncomputable section

section

/-! # Weak convergence in probability of random measures: deterministic part

A sequence of finite random measures `μ n` converges weakly in probability to `μ₀` if the
integrals of bounded measurable functions with bounded support converge in probability. To pass
such convergence to double integrals of kernels that are only continuous off the diagonal, the
double integral is compared with the finite grid sums `∑ μ(Q_i) ∫ H(c_i, y) dμ(y)`. The error is
controlled by the kernel's modulus of continuity away from the diagonal and by the near-diagonal
mass `∫_{|x| ≤ ρ} μ(B(x, t)) dμ(x)`, which tends to zero as `t → 0` for a measure without atoms. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Weak convergence in probability of finite random measures, tested against bounded
measurable functions with bounded support. -/
structure BPZWeakConv (P : Measure Ω) (μ : ℕ → Ω → Measure ℂ) (μ₀ : Ω → Measure ℂ) : Prop where
  meas : ∀ n, Measurable (μ n)
  meas₀ : Measurable μ₀
  fin : ∀ n ω, IsFiniteMeasure (μ n ω)
  fin₀ : ∀ ω, IsFiniteMeasure (μ₀ ω)
  conv : ∀ f : ℂ → ℝ, Measurable f → ∀ C R : ℝ, (∀ x, |f x| ≤ C) → (∀ x, R < ‖x‖ → f x = 0) →
    TendstoInMeasure P (fun n ω => ∫ x, f x ∂μ n ω) atTop (fun ω => ∫ x, f x ∂μ₀ ω)

/-- Iterated integrals against two measurable families of finite measures are measurable. -/
theorem bpz_measurable_double_integral {μ ν : Ω → Measure ℂ} (hμ : Measurable μ)
    (hμfin : ∀ ω, IsFiniteMeasure (μ ω)) (hν : Measurable ν)
    (hνfin : ∀ ω, IsFiniteMeasure (ν ω)) (g : ℂ → ℂ → ℝ)
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun ω => ∫ x, ∫ y, g x y ∂ν ω ∂μ ω) := by
  exact (measurable_integral_finite_family μ hμ hμfin
    (fun ω' x => ∫ y, g x y ∂ν ω') (measurable_integral_finite_family ν hν hνfin g hg)).comp (measurable_id.prodMk measurable_id)

/-- The near-diagonal kernel `1{|x| ≤ ρ} 1{|y - x| < t}`. -/
def bpzNearKernel (ρ t : ℝ) (x y : ℂ) : ℝ :=
  if ‖x‖ ≤ ρ ∧ dist y x < t then 1 else 0

/-- The near-diagonal mass `∫_{|x| ≤ ρ} μ(B(x, t)) dμ(x)`. -/
def bpzNearDiag (ρ t : ℝ) (μ : Measure ℂ) : ℝ :=
  ∫ x, ∫ y, bpzNearKernel ρ t x y ∂μ ∂μ

theorem measurable_bpzNearKernel (ρ t : ℝ) : Measurable (Function.uncurry (bpzNearKernel ρ t)) := by
  exact Measurable.ite ((measurableSet_le continuous_fst.norm.measurable measurable_const).inter
    (measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const)) measurable_const measurable_const

theorem bpzNearKernel_nonneg (ρ t : ℝ) (x y : ℂ) : 0 ≤ bpzNearKernel ρ t x y := by
  unfold bpzNearKernel; positivity

theorem bpzNearKernel_le_one (ρ t : ℝ) (x y : ℂ) : bpzNearKernel ρ t x y ≤ 1 := by
  unfold bpzNearKernel; split_ifs <;> norm_num

theorem bpzNearKernel_mono {ρ ρ' t t' : ℝ} (hρ : ρ ≤ ρ') (ht : t ≤ t') (x y : ℂ) :
    bpzNearKernel ρ t x y ≤ bpzNearKernel ρ' t' x y := by
  unfold bpzNearKernel
  grind

/-- The inner integral of the near-diagonal kernel is the mass of a ball. -/
theorem integral_bpzNearKernel (μ : Measure ℂ) [IsFiniteMeasure μ] (ρ t : ℝ) (x : ℂ) :
    ∫ y, bpzNearKernel ρ t x y ∂μ = if ‖x‖ ≤ ρ then μ.real (Metric.ball x t) else 0 := by
  by_cases hx : ‖x‖ ≤ ρ
  · rw [ite_eq_left hx]
    conv_lhs => rhs; equals (Metric.ball x t).indicator 1 =>
      funext y
      simp only [bpzNearKernel, hx, true_and, Set.indicator, Metric.mem_ball, Pi.one_apply]
    rw [integral_indicator_one measurableSet_ball]
  · rw [ite_eq_right hx]
    conv_lhs => rhs; ext y; simp only [bpzNearKernel, hx, false_and, ite_false]
    rw [integral_zero]

theorem bpzNearDiag_nonneg (ρ t : ℝ) (μ : Measure ℂ) : 0 ≤ bpzNearDiag ρ t μ :=
  integral_nonneg fun x => integral_nonneg (bpzNearKernel_nonneg ρ t x)

theorem integrable_of_bdd_finite {μ : Measure ℂ} [IsFiniteMeasure μ] {f : ℂ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    exact hC x)

/-- Inner integrals of a bounded kernel are bounded and measurable. -/
theorem bpz_inner_integral_bdd {μ : Measure ℂ} [IsFiniteMeasure μ] {g : ℂ → ℂ → ℝ}
    {C : ℝ} (hC : ∀ x y, |g x y| ≤ C) (x : ℂ) :
    |∫ y, g x y ∂μ| ≤ C * μ.real Set.univ := by
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => g x y) (C := C)
    (Eventually.of_forall fun y => hC x y)
  exact this

theorem bpzNearDiag_mono {ρ ρ' t t' : ℝ} (hρ : ρ ≤ ρ') (ht : t ≤ t') (μ : Measure ℂ)
    [IsFiniteMeasure μ] : bpzNearDiag ρ t μ ≤ bpzNearDiag ρ' t' μ := by
  have hmeas : ∀ ρ t, Measurable fun x => ∫ y, bpzNearKernel ρ t x y ∂μ := fun ρ t =>
    ((measurable_bpzNearKernel ρ t).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  refine integral_mono (integrable_of_bdd_finite (hmeas ρ t) (C := μ.real Set.univ) ?_)
    (integrable_of_bdd_finite (hmeas ρ' t') (C := μ.real Set.univ) ?_) fun x => ?_
  · intro x
    simpa using bpz_inner_integral_bdd (C := 1)
      (fun x y => by
        rw [abs_of_nonneg (bpzNearKernel_nonneg ρ t x y)]
        exact bpzNearKernel_le_one ρ t x y) x
  · intro x
    simpa using bpz_inner_integral_bdd (C := 1)
      (fun x y => by
        rw [abs_of_nonneg (bpzNearKernel_nonneg ρ' t' x y)]
        exact bpzNearKernel_le_one ρ' t' x y) x
  · exact integral_mono (integrable_of_bdd_finite ((measurable_bpzNearKernel ρ t).comp
      (measurable_const.prodMk measurable_id)) (C := 1) fun y => by
        rw [abs_of_nonneg (bpzNearKernel_nonneg ρ t x y)]; exact bpzNearKernel_le_one ρ t x y)
      (integrable_of_bdd_finite ((measurable_bpzNearKernel ρ' t').comp
        (measurable_const.prodMk measurable_id)) (C := 1) fun y => by
        rw [abs_of_nonneg (bpzNearKernel_nonneg ρ' t' x y)]
        exact bpzNearKernel_le_one ρ' t' x y)
      (bpzNearKernel_mono hρ ht x)

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Grid approximation of double integrals

For a finite measure `m`, the double integral of a kernel `K` that is close to a kernel `H₀` away
from the diagonal is compared with the grid sum `∑ m(Q_i) ∫ H₀(c_i, y) dm(y)` over the squares
`Q_i` with corners `c_i`. The error is bounded by the modulus of continuity of `H₀` away from the
diagonal and by the near-diagonal mass. The near-diagonal mass is itself squeezed between grid
sums, and it tends to zero as the width shrinks when `m` has no atoms. -/

theorem bpz_integrable_slice {m : Measure ℂ} [IsFiniteMeasure m] {g : ℂ → ℂ → ℝ}
    (hg : Measurable (Function.uncurry g)) {C : ℝ} (hC : ∀ x y, |g x y| ≤ C) (x : ℂ) :
    Integrable (g x) m :=
  integrable_of_bdd_finite (hg.comp (measurable_const.prodMk measurable_id)) (hC x)

theorem bpz_measurable_inner {ν : Measure ℂ} [IsFiniteMeasure ν] {g : ℂ → ℂ → ℝ}
    (hg : Measurable (Function.uncurry g)) : Measurable (fun x => ∫ y, g x y ∂ν) :=
  (hg.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

theorem bpz_integrable_inner {m ν : Measure ℂ} [IsFiniteMeasure m] [IsFiniteMeasure ν]
    {g : ℂ → ℂ → ℝ} (hg : Measurable (Function.uncurry g)) {C : ℝ} (hC : ∀ x y, |g x y| ≤ C) :
    Integrable (fun x => ∫ y, g x y ∂ν) m :=
  integrable_of_bdd_finite (bpz_measurable_inner hg) (C := C * ν.real Set.univ)
    (bpz_inner_integral_bdd hC)

theorem bpzNearKernel_abs_le (ρ t : ℝ) (x y : ℂ) : |bpzNearKernel ρ t x y| ≤ 1 := by
  rw [abs_of_nonneg (bpzNearKernel_nonneg ρ t x y)]; exact bpzNearKernel_le_one ρ t x y

theorem bpzNearDiag_eq (ρ t : ℝ) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    bpzNearDiag ρ t μ = ∫ x, (if ‖x‖ ≤ ρ then μ.real (Metric.ball x t) else 0) ∂μ := by
  unfold bpzNearDiag
  congr 1
  funext x
  exact integral_bpzNearKernel μ ρ t x

theorem iInter_ball_inv_succ (x : ℂ) :
    ⋂ k : ℕ, Metric.ball x (1 / (k + 1)) = {x} := by
  ext y
  simp only [Set.mem_iInter, Metric.mem_ball, Set.mem_singleton_iff]
  constructor
  · intro hy
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    grind
  · rintro rfl k
    rw [dist_self]
    positivity

/-- For a finite measure without atoms the near-diagonal mass vanishes in the limit. -/
theorem tendsto_bpzNearDiag_zero (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : ∀ x, μ {x} = 0)
    (ρ : ℝ) : Tendsto (fun k : ℕ => bpzNearDiag ρ (1 / (k + 1)) μ) atTop (𝓝 0) := by
  simp_rw [bpzNearDiag_eq]
  have hlim : ∀ x, Tendsto (fun k : ℕ =>
      if ‖x‖ ≤ ρ then μ.real (Metric.ball x (1 / (k + 1))) else 0) atTop (𝓝 0) := by
    intro x
    by_cases hx : ‖x‖ ≤ ρ
    · simp only [hx, ↓reduceIte]
      have hanti : Antitone fun k : ℕ => Metric.ball x (1 / (k + 1)) := by
        intro i j hij
        apply Metric.ball_subset_ball
        gcongr
      have h := tendsto_measure_iInter_atTop (μ := μ)
        (fun _ => measurableSet_ball.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      rw [iInter_ball_inv_succ, hμ x] at h
      have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
      assumption
    · simp only [hx, ↓reduceIte]
      exact tendsto_const_nhds
  have hint := tendsto_integral_of_dominated_convergence (μ := μ)
    (fun _ : ℂ => μ.real Set.univ) (F := fun (k : ℕ) x =>
      if ‖x‖ ≤ ρ then μ.real (Metric.ball x (1 / ((k : ℝ) + 1))) else 0) (f := fun _ => 0)
    (fun k => ?_) (integrable_const _) (fun k => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall hlim)
  · simpa using hint
  · have hm := bpz_measurable_inner (ν := μ) (measurable_bpzNearKernel ρ (1 / ((k : ℝ) + 1)))
    conv at hm => rhs; equals fun x =>
      if ‖x‖ ≤ ρ then μ.real (Metric.ball x (1 / (k + 1))) else 0 =>
      funext x; exact integral_bpzNearKernel μ ρ _ x
    exact hm.aestronglyMeasurable
  · split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (Set.subset_univ _)
    · simp

/-- The near-diagonal mass is bounded by a grid sum. -/
theorem bpzNearDiag_le_grid (μ : Measure ℂ) [IsFiniteMeasure μ] {ρ t h : ℝ} (hh : 0 < h) :
    bpzNearDiag ρ t μ ≤ ∑ i ∈ bpzGridBox ⌈ρ / h⌉₊, μ.real (bpzGridIdx h ⁻¹' {i}) *
      μ.real (Metric.ball (bpzGridCorner h i) (t + 2 * h)) := by
  rw [← integral_bpzGrid_step,
    bpzNearDiag_eq]
  refine integral_mono (integrable_of_bdd_finite ?_ (C := μ.real Set.univ) ?_)
    (integrable_of_bdd_finite (measurable_bpzGrid_step h (bpzGridBox ⌈ρ / h⌉₊)
      (fun i => μ.real (Metric.ball (bpzGridCorner h i) (t + 2 * h)))) (C := μ.real Set.univ) ?_)
    fun x => ?_
  · have hm := bpz_measurable_inner (ν := μ) (measurable_bpzNearKernel ρ t)
    have heq : (fun x => ∫ y, bpzNearKernel ρ t x y ∂μ) = fun x =>
        if ‖x‖ ≤ ρ then μ.real (Metric.ball x t) else 0 := by
      funext x; exact integral_bpzNearKernel μ ρ t x
    rwa [heq] at hm
  · intro x
    split_ifs
    · rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _)
    · simp
  · intro x
    split_ifs
    · rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _)
    · simp
  · dsimp only
    by_cases hx : ‖x‖ ≤ ρ
    · rw [ite_eq_left hx, ite_eq_left (bpzGridIdx_mem_box hh hx)]
      refine measureReal_mono (fun y hy => ?_)
      rw [Metric.mem_ball] at hy ⊢
      have := norm_sub_bpzGridCorner_le hh x
      rw [dist_eq_norm] at hy ⊢
      exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _) (add_lt_add_of_lt_of_le hy this)
    · rw [ite_eq_right hx]
      positivity

/-- A grid sum is bounded by the near-diagonal mass at a larger width and radius. -/
theorem grid_le_bpzNearDiag (μ : Measure ℂ) [IsFiniteMeasure μ] {ρ t h : ℝ} {N : ℕ}
    (hh : 0 < h) (hρ : 2 * ((N + 1) * h) ≤ ρ) :
    ∑ i ∈ bpzGridBox N, μ.real (bpzGridIdx h ⁻¹' {i}) *
      μ.real (Metric.ball (bpzGridCorner h i) (t + 2 * h)) ≤ bpzNearDiag ρ (t + 4 * h) μ := by
  rw [← integral_bpzGrid_step,
    bpzNearDiag_eq]
  refine integral_mono
    (integrable_of_bdd_finite (measurable_bpzGrid_step h (bpzGridBox N)
      (fun i => μ.real (Metric.ball (bpzGridCorner h i) (t + 2 * h)))) (C := μ.real Set.univ) ?_)
    (integrable_of_bdd_finite ?_ (C := μ.real Set.univ) ?_) fun x => ?_
  · intro x
    split_ifs
    · rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _)
    · simp
  · have hm := bpz_measurable_inner (ν := μ) (measurable_bpzNearKernel ρ (t + 4 * h))
    have heq : (fun x => ∫ y, bpzNearKernel ρ (t + 4 * h) x y ∂μ) = fun x =>
        if ‖x‖ ≤ ρ then μ.real (Metric.ball x (t + 4 * h)) else 0 := by
      funext x; exact integral_bpzNearKernel μ ρ _ x
    rwa [heq] at hm
  · intro x
    split_ifs
    · rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _)
    · simp
  · dsimp only
    by_cases hS : bpzGridIdx h x ∈ bpzGridBox N
    · rw [ite_eq_left hS, ite_eq_left ((norm_le_of_bpzGridIdx_mem_box hh hS).trans hρ)]
      refine measureReal_mono (fun y hy => ?_)
      rw [Metric.mem_ball] at hy ⊢
      have := norm_sub_bpzGridCorner_le hh x
      rw [dist_eq_norm] at hy ⊢
      calc _ ≤ ‖y - bpzGridCorner h (bpzGridIdx h x)‖ +
            ‖bpzGridCorner h (bpzGridIdx h x) - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < t + 2 * h + 2 * h := by
            rw [norm_sub_rev (bpzGridCorner h _)]
            exact add_lt_add_of_lt_of_le hy this
        _ = t + 4 * h := by ring
    · rw [ite_eq_right hS]
      positivity

theorem bpzGrid_box_radius {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h) (hh1 : h ≤ 1 / 4) :
    2 * ((⌈R / h⌉₊ + 1) * h) ≤ 2 * R + 1 := by
  have hc := Nat.ceil_lt_add_one (div_nonneg hR hh.le)
  have : ((⌈R / h⌉₊) + 1) * h < (R / h + 2) * h := by
    apply mul_lt_mul_of_pos_right _ hh; linarith
  have h2 : (R / h + 2) * h = R + 2 * h := by field_simp
  nlinarith

/-- Pathwise error of the grid approximation of a double integral. -/
theorem bpz_double_grid_error (m : Measure ℂ) [IsFiniteMeasure m] (K H₀ : ℂ → ℂ → ℝ)
    (hKm : Measurable (Function.uncurry K)) (hH₀m : Measurable (Function.uncurry H₀))
    {C R η ε₁ δ h : ℝ} (hR : 0 ≤ R) (hh : 0 < h) (hh1 : h ≤ 1 / 4) (hhδ : 2 * h ≤ δ)
    (hε₁ : 0 ≤ ε₁) (hKb : ∀ x y, |K x y| ≤ C) (hH₀b : ∀ x y, |H₀ x y| ≤ C)
    (hKs : ∀ x y, (R < ‖x‖ ∨ R < ‖y‖) → K x y = 0)
    (hH₀s : ∀ x y, (R < ‖x‖ ∨ R < ‖y‖) → H₀ x y = 0)
    (hKH : ∀ x y, η ≤ ‖x - y‖ → |K x y - H₀ x y| ≤ ε₁)
    (hcδ : ∀ x x' y, η ≤ ‖x - y‖ → ‖x - x'‖ ≤ δ → |H₀ x y - H₀ x' y| ≤ ε₁) :
    |∫ x, ∫ y, K x y ∂m ∂m - ∑ i ∈ bpzGridBox ⌈R / h⌉₊,
        m.real (bpzGridIdx h ⁻¹' {i}) * ∫ y, H₀ (bpzGridCorner h i) y ∂m| ≤
      2 * ε₁ * (m.real (Metric.closedBall 0 (2 * R + 1)) * m.real (Metric.closedBall 0 R)) +
        2 * C * bpzNearDiag (2 * R + 1) η m := by
  set S := bpzGridBox ⌈R / h⌉₊ with hS
  have hC : 0 ≤ C := (abs_nonneg _).trans (hKb 0 0)
  set Kt : ℂ → ℂ → ℝ := fun x y =>
    if bpzGridIdx h x ∈ S then H₀ (bpzGridCorner h (bpzGridIdx h x)) y else 0 with hKt
  have hKtm : Measurable (Function.uncurry Kt) := by
    exact Measurable.ite (((measurable_bpzGridIdx h).comp measurable_fst) (Set.Finite.measurableSet S.finite_toSet)) (hH₀m.comp (by
      have : Measurable (bpzGridCorner h) := measurable_of_countable _
      exact (this.comp ((measurable_bpzGridIdx h).comp measurable_fst)).prodMk measurable_snd)) measurable_const
  have hKtb : ∀ x y, |Kt x y| ≤ C := by
    intro x y
    simp only [hKt]
    split_ifs
    · exact hH₀b _ _
    · simpa using hC
  set B₂ : Set ℂ := Metric.closedBall 0 (2 * R + 1)
  set B : Set ℂ := Metric.closedBall 0 R
  set Bd : ℂ → ℂ → ℝ := fun x y =>
    2 * ε₁ * (B₂.indicator 1 x * B.indicator 1 y) + 2 * C * bpzNearKernel (2 * R + 1) η x y
    with hBd
  have hBdm : Measurable (Function.uncurry Bd) := by
    have h1 : Measurable (fun p : ℂ × ℂ => B₂.indicator (1 : ℂ → ℝ) p.1) :=
      (measurable_one.indicator measurableSet_closedBall).comp measurable_fst
    have h2 : Measurable (fun p : ℂ × ℂ => B.indicator (1 : ℂ → ℝ) p.2) :=
      (measurable_one.indicator measurableSet_closedBall).comp measurable_snd
    exact ((h1.mul h2).const_mul _).add ((measurable_bpzNearKernel _ _).const_mul _)
  have hBdb : ∀ x y, |Bd x y| ≤ 2 * ε₁ + 2 * C := by
    intro x y
    have hi1 : B₂.indicator (1 : ℂ → ℝ) x ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) x
    have hi2 : B.indicator (1 : ℂ → ℝ) y ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) y
    have hi1' : 0 ≤ B₂.indicator (1 : ℂ → ℝ) x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have hi2' : 0 ≤ B.indicator (1 : ℂ → ℝ) y := Set.indicator_nonneg (fun _ _ => zero_le_one) y
    have hk := bpzNearKernel_le_one (2 * R + 1) η x y
    have hk' := bpzNearKernel_nonneg (2 * R + 1) η x y
    have hprod : B₂.indicator (1 : ℂ → ℝ) x * B.indicator 1 y ≤ 1 := by nlinarith
    rw [abs_of_nonneg (by positivity)]
    simp only [hBd]
    nlinarith
  have hpt : ∀ x y, |K x y - Kt x y| ≤ Bd x y := by
    intro x y
    have hi1' : 0 ≤ B₂.indicator (1 : ℂ → ℝ) x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have hi2' : 0 ≤ B.indicator (1 : ℂ → ℝ) y := Set.indicator_nonneg (fun _ _ => zero_le_one) y
    have hk' := bpzNearKernel_nonneg (2 * R + 1) η x y
    have hBd0 : 0 ≤ Bd x y := by positivity
    by_cases hy : R < ‖y‖
    · have h1 : K x y = 0 := hKs x y (Or.inr hy)
      have h2 : Kt x y = 0 := by
        simp only [hKt]
        split_ifs
        · exact hH₀s _ y (Or.inr hy)
        · rfl
      rw [h1, h2, sub_zero, abs_zero]; exact hBd0
    push Not at hy
    by_cases hxS : bpzGridIdx h x ∈ S
    · have hx2 : ‖x‖ ≤ 2 * R + 1 :=
        (norm_le_of_bpzGridIdx_mem_box hh hxS).trans (bpzGrid_box_radius hR hh hh1)
      have hxc : ‖x - bpzGridCorner h (bpzGridIdx h x)‖ ≤ δ :=
        (norm_sub_bpzGridCorner_le hh x).trans hhδ
      have hi1 : B₂.indicator (1 : ℂ → ℝ) x = 1 :=
        Set.indicator_of_mem (by simpa [B₂] using hx2) _
      have hi2 : B.indicator (1 : ℂ → ℝ) y = 1 := Set.indicator_of_mem (by simpa [B] using hy) _
      rw [show Kt x y = H₀ (bpzGridCorner h (bpzGridIdx h x)) y by
        exact ite_eq_left hxS]
      by_cases hη : η ≤ ‖x - y‖
      · have e1 := hKH x y hη
        have e2 := hcδ x _ y hη hxc
        trans ε₁ + ε₁
        · exact le_trans (abs_sub_le _ _ _) (add_le_add e1 e2)
        simp only [hBd, hi1, hi2, mul_one]
        have : 0 ≤ 2 * C * bpzNearKernel (2 * R + 1) η x y := by positivity
        linarith
      · push Not at hη
        have hk : bpzNearKernel (2 * R + 1) η x y = 1 := by
          unfold bpzNearKernel
          rw [ite_eq_left ⟨hx2, by rw [dist_eq_norm, norm_sub_rev]; exact hη⟩]
        refine le_trans (abs_sub _ _) ?_
        trans C + C
        · exact add_le_add (hKb x y) (hH₀b _ y)
        simp only [hBd, hk, hi1, hi2, mul_one]
        linarith
    · have hx : R < ‖x‖ := by
        by_contra hcon
        push Not at hcon
        exact hxS (bpzGridIdx_mem_box hh hcon)
      have h1 : K x y = 0 := hKs x y (Or.inl hx)
      rw [h1, show Kt x y = 0 by exact ite_eq_right hxS, sub_zero, abs_zero]; exact hBd0
  -- integrate the pointwise bound
  have hIK : Integrable (fun x => ∫ y, K x y ∂m) m := bpz_integrable_inner hKm hKb
  have hIKt : Integrable (fun x => ∫ y, Kt x y ∂m) m := bpz_integrable_inner hKtm hKtb
  have hdm : Measurable (Function.uncurry fun x y => K x y - Kt x y) := hKm.sub hKtm
  have hdb : ∀ x y, |K x y - Kt x y| ≤ 2 * C := fun x y =>
    (abs_sub _ _).trans (by linarith [hKb x y, hKtb x y])
  have hBdint : ∫ x, ∫ y, Bd x y ∂m ∂m =
      2 * ε₁ * (m.real B₂ * m.real B) + 2 * C * bpzNearDiag (2 * R + 1) η m := by
    have hin : ∀ x, ∫ y, Bd x y ∂m =
        2 * ε₁ * (B₂.indicator 1 x * m.real B) +
          2 * C * ∫ y, bpzNearKernel (2 * R + 1) η x y ∂m := by
      intro x
      rw [integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_indicator_one measurableSet_closedBall]
      · exact ((integrable_const _).indicator measurableSet_closedBall).const_mul _ |>.const_mul _
      · exact (bpz_integrable_slice (measurable_bpzNearKernel _ _)
          (bpzNearKernel_abs_le _ _) x).const_mul _
    simp_rw [hin]
    rw [integral_add, integral_const_mul, integral_const_mul, integral_mul_const,
      integral_indicator_one measurableSet_closedBall]
    · rfl
    · exact (((integrable_const 1).indicator measurableSet_closedBall).mul_const
        _).const_mul _
    · exact (bpz_integrable_inner (measurable_bpzNearKernel _ _)
        (bpzNearKernel_abs_le _ _)).const_mul _
  conv_lhs => rhs; rhs; equals ∫ x, ∫ y, Kt x y ∂m ∂m =>
    rw [← integral_bpzGrid_step h S (fun i => ∫ y, H₀ (bpzGridCorner h i) y ∂m)]
    congr 1
    funext x
    simp only [hKt]
    split_ifs <;> simp
  conv_lhs => rhs; equals ∫ x, ∫ y, (K x y - Kt x y) ∂m ∂m =>
    rw [← integral_sub hIK hIKt]
    congr 1
    funext x
    rw [integral_sub (bpz_integrable_slice hKm hKb x) (bpz_integrable_slice hKtm hKtb x)]
  refine le_trans ?_ hBdint.le
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (bpz_integrable_inner hdm hdb).norm (bpz_integrable_inner hBdm hBdb) fun x => ?_)
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (bpz_integrable_slice hdm hdb x).abs (bpz_integrable_slice hBdm hBdb x) (hpt x))

end DOZZ.Proofs

section

/-! # Double integrals under weak convergence in probability

If finite random measures `μ n` converge weakly in probability to `μ₀` and `μ₀` almost surely has
no atoms, then double integrals of bounded kernels `H n` that converge uniformly away from the
diagonal to a kernel `H₀`, continuous in the first variable away from the diagonal, converge in
probability. The proof compares both sides with finite grid sums, which converge by the single
integral convergence; the error is a modulus-of-continuity term plus the near-diagonal mass,
which is small in probability because `μ₀` has no atoms. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : ℕ → Ω → Measure ℂ}
  {μ₀ : Ω → Measure ℂ}

namespace BPZWeakConv

theorem measurable_integral (hμ : BPZWeakConv P μ μ₀) {f : ℂ → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (fun ω => ∫ x, f x ∂μ n ω) :=
  (measurable_integral_measure hf).comp (hμ.meas n)

/-- Finite sums of products of single integrals converge in probability. -/
theorem conv_sum_mul [IsFiniteMeasure P] (hμ : BPZWeakConv P μ μ₀) {ι : Type*} (s : Finset ι)
    (f g : ι → ℂ → ℝ) (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (C R : ι → ℝ) (hfb : ∀ i x, |f i x| ≤ C i) (hgb : ∀ i x, |g i x| ≤ C i)
    (hfs : ∀ i x, R i < ‖x‖ → f i x = 0) (hgs : ∀ i x, R i < ‖x‖ → g i x = 0) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, (∫ x, f i x ∂μ n ω) * ∫ x, g i x ∂μ n ω) atTop
      (fun ω => ∑ i ∈ s, (∫ x, f i x ∂μ₀ ω) * ∫ x, g i x ∂μ₀ ω) := by
  refine bpz_tendstoInMeasure_finset_sum s
    (fun i n => ((hμ.measurable_integral (hf i) n).mul
      (hμ.measurable_integral (hg i) n)).aestronglyMeasurable) fun i _ => ?_
  exact bpz_tendstoInMeasure_mul (fun n => (hμ.measurable_integral (hf i) n).aestronglyMeasurable)
    (fun n => (hμ.measurable_integral (hg i) n).aestronglyMeasurable)
    (hμ.conv (f i) (hf i) (C i) (R i) (hfb i) (hfs i))
    (hμ.conv (g i) (hg i) (C i) (R i) (hgb i) (hgs i))

end BPZWeakConv

theorem bpz_indicator_one_abs_le (A : Set ℂ) (x : ℂ) : |A.indicator (1 : ℂ → ℝ) x| ≤ 1 := by
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx]

theorem bpz_indicator_one_eq_zero_of_subset {A : Set ℂ} {R : ℝ}
    (hA : A ⊆ Metric.closedBall 0 R) (x : ℂ) (hx : R < ‖x‖) : A.indicator (1 : ℂ → ℝ) x = 0 := by
  refine Set.indicator_of_notMem (fun hxA => ?_) _
  have := hA hxA
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

theorem bpzGrid_cell_subset (h : ℝ) (hh : 0 < h) (i : ℤ × ℤ) :
    bpzGridIdx h ⁻¹' {i} ⊆ Metric.closedBall 0 (‖bpzGridCorner h i‖ + 2 * h) := by
  intro x hx
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have := norm_sub_bpzGridCorner_le hh x
  rw [hx] at this
  trans ‖x - bpzGridCorner h i‖ + ‖bpzGridCorner h i‖
  · refine le_of_eq_of_le ?_ (norm_add_le _ _)
    ring_nf
  refine le_of_le_of_eq (b := 2 * h + ‖bpzGridCorner h i‖) ?_ ?_
  · linarith
  ring

theorem bpz_ball_subset_closedBall (c : ℂ) (r : ℝ) :
    Metric.ball c r ⊆ Metric.closedBall 0 (‖c‖ + |r|) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  trans ‖x - c‖ + ‖c‖
  · refine le_of_eq_of_le ?_ (norm_add_le _ _)
    ring_nf
  refine le_of_le_of_eq (b := |r| + ‖c‖) ?_ ?_
  · linarith [le_abs_self r]
  ring

/-- A real random variable times a scale tending to zero is small in probability. -/
theorem bpz_exists_scale_small [IsFiniteMeasure P] {W : Ω → ℝ} (hW : Measurable W) {s : ℝ}
    (hs : 0 < s) {t : ℝ≥0∞} (ht : 0 < t) :
    ∃ k : ℕ, P {ω | s ≤ |1 / (k + 1) * W ω|} ≤ t := by
  have hconv := bpz_tendstoInMeasure_const_mul_of_tendsto (P := P)
    tendsto_one_div_add_atTop_nhds_zero_nat (f := fun _ => W) (f₀ := W)
    (fun _ => hW.aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_ae (fun _ => hW.aestronglyMeasurable)
      (Eventually.of_forall fun _ => tendsto_const_nhds))
  rw [tendstoInMeasure_iff_norm] at hconv
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 (hconv s hs)) t ht).exists
  refine ⟨k, le_trans (measure_mono fun ω hω => ?_) hk⟩
  simp only [Set.mem_ofPred_eq, zero_mul, sub_zero, Real.norm_eq_abs] at hω ⊢
  exact hω

namespace BPZWeakConv

/-- **Double integrals under weak convergence in probability.** Bounded kernels `H n` supported
in a ball, converging uniformly away from the diagonal to a kernel `H₀` that is uniformly
continuous in the first variable away from the diagonal, have double integrals converging in
probability, provided the limit measure has no atoms. -/
theorem tendstoInMeasure_double [IsProbabilityMeasure P] (hμ : BPZWeakConv P μ μ₀)
    (hatom : ∀ᵐ ω ∂P, ∀ x, μ₀ ω {x} = 0)
    (H : ℕ → ℂ → ℂ → ℝ) (H₀ : ℂ → ℂ → ℝ)
    (hHm : ∀ n, Measurable (Function.uncurry (H n))) (hH₀m : Measurable (Function.uncurry H₀))
    {C R : ℝ} (hR : 0 ≤ R) (hbd : ∀ n x y, |H n x y| ≤ C) (hbd₀ : ∀ x y, |H₀ x y| ≤ C)
    (hsupp : ∀ n x y, (R < ‖x‖ ∨ R < ‖y‖) → H n x y = 0)
    (hsupp₀ : ∀ x y, (R < ‖x‖ ∨ R < ‖y‖) → H₀ x y = 0)
    (hcont : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x x' y, η ≤ ‖x - y‖ →
      ‖x - x'‖ ≤ δ → |H₀ x y - H₀ x' y| ≤ ε)
    (hunif : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x y, η ≤ ‖x - y‖ →
      |H n x y - H₀ x y| ≤ ε) :
    TendstoInMeasure P (fun n ω => ∫ x, ∫ y, H n x y ∂μ n ω ∂μ n ω) atTop
      (fun ω => ∫ x, ∫ y, H₀ x y ∂μ₀ ω ∂μ₀ ω) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbd₀ 0 0)
  set ρ₂ : ℝ := 2 * R + 1 with hρ₂
  set ρ₃ : ℝ := 2 * ρ₂ + 1 with hρ₃
  have hρ₂0 : 0 ≤ ρ₂ := by positivity
  -- the near-diagonal masses of the limit tend to zero in measure
  set ND : ℕ → Ω → ℝ := fun k ω => bpzNearDiag ρ₃ (1 / (k + 1)) (μ₀ ω) with hND
  have hNDm : ∀ k, Measurable (ND k) := fun k =>
    bpz_measurable_double_integral hμ.meas₀ hμ.fin₀ hμ.meas₀ hμ.fin₀ _
      (measurable_bpzNearKernel _ _)
  have hNDconv : TendstoInMeasure P ND atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun k => (hNDm k).aestronglyMeasurable) ?_
    filter_upwards [hatom] with ω hω
    have := hμ.fin₀ ω
    exact tendsto_bpzNearDiag_zero _ hω ρ₃
  set Wv : Ω → ℝ := fun ω => (μ₀ ω).real (Metric.closedBall 0 ρ₃) with hWv
  have hWm : Measurable Wv :=
    ((Measure.measurable_coe measurableSet_closedBall).comp hμ.meas₀).ennreal_toReal
  refine bpz_tendstoInMeasure_of_approx fun ε hε => ?_
  set C' : ℝ := C + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  -- choose the near-diagonal width
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, P {ω | ε / (8 * C') ≤ ND k₁ ω} ≤ ENNReal.ofReal (ε / 4) := by
    rw [tendstoInMeasure_iff_norm] at hNDconv
    have h := (ENNReal.tendsto_nhds_zero.1 (hNDconv (ε / (8 * C')) (by positivity)))
      (ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.2 (by positivity))
    obtain ⟨k, hk⟩ := h.exists
    refine ⟨k, le_trans (measure_mono fun ω hω => ?_) hk⟩
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    exact hω.trans (le_abs_self _)
  -- choose the uniform tolerance
  obtain ⟨k₂, hk₂⟩ := bpz_exists_scale_small (P := P) (hWm.mul hWm) (s := ε / 8) (by positivity)
    (t := ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.2 (by positivity))
  set t : ℝ := 1 / (k₁ + 1) with ht
  have ht0 : 0 < t := by positivity
  set η : ℝ := t / 2 with hη
  have hη0 : 0 < η := by positivity
  set ε₁ : ℝ := 1 / (k₂ + 1) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hcδ⟩ := hcont η hη0 ε₁ hε₁0
  set h : ℝ := min (min (η / 4) (1 / 4)) (δ / 2) with hhdef
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hhη : h ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hhδ : 2 * h ≤ δ := by have := min_le_right (min (η / 4) (1 / 4)) (δ / 2); linarith
  set S := bpzGridBox ⌈R / h⌉₊ with hS
  set S' := bpzGridBox ⌈ρ₂ / h⌉₊ with hS'
  set c := bpzGridCorner h with hc
  set cell : ℤ × ℤ → Set ℂ := fun i => bpzGridIdx h ⁻¹' {i} with hcell
  have hcellm : ∀ i, MeasurableSet (cell i) := measurableSet_bpzGridCell h
  -- the approximating grid sums
  set A : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ S, (μ n ω).real (cell i) * ∫ y, H₀ (c i) y ∂μ n ω
    with hA
  set A₀ : Ω → ℝ := fun ω => ∑ i ∈ S, (μ₀ ω).real (cell i) * ∫ y, H₀ (c i) y ∂μ₀ ω with hA₀
  have hslice : ∀ i, Measurable (H₀ (c i)) := fun i =>
    hH₀m.comp (measurable_const.prodMk measurable_id)
  have hAconv : TendstoInMeasure P A atTop A₀ := by
    have h := hμ.conv_sum_mul S (fun i => (cell i).indicator 1) (fun i => H₀ (c i))
      (fun i => measurable_one.indicator (hcellm i)) hslice (fun _ => max 1 C)
      (fun i => max (‖c i‖ + 2 * h) R)
      (fun i x => (bpz_indicator_one_abs_le _ x).trans (le_max_left _ _))
      (fun i x => (hbd₀ _ x).trans (le_max_right _ _))
      (fun i x hx => bpz_indicator_one_eq_zero_of_subset (bpzGrid_cell_subset h hh0 i) x
        (lt_of_le_of_lt (le_max_left _ _) hx))
      (fun i x hx => hsupp₀ _ x (Or.inr (lt_of_le_of_lt (le_max_right _ _) hx)))
    simp only [integral_indicator_one (hcellm _)] at h
    exact h
  -- the near-diagonal grid sums
  set G : ℕ → Ω → ℝ := fun n ω =>
    ∑ i ∈ S', (μ n ω).real (cell i) * (μ n ω).real (Metric.ball (c i) (η + 2 * h)) with hG
  set G₀ : Ω → ℝ := fun ω =>
    ∑ i ∈ S', (μ₀ ω).real (cell i) * (μ₀ ω).real (Metric.ball (c i) (η + 2 * h)) with hG₀
  have hGconv : TendstoInMeasure P G atTop G₀ := by
    have h := hμ.conv_sum_mul S' (fun i => (cell i).indicator 1)
      (fun i => (Metric.ball (c i) (η + 2 * h)).indicator 1)
      (fun i => measurable_one.indicator (hcellm i))
      (fun i => measurable_one.indicator measurableSet_ball) (fun _ => 1)
      (fun i => max (‖c i‖ + 2 * h) (‖c i‖ + |η + 2 * h|))
      (fun i => bpz_indicator_one_abs_le _) (fun i => bpz_indicator_one_abs_le _)
      (fun i x hx => bpz_indicator_one_eq_zero_of_subset (bpzGrid_cell_subset h hh0 i) x
        (lt_of_le_of_lt (le_max_left _ _) hx))
      (fun i x hx => bpz_indicator_one_eq_zero_of_subset (bpz_ball_subset_closedBall _ _) x
        (lt_of_le_of_lt (le_max_right _ _) hx))
    simp only [integral_indicator_one (hcellm _), integral_indicator_one measurableSet_ball] at h
    exact h
  have hmassm : ∀ (s : Set ℂ), MeasurableSet s → ∀ n, Measurable fun ω => (μ n ω).real s :=
    fun s hs n => ((Measure.measurable_coe hs).comp (hμ.meas n)).ennreal_toReal
  have hGm : ∀ n, Measurable (G n) := fun n => Finset.measurable_sum _ fun i _ =>
    (hmassm _ (hcellm i) n).mul (hmassm _ measurableSet_ball n)
  -- the error bounds
  set B₂ : Set ℂ := Metric.closedBall 0 ρ₂
  set B : Set ℂ := Metric.closedBall 0 R
  set Bn : ℕ → Ω → ℝ := fun n ω =>
    2 * ε₁ * ((μ n ω).real B₂ * (μ n ω).real B) + 2 * C * G n ω with hBn
  set B₀ : Ω → ℝ := fun ω => 2 * ε₁ * ((μ₀ ω).real B₂ * (μ₀ ω).real B) + 2 * C * G₀ ω
    with hB₀
  have hBconv : TendstoInMeasure P Bn atTop B₀ := by
    have hm1 : ∀ n, Measurable fun ω => (μ n ω).real B₂ * (μ n ω).real B := fun n =>
      (hmassm _ measurableSet_closedBall n).mul (hmassm _ measurableSet_closedBall n)
    have h1 : TendstoInMeasure P (fun n ω => (μ n ω).real B₂ * (μ n ω).real B) atTop
        (fun ω => (μ₀ ω).real B₂ * (μ₀ ω).real B) := by
      have h := hμ.conv_sum_mul {()} (fun _ => B₂.indicator 1) (fun _ => B.indicator 1)
        (fun _ => measurable_one.indicator measurableSet_closedBall)
        (fun _ => measurable_one.indicator measurableSet_closedBall) (fun _ => 1)
        (fun _ => max ρ₂ R) (fun _ x => bpz_indicator_one_abs_le _ x)
        (fun _ x => bpz_indicator_one_abs_le _ x)
        (fun _ x hx => bpz_indicator_one_eq_zero_of_subset subset_rfl x
          (lt_of_le_of_lt (le_max_left _ _) hx))
        (fun _ x hx => bpz_indicator_one_eq_zero_of_subset subset_rfl x
          (lt_of_le_of_lt (le_max_right _ _) hx))
      have hB₂m : MeasurableSet B₂ := measurableSet_closedBall
      have hBm : MeasurableSet B := measurableSet_closedBall
      simp only [Finset.sum_singleton, integral_indicator_one hB₂m, integral_indicator_one hBm] at h
      exact h
    exact bpz_tendstoInMeasure_add
      (fun n => ((hm1 n).const_mul _).aestronglyMeasurable)
      (fun n => ((hGm n).const_mul _).aestronglyMeasurable)
      (bpz_tendstoInMeasure_const_mul_of_tendsto tendsto_const_nhds
        (fun n => (hm1 n).aestronglyMeasurable) h1)
      (bpz_tendstoInMeasure_const_mul_of_tendsto tendsto_const_nhds
        (fun n => (hGm n).aestronglyMeasurable) hGconv)
  -- the limit bound in terms of the chosen small quantities
  have hB₀le : ∀ ω, B₀ ω ≤ 2 * (ε₁ * (Wv ω * Wv ω)) + 2 * C * ND k₁ ω := by
    intro ω
    have := hμ.fin₀ ω
    have hsub2 : B₂ ⊆ Metric.closedBall 0 ρ₃ :=
      Metric.closedBall_subset_closedBall (by linarith)
    have hsub : B ⊆ Metric.closedBall 0 ρ₃ :=
      Metric.closedBall_subset_closedBall (by linarith)
    have hm2 : (μ₀ ω).real B₂ * (μ₀ ω).real B ≤ Wv ω * Wv ω :=
      mul_le_mul (measureReal_mono hsub2) (measureReal_mono hsub) measureReal_nonneg
        measureReal_nonneg
    have hgrid : G₀ ω ≤ ND k₁ ω := by
      have h1 := grid_le_bpzNearDiag (μ₀ ω) (t := η) (N := ⌈ρ₂ / h⌉₊) hh0
        (ρ := ρ₃) (bpzGrid_box_radius hρ₂0 hh0 hh1)
      have h2 : bpzNearDiag ρ₃ (η + 4 * h) (μ₀ ω) ≤ bpzNearDiag ρ₃ t (μ₀ ω) :=
        bpzNearDiag_mono le_rfl (by linarith) _
      exact h1.trans h2
    simp only [hB₀]
    have h1 := mul_le_mul_of_nonneg_left hgrid (mul_nonneg zero_le_two hC)
    have h2 := mul_le_mul_of_nonneg_left hm2 (mul_nonneg zero_le_two hε₁0.le)
    linarith only [h1, h2]
  -- the probability bound on the limit
  have hP₀ : P {ω | ε / 2 ≤ 2 * (ε₁ * (Wv ω * Wv ω)) + 2 * C * ND k₁ ω} ≤
      ENNReal.ofReal (ε / 2) := by
    have hsub : {ω | ε / 2 ≤ 2 * (ε₁ * (Wv ω * Wv ω)) + 2 * C * ND k₁ ω} ⊆
        {ω | ε / 8 ≤ |ε₁ * (Wv ω * Wv ω)|} ∪ {ω | ε / (8 * C') ≤ ND k₁ ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      have hND0 : 0 ≤ ND k₁ ω := by
        have := hμ.fin₀ ω; exact bpzNearDiag_nonneg _ _ _
      have h1' : ε₁ * (Wv ω * Wv ω) < ε / 8 := lt_of_le_of_lt (le_abs_self _) h1
      have h2' : 2 * C * ND k₁ ω < ε / 4 := by
        have : C * ND k₁ ω ≤ C' * ND k₁ ω := mul_le_mul_of_nonneg_right (by linarith) hND0
        have h3 : C' * ND k₁ ω < C' * (ε / (8 * C')) := mul_lt_mul_of_pos_left h2 hC'0
        have h4 : C' * (ε / (8 * C')) = ε / 8 := by field_simp
        linarith
      linarith
    refine le_trans (measure_mono hsub) ?_
    refine le_trans (measure_union_le _ _) ?_
    refine le_of_le_of_eq (add_le_add hk₂ hk₁) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  refine ⟨A, A₀, hAconv, ?_, ?_⟩
  · -- the sequence side
    obtain ⟨n₀, hn₀⟩ := (hunif η hη0 ε₁ hε₁0).exists_forall_of_atTop
    set E : ℕ → Ω → ℝ := fun n ω => if n₀ ≤ n then
      (∫ x, ∫ y, H n x y ∂μ n ω ∂μ n ω) - A n ω else 0 with hE
    have hEB : ∀ n, ∀ᵐ ω ∂P, |E n ω| ≤ Bn n ω := by
      intro n
      refine Eventually.of_forall fun ω => ?_
      have := hμ.fin n ω
      have hBn0 : 0 ≤ Bn n ω := by
        have h1 : 0 ≤ G n ω := Finset.sum_nonneg fun i _ =>
          mul_nonneg measureReal_nonneg measureReal_nonneg
        simp only [hBn]
        have : 0 ≤ (μ n ω).real B₂ * (μ n ω).real B :=
          mul_nonneg measureReal_nonneg measureReal_nonneg
        exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two hε₁0.le) this)
          (mul_nonneg (mul_nonneg zero_le_two hC) h1)
      simp only [hE]
      split_ifs with hn
      · have herr := bpz_double_grid_error (μ n ω) (H n) H₀ (hHm n) hH₀m hR hh0 hh1 hhδ
          hε₁0.le (hbd n) hbd₀ (hsupp n) hsupp₀ (hn₀ n hn) hcδ
        have hnd := bpzNearDiag_le_grid (μ n ω) (ρ := ρ₂) (t := η) hh0
        refine le_trans herr ?_
        bound
      · simpa using hBn0
    have hfin := bpz_eventually_measure_le_of_le_tendstoInMeasure hBconv hEB hε
      (lt_of_le_of_lt ((measure_mono fun ω hω => by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact hω.trans (hB₀le ω)).trans hP₀)
        (ENNReal.ofReal_lt_ofReal_iff hε |>.2 (by linarith)))
    filter_upwards [hfin, eventually_ge_atTop n₀] with n hn hn'
    simp only [hE, ite_eq_left hn'] at hn
    exact hn
  · -- the limit side
    have hle : ∀ ω, |(∫ x, ∫ y, H₀ x y ∂μ₀ ω ∂μ₀ ω) - A₀ ω| ≤
        2 * (ε₁ * (Wv ω * Wv ω)) + 2 * C * ND k₁ ω := by
      intro ω
      have := hμ.fin₀ ω
      have herr := bpz_double_grid_error (μ₀ ω) H₀ H₀ hH₀m hH₀m hR hh0 hh1 hhδ hε₁0.le hbd₀ hbd₀
        hsupp₀ hsupp₀ (fun x y _ => by simpa using hε₁0.le) hcδ
      have hnd : bpzNearDiag ρ₂ η (μ₀ ω) ≤ ND k₁ ω :=
        bpzNearDiag_mono (by linarith) (by linarith) _
      have hsub2 : B₂ ⊆ Metric.closedBall 0 ρ₃ :=
        Metric.closedBall_subset_closedBall (by linarith)
      have hsub : B ⊆ Metric.closedBall 0 ρ₃ :=
        Metric.closedBall_subset_closedBall (by linarith)
      have hm2 : (μ₀ ω).real B₂ * (μ₀ ω).real B ≤ Wv ω * Wv ω :=
        mul_le_mul (measureReal_mono hsub2) (measureReal_mono hsub) measureReal_nonneg
          measureReal_nonneg
      refine le_trans herr ?_
      have h1 := mul_le_mul_of_nonneg_left hnd (mul_nonneg zero_le_two hC)
      have h2 := mul_le_mul_of_nonneg_left hm2 (mul_nonneg zero_le_two hε₁0.le)
      linarith
    calc _
        ≤ P {ω | ε / 2 ≤ 2 * (ε₁ * (Wv ω * Wv ω)) + 2 * C * ND k₁ ω} :=
          measure_mono fun ω hω => by
            simp only [Set.mem_ofPred_eq] at hω ⊢
            linarith [hle ω]
      _ ≤ ENNReal.ofReal (ε / 2) := hP₀
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

end BPZWeakConv

end DOZZ.Proofs

end

section

/-! # Random test functions under weak convergence in probability

If `μ n → μ₀` weakly in probability, then `∫ g_n(ω, x) dμ_n(x) → ∫ g₀(ω, x) dμ₀(x)` in probability
for random test functions supported in a fixed ball, equicontinuous in `x` with a modulus scaled
by a finite random variable `V`, and converging uniformly in the same scale. This handles
integrands that depend on the sample through another random measure, such as
`x ↦ ∫ A(x, y) dν(y)`. The proof compares with grid sums `∑ μ(Q_i) g₀(c_i)`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

/-- Pathwise error of the grid approximation of a single integral. -/
theorem bpz_single_grid_error (m : Measure ℂ) [IsFiniteMeasure m] (G G₀ : ℂ → ℝ)
    (hGm : Measurable G) {R δ h ε₁ V : ℝ} (hR : 0 ≤ R) (hh : 0 < h) (hh1 : h ≤ 1 / 4)
    (hhδ : 2 * h ≤ δ) (hε₁ : 0 ≤ ε₁) (hV : 0 ≤ V) (hGb : ∀ x, |G x| ≤ V)
    (hG₀b : ∀ x, |G₀ x| ≤ V)
    (hGs : ∀ x, R < ‖x‖ → G x = 0) (hGG : ∀ x, |G x - G₀ x| ≤ ε₁ * V)
    (hcδ : ∀ x x', ‖x - x'‖ ≤ δ → |G₀ x - G₀ x'| ≤ ε₁ * V) :
    |∫ x, G x ∂m - ∑ i ∈ bpzGridBox ⌈R / h⌉₊,
        m.real (bpzGridIdx h ⁻¹' {i}) * G₀ (bpzGridCorner h i)| ≤
      2 * ε₁ * V * m.real (Metric.closedBall 0 (2 * R + 1)) := by
  set S := bpzGridBox ⌈R / h⌉₊ with hS
  rw [← integral_bpzGrid_step h S (fun i => G₀ (bpzGridCorner h i))]
  set st : ℂ → ℝ := fun x =>
    if bpzGridIdx h x ∈ S then G₀ (bpzGridCorner h (bpzGridIdx h x)) else 0 with hst
  have hstb : ∀ x, |st x| ≤ V := by
    intro x
    simp only [hst]
    split_ifs
    · exact hG₀b _
    · simpa using hV
  set B₂ : Set ℂ := Metric.closedBall 0 (2 * R + 1)
  have hpt : ∀ x, |G x - st x| ≤ 2 * ε₁ * V * B₂.indicator 1 x := by
    intro x
    by_cases hxS : bpzGridIdx h x ∈ S
    · have hi : B₂.indicator (1 : ℂ → ℝ) x = 1 := Set.indicator_of_mem (by simpa [B₂] using (norm_le_of_bpzGridIdx_mem_box hh hxS).trans (bpzGrid_box_radius hR hh hh1)) _
      have hst' : st x = G₀ (bpzGridCorner h (bpzGridIdx h x)) := ite_eq_left hxS
      have hxc :=
        (norm_sub_bpzGridCorner_le hh x).trans hhδ
      rw [hi, hst', mul_one]
      grind
    · have hst' : st x = 0 := ite_eq_right hxS
      rw [hGs x (by
        by_contra hcon
        push Not at hcon
        exact hxS (bpzGridIdx_mem_box hh hcon)), hst', sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  rw [← integral_sub (integrable_of_bdd_finite hGm hGb) (integrable_of_bdd_finite (measurable_bpzGrid_step h S (fun i => G₀ (bpzGridCorner h i))) hstb),
    ← Real.norm_eq_abs, ← integral_indicator_one measurableSet_closedBall,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((((integrable_const (1 : ℝ)).indicator measurableSet_closedBall).const_mul
      (2 * ε₁ * V))) (Eventually.of_forall fun x => ?_)
  exact hpt x

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : ℕ → Ω → Measure ℂ}
  {μ₀ : Ω → Measure ℂ}

namespace BPZWeakConv

/-- Integrals of jointly measurable random integrands against a measurable family of finite
measures are measurable. -/
theorem measurable_integral_random {m : Ω → Measure ℂ} (hm : Measurable m)
    (hmfin : ∀ ω, IsFiniteMeasure (m ω)) {g : Ω → ℂ → ℝ}
    (hg : Measurable (fun p : Ω × ℂ => g p.1 p.2)) :
    Measurable (fun ω => ∫ x, g ω x ∂m ω) :=
  (measurable_integral_finite_family m hm hmfin g hg).comp (measurable_id.prodMk measurable_id)

/-- **Random test functions under weak convergence in probability.** -/
theorem tendstoInMeasure_random_test [IsProbabilityMeasure P] (hμ : BPZWeakConv P μ μ₀)
    (g : ℕ → Ω → ℂ → ℝ) (g₀ : Ω → ℂ → ℝ)
    (hgm : ∀ n, Measurable (fun p : Ω × ℂ => g n p.1 p.2))
    (hg₀m : Measurable (fun p : Ω × ℂ => g₀ p.1 p.2))
    {R : ℝ} (hR : 0 ≤ R) {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ ω, 0 ≤ V ω)
    (hgb : ∀ n, ∀ᵐ ω ∂P, ∀ x, |g n ω x| ≤ V ω) (hg₀b : ∀ᵐ ω ∂P, ∀ x, |g₀ ω x| ≤ V ω)
    (hsupp : ∀ n ω x, R < ‖x‖ → g n ω x = 0) (hsupp₀ : ∀ ω x, R < ‖x‖ → g₀ ω x = 0)
    (hcont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ ω ∂P, ∀ x x', ‖x - x'‖ ≤ δ →
      |g₀ ω x - g₀ ω x'| ≤ ε * V ω)
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∀ x, |g n ω x - g₀ ω x| ≤ ε * V ω) :
    TendstoInMeasure P (fun n ω => ∫ x, g n ω x ∂μ n ω) atTop
      (fun ω => ∫ x, g₀ ω x ∂μ₀ ω) := by
  set B₂ : Set ℂ := Metric.closedBall 0 (2 * R + 1) with hB₂
  have hB₂m : MeasurableSet B₂ := measurableSet_closedBall
  have hmassm : ∀ (s : Set ℂ), MeasurableSet s → ∀ n, Measurable fun ω => (μ n ω).real s :=
    fun s hs n => ((Measure.measurable_coe hs).comp (hμ.meas n)).ennreal_toReal
  have hmassm₀ : ∀ (s : Set ℂ), MeasurableSet s → Measurable fun ω => (μ₀ ω).real s :=
    fun s hs => ((Measure.measurable_coe hs).comp hμ.meas₀).ennreal_toReal
  have hg₀pt : ∀ x, Measurable fun ω => g₀ ω x := fun x =>
    hg₀m.comp (measurable_id.prodMk measurable_const)
  refine bpz_tendstoInMeasure_of_approx fun ε hε => ?_
  have hWm : Measurable (fun ω => V ω * (μ₀ ω).real B₂) := hVm.mul (hmassm₀ B₂ hB₂m)
  obtain ⟨k, hk⟩ := bpz_exists_scale_small (P := P) hWm
    (s := ε / 4) (by positivity) (t := ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  set ε₁ : ℝ := 1 / (k + 1) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hcδ⟩ := hcont ε₁ hε₁0
  set h : ℝ := min (1 / 4) (δ / 2) with hhdef
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 / 4 := min_le_left _ _
  have hhδ : 2 * h ≤ δ := by have := min_le_right (1 / 4 : ℝ) (δ / 2); linarith
  set S := bpzGridBox ⌈R / h⌉₊ with hS
  set c := bpzGridCorner h with hc
  set cell : ℤ × ℤ → Set ℂ := fun i => bpzGridIdx h ⁻¹' {i} with hcell
  have hcellm : ∀ i, MeasurableSet (cell i) := measurableSet_bpzGridCell h
  set A : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ S, (μ n ω).real (cell i) * g₀ ω (c i) with hA
  set A₀ : Ω → ℝ := fun ω => ∑ i ∈ S, (μ₀ ω).real (cell i) * g₀ ω (c i) with hA₀
  have hAconv : TendstoInMeasure P A atTop A₀ := by
    refine bpz_tendstoInMeasure_finset_sum S
      (fun i n => ((hmassm _ (hcellm i) n).mul (hg₀pt (c i))).aestronglyMeasurable)
      fun i _ => ?_
    refine bpz_tendstoInMeasure_mul (fun n => (hmassm _ (hcellm i) n).aestronglyMeasurable)
      (fun _ => (hg₀pt (c i)).aestronglyMeasurable) ?_
      (tendstoInMeasure_of_tendsto_ae (fun _ => (hg₀pt (c i)).aestronglyMeasurable)
        (Eventually.of_forall fun _ => tendsto_const_nhds))
    have h := hμ.conv ((cell i).indicator 1) (measurable_one.indicator (hcellm i)) 1
      (‖c i‖ + 2 * h) (fun x => bpz_indicator_one_abs_le _ x)
      (fun x hx => bpz_indicator_one_eq_zero_of_subset (bpzGrid_cell_subset h hh0 i) x hx)
    simp only [integral_indicator_one (hcellm i)] at h
    exact h
  set Bn : ℕ → Ω → ℝ := fun n ω => 2 * ε₁ * V ω * (μ n ω).real B₂ with hBn
  set B₀ : Ω → ℝ := fun ω => 2 * ε₁ * V ω * (μ₀ ω).real B₂ with hB₀
  have hBconv : TendstoInMeasure P Bn atTop B₀ := by
    exact bpz_tendstoInMeasure_mul (fun _ => (hVm.const_mul _).aestronglyMeasurable)
      (fun n => (hmassm _ hB₂m n).aestronglyMeasurable) (tendstoInMeasure_of_tendsto_ae (fun _ => (hVm.const_mul _).aestronglyMeasurable)
        (Eventually.of_forall fun _ => tendsto_const_nhds)) (by
        have h := hμ.conv (B₂.indicator 1) (measurable_one.indicator hB₂m) 1 (2 * R + 1)
          (fun x => bpz_indicator_one_abs_le _ x)
          (fun x hx => bpz_indicator_one_eq_zero_of_subset subset_rfl x hx)
        simp only [integral_indicator_one hB₂m] at h
        exact h)
  have hP₀ : P {ω | ε / 2 ≤ B₀ ω} ≤ ENNReal.ofReal (ε / 2) := by
    refine le_trans (measure_mono fun ω hω => ?_) hk
    simp only [Set.mem_ofPred_eq, hB₀] at hω ⊢
    have hpos : 0 ≤ ε₁ * (V ω * (μ₀ ω).real B₂) :=
      mul_nonneg hε₁0.le (mul_nonneg (hV0 ω) measureReal_nonneg)
    rw [abs_of_nonneg hpos]
    linarith
  refine ⟨A, A₀, hAconv, ?_, ?_⟩
  · obtain ⟨n₀, hn₀⟩ := (hunif ε₁ hε₁0).exists_forall_of_atTop
    set E : ℕ → Ω → ℝ := fun n ω => if n₀ ≤ n then (∫ x, g n ω x ∂μ n ω) - A n ω else 0
      with hE
    have hEB : ∀ n, ∀ᵐ ω ∂P, |E n ω| ≤ Bn n ω := by
      intro n
      have hBn0 : ∀ ω, 0 ≤ Bn n ω := fun ω => by
        bound
      by_cases hn : n₀ ≤ n
      · filter_upwards [hgb n, hg₀b, hcδ, hn₀ n hn] with ω h1 h2 h3 h4
        have := hμ.fin n ω
        simp only [hE, ite_eq_left hn]
        exact bpz_single_grid_error (μ n ω) (g n ω) (g₀ ω)
          ((hgm n).comp (measurable_const.prodMk measurable_id)) hR hh0 hh1 hhδ hε₁0.le
          (hV0 ω) h1 h2 (hsupp n ω) h4 h3
      · refine Eventually.of_forall fun ω => ?_
        simp only [hE, ite_eq_right hn, abs_zero]
        exact hBn0 ω
    have hfin := bpz_eventually_measure_le_of_le_tendstoInMeasure hBconv hEB hε
      (lt_of_le_of_lt hP₀ ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)))
    filter_upwards [hfin, eventually_ge_atTop n₀] with n hn hn'
    simp only [hE, ite_eq_left hn'] at hn
    exact hn
  · have hle : ∀ᵐ ω ∂P, |(∫ x, g₀ ω x ∂μ₀ ω) - A₀ ω| ≤ B₀ ω := by
      filter_upwards [hg₀b, hcδ] with ω h2 h3
      have := hμ.fin₀ ω
      have := bpz_single_grid_error (μ₀ ω) (g₀ ω) (g₀ ω)
        (hg₀m.comp (measurable_const.prodMk measurable_id)) hR hh0 hh1 hhδ hε₁0.le (hV0 ω)
        h2 h2 (hsupp₀ ω)
        (fun x => by rw [sub_self, abs_zero]; bound) h3
      simpa [hB₀] using this
    calc _
        ≤ P {ω | ε / 2 ≤ B₀ ω} := measure_mono_ae (hle.mono fun ω hω hεω => by
          simp only [Set.mem_ofPred_eq] at hεω ⊢
          linarith)
      _ ≤ ENNReal.ofReal (ε / 2) := hP₀
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

end BPZWeakConv

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # The chaos measure has no atoms

The mass of the dyadic square of generation `k` containing `u` is a jointly measurable function
of the root `u` and the measure, and it decreases to the atom at `u` for a finite measure. Rooting
at `u` keeps the atom at `u` zero, because the chaos has no atom at a fixed point and the rooted
measure is finite. The rooted identity then shows that `∫ M{u} dM(u) = 0` almost surely, so the
chaos measure has almost surely no atoms at all. -/

/-- The mass of the dyadic grid square of generation `k` containing `x`. -/
def bpzDyadicMass (k : ℕ) (m : Measure ℂ) (x : ℂ) : ℝ≥0∞ :=
  m (bpzGridIdx ((2 ^ k)⁻¹) ⁻¹' {bpzGridIdx ((2 ^ k)⁻¹) x})

theorem measurable_bpzDyadicMass (k : ℕ) :
    Measurable (fun p : Measure ℂ × ℂ => bpzDyadicMass k p.1 p.2) := by
  set h : ℝ := (2 ^ k)⁻¹
  have hF : Measurable (fun q : (ℤ × ℤ) × Measure ℂ => q.2 (bpzGridIdx h ⁻¹' {q.1})) :=
    measurable_from_prod_countable_right fun i =>
      Measure.measurable_coe (measurableSet_bpzGridCell h i)
  exact hF.comp (((measurable_bpzGridIdx h).comp measurable_snd).prodMk measurable_fst)

theorem bpzDyadic_cell_subset_ball (k : ℕ) (x : ℂ) :
    bpzGridIdx ((2 ^ k)⁻¹) ⁻¹' {bpzGridIdx ((2 ^ k)⁻¹) x} ⊆
      Metric.closedBall x (4 * (2 ^ k)⁻¹) := by
  intro y hy
  set h : ℝ := (2 ^ k)⁻¹ with hhdef
  have hh : 0 < h := by positivity
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  set c := bpzGridCorner h (bpzGridIdx h x)
  have h1 := norm_sub_bpzGridCorner_le hh y
  rw [hy] at h1
  trans ‖y - c‖ + ‖x - c‖
  · refine le_of_eq_of_le ?_ (norm_sub_le _ _)
    ring_nf
  refine le_of_le_of_eq (add_le_add h1 (norm_sub_bpzGridCorner_le hh x)) ?_
  ring

theorem le_bpzDyadicMass (k : ℕ) (m : Measure ℂ) (x : ℂ) : m {x} ≤ bpzDyadicMass k m x :=
  measure_mono (Set.singleton_subset_iff.mpr (by simp))

theorem iInter_closedBall_four_mul_inv_pow (x : ℂ) :
    ⋂ k : ℕ, Metric.closedBall x (4 * (2 ^ k)⁻¹) = {x} := by
  ext y
  simp only [Set.mem_iInter, Metric.mem_closedBall, Set.mem_singleton_iff]
  constructor
  · intro hy
    by_contra hne
    have hpos := dist_pos.mpr hne
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < dist y x / 4 by positivity)
      (show (1 / 2) < 1 by norm_num)
    have := hy k
    rw [one_div, inv_pow] at hk
    linarith
  · rintro rfl k
    simp

/-- For a finite measure, the dyadic masses at a point decrease to the atom at the point. -/
theorem iInf_bpzDyadicMass_le (m : Measure ℂ) [IsFiniteMeasure m] (x : ℂ) :
    ⨅ k, bpzDyadicMass k m x ≤ m {x} := by
  rw [← iInter_closedBall_four_mul_inv_pow]
  refine le_of_le_of_eq (iInf_mono fun k => measure_mono (bpzDyadic_cell_subset_ball k x)) (Antitone.measure_iInter ?_ (fun _ => measurableSet_closedBall.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩).symm
  intro i j hij
  apply Metric.closedBall_subset_closedBall
  have : ((2 : ℝ) ^ j)⁻¹ ≤ (2 ^ i)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hij)
  linarith

/-- A measure for which almost every point is not an atom has no atoms. -/
theorem measure_singleton_eq_zero_of_ae {μ : Measure ℂ} (h : ∀ᵐ u ∂μ, μ {u} = 0) (x : ℂ) :
    μ {x} = 0 := by
  rw [ae_iff] at h
  by_contra hx
  exact hx (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans h.le)
    zero_le)

/-- The chaos measure almost surely has no atoms. -/
theorem gmc_noAtoms_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) :
    ∀ᵐ ω ∂P, ∀ x, M ω {x} = 0 := by
  set g : Measure ℂ → ℂ → ℝ≥0∞ := fun m u => ⨅ k, bpzDyadicMass k m u with hg
  have hgm :=
    Measurable.iInf measurable_bpzDyadicMass
  set H : ℂ → (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun u _ m => g m u with hH
  have hzero : ∀ u, ∫⁻ ω, H u (fun f => X ω f + γ * gffRootCovariance u f)
      (gmcRootedMeasure γ u (M ω)) ∂P = 0 := by
    intro u
    rw [lintegral_eq_zero_iff' ?_]
    · filter_upwards [equatorGFF_rooted_measure_finite P X hX γ hγ hγ2 M hM u,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM u] with ω hfin h0
      exact le_antisymm ((iInf_bpzDyadicMass_le _ u).trans (withDensity_absolutelyContinuous _ _ h0).le) zero_le
    · refine (hgm.comp (Measurable.prodMk ?_ measurable_const)).aemeasurable
      refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
      have heq : (fun ω => gmcRootedMeasure γ u (M ω) t) = (fun m =>
          ∫⁻ y, t.indicator (fun x => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x))) y
            ∂m) ∘ M := by
        funext ω
        simp [gmcRootedMeasure, withDensity_apply _ ht, lintegral_indicator ht]
      exact heq ▸ (Measure.measurable_lintegral ((measurable_gmcRootedDensity u).indicator ht)).comp
        hMm
  have hlhs : ∫⁻ ω, ∫⁻ u, g (M ω) u ∂M ω ∂P = 0 := by
    have h := equatorGFF_rooted_GMC_identity P X hX γ hγ hγ2 M hM H (hgm.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
    simp only [hH] at h hzero
    simp [h, hzero]
  filter_upwards [(lintegral_eq_zero_iff ((bpz_measurable_lintegral_finite_family M hMm hM.1 g hgm).comp
    (measurable_id.prodMk hMm))).mp hlhs] with ω hω
  refine measure_singleton_eq_zero_of_ae ?_
  filter_upwards [((lintegral_eq_zero_iff (hgm.comp (measurable_const.prodMk measurable_id))).mp hω)] with u hu
  exact le_antisymm ((le_iInf fun k => le_bpzDyadicMass k _ u).trans hu.le) zero_le

end DOZZ.Proofs

section

/-! # The cutoff chaos converges weakly in probability

Along integer cutoffs, the circle-average chaos converges to the limit chaos in `L¹` against every
bounded measurable test function with bounded support. Replacing the cutoff chaos by the zero
measure on the null event where its total mass is infinite gives a sequence of finite random
measures converging weakly in probability in the sense of `BPZWeakConv`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The cutoff chaos, replaced by the zero measure where its total mass is infinite. -/
def bpzCutChaos (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (ω : Ω) :
    Measure ℂ :=
  if regularizedGMC P Xc γ r ω Set.univ < ⊤ then regularizedGMC P Xc γ r ω else 0

theorem bpzCutChaos_isFiniteMeasure (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (ω : Ω) :
    IsFiniteMeasure (bpzCutChaos P Xc γ r ω) := by
  unfold bpzCutChaos
  split_ifs with h
  · exact ⟨h⟩
  · infer_instance

theorem measurable_bpzCutChaos (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) :
    Measurable (bpzCutChaos P Xc γ r) := by
  have hm := regularizedGMC_measurable P X hX Xc hXc γ r
  exact Measurable.ite (measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const) hm measurable_const

theorem bpzCutChaos_ae_eq (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) :
    ∀ᵐ ω ∂P, bpzCutChaos P Xc γ r ω = regularizedGMC P Xc γ r ω := by
  filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω
  exact ite_eq_left hω.measure_univ_lt_top

/-- The integer-cutoff chaos converges weakly in probability to the limit chaos. -/
theorem bpzWeakConv_gmc (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hMm : Measurable M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) :
    BPZWeakConv P (fun n => bpzCutChaos P Xc γ n) M where
  meas n := measurable_bpzCutChaos P X hX Xc hXc γ n
  meas₀ := hMm
  fin n ω := bpzCutChaos_isFiniteMeasure P Xc γ n ω
  fin₀ := hM.1
  conv f hf C R hfb hfs := by
    have hcongr : ∀ n : ℕ, (fun ω => ∫ x, f x ∂bpzCutChaos P Xc γ n ω) =ᵐ[P]
        fun ω => ∫ x, f x ∂regularizedGMC P Xc γ n ω := by
      intro n
      filter_upwards [bpzCutChaos_ae_eq P X hX Xc hXc γ n] with ω hω
      rw [hω]
    refine TendstoInMeasure.congr_left (fun n => (hcongr n).symm) ?_
    exact DOZZ.Assembly.tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P _ _
      (fun n => ((measurable_integral_measure hf).comp
        (regularizedGMC_measurable P X hX Xc hXc γ n)).aestronglyMeasurable)
      ((measurable_integral_measure hf).comp hMm).aestronglyMeasurable ((regularizedGMC_integral_l1_tendsto P X hX γ hγ hγ2 M hM Xc hXc f hf C hfb R
        (fun x hx => hfs x (by
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          exact hx))).comp tendsto_natCast_atTop_atTop)

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Symmetrization of the cutoff Ward identity

The right side of the cutoff Ward identity integrates `φ k₁ Ŷ_v` against the cutoff chaos, where
`Ŷ_v` integrates the kernel derivatives against the cutoff chaos (cutoff region) and the limit
chaos (far region). Since `Λ_r'` is odd, the cutoff-region double integral equals the double
integral of the antisymmetrized kernel `(φ(x)ρ(y) − φ(y)ρ(x)) k₁(x) k₁(y) Λ_r'(x − y)v / 2`,
which is bounded uniformly in the cutoff because `φ(x)ρ(y) − φ(y)ρ(x) = φ(x) − φ(y)` near the
diagonal. The far-region part is a test function of `x` built from the limit chaos. -/

/-- The antisymmetrized kernel `(φ(x)ρ(y) − φ(y)ρ(x)) k(x) k(y) L(x − y) / 2`. -/
def bpzSymKer (φ ρ k L : ℂ → ℝ) (x y : ℂ) : ℝ :=
  (φ x * ρ y - φ y * ρ x) * (k x * k y) * L (x - y) / 2

/-- The far-region test function `x ↦ ∫ (1 − ρ(y)) k₂(y) φ(x) k(x) L(x − y) dm(y)`. -/
def bpzMixTest (φ ρ k k₂ L : ℂ → ℝ) (m : Measure ℂ) (x : ℂ) : ℝ :=
  ∫ y, (1 - ρ y) * k₂ y * (φ x * k x * L (x - y)) ∂m

theorem measurable_bpzSymKer {φ ρ k L : ℂ → ℝ} (hφ : Measurable φ) (hρ : Measurable ρ)
    (hk : Measurable k) (hL : Measurable L) : Measurable (Function.uncurry (bpzSymKer φ ρ k L)) := by
  unfold bpzSymKer
  fun_prop

/-- Antisymmetrization of a double integral. -/
theorem bpz_integral_integral_symm {m : Measure ℂ} [SFinite m] {F : ℂ → ℂ → ℝ}
    (hF : Integrable (Function.uncurry F) (m.prod m)) :
    ∫ x, ∫ y, F x y ∂m ∂m = ∫ x, ∫ y, (F x y + F y x) / 2 ∂m ∂m := by
  have hF' : Integrable (fun p => F p.1 p.2) (m.prod m) := hF
  have hFs : Integrable (fun p => F p.2 p.1) (m.prod m) := hF.swap
  have hsum : Integrable (fun p => (F p.1 p.2 + F p.2 p.1) / 2) (m.prod m) :=
    (hF'.add hFs).div_const 2
  rw [← integral_prod _ hF',
    ← integral_prod _ hsum,
    integral_div, integral_add hF' hFs]
  have hswap : ∫ p : ℂ × ℂ, F p.2 p.1 ∂m.prod m = ∫ p : ℂ × ℂ, F p.1 p.2 ∂m.prod m :=
    integral_prod_swap (fun p : ℂ × ℂ => F p.1 p.2)
  rw [hswap]
  ring

theorem bpz_integrable_prod_of_bdd {m : Measure ℂ} [IsFiniteMeasure m] {F : ℂ → ℂ → ℝ}
    (hF : Measurable (Function.uncurry F)) {C : ℝ} (hC : ∀ x y, |F x y| ≤ C) :
    Integrable (Function.uncurry F) (m.prod m) :=
  Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall fun p => by
    exact hC _ _)

/-- The cutoff-region double integral equals the antisymmetrized one. -/
theorem bpz_integral_symKer {m : Measure ℂ} [IsFiniteMeasure m] {φ ρ k L : ℂ → ℝ}
    (hφ : Measurable φ) (hρ : Measurable ρ) (hk : Measurable k) (hL : Measurable L)
    (hodd : ∀ w, L (-w) = -L w) {C : ℝ}
    (hC : ∀ x y, |φ x * k x * (ρ y * k y) * L (x - y)| ≤ C) :
    ∫ x, ∫ y, φ x * k x * (ρ y * k y) * L (x - y) ∂m ∂m =
      ∫ x, ∫ y, bpzSymKer φ ρ k L x y ∂m ∂m := by
  have hFm : Measurable (Function.uncurry fun x y => φ x * k x * (ρ y * k y) * L (x - y)) :=
    (((hφ.comp measurable_fst).mul (hk.comp measurable_fst)).mul
      ((hρ.comp measurable_snd).mul (hk.comp measurable_snd))).mul
      (hL.comp (measurable_fst.sub measurable_snd))
  rw [bpz_integral_integral_symm (bpz_integrable_prod_of_bdd hFm hC)]
  congr 1
  funext x
  congr 1
  funext y
  unfold bpzSymKer
  rw [show y - x = -(x - y) by ring, hodd]
  ring

/-- **Pathwise symmetrization of the right side of the cutoff Ward identity.** -/
theorem bpz_cutoff_sym_identity {γ r : ℝ} {φ ρ k₁ k₂ : ℂ → ℝ} {m₁ m₂ : Measure ℂ}
    [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] (hφ : Measurable φ) (hρ : Measurable ρ) (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) {C₁ C₂ : ℝ} (hφk : ∀ x, |φ x * k₁ x| ≤ C₁)
    (hρk : ∀ y, |ρ y * k₁ y| ≤ C₂) (h₂ : Integrable (fun y => (1 - ρ y) * k₂ y) m₂) (v : ℂ) :
    ∫ x, φ x * k₁ x * bpzMixedDerivReal γ r ρ k₁ k₂ x v m₁ m₂ ∂m₁ =
      γ ^ 2 * (∫ x, ∫ y, bpzSymKer φ ρ k₁ (bpzLamDeriv r · v) x y ∂m₁ ∂m₁ +
        ∫ x, bpzMixTest φ ρ k₁ k₂ (bpzTruncLogDeriv r · v) m₂ x ∂m₁) := by
  set L : ℂ → ℝ := (bpzLamDeriv r · v) with hLdef
  set T : ℂ → ℝ := (bpzTruncLogDeriv r · v) with hTdef
  have hLm : Measurable L :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzLamDeriv r)
  have hTm : Measurable T :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzTruncLogDeriv r)
  have hLb : ∀ w, |L w| ≤ Real.exp r * ‖v‖ := fun w => ((bpzLamDeriv r w).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_bpzLamDeriv_le_exp r w) (norm_nonneg v))
  have hTb : ∀ w, |T w| ≤ Real.exp r * ‖v‖ := fun w => ((bpzTruncLogDeriv r w).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_bpzTruncLogDeriv_le r w).1 (norm_nonneg v))
  have hC₁ := (abs_nonneg _).trans (hφk 0)
  have hC₂ := (abs_nonneg _).trans (hρk 0)
  set Cb : ℝ := C₁ * C₂ * (Real.exp r * ‖v‖)
  have hFb : ∀ x y, |φ x * k₁ x * (ρ y * k₁ y) * L (x - y)| ≤ Cb := fun x y => by
    rw [abs_mul, abs_mul]
    bound
  have hFm :=
    (((hφ.comp measurable_fst).mul (hk₁.comp measurable_fst)).mul
      ((hρ.comp measurable_snd).mul (hk₁.comp measurable_snd))).mul
      (hLm.comp (measurable_fst.sub measurable_snd))
  -- pointwise decomposition
  have hpt : ∀ x, φ x * k₁ x * bpzMixedDerivReal γ r ρ k₁ k₂ x v m₁ m₂ =
      γ ^ 2 * ((∫ y, φ x * k₁ x * (ρ y * k₁ y) * L (x - y) ∂m₁) +
        bpzMixTest φ ρ k₁ k₂ T m₂ x) := by
    intro x
    simp [bpzMixedDerivReal, bpzMixTest, mul_add, ← integral_const_mul]
    congr 1
    · grind
    · grind
  simp_rw [hpt]
  have hI1 : Integrable (fun x => ∫ y, φ x * k₁ x * (ρ y * k₁ y) * L (x - y) ∂m₁) m₁ :=
    bpz_integrable_inner hFm hFb
  have hI2 : Integrable (bpzMixTest φ ρ k₁ k₂ T m₂) m₁ := by
    refine integrable_of_bdd_finite ((((measurable_const.sub (hρ.comp measurable_snd)).mul (hk₂.comp measurable_snd)).mul
      (((hφ.comp measurable_fst).mul (hk₁.comp measurable_fst)).mul
        (hTm.comp (measurable_fst.sub measurable_snd)))).stronglyMeasurable.integral_prod_right' (ν := m₂)).measurable (C := C₁ * (Real.exp r * ‖v‖) *
      ∫ y, |(1 - ρ y) * k₂ y| ∂m₂) fun x => ?_
    unfold bpzMixTest
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
      (h₂.abs.const_mul _) (Eventually.of_forall fun y => ?_)
    dsimp only
    have := mul_le_mul (hφk x) (hTb (x - y)) (abs_nonneg _) hC₁
    rw [Real.norm_eq_abs, abs_mul, abs_mul (φ x * k₁ x)]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left this (abs_nonneg _)) ?_
    ring
  rw [integral_const_mul, integral_add hI1 hI2,
    bpz_integral_symKer hφ hρ hk₁ hLm (fun w => by simp [hLdef, bpzLamDeriv_neg])
      hFb]

end DOZZ.Proofs
