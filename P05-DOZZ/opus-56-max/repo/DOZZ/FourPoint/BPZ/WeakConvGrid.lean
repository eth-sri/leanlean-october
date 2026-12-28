module

public import DOZZ.FourPoint.BPZ.WeakConv
public import DOZZ.FourPoint.BPZ.SoftUniform

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {m ν μ : Measure ℂ} [IsFiniteMeasure m] {R : ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
  {ρ t : ℝ} {g : ℂ → ℂ → ℝ} {x : ℂ} (hR : 0 ≤ R) {h C : ℝ} (hg : Measurable (Function.uncurry g))
  (hh : 0 < h) (hh1 : h ≤ 1 / 4)

include hg

theorem bpz_integrable_slice (hC : ∀ x y, |g x y| ≤ C) :
    Integrable (fun y => g x y) m :=
  integrable_of_bdd_finite (by fun_prop) (hC x)

theorem bpz_measurable_inner : Measurable  fun x => ∫ y, g x y ∂ν  :=
  (hg.stronglyMeasurable.integral_prod_right' ).measurable

theorem bpz_integrable_inner (hC : ∀ x y, |g x y| ≤ C) :
    Integrable (fun x => ∫ y, g x y ∂ν) m :=
  integrable_of_bdd_finite (bpz_measurable_inner hg) 
    (bpz_inner_integral_bdd hC)

omit hg

theorem bpzNearKernel_abs_le (ρ t : ℝ) (x y : ℂ) : |bpzNearKernel ρ t x y| ≤ 1 := by
  grind [bpzNearKernel_nonneg, bpzNearKernel_le_one]

theorem bpzNearDiag_eq :
    bpzNearDiag ρ t μ = ∫ x,  if ‖x‖ ≤ ρ then μ.real (Metric.ball x t) else 0  ∂μ := by
  unfold bpzNearDiag
  grind [integral_bpzNearKernel]

theorem iInter_ball_inv_succ :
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
theorem tendsto_bpzNearDiag_zero (hμ : ∀ x, μ {x} = 0) : Tendsto (fun k : ℕ => bpzNearDiag ρ (1 / (k + 1)) μ) atTop (𝓝 0) := by
  simp_rw [bpzNearDiag_eq]
  have hint := tendsto_integral_of_dominated_convergence (μ := μ)
    (fun _ : ℂ => μ.real Set.univ) (F := fun (k : ℕ) x =>
      if ‖x‖ ≤ ρ then μ.real (Metric.ball x (1 / ((k : ℝ) + 1))) else 0) (f := fun _ => 0)
    (fun k => ?_) (integrable_const _) (fun k => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall (by
      intro x
      by_cases hx : ‖x‖ ≤ ρ
      · simp only [hx, ↓reduceIte]
        have hanti : Antitone fun k : ℕ => Metric.ball x (1 / ((k : ℝ) + 1)) := by
          intro i j hij
          apply Metric.ball_subset_ball
          gcongr
        have h := tendsto_measure_iInter_atTop (μ := μ)
          (fun _ => measurableSet_ball.nullMeasurableSet) hanti (by simp)
        rw [iInter_ball_inv_succ, hμ x] at h
        exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
      simp [hx]))
  · simpa using hint
  · have hm := bpz_measurable_inner (ν := μ) (measurable_bpzNearKernel ρ (1 / ((k : ℝ) + 1)))
    rw [show (fun x => ∫ y, bpzNearKernel .. ∂μ) = fun x =>
        if ‖x‖ ≤ ρ then μ.real _ else 0 by funext x; exact integral_bpzNearKernel ..] at hm
    fun_prop
  · split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (Set.subset_univ _)
    simp

include hh

/-- The near-diagonal mass is bounded by a grid sum. -/
theorem bpzNearDiag_le_grid :
    bpzNearDiag ρ t μ ≤ ∑ i ∈ bpzGridBox ⌈ρ / h⌉₊, μ.real (bpzGridIdx h ⁻¹' {i}) *
      μ.real (Metric.ball (bpzGridCorner h i) (t + 2 * h)) := by
  rw [← integral_bpzGrid_step (h := h) ..,
    bpzNearDiag_eq]
  refine integral_mono (integrable_of_bdd_finite ?_ (C := μ.real Set.univ) ?_)
    (integrable_of_bdd_finite (measurable_bpzGrid_step (h := h) _ fun i => μ.real (Metric.ball (bpzGridCorner h i) (t + 2 * h))) (C := μ.real Set.univ) ?_)
    fun x => ?_
  · have hm := bpz_measurable_inner (ν := μ) (measurable_bpzNearKernel ρ t)
    rwa [show (fun x => ∫ y, bpzNearKernel .. ∂μ) = fun x =>
        if ‖x‖ ≤ ρ then μ.real _ else 0 by funext x; exact integral_bpzNearKernel ..] at hm
  · intro x
    split_ifs
    · rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _)
    simp
  · intro x
    split_ifs
    · rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _)
    simp
  · by_cases hx : ‖x‖ ≤ ρ
    · rw [ite_eq_left hx, ite_eq_left (bpzGridIdx_mem_box hh hx)]
      refine measureReal_mono fun y hy => ?_
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      exact (norm_sub_le_norm_sub_add_norm_sub ..).trans_lt (add_lt_add_of_lt_of_le hy (norm_sub_bpzGridCorner_le  hh))
    · rw [ite_eq_right hx]
      positivity

/-- A grid sum is bounded by the near-diagonal mass at a larger width and radius. -/
theorem grid_le_bpzNearDiag {N : ℕ} (hρ : 2 * ((N + 1) * h) ≤ ρ) :
    ∑ i ∈ bpzGridBox N, μ.real (bpzGridIdx h ⁻¹' {i}) *
      μ.real (Metric.ball (bpzGridCorner h i) (t + 2 * h)) ≤ bpzNearDiag ρ (t + 4 * h) μ := by
  rw [← integral_bpzGrid_step (h := h) ..,
    bpzNearDiag_eq]
  refine integral_mono
    (integrable_of_bdd_finite (measurable_bpzGrid_step (h := h) _ fun i => μ.real (Metric.ball (bpzGridCorner h i) (t + 2 * h))) (C := μ.real Set.univ) ?_)
    (integrable_of_bdd_finite ?_ (C := μ.real Set.univ) ?_) fun x => ?_
  · intro x
    split_ifs
    · rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _)
    simp
  · have hm := bpz_measurable_inner (ν := μ) (measurable_bpzNearKernel ρ (t + 4 * h))
    rwa [show (fun x => ∫ y, bpzNearKernel .. ∂μ) = fun x =>
        if ‖x‖ ≤ ρ then μ.real _ else 0 by funext x; exact integral_bpzNearKernel ..] at hm
  · intro x
    split_ifs
    · rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _)
    simp
  · by_cases hS : bpzGridIdx h x ∈ bpzGridBox N
    · rw [ite_eq_left hS, ite_eq_left ((norm_le_of_bpzGridIdx_mem_box hh hS).trans hρ)]
      refine measureReal_mono fun y hy => ?_
      rw [Metric.mem_ball] at hy ⊢
      have := norm_sub_bpzGridCorner_le (x := x) hh
      rw [dist_eq_norm] at hy ⊢
      calc _ < t + 2 * h + 2 * h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by
              rw [norm_sub_rev (bpzGridCorner h _)]
              linarith)
        _ = t + 4 * h := by ring
    · rw [ite_eq_right hS]
      positivity

include hR hh1

theorem bpzGrid_box_radius :
    2 * ((⌈R / h⌉₊ + 1) * h) ≤ 2 * R + 1 := by
  have hc  := Nat.ceil_lt_add_one (div_nonneg hR hh.le)
  have h2 : (R / h + 2) * h = R + 2 * h := by field_simp
  nlinarith

/-- Pathwise error of the grid approximation of a double integral. -/
theorem bpz_double_grid_error {K H₀ : ℂ → ℂ → ℝ} (hKm : Measurable (Function.uncurry K)) (hH₀m : Measurable (Function.uncurry H₀)) {η ε₁ δ : ℝ} (hhδ : 2 * h ≤ δ) (hε₁ : 0 ≤ ε₁) (hKb : ∀ x y, |K x y| ≤ C) (hH₀b : ∀ x y, |H₀ x y| ≤ C) (hKs : ∀ x y,  R < ‖x‖ ∨ R < ‖y‖  → K x y = 0) (hH₀s : ∀ x y,  R < ‖x‖ ∨ R < ‖y‖  → H₀ x y = 0) (hKH : ∀ x y, η ≤ ‖x - y‖ → |K x y - H₀ x y| ≤ ε₁) (hcδ : ∀ x x' y, η ≤ ‖x - y‖ → ‖x - x'‖ ≤ δ → |H₀ x y - H₀ x' y| ≤ ε₁) :
    |∫ x, ∫ y, K x y ∂m ∂m - ∑ i ∈ bpzGridBox ⌈R / h⌉₊,
        m.real (bpzGridIdx h ⁻¹' {i}) * ∫ y, H₀ (bpzGridCorner h i) y ∂m| ≤
      2 * ε₁ * (m.real (Metric.closedBall 0 (2 * R + 1)) * m.real (Metric.closedBall 0 R)) +
        2 * C * bpzNearDiag (2 * R + 1) η m := by
  set S := bpzGridBox ⌈R / h⌉₊ with hS
  have hC : 0 ≤ C := (abs_nonneg _).trans (hKb 0 0)
  set Kt : ℂ → ℂ → ℝ := fun x y =>
    if bpzGridIdx h x ∈ S then H₀ (bpzGridCorner h (bpzGridIdx h x)) y else 0 with hKt
  have hKtm : Measurable (Function.uncurry Kt) := by
    have hc : Measurable  fun p : ℂ × ℂ => (bpzGridCorner h (bpzGridIdx h p.1), p.2)  := by
      have : Measurable  fun i : ℤ × ℤ => bpzGridCorner h i  := measurable_of_countable _
      exact (this.comp ((measurable_bpzGridIdx (h := h)).comp measurable_fst)).prodMk measurable_snd
    have hs : MeasurableSet {p : ℂ × ℂ | bpzGridIdx h p.1 ∈ S} :=
      ((measurable_bpzGridIdx (h := h)).comp measurable_fst) (Set.Finite.measurableSet S.finite_toSet)
    exact Measurable.ite hs (hH₀m.comp hc) measurable_const
  have hKtb : ∀ x y, |Kt x y| ≤ C := by
    grind
  have hsum : ∑ i ∈ S, m.real (bpzGridIdx h ⁻¹' {i}) * ∫ y, H₀ (bpzGridCorner h i) y ∂m =
      ∫ x, ∫ y, Kt x y ∂m ∂m := by
    rw [← integral_bpzGrid_step (h := h) S fun i => ∫ y, H₀ (bpzGridCorner h i) y ∂m]
    congr 1
    funext x
    simp only [hKt]
    split_ifs <;> simp
  set B₂ : Set ℂ := Metric.closedBall 0 (2 * R + 1)
  set B : Set ℂ := Metric.closedBall 0 R
  set Bd : ℂ → ℂ → ℝ := fun x y =>
    2 * ε₁ * (B₂.indicator 1 x * B.indicator 1 y) + 2 * C * bpzNearKernel (2 * R + 1) η x y
    with hBd
  have hBdm : Measurable (Function.uncurry Bd) := by
    have h1 : Measurable  fun p : ℂ × ℂ => B₂.indicator (1 : ℂ → ℝ) p.1  :=
      (measurable_one.indicator measurableSet_closedBall).comp measurable_fst
    have h2 : Measurable  fun p : ℂ × ℂ => B.indicator (1 : ℂ → ℝ) p.2  :=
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
    nlinarith
  have hpt : ∀ x y, |K x y - Kt x y| ≤ Bd x y := by
    intro x y
    have hi1' : 0 ≤ B₂.indicator (1 : ℂ → ℝ) x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have hi2' : 0 ≤ B.indicator (1 : ℂ → ℝ) y := Set.indicator_nonneg (fun _ _ => zero_le_one) y
    have hk' := bpzNearKernel_nonneg (2 * R + 1) η x y
    have hBd0 : 0 ≤ Bd x y := by positivity
    by_cases hy : R < ‖y‖
    · simp_all
    push Not at hy
    by_cases hxS : bpzGridIdx h x ∈ S
    · have hx2 : ‖x‖ ≤ 2 * R + 1 :=
        (norm_le_of_bpzGridIdx_mem_box hh hxS).trans (bpzGrid_box_radius hR hh hh1)
      have hKt' : Kt x y = H₀ (bpzGridCorner h (bpzGridIdx h x)) y := ite_eq_left hxS
      have hxc : ‖x - bpzGridCorner h (bpzGridIdx h x)‖ ≤ δ :=
        (norm_sub_bpzGridCorner_le (x := x) hh).trans hhδ
      have hi1 : B₂.indicator (1 : ℂ → ℝ) x = 1 :=
        Set.indicator_of_mem (by simpa [B₂] using hx2) _
      have hi2 : B.indicator (1 : ℂ → ℝ) y = 1 := Set.indicator_of_mem (by simpa [B] using hy) _
      rw [hKt']
      by_cases hη : η ≤ ‖x - y‖
      · have e1 := hKH x y hη
        have e2 := hcδ x (bpzGridCorner h (bpzGridIdx h x)) y hη hxc
        exact ((abs_sub_le _ _ _).trans (add_le_add e1 e2)).trans (by
                simp only [hBd, hi1, hi2, mul_one]
                have : 0 ≤ 2 * C * bpzNearKernel (2 * R + 1) η x y := by positivity
                linarith)
      · push Not at hη
        have hk : bpzNearKernel (2 * R + 1) η x y = 1 := by
          unfold bpzNearKernel
          rw [ite_eq_left ⟨hx2, by rwa [dist_eq_norm, norm_sub_rev]⟩]
        exact ((abs_sub _ _).trans (add_le_add (hKb x y) (hH₀b _ y))).trans (by
                simp only [hBd, hk, hi1, hi2, mul_one]
                linarith)
    · have hx : R < ‖x‖ := by
        grind [bpzGridIdx_mem_box]
      have h1  := hKs x y (Or.inl hx)
      have h2 : Kt x y = 0 := by simp only [hKt]; exact ite_eq_right hxS
      grind
  -- integrate the pointwise bound
  have hIK : Integrable (fun x => ∫ y, K x y ∂m) m := bpz_integrable_inner hKm hKb
  have hIKt : Integrable (fun x => ∫ y, Kt x y ∂m) m := bpz_integrable_inner hKtm hKtb
  have hdiff : ∫ x, ∫ y, K x y ∂m ∂m - ∫ x, ∫ y, Kt x y ∂m ∂m =
      ∫ x, ∫ y,  K x y - Kt x y  ∂m ∂m := by
    rw [← integral_sub hIK hIKt]
    congr 1
    funext x
    rw [integral_sub (bpz_integrable_slice hKm hKb) (bpz_integrable_slice hKtm hKtb)]
  have hdm : Measurable (Function.uncurry fun x y => K x y - Kt x y) := hKm.sub hKtm
  have hdb : ∀ x y, |K x y - Kt x y| ≤ 2 * C := fun x y =>
    (abs_sub _ _).trans (by linarith [hKb x y, hKtb x y])
  have hbound : |∫ x, ∫ y,  K x y - Kt x y  ∂m ∂m| ≤ ∫ x, ∫ y, Bd x y ∂m ∂m := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (bpz_integrable_inner hdm hdb).norm (bpz_integrable_inner hBdm hBdb) fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans (integral_mono
      (bpz_integrable_slice hdm hdb).abs (bpz_integrable_slice hBdm hBdb) fun y => hpt x y)
  have hBdint : ∫ x, ∫ y, Bd x y ∂m ∂m =
      2 * ε₁ * (m.real B₂ * m.real B) + 2 * C * bpzNearDiag (2 * R + 1) η m := by
    have hin : ∀ x, ∫ y, Bd x y ∂m =
        2 * ε₁ * (B₂.indicator 1 x * m.real B) +
          2 * C * ∫ y, bpzNearKernel (2 * R + 1) η x y ∂m := by
      intro x
      rw [integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_indicator_one measurableSet_closedBall]
      · exact ((integrable_const _).indicator measurableSet_closedBall).const_mul _ |>.const_mul _
      · exact (bpz_integrable_slice (measurable_bpzNearKernel _ _) (bpzNearKernel_abs_le _ _)).const_mul _
    simp_rw [hin]
    rw [integral_add, integral_const_mul, integral_const_mul, integral_mul_const,
      integral_indicator_one measurableSet_closedBall]
    · rfl
    · exact  (((integrable_const (1 : ℝ)).indicator measurableSet_closedBall).mul_const
        _).const_mul _ 
    · exact (bpz_integrable_inner (measurable_bpzNearKernel _ _)
        (bpzNearKernel_abs_le _ _)).const_mul _
  grind

end DOZZ.Proofs
