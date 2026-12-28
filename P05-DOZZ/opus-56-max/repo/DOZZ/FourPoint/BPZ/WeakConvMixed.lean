module

public import DOZZ.FourPoint.BPZ.WeakConvGrid
public import DOZZ.FourPoint.BPZ.SoftUniform
public import DOZZ.FourPoint.BPZ.WardStarPrep
public import DOZZ.FourPoint.BPZ.WeakConv

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : ℕ → Ω → Measure ℂ}
  {μ₀ : Ω → Measure ℂ}

namespace BPZWeakConv

theorem measurable_integral (hμ : BPZWeakConv P μ μ₀) {f : ℂ → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable  fun ω => ∫ x, f x ∂μ n ω  :=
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
    (hμ.conv _ (hf i) _ _ (hfb i) (hfs i))
    (hμ.conv _ (hg i) _ _ (hgb i) (hgs i))

end BPZWeakConv

theorem bpz_indicator_one_abs_le (A : Set ℂ) (x : ℂ) : |A.indicator (1 : ℂ → ℝ) x| ≤ 1 := by
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx]

theorem bpz_indicator_one_eq_zero_of_subset {A : Set ℂ} {R : ℝ}
    (hA : A ⊆ Metric.closedBall 0 R) (x : ℂ) (hx : R < ‖x‖) : A.indicator (1 : ℂ → ℝ) x = 0 := by
  grind [Set.indicator_of_notMem, Metric.mem_closedBall, dist_zero_right]

theorem bpzGrid_cell_subset (h : ℝ) (hh : 0 < h) (i : ℤ × ℤ) :
    bpzGridIdx h ⁻¹' {i} ⊆ Metric.closedBall 0 (‖bpzGridCorner h i‖ + 2 * h) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have := norm_sub_bpzGridCorner_le (x := x) hh
  rw [hx] at this
  calc _ = ‖ x - bpzGridCorner h i  + bpzGridCorner h i‖ := by ring_nf
    _ ≤ 2 * h + ‖bpzGridCorner h i‖ := (norm_add_le _ _).trans (by linarith)
    _ = ‖bpzGridCorner h i‖ + 2 * h := by ring

theorem bpz_ball_subset_closedBall (c : ℂ) (r : ℝ) :
    Metric.ball c r ⊆ Metric.closedBall 0 (‖c‖ + |r|) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  calc _ = ‖ x - c  + c‖ := by ring_nf
    _ ≤ |r| + ‖c‖ := (norm_add_le _ _).trans (by grind)
    _ = ‖c‖ + |r| := by ring

/-- A real random variable times a scale tending to zero is small in probability. -/
theorem bpz_exists_scale_small [IsFiniteMeasure P] {W : Ω → ℝ} (hW : Measurable W) {s : ℝ}
    (hs : 0 < s) {t : ℝ≥0∞} (ht : 0 < t) :
    ∃ k : ℕ, P {ω | s ≤ |1 / (k + 1) * W ω|} ≤ t := by
  have hconv := bpz_tendstoInMeasure_const_mul_of_tendsto (P := P)
    tendsto_one_div_add_atTop_nhds_zero_nat (f := fun _ => W) (f₀ := W)
    (fun _ => hW.aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_ae (fun _ => hW.aestronglyMeasurable)
      (by simp))
  rw [tendstoInMeasure_iff_norm] at hconv
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 (hconv s hs)) t ht).exists
  refine ⟨k, le_trans (measure_mono fun ω hω => ?_) hk⟩
  simp_all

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
    (hcont : ∀ η , 0 < η → ∀ ε , 0 < ε → ∃ δ , 0 < δ ∧ ∀ x x' y, η ≤ ‖x - y‖ →
      ‖x - x'‖ ≤ δ → |H₀ x y - H₀ x' y| ≤ ε)
    (hunif : ∀ η , 0 < η → ∀ ε , 0 < ε → ∀ᶠ n in atTop, ∀ x y, η ≤ ‖x - y‖ →
      |H n x y - H₀ x y| ≤ ε) :
    TendstoInMeasure P (fun n ω => ∫ x, ∫ y, H n x y ∂μ n ω ∂μ n ω) atTop
      (fun ω => ∫ x, ∫ y, H₀ x y ∂μ₀ ω ∂μ₀ ω) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbd₀ 0 0)
  set ρ₂ : ℝ := 2 * R + 1 with hρ₂
  set ρ₃ : ℝ := 2 * ρ₂ + 1 with hρ₃
  have hρ₂0 : 0 ≤ ρ₂ := by positivity
  -- the near-diagonal masses of the limit tend to zero in measure
  set ND : ℕ → Ω → ℝ := fun k ω => bpzNearDiag ρ₃ (1 / ((k : ℝ) + 1)) (μ₀ ω) with hND
  have hNDm : ∀ k, Measurable (ND k) := fun k =>
    bpz_measurable_double_integral hμ.meas₀ hμ.fin₀ hμ.meas₀ hμ.fin₀ _
      (measurable_bpzNearKernel _ _)
  have hNDconv : TendstoInMeasure P ND atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun k => (hNDm k).aestronglyMeasurable) ?_
    filter_upwards [hatom] with ω hω
    have := hμ.fin₀ ω
    exact tendsto_bpzNearDiag_zero hω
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
      (ENNReal.ofReal (ε / 4)) (by positivity)
    obtain ⟨k, hk⟩ := h.exists
    refine ⟨k, le_trans (measure_mono fun ω hω => ?_) hk⟩
    grind [Real.norm_eq_abs, le_abs_self]
  -- choose the uniform tolerance
  obtain ⟨k₂, hk₂⟩ := bpz_exists_scale_small (P := P) (hWm.mul hWm) (s := ε / 8) (by positivity)
    (t := ENNReal.ofReal (ε / 4)) (by positivity)
  set t : ℝ := 1 / ((k₁ : ℝ) + 1) with ht
  set η : ℝ := t / 2 with hη
  have hη0 : 0 < η := by positivity
  set ε₁ : ℝ := 1 / ((k₂ : ℝ) + 1) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hcδ⟩ := hcont η hη0 ε₁ hε₁0
  set h : ℝ := min (min (η / 4) (1 / 4)) (δ / 2) with hhdef
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 / 4 := (min_le_left _ _).trans (by simp)
  have hhη : h ≤ η / 4 := (min_le_left _ _).trans (by simp)
  have hhδ : 2 * h ≤ δ := by grind [min_le_right]
  set S := bpzGridBox ⌈R / h⌉₊ with hS
  set S' := bpzGridBox ⌈ρ₂ / h⌉₊ with hS'
  set c := bpzGridCorner h with hc
  set cell : ℤ × ℤ → Set ℂ := fun i => bpzGridIdx h ⁻¹' {i} with hcell
  have hcellm : ∀ i, MeasurableSet (cell i) := measurableSet_bpzGridCell h
  -- the approximating grid sums
  set A : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ S, (μ n ω).real (cell i) * ∫ y, H₀ (c i) y ∂μ n ω
    with hA
  set A₀ : Ω → ℝ := fun ω => ∑ i ∈ S, (μ₀ ω).real (cell i) * ∫ y, H₀ (c i) y ∂μ₀ ω with hA₀
  have hslice : ∀ i, Measurable (fun y => H₀ (c i) y) := fun i =>
    hH₀m.comp (measurable_const.prodMk measurable_id)
  have hAconv : TendstoInMeasure P A atTop A₀ := by
    have h := hμ.conv_sum_mul S (fun i => (cell i).indicator 1) (fun i y => H₀ (c i) y)
      (fun i => measurable_one.indicator (hcellm i)) hslice (fun _ => max 1 C)
      (fun i => max (‖c i‖ + 2 * h) R)
      (fun i x => (bpz_indicator_one_abs_le _ x).trans (by simp))
      (fun i x => (hbd₀ _ x).trans (by simp))
      (fun i x hx => bpz_indicator_one_eq_zero_of_subset (bpzGrid_cell_subset h hh0 i) x
        (lt_of_le_of_lt (le_max_left _ _) hx))
      fun i x hx => hsupp₀ _ x (Or.inr (lt_of_le_of_lt (by simp) hx))
    simp only [integral_indicator_one (hcellm _)] at h
    assumption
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
      (fun i x => bpz_indicator_one_abs_le _ x) (fun i x => bpz_indicator_one_abs_le _ x)
      (fun i x hx => bpz_indicator_one_eq_zero_of_subset (bpzGrid_cell_subset h hh0 i) x
        (lt_of_le_of_lt (le_max_left _ _) hx))
      fun i x hx => bpz_indicator_one_eq_zero_of_subset (bpz_ball_subset_closedBall _ _) x
       (lt_of_le_of_lt (by simp) hx)
    simp only [integral_indicator_one (hcellm _), integral_indicator_one measurableSet_ball] at h
    assumption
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
          (lt_of_le_of_lt (by simp) hx))
        fun _ x hx => bpz_indicator_one_eq_zero_of_subset subset_rfl x
         (lt_of_le_of_lt (by simp) hx)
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
      have h1 := grid_le_bpzNearDiag (μ := μ₀ ω) (t := η) (N := ⌈ρ₂ / h⌉₊) (ρ := ρ₃) hh0 (bpzGrid_box_radius hρ₂0 hh0 hh1)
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
      have hND0 : 0 ≤ ND k₁ ω := integral_nonneg fun x => integral_nonneg (bpzNearKernel_nonneg ρ₃ ((1 / (↑k₁ + 1)) : ℝ) x)
      have h1' : ε₁ * (Wv ω * Wv ω) < ε / 8 := lt_of_le_of_lt (le_abs_self _) h1
      have h2' : 2 * C * ND k₁ ω < ε / 4 := by
        have h3 : C' * ND k₁ ω < C' * (ε / (8 * C')) := mul_lt_mul_of_pos_left h2 hC'0
        have h4 : C' * (ε / (8 * C')) = ε / 8 := by field_simp
        linarith
      linarith
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans ((add_le_add hk₂ hk₁).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf))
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
        exact add_nonneg (by positivity)
          (mul_nonneg (by positivity) h1)
      simp only [hE]
      split_ifs with hn
      · have herr := bpz_double_grid_error (m := μ n ω) hR hh0 hh1 (hHm n) hH₀m hhδ hε₁0.le (hbd n) hbd₀ (hsupp n) hsupp₀ (hn₀ n hn) hcδ
        have hnd := bpzNearDiag_le_grid (μ := μ n ω) (ρ := ρ₂) (t := η) hh0
        exact herr.trans (by
                simp only [hBn, hG]
                have := mul_le_mul_of_nonneg_left hnd (mul_nonneg zero_le_two hC)
                linarith only [this])
      · rwa [abs_zero]
    have hfin := bpz_eventually_measure_le_of_le_tendstoInMeasure hBconv hEB hε
      (lt_of_le_of_lt ((measure_mono fun ω hω => (by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact hω.trans (hB₀le ω))).trans hP₀)
        (ENNReal.ofReal_lt_ofReal_iff hε |>.2 (by linarith)))
    filter_upwards [hfin, eventually_ge_atTop n₀] with n hn hn'
    simp only [hE, ite_eq_left hn'] at hn
    exact hn
  · -- the limit side
    have hle : ∀ ω, |(∫ x, ∫ y, H₀ x y ∂μ₀ ω ∂μ₀ ω) - A₀ ω| ≤
        2 * (ε₁ * (Wv ω * Wv ω)) + 2 * C * ND k₁ ω := by
      intro ω
      have := hμ.fin₀ ω
      have herr := bpz_double_grid_error (m := μ₀ ω) hR hh0 hh1 hH₀m hH₀m hhδ hε₁0.le hbd₀ hbd₀ hsupp₀ hsupp₀ (fun x y _ => by rw [sub_self, abs_zero]; exact hε₁0.le) hcδ
      have hnd : bpzNearDiag ρ₂ η (μ₀ ω) ≤ ND k₁ ω :=
        bpzNearDiag_mono (by linarith) (by linarith) _
      have hsub2 : B₂ ⊆ Metric.closedBall 0 ρ₃ :=
        Metric.closedBall_subset_closedBall (by linarith)
      have hsub : B ⊆ Metric.closedBall 0 ρ₃ :=
        Metric.closedBall_subset_closedBall (by linarith)
      have hm2 : (μ₀ ω).real B₂ * (μ₀ ω).real B ≤ Wv ω * Wv ω :=
        mul_le_mul (measureReal_mono hsub2) (measureReal_mono hsub) measureReal_nonneg
          measureReal_nonneg
      exact herr.trans (by
              have h1 := mul_le_mul_of_nonneg_left hnd (mul_nonneg zero_le_two hC)
              have h2 := mul_le_mul_of_nonneg_left hm2 (mul_nonneg zero_le_two hε₁0.le)
              linarith only [h1, h2])
    exact ((measure_mono fun ω hω => by
simp only [Set.mem_ofPred_eq] at hω ⊢
linarith [hle ω]).trans hP₀).trans (ENNReal.ofReal_le_ofReal (by linarith))

end BPZWeakConv

end DOZZ.Proofs

end

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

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
  set S := bpzGridBox _ with hS
  rw [← integral_bpzGrid_step (h := h) ..]
  set st : ℂ → ℝ := fun x =>
    if bpzGridIdx h x ∈ S then G₀ _ else 0 with hst
  have hstb : ∀ x, |st x| ≤ V := by
    grind
  set B₂ : Set ℂ := Metric.closedBall 0 _
  have hpt x : |G x - st x| ≤ 2 * ε₁ * V * B₂.indicator 1 x := by
    by_cases hxS : bpzGridIdx h x ∈ S
    · have hi : B₂.indicator (1 : ℂ → ℝ) x = 1 := Set.indicator_of_mem (by simpa [B₂] using  (norm_le_of_bpzGridIdx_mem_box hh hxS).trans (bpzGrid_box_radius hR hh hh1) ) _
      have hst' : st x = _ := ite_eq_left hxS
      have hxc  :=
        (norm_sub_bpzGridCorner_le (x := x) hh).trans hhδ
      rw [hi, hst', mul_one]
      grind
    · rw [hGs x (by
          grind [bpzGridIdx_mem_box]), show st x = 0 by exact ite_eq_right hxS, sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  rw [← integral_sub (integrable_of_bdd_finite hGm hGb) (integrable_of_bdd_finite (measurable_bpzGrid_step  S fun i => G₀ (bpzGridCorner h i)) hstb), ← Real.norm_eq_abs]
  calc _ ≤ ∫ x, 2 * ε₁ * V * B₂.indicator 1 x ∂m := by
        refine norm_integral_le_of_norm_le
           (((integrable_const _).indicator measurableSet_closedBall).const_mul
            _)  (Eventually.of_forall fun x => ?_)
        grind [Real.norm_eq_abs]
    _ = _ := by
        rw [integral_const_mul, integral_indicator_one measurableSet_closedBall]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : ℕ → Ω → Measure ℂ}
  {μ₀ : Ω → Measure ℂ}

namespace BPZWeakConv

/-- Integrals of jointly measurable random integrands against a measurable family of finite
measures are measurable. -/
theorem measurable_integral_random {m : Ω → Measure ℂ} (hm : Measurable m)
    (hmfin : ∀ ω, IsFiniteMeasure (m ω)) {g : Ω → ℂ → ℝ}
    (hg : Measurable  fun p : Ω × ℂ => g p.1 p.2 ) :
    Measurable  fun ω => ∫ x, g ω x ∂m ω  :=
  (measurable_integral_finite_family hm hmfin hg).comp (measurable_id.prodMk measurable_id)

/-- **Random test functions under weak convergence in probability.** -/
theorem tendstoInMeasure_random_test [IsProbabilityMeasure P] (hμ : BPZWeakConv P μ μ₀)
    (g : ℕ → Ω → ℂ → ℝ) (g₀ : Ω → ℂ → ℝ)
    (hgm : ∀ n, Measurable (fun p : Ω × ℂ => g n p.1 p.2))
    (hg₀m : Measurable (fun p : Ω × ℂ => g₀ p.1 p.2))
    {R : ℝ} (hR : 0 ≤ R) {V : Ω → ℝ} (hVm : Measurable V) (hV0 : ∀ ω, 0 ≤ V ω)
    (hgb : ∀ n, ∀ᵐ ω ∂P, ∀ x, |g n ω x| ≤ V ω) (hg₀b : ∀ᵐ ω ∂P, ∀ x, |g₀ ω x| ≤ V ω)
    (hsupp : ∀ n ω x, R < ‖x‖ → g n ω x = 0) (hsupp₀ : ∀ ω x, R < ‖x‖ → g₀ ω x = 0)
    (hcont : ∀ ε , 0 < ε → ∃ δ , 0 < δ ∧ ∀ᵐ ω ∂P, ∀ x x', ‖x - x'‖ ≤ δ →
      |g₀ ω x - g₀ ω x'| ≤ ε * V ω)
    (hunif : ∀ ε , 0 < ε → ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∀ x, |g n ω x - g₀ ω x| ≤ ε * V ω) :
    TendstoInMeasure P (fun n ω => ∫ x, g n ω x ∂μ n ω) atTop
      (fun ω => ∫ x, g₀ ω x ∂μ₀ ω) := by
  set B₂ : Set ℂ := Metric.closedBall 0 (2 * R + 1) with hB₂
  have hB₂m : MeasurableSet B₂ := measurableSet_closedBall
  have hmassm : ∀ (s : _), _ → ∀ n, Measurable fun ω => (μ n ω).real s :=
    fun s hs n => ((Measure.measurable_coe hs).comp (hμ.meas n)).ennreal_toReal
  have hg₀pt : ∀ x, Measurable fun ω => g₀ ω x := fun x =>
    hg₀m.comp (measurable_id.prodMk measurable_const)
  refine bpz_tendstoInMeasure_of_approx fun ε hε => ?_
  have hWm : Measurable (fun ω => _ * (μ₀ ω).real B₂) := hVm.mul ((fun s hs => ((Measure.measurable_coe hs).comp hμ.meas₀).ennreal_toReal) B₂ hB₂m)
  obtain ⟨k, hk⟩ := bpz_exists_scale_small (P := P) hWm
    (s := ε / 4) (by positivity) (t := ENNReal.ofReal (ε / 2))
    (by positivity)
  set ε₁ : ℝ := 1 / (k + 1) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hcδ⟩ := hcont ε₁ hε₁0
  set h : ℝ := min (1 / 4) (δ / 2) with hhdef
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ _ := min_le_left _ _
  have hhδ : 2 * h ≤ δ := by grind
  set S := bpzGridBox ⌈R / h⌉₊ with hS
  set c := bpzGridCorner h with hc
  set cell : ℤ × ℤ → Set ℂ := fun i => bpzGridIdx h ⁻¹' {i} with hcell
  have hcellm  := measurableSet_bpzGridCell h
  set A : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ S, (μ n ω).real (cell i) * g₀ ω (c i) with hA
  set A₀ : Ω → ℝ := fun ω => ∑ i ∈ S, (μ₀ ω).real (cell i) * g₀ ω (c i) with hA₀
  have hAconv : TendstoInMeasure P A atTop A₀ := by
    refine bpz_tendstoInMeasure_finset_sum S
      (fun i n => ((hmassm _ (hcellm i) n).mul (hg₀pt _)).aestronglyMeasurable)
      fun i _ => ?_
    exact bpz_tendstoInMeasure_mul (fun n => (hmassm _ (hcellm i) n).aestronglyMeasurable)
      (fun _ => (hg₀pt (c i)).aestronglyMeasurable) (by
        have h := hμ.conv _ (measurable_one.indicator (hcellm i)) 1
          _ (bpz_indicator_one_abs_le _)
          (bpz_indicator_one_eq_zero_of_subset (bpzGrid_cell_subset h hh0 i))
        simp only [integral_indicator_one (hcellm i)] at h
        assumption)
      (tendstoInMeasure_of_tendsto_ae (fun _ => (hg₀pt (c i)).aestronglyMeasurable)
        (by simp))
  set Bn : ℕ → Ω → ℝ := fun n ω => 2 * ε₁ * V ω * (μ n ω).real B₂ with hBn
  set B₀ : Ω → ℝ := fun ω => 2 * ε₁ * V ω * (μ₀ ω).real B₂ with hB₀
  have hBconv : TendstoInMeasure P Bn atTop B₀ := bpz_tendstoInMeasure_mul (fun _ => (hVm.const_mul _).aestronglyMeasurable)
                                              (fun n => (hmassm _ hB₂m n).aestronglyMeasurable) (tendstoInMeasure_of_tendsto_ae (fun _ => (hVm.const_mul _).aestronglyMeasurable)
                                                                                                   (by simp)) (by
                                                have h := hμ.conv _ (measurable_one.indicator hB₂m) 1 _
                                                  (bpz_indicator_one_abs_le _)
                                                  (bpz_indicator_one_eq_zero_of_subset subset_rfl)
                                                simp only [integral_indicator_one hB₂m] at h
                                                exact h)
  have hP₀ : P {ω | ε / 2 ≤ B₀ ω} ≤ ENNReal.ofReal (ε / 2) := by
    grind [abs_of_nonneg, measureReal_nonneg]
  refine ⟨A, A₀, hAconv, ?_, ((measure_mono_ae ((show ∀ᵐ ω ∂P, |(∫ x, g₀ ω x ∂μ₀ ω) - A₀ ω| ≤ B₀ ω by
                           filter_upwards [hg₀b, hcδ] with ω h2 h3
                           have := hμ.fin₀ ω
                           exact (bpz_single_grid_error _ (g₀ ω) _
                            (by fun_prop) hR hh0 hh1 hhδ hε₁0.le (hV0 ω)
                            h2 h2 (hsupp₀ ω)
                            (fun x => by rw [sub_self, abs_zero]; exact mul_nonneg hε₁0.le (hV0 ω)) h3)).mono fun ω hω hεω => by
                   simp at hεω ⊢
                   linarith)).trans hP₀).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  · obtain ⟨n₀, hn₀⟩ := (hunif ε₁ hε₁0).exists_forall_of_atTop
    set E : ℕ → Ω → ℝ := fun n ω => if n₀ ≤ n then (∫ x, g n ω x ∂μ n ω) - A n ω else 0
      with hE
    have hEB n : ∀ᵐ ω ∂P, |E n ω| ≤ Bn n ω := by
      by_cases hn : n₀ ≤ n
      · filter_upwards [hgb n, hg₀b, hcδ, hn₀ n hn] with ω h1 h2 h3 h4
        have := hμ.fin n ω
        simp only [hE, ite_eq_left hn]
        exact bpz_single_grid_error _ _ _
          (by fun_prop) hR hh0 hh1 hhδ hε₁0.le
          (hV0 ω) h1 h2 (hsupp n ω) h4 h3
      · refine Eventually.of_forall fun ω => ?_
        simp only [hE, ite_eq_right hn, abs_zero]
        exact (fun ω => mul_nonneg (mul_nonneg (by positivity) (hV0 ω)) measureReal_nonneg) ω
    have hfin := bpz_eventually_measure_le_of_le_tendstoInMeasure hBconv hEB hε
      (lt_of_le_of_lt hP₀ ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)))
    filter_upwards [hfin, eventually_ge_atTop n₀] with n hn hn'
    simp only [hE, ite_eq_left hn'] at hn
    exact hn

end BPZWeakConv

end DOZZ.Proofs

end
