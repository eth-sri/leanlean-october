module

public import RequestProject.LocalDirichletHigherDifferences

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set Metric Filter Complex MeasureTheory
open scoped Topology ContDiff

local notation "HB" => smoothDirichletHalfBox
local notation "CHB" => smoothDirichletClosedHalfBox
local notation "DΔ" => dirichletTangentialDifferenceIter
local notation "D∂" => dirichletTangentialDerivative

private def gSq (v : ℂ → ℂ) (z : ℂ) : ℝ := ‖dirD v 1 z‖ ^ 2 + ‖dirD v Complex.I z‖ ^ 2

private theorem gSq_int {μ : Measure ℂ} {v : ℂ → ℂ} (hg : ∀ i : Fin 2, MemLp (dirD v (coordDir i)) 2 μ) :
    Integrable (gSq v) μ :=
  ((show MemLp (dirD v 1) 2 μ by simpa [coordDir] using hg 0).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).add
    ((show MemLp (dirD v Complex.I) 2 μ by simpa [coordDir] using hg 1).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))

private theorem diffIter_congr_halfBox {A a b h : ℝ} (k : ℕ) (hm : a + (k : ℝ) * |h| ≤ A) {u v : ℂ → ℂ}
    (heq : EqOn u v (HB A b)) {z : ℂ} (hz : z ∈ HB a b) : DΔ h k u z = DΔ h k v z := by
  induction k generalizing a z with
  | zero => exact heq ⟨hz.1.trans_le (by simpa using hm), hz.2⟩
  | succ k ih =>
    have hm' : (a + |h|) + (k : ℝ) * |h| ≤ A := by push_cast at hm; linarith
    have hz' : z ∈ HB (a + |h|) b := ⟨hz.1.trans_le (le_add_of_nonneg_right (abs_nonneg h)), hz.2⟩
    have hzh : z + (h : ℂ) ∈ HB (a + |h|) b := by
      simpa [smoothDirichletHalfBox] using (⟨(abs_add_le z.re h).trans_lt (add_lt_add_of_lt_of_le hz.1 le_rfl), hz.2⟩ : |z.re + h| < a + |h| ∧ 0 < z.im ∧ z.im < b)
    change (DΔ h k u (z + ↑h) - DΔ h k u z) / ↑h = (DΔ h k v (z + ↑h) - DΔ h k v z) / ↑h
    rw [ih hm' hzh, ih hm' hz']

private theorem diffIter_weak_eq {A a b h : ℝ} (k : ℕ) (hm : a + (k : ℝ) * |h| ≤ A) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {u G : ℂ → ℂ} (hs : ContDiffOn ℝ (⊤ : ℕ∞) u (HB A b))
    (hstrong : ∀ z ∈ HB A b, dirichletFlattenedDivergence f u z = -G z)
    {φ : ℂ → ℂ} (hφ : TestFunction (HB a b) φ) :
    (∫ z in HB a b, ∑ i : Fin 2, (dirichletShiftedFlux f ((k : ℝ) * h) (DΔ h k u) i z +
      dirichletHigherCoefficientDifferenceFlux f h k u i z) * dirD φ (coordDir i) z) =
      ∫ z in HB a b, DΔ h k G z * φ z := by
  let U := HB A b; let V := HB a b
  let H : Fin 2 → ℂ → ℂ := fun i => DΔ h k (dirichletFlattenedFlux f u i)
  have hU := isOpen_smoothDirichletHalfBox A b; have hV := isOpen_smoothDirichletHalfBox a b
  have hflux (i : Fin 2) := dirichletFlattenedFlux_contDiffOn hU hf hs i
  have hH (i : Fin 2) := dirichletTangentialDifferenceIter_contDiffOn k hm (hflux i)
  have hdiv (z : ℂ) (hz : z ∈ V) : (∑ i : Fin 2, dirD (H i) (coordDir i) z) = -DΔ h k G z := by
    simp_rw [show ∀ i : Fin 2, dirD (H i) (coordDir i) z = DΔ h k (dirD (dirichletFlattenedFlux f u i) (coordDir i)) z from
      fun i => dirichletTangentialDifferenceIter_dirD k hm (hflux i) hz _]
    rw [Fin.sum_univ_two]; simp only [coordDir, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← congrFun (dirichletTangentialDifferenceIter_add h k _ _) z]
    change DΔ h k (dirichletFlattenedDivergence f u) z = _
    rw [diffIter_congr_halfBox k hm hstrong hz]
    simpa only [neg_one_mul] using congrFun (dirichletTangentialDifferenceIter_const_mul h k (-1 : ℂ) G) z
  have hI (i : Fin 2) := dirichlet_local_smooth_mul_test_integrable hV (hH i) (hφ.dirD (coordDir i))
  have hDI (i : Fin 2) := dirichlet_local_smooth_mul_test_integrable hV (dirichlet_contDiffOn_dirD hV (hH i) (coordDir i)) hφ
  rw [setIntegral_congr_fun hV.measurableSet fun z hz => Finset.sum_congr rfl fun i _ =>
      by rw [← dirichletTangentialDifferenceIter_flux_split k hm f hs hz i],
    integral_finset_sum _ fun i _ => hI i,
    Finset.sum_congr rfl fun i _ => dirichlet_local_smooth_field_test_eq_neg_dirD hV (hH i) hφ i,
    Finset.sum_neg_distrib, ← integral_finset_sum _ fun i _ => hDI i, ← integral_neg]
  exact setIntegral_congr_fun hV.measurableSet fun z hz => by
    rw [← Finset.sum_mul, hdiv z hz]; ring

private theorem diffIter_measurable {v : ℂ → ℂ} (hv : Measurable v) (h : ℝ) (k : ℕ) : Measurable (DΔ h k v) := by
  induction k with
  | zero => exact hv
  | succ k ih => exact ((ih.comp (measurable_id.add_const (h : ℂ))).sub ih).div_const (h : ℂ)

private theorem commFlux_memLp_and_energy {A a b h M E : ℝ} (k : ℕ) (hm : a + (k : ℝ) * |h| ≤ A)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {u : ℂ → ℂ} (hs : ContDiffOn ℝ (⊤ : ℕ∞) u (HB A b)) (hM : 0 ≤ M)
    (hbound : ∀ (v : ℂ → ℂ) (z : ℂ), z ∈ CHB a b →
      (‖dirichletHigherCoefficientCommutator h k (dirichletGraphSlope f) v z‖ ≤ M * ∑ j ∈ Finset.range k, (k.choose j : ℝ) * ‖DΔ h j v z‖) ∧
      (‖dirichletHigherCoefficientCommutator h k (fun w => 1 + dirichletGraphSlope f w ^ 2) v z‖ ≤ M * ∑ j ∈ Finset.range k, (k.choose j : ℝ) * ‖DΔ h j v z‖))
    (hg : ∀ i : Fin 2, MemLp (dirD u (coordDir i)) 2 (volume.restrict (HB A b)))
    (henergy : ∀ j ∈ Finset.range k, (∫ z in HB a b, gSq (DΔ h j u) z) ≤ E) :
    (∀ i : Fin 2, MemLp (dirichletHigherCoefficientDifferenceFlux f h k u i) 2 (volume.restrict (HB a b))) ∧
    (∫ z in HB a b, ‖dirichletHigherCoefficientDifferenceFlux f h k u 0 z‖ ^ 2 + ‖dirichletHigherCoefficientDifferenceFlux f h k u 1 z‖ ^ 2) ≤
      (3 * M ^ 2 * ∑ j ∈ Finset.range k, (k.choose j : ℝ) ^ 2) * ((k : ℝ) * E) := by
  let V := HB a b; let μ := volume.restrict V
  have hmj (j : ℕ) (hj : j ∈ Finset.range k) : a + (j : ℝ) * |h| ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hj).le) (abs_nonneg h))).trans hm
  have hux : MemLp (dirD u 1) 2 (volume.restrict (HB A b)) := by simpa [coordDir] using hg 0
  have huy : MemLp (dirD u Complex.I) 2 (volume.restrict (HB A b)) := by simpa [coordDir] using hg 1
  have hCm (i : Fin 2) : MemLp (dirichletHigherCoefficientDifferenceFlux f h k u i) 2 μ := by
    let B : ℂ → ℝ := fun z => M * ∑ j ∈ Finset.range k, (k.choose j : ℝ) * (‖DΔ h j (dirD u 1) z‖ + ‖DΔ h j (dirD u Complex.I) z‖)
    have hBm : MemLp B 2 μ := (memLp_finset_sum _ fun j hj =>
      ((dirichletTangentialDifferenceIter_memLp j (hmj j hj) hux).norm.add
        (dirichletTangentialDifferenceIter_memLp j (hmj j hj) huy).norm).const_mul (k.choose j : ℝ)).const_mul M
    have hmeas : Measurable (dirichletHigherCoefficientDifferenceFlux f h k u i) := by
      have hd := (dirichletGraphSlope_contDiff hf).continuous.measurable
      have hcM {a v : ℂ → ℂ} (ha : Measurable a) (hv : Measurable v) : Measurable (dirichletHigherCoefficientCommutator h k a v) :=
        (diffIter_measurable (ha.mul hv) h k).sub ((ha.comp (measurable_id.add_const (((k : ℝ) * h : ℝ) : ℂ))).mul (diffIter_measurable hv h k))
      fin_cases i
      · exact (hcM hd (measurable_fderiv_apply_const ℝ u Complex.I)).neg
      · exact (hcM hd (measurable_fderiv_apply_const ℝ u 1)).neg.add
          (hcM (measurable_const.add (hd.pow_const 2)) (measurable_fderiv_apply_const ℝ u Complex.I))
    refine hBm.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isOpen_smoothDirichletHalfBox a b).measurableSet] with z hz
    have hz' : z ∈ CHB a b := ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
    have hBS : B z = M * (∑ j ∈ Finset.range k, (k.choose j : ℝ) * ‖DΔ h j (dirD u 1) z‖ +
        ∑ j ∈ Finset.range k, (k.choose j : ℝ) * ‖DΔ h j (dirD u Complex.I) z‖) := by simp only [B, mul_add, Finset.sum_add_distrib]
    have hSx : 0 ≤ ∑ j ∈ Finset.range k, (k.choose j : ℝ) * ‖DΔ h j (dirD u 1) z‖ := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    fin_cases i
    · change ‖-dirichletHigherCoefficientCommutator h k (dirichletGraphSlope f) (dirD u Complex.I) z‖ ≤ B z
      rw [norm_neg, hBS]; nlinarith [(hbound (dirD u Complex.I) z hz').1, mul_nonneg hM hSx]
    · change ‖-_ + _‖ ≤ B z; rw [hBS]
      exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [(hbound (dirD u 1) z hz').1, (hbound (dirD u Complex.I) z hz').2])
  refine ⟨hCm, ?_⟩
  let D := 3 * M ^ 2 * ∑ j ∈ Finset.range k, (k.choose j : ℝ) ^ 2
  have hD : 0 ≤ D := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hgi (j : ℕ) (hj : j ∈ Finset.range k) : IntegrableOn (gSq (DΔ h j u)) V :=
    gSq_int fun i => dirichletTangentialDifferenceIter_gradient_memLp j (hmj j hj) hs (hg i)
  have hbnd : (∫ z in V, ‖dirichletHigherCoefficientDifferenceFlux f h k u 0 z‖ ^ 2 + ‖dirichletHigherCoefficientDifferenceFlux f h k u 1 z‖ ^ 2) ≤
      ∫ z in V, D * ∑ j ∈ Finset.range k, gSq (DΔ h j u) z := by
    refine integral_mono_ae (((hCm 0).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).add ((hCm 1).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)))
      ((integrable_finset_sum _ hgi).const_mul D) ?_
    filter_upwards [ae_restrict_mem (isOpen_smoothDirichletHalfBox a b).measurableSet] with z hz
    let vx : ℕ → ℝ := fun j => ‖dirD (DΔ h j u) 1 z‖; let vy : ℕ → ℝ := fun j => ‖dirD (DΔ h j u) Complex.I z‖
    let Sx := ∑ j ∈ Finset.range k, (k.choose j : ℝ) * vx j; let Sy := ∑ j ∈ Finset.range k, (k.choose j : ℝ) * vy j
    let P := ∑ j ∈ Finset.range k, (k.choose j : ℝ) ^ 2
    have hdir (j : ℕ) (hj : j ∈ Finset.range k) (w : ℂ) : DΔ h j (dirD u w) z = dirD (DΔ h j u) w z :=
      (dirichletTangentialDifferenceIter_dirD j (hmj j hj) hs hz w).symm
    have hz' : z ∈ CHB a b := ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
    have hcx : ‖dirichletHigherCoefficientCommutator h k (dirichletGraphSlope f) (dirD u 1) z‖ ≤ M * Sx :=
      (hbound (dirD u 1) z hz').1.trans_eq (congrArg (M * ·) (Finset.sum_congr rfl fun j hj => by rw [hdir j hj]))
    have hcy : ‖dirichletHigherCoefficientCommutator h k (dirichletGraphSlope f) (dirD u Complex.I) z‖ ≤ M * Sy :=
      (hbound (dirD u Complex.I) z hz').1.trans_eq (congrArg (M * ·) (Finset.sum_congr rfl fun j hj => by rw [hdir j hj]))
    have hsy : ‖dirichletHigherCoefficientCommutator h k (fun w => 1 + dirichletGraphSlope f w ^ 2) (dirD u Complex.I) z‖ ≤ M * Sy :=
      (hbound (dirD u Complex.I) z hz').2.trans_eq (congrArg (M * ·) (Finset.sum_congr rfl fun j hj => by rw [hdir j hj]))
    have h0 : ‖dirichletHigherCoefficientDifferenceFlux f h k u 0 z‖ ≤ M * Sy := by simpa [dirichletHigherCoefficientDifferenceFlux] using hcy
    have h1 : ‖dirichletHigherCoefficientDifferenceFlux f h k u 1 z‖ ≤ M * (Sx + Sy) :=
      (norm_add_le _ _).trans (by rw [norm_neg]; nlinarith [hcx, hsy])
    have hsum : Sx ^ 2 + Sy ^ 2 ≤ P * ∑ j ∈ Finset.range k, gSq (DΔ h j u) z := by
      simpa only [gSq, Finset.sum_add_distrib, vx, vy, mul_add] using add_le_add
        (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun j => (k.choose j : ℝ)) vx)
        (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun j => (k.choose j : ℝ)) vy)
    have hmain : ‖dirichletHigherCoefficientDifferenceFlux f h k u 0 z‖ ^ 2 + ‖dirichletHigherCoefficientDifferenceFlux f h k u 1 z‖ ^ 2 ≤
        3 * M ^ 2 * (Sx ^ 2 + Sy ^ 2) := by
      have hc0 := pow_le_pow_left₀ (norm_nonneg _) h0 2; have hc1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hab : Sy ^ 2 + (Sx + Sy) ^ 2 ≤ 3 * (Sx ^ 2 + Sy ^ 2) := by nlinarith [sq_nonneg (Sx - Sy), sq_nonneg Sx]
      have hmab := mul_le_mul_of_nonneg_left hab (sq_nonneg M); nlinarith
    exact hmain.trans (by simpa only [D, mul_assoc] using mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 3 * M ^ 2))
  rw [integral_const_mul, integral_finset_sum _ hgi] at hbnd
  exact hbnd.trans (mul_le_mul_of_nonneg_left (by simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum henergy) hD)

private theorem hb_mono {a b c d : ℝ} (h1 : a ≤ c) (h2 : b ≤ d) : HB a b ⊆ HB c d :=
  fun _ hz => ⟨hz.1.trans_le h1, hz.2.1, hz.2.2.trans_le h2⟩

theorem exists_dirichlet_halfBox_higher_tangential_memLp
    {A b : ℝ} (hA : 0 < A) (hb : 0 < b) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {K : NNReal} (hLip : LipschitzWith K f)
    {u G : ℂ → ℂ} (hc : ContinuousOn u (CHB A b)) (hs : ContDiffOn ℝ (⊤ : ℕ∞) u (HB A b))
    (hz : ∀ x : ℝ, |x| < A → u (x : ℂ) = 0)
    (hm : MemLp u 2 (volume.restrict (HB A b))) (hg : ∀ i : Fin 2, MemLp (dirD u (coordDir i)) 2 (volume.restrict (HB A b)))
    (hstrong : ∀ z ∈ HB A b, dirichletFlattenedDivergence f u z = -G z) (hGs : ContDiff ℝ (⊤ : ℕ∞) G) (n : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < A / 2 ∧ ρ < b ∧
      ∀ j ≤ n, MemLp (D∂ j u) 2 (volume.restrict (HB ρ ρ)) ∧ MemLp (dirD (D∂ j u) Complex.I) 2 (volume.restrict (HB ρ ρ)) := by
  have hdiff_energy : ∃ ρ ε E : ℝ, 0 < ρ ∧ ρ < A / 2 ∧ ρ < b ∧ 0 < ε ∧ 0 ≤ E ∧
      ∀ h ∈ Ioo 0 ε, ∀ j ≤ n, (∫ z in HB ρ ρ, gSq (DΔ h j u) z) ≤ E := by
    induction n with
    | zero =>
      let ρ := min A b / 4
      have hρ : 0 < ρ := div_pos (lt_min hA hb) (by norm_num)
      have hρA : ρ < A / 2 := by dsimp [ρ]; linarith [min_le_left A b]
      have hρb : ρ < b := by dsimp [ρ]; linarith [min_le_right A b]
      refine ⟨ρ, 1, ∫ z in HB A b, gSq u z, hρ, hρA, hρb, one_pos, integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _), fun _ _ j hj => ?_⟩
      rw [Nat.eq_zero_of_le_zero hj]
      exact setIntegral_mono_set (gSq_int hg) (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (show HB ρ ρ ⊆ HB A b from fun _ hz' => ⟨hz'.1.trans (by linarith), hz'.2.1, hz'.2.2.trans hρb⟩).eventuallyLE
    | succ n ih =>
      obtain ⟨ρ, ε₀, E₀, hρ, hρA, hρb, hε₀, hE₀, hprev⟩ := ih
      let k := n + 1; let W := HB ρ ρ; let V := HB (ρ / 2) ρ
      let ε := min ε₀ (ρ / (4 * ((k : ℝ) + 1)))
      have hε : 0 < ε := lt_min hε₀ (div_pos hρ (by positivity))
      have hVW : V ⊆ W := fun _ hz' => ⟨hz'.1.trans (by linarith), hz'.2⟩
      have hsteps {h : ℝ} (hh : h ∈ Ioo 0 ε) : h ∈ Ioo 0 ε₀ ∧ ρ / 2 + (k : ℝ) * |h| ≤ ρ ∧ ρ + (k : ℝ) * |h| ≤ A ∧ ρ / 2 + h < ρ := by
        have hkh : ((k : ℝ) + 1) * h < ρ / 4 := by
          have := (lt_div_iff₀ (show 0 < 4 * ((k : ℝ) + 1) by positivity)).mp (hh.2.trans_le (min_le_right _ _)); nlinarith
        have hkh0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.1.le
        rw [abs_of_pos hh.1]; refine ⟨⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩, ?_, ?_, ?_⟩ <;> nlinarith
      have hmargin {h : ℝ} (hh : h ∈ Ioo 0 ε) : ρ / 2 + (k : ℝ) * |h| ≤ A := (hsteps hh).2.1.trans (by linarith)
      have hsmallgrad {h : ℝ} (hh : h ∈ Ioo 0 ε) {j : ℕ} (hj : j ≤ k) (i : Fin 2) : MemLp (dirD (DΔ h j u) (coordDir i)) 2 (volume.restrict W) :=
        (dirichletTangentialDifferenceIter_gradient_memLp j
          ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (abs_nonneg h))).trans (hsteps hh).2.2.1) hs (hg i)).mono_measure
          (Measure.restrict_mono_set volume (hb_mono le_rfl hρb.le))
      have hlower {h : ℝ} (hh : h ∈ Ioo 0 ε) {j : ℕ} (hj : j ≤ n) : (∫ z in V, gSq (DΔ h j u) z) ≤ E₀ :=
        (setIntegral_mono_set (gSq_int (hsmallgrad hh (hj.trans (Nat.le_succ n))))
          (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hVW.eventuallyLE).trans (hprev h (hsteps hh).1 j hj)
      obtain ⟨MQ, _, hQbound⟩ := exists_dirichletTangentialDifferenceIter_bound hGs ρ ρ k
      letI : IsFiniteMeasure (volume.restrict V) := ⟨by simpa [Measure.restrict_apply_univ] using (dirichlet_halfBox_isBounded (a := ρ / 2) (b := ρ)).measure_lt_top⟩
      let EQ := ∫ _ : ℂ in V, MQ ^ 2
      have hQm {h : ℝ} (hh : h ∈ Ioo 0 ε) : MemLp (DΔ h k G) 2 (volume.restrict V) :=
        MemLp.of_bound (dirichletTangentialDifferenceIter_contDiff hGs h k).continuous.aestronglyMeasurable MQ
          (by filter_upwards [ae_restrict_mem (isOpen_smoothDirichletHalfBox _ _).measurableSet] with z hz'
              exact hQbound (ρ / 2) h hh.1 (by have := (hsteps hh).2.1; rwa [abs_of_pos hh.1] at this) z ⟨hz'.1.le, hz'.2.1.le, hz'.2.2.le⟩)
      have hQE {h : ℝ} (hh : h ∈ Ioo 0 ε) : (∫ z in V, ‖DΔ h k G z‖ ^ 2) ≤ EQ :=
        integral_mono_ae ((hQm hh).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)) (integrable_const _)
          (by filter_upwards [ae_restrict_mem (isOpen_smoothDirichletHalfBox _ _).measurableSet] with z hz'
              exact pow_le_pow_left₀ (norm_nonneg _) (hQbound (ρ / 2) h hh.1 (by have := (hsteps hh).2.1; rwa [abs_of_pos hh.1] at this) z ⟨hz'.1.le, hz'.2.1.le, hz'.2.2.le⟩) 2)
      obtain ⟨MC, hMC, hCbound⟩ := exists_dirichletGraphHigherCommutator_bound hf ρ ρ k
      let EC := (3 * MC ^ 2 * ∑ j ∈ Finset.range k, (k.choose j : ℝ) ^ 2) * ((k : ℝ) * E₀)
      have hus : ContDiffOn ℝ (⊤ : ℕ∞) u (HB A ρ) := hs.mono (hb_mono le_rfl hρb.le)
      have hug (i : Fin 2) : MemLp (dirD u (coordDir i)) 2 (volume.restrict (HB A ρ)) :=
        (hg i).mono_measure (Measure.restrict_mono_set volume (hb_mono le_rfl hρb.le))
      obtain ⟨r, hr, _, hrρ, η, B, hB, hηsupp, hη, hηgrad, hηone⟩ := exists_dirichlet_boundary_energy_cutoff (show 0 < ρ / 2 by linarith) hρ
      let M := 2 * (1 + (K : ℝ) ^ 2)
      let E₁ := 2 * M * (EQ + (4 * M + 2 * B ^ 2) * EC + (32 * B ^ 2 * M ^ 3 + 2) * E₀)
      have hM : 0 < M := by dsimp [M]; positivity
      have hEQ0 : 0 ≤ EQ := integral_nonneg fun _ => sq_nonneg _
      have hEC0 : 0 ≤ EC := mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) hE₀)
      have hrW : HB (r / 2) (r / 2) ⊆ W := hb_mono (by linarith) (by linarith)
      refine ⟨r / 2, ε, max E₀ E₁, by linarith, by linarith, by linarith, hε, hE₀.trans (le_max_left _ _), fun h hh j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hjk
      · have hCmE := commFlux_memLp_and_energy k (hmargin hh) hf hus hMC
          (hCbound (ρ / 2) h hh.1 (by have := (hsteps hh).2.1; rwa [abs_of_pos hh.1] at this)) hug
          (fun j hj => hlower hh (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        have hvg (i : Fin 2) : MemLp (dirD (DΔ h k u) (coordDir i)) 2 (volume.restrict V) :=
          (hsmallgrad hh le_rfl i).mono_measure (Measure.restrict_mono_set volume hVW)
        have hvm : MemLp (DΔ h k u) 2 (volume.restrict V) :=
          (dirichletTangentialDifferenceIter_memLp k (hmargin hh) hm).mono_measure
            (Measure.restrict_mono_set volume (hb_mono le_rfl hρb.le))
        have hvE : (∫ z in V, ‖DΔ h k u z‖ ^ 2) ≤ E₀ := by
          have hnm' : ρ + (n : ℝ) * |h| ≤ A := (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (abs_nonneg h))).trans (hsteps hh).2.2.1
          have hnx : MemLp (dirD (DΔ h n u) 1) 2 (volume.restrict W) := by simpa [coordDir] using hsmallgrad hh (Nat.le_succ n) 0
          have hv' := dirichlet_halfBox_tangential_difference_energy_le (show 0 < ρ / 2 by linarith) hρ hh.1 (hsteps hh).2.2.2
            ((dirichletTangentialDifferenceIter_contDiffOn n hnm' hs).mono (hb_mono le_rfl hρb.le))
            ((dirichletTangentialDifferenceIter_memLp n hnm' hm).mono_measure (Measure.restrict_mono_set volume (hb_mono le_rfl hρb.le))) hnx
          exact hv'.trans ((integral_mono_ae (hnx.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)) (gSq_int (hsmallgrad hh (Nat.le_succ n)))
            (Eventually.of_forall fun _ => le_add_of_nonneg_right (sq_nonneg _))).trans (hprev h (hsteps hh).1 n le_rfl))
        have henergy := dirichlet_localized_boundary_energy_bound hρ hM hB η hηsupp hη hηgrad
          ((dirichletTangentialDifferenceIter_continuousOn k (hmargin hh) hc).mono fun _ hz' => ⟨hz'.1, hz'.2.1, hz'.2.2.trans hρb.le⟩)
          ((dirichletTangentialDifferenceIter_contDiffOn k (hmargin hh) hs).mono fun _ hz' => ⟨hz'.1, hz'.2.1, hz'.2.2.trans hρb⟩)
          (fun _ hx => dirichletTangentialDifferenceIter_zero_bottom k (hmargin hh) hz hx) hvm hvg
          (fun i => dirichletShiftedFlux_memLp hf hLip ((k : ℝ) * h) hvg i) hCmE.1 (hQm hh)
          (fun z _ => dirichletShiftedFlux_coercive hLip ((k : ℝ) * h) (DΔ h k u) z)
          (fun z _ => dirichletShiftedFlux_norm_sum_bound hLip ((k : ℝ) * h) (DΔ h k u) z)
          (fun _ hφ => diffIter_weak_eq k (hmargin hh) hf hus (fun z hz' => hstrong z ⟨hz'.1, hz'.2.1, hz'.2.2.trans hρb⟩) hφ)
        have hJbound : (∫ z in V, ‖η z‖ ^ 2 * gSq (DΔ h k u) z) ≤ E₁ := by
          have hbnd := henergy.trans (add_le_add (add_le_add (hQE hh) (mul_le_mul_of_nonneg_left hCmE.2 (by positivity)))
            (mul_le_mul_of_nonneg_left hvE (by positivity)))
          exact ((div_le_iff₀ (show 0 < 2 * M by positivity)).mp hbnd).trans_eq (by dsimp [E₁]; ring)
        have hJi : IntegrableOn (fun z => ‖η z‖ ^ 2 * gSq (DΔ h k u) z) V :=
          (((dirichlet_localized_memLp η (by simpa [coordDir] using hvg 0)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).add
            ((dirichlet_localized_memLp η (by simpa [coordDir] using hvg 1)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))).congr
            (Eventually.of_forall fun z => by change ‖η z * dirD (DΔ h k u) 1 z‖ ^ 2 + ‖η z * dirD (DΔ h k u) Complex.I z‖ ^ 2 = _; simp only [gSq, norm_mul, mul_pow]; ring)
        have hW : (∫ z in HB (r / 2) (r / 2), gSq (DΔ h k u) z) = ∫ z in HB (r / 2) (r / 2), ‖η z‖ ^ 2 * gSq (DΔ h k u) z :=
          setIntegral_congr_fun (isOpen_smoothDirichletHalfBox _ _).measurableSet fun z hzW => by rw [hηone z hzW, norm_one]; simp
        rw [hW]
        exact ((setIntegral_mono_set hJi (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (show HB (r / 2) (r / 2) ⊆ V from fun _ hz' => ⟨hz'.1.trans (by linarith), hz'.2.1, hz'.2.2.trans (by linarith)⟩).eventuallyLE).trans hJbound).trans (le_max_right _ _)
      · have hjn := Nat.le_of_lt_succ hjk
        exact (setIntegral_mono_set (gSq_int (hsmallgrad hh (hjn.trans (Nat.le_succ n))))
          (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hrW.eventuallyLE).trans
          ((hprev h (hsteps hh).1 j hjn).trans (le_max_left _ _))
  obtain ⟨ρ, ε₀, E, hρ, hρA, hρb, hε₀, _, henergy⟩ := hdiff_energy
  let W := HB ρ ρ; let U := HB A b; let μ := volume.restrict W
  let ε := min ε₀ ((A - ρ) / ((n : ℝ) + 1))
  have hε : 0 < ε := lt_min hε₀ (div_pos (by linarith) (by positivity))
  have hWU : W ⊆ U := fun _ hz' => ⟨hz'.1.trans (by linarith), hz'.2.1, hz'.2.2.trans hρb⟩
  have htd_contDiff {v : ℂ → ℂ} (hvs : ContDiffOn ℝ (⊤ : ℕ∞) v U) (j : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (D∂ j v) U := by
    induction j with | zero => exact hvs | succ j ih => exact dirichlet_contDiffOn_dirD (isOpen_smoothDirichletHalfBox A b) ih 1
  have hgrad (j : ℕ) (hj : j ≤ n) (i : Fin 2) : MemLp (D∂ j (dirD u (coordDir i))) 2 μ := by
    let F : ℝ → ℂ → ℂ := fun h => dirD (DΔ h j u) (coordDir i)
    have hstep {h : ℝ} (hh : h ∈ Ioo 0 ε) : h ∈ Ioo 0 ε₀ ∧ ρ + (j : ℝ) * |h| ≤ A := by
      have hh' := (lt_div_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mp (hh.2.trans_le (min_le_right _ _))
      have hjh : (j : ℝ) * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.1.le
      rw [abs_of_pos hh.1]; exact ⟨⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩, by nlinarith⟩
    have hmem {h : ℝ} (hh : h ∈ Ioo 0 ε) (l : Fin 2) : MemLp (dirD (DΔ h j u) (coordDir l)) 2 μ :=
      (dirichletTangentialDifferenceIter_gradient_memLp j (hstep hh).2 hs (hg l)).mono_measure
        (Measure.restrict_mono_set volume (hb_mono le_rfl hρb.le))
    have hbound : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), eLpNorm (F h) 2 μ ≤ ENNReal.ofReal (Real.sqrt E) := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with h hh hhε
      have hhI : h ∈ Ioo (0 : ℝ) ε := ⟨hh, hhε⟩
      refine (ENNReal.toReal_le_toReal (hmem hhI i).eLpNorm_ne_top (by simp)).mp ?_
      rw [dirichlet_eLpNorm_toReal_eq_sqrt_energy (hmem hhI i), ENNReal.toReal_ofReal (Real.sqrt_nonneg E)]
      refine Real.sqrt_le_sqrt ((integral_mono_ae ((hmem hhI i).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)) (gSq_int (hmem hhI))
        (Eventually.of_forall fun z => by
          fin_cases i
          · exact le_add_of_nonneg_right (sq_nonneg _)
          · exact le_add_of_nonneg_left (sq_nonneg _))).trans
        (henergy h (hstep hhI).1 j hj))
    refine lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto hbound
      (fun h => (measurable_fderiv_apply_const ℝ (DΔ h j u) (coordDir i)).aestronglyMeasurable)
      (((htd_contDiff (dirichlet_contDiffOn_dirD (isOpen_smoothDirichletHalfBox A b) hs (coordDir i)) j).continuousOn.aestronglyMeasurable
        (isOpen_smoothDirichletHalfBox A b).measurableSet).mono_measure (Measure.restrict_mono_set volume hWU)) ?_) (by simp)
    filter_upwards [ae_restrict_mem (isOpen_smoothDirichletHalfBox ρ ρ).measurableSet] with z hzW
    exact (dirichletTangentialDifferenceIter_tendsto_of_contDiffOn (isOpen_smoothDirichletHalfBox A b)
      (dirichlet_contDiffOn_dirD (isOpen_smoothDirichletHalfBox A b) hs (coordDir i)) j (hWU hzW)).congr' (by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with h hh hhε
      exact (dirichletTangentialDifferenceIter_dirD j (hstep ⟨hh, hhε⟩).2 hs ⟨hzW.1, hzW.2.1, hzW.2.2.trans hρb⟩ (coordDir i)).symm)
  have hcomm (j : ℕ) : EqOn (dirD (D∂ j u) Complex.I) (D∂ j (dirD u Complex.I)) U := by
    induction j with
    | zero => exact fun _ _ => rfl
    | succ j ih =>
      intro z hz'
      change dirD (dirD (D∂ j u) 1) Complex.I z = dirD (D∂ j (dirD u Complex.I)) 1 z
      rw [dirichlet_dirD_comm (isOpen_smoothDirichletHalfBox A b) (htd_contDiff hs j) hz' 1 Complex.I]
      have heq : dirD (D∂ j u) Complex.I =ᶠ[𝓝 z] D∂ j (dirD u Complex.I) :=
        Filter.eventually_of_mem ((isOpen_smoothDirichletHalfBox A b).mem_nhds hz') fun _ hx => ih hx
      exact congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (heq.fderiv_eq (𝕜 := ℝ))
  refine ⟨ρ, hρ, hρA, hρb, fun j hj => ⟨?_, ?_⟩⟩
  · cases j with
    | zero => exact hm.mono_measure (Measure.restrict_mono_set volume hWU)
    | succ j => simpa only [coordDir, Matrix.cons_val_zero, dirichletTangentialDerivative_succ_right] using hgrad j (by omega) 0
  · exact (show MemLp (D∂ j (dirD u Complex.I)) 2 μ by simpa [coordDir] using hgrad j hj 1).ae_eq (by
      filter_upwards [ae_restrict_mem (isOpen_smoothDirichletHalfBox ρ ρ).measurableSet] with z hzW; exact (hcomm j (hWU hzW)).symm)

end PolyaNeumann

end
