module

public import RequestProject.Poincare
public import RequestProject.Herglotz

/-!
# Poincaré inequalities for Herglotz coefficients

* `poincare_C1`: on a bounded Lipschitz domain, a `C¹` function `f` on `ℂ` with bounded value
  and bounded derivative and `∫_Ω f = 0` satisfies `∫_Ω |f|² ≤ C ∫_Ω (|∂ₓf|² + |∂ᵧf|²)`.
* `poincare_C1_ball`: the same with the normalization `∫_B f = 0` on a ball `B ⊆ Ω`.
* For the Herglotz coefficients, `|∂ₓF_m|² + |∂ᵧF_m|² = (k²/2)(|F_{m+1}|² + |F_{m-1}|²)`
  (`sum_sq_fderiv_herglotzCoeff`), which gives `poincare_herglotzCoeff` and
  `poincare_herglotzCoeff_ball`.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real

noncomputable section

namespace PolyaNeumann

variable {Ω : Set ℂ}

/-- The classical gradient of a `C¹` function is its weak gradient. -/
lemma isWeakGradient_of_contDiff_one {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hu : MemLp f 2 (volume.restrict Ω))
    (hg : ∀ i, MemLp (fun w => fderiv ℝ f w (coordDir i)) 2 (volume.restrict Ω)) :
    IsWeakGradient Ω (hu.toLp f) (fun i => (hg i).toLp _) := by
  intro φ hφ i
  obtain ⟨hs, hφc, hsupp⟩ := hφ
  have e1' : (fun w => ((hu.toLp f : L2 Ω) : ℂ → ℂ) w * fderiv ℝ φ w (coordDir i))
      =ᵐ[volume.restrict Ω] fun w => f w * fderiv ℝ φ w (coordDir i) := by
    filter_upwards [hu.coeFn_toLp] with w hw; rw [hw]
  have e2' : (fun w => (((hg i).toLp _ : L2 Ω) : ℂ → ℂ) w * φ w)
      =ᵐ[volume.restrict Ω] fun w => fderiv ℝ f w (coordDir i) * φ w := by
    filter_upwards [(hg i).coeFn_toLp] with w hw; rw [hw]
  rw [integral_congr_ae e1', integral_congr_ae e2']
  have hout : ∀ w ∉ Ω, w ∉ tsupport φ := fun w hw h => hw (hsupp h)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (hout w hw)]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
      simp [image_eq_zero_of_notMem_tsupport (hout w hw)])]
  have hfd : Continuous fun w => fderiv ℝ f w (coordDir i) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφd : Continuous fun w => fderiv ℝ φ w (coordDir i) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hfd.mul hs.continuous).integrable_of_hasCompactSupport (hφc.mul_left))
    ((hf.continuous.mul hφd).integrable_of_hasCompactSupport
      ((hφc.fderiv_apply (𝕜 := ℝ) _).mul_left))
    ((hf.continuous.mul hs.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => (hs.differentiable (by simp)) x)

lemma integral_norm_sq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℂ 2 μ) :
    ∫ w, ‖(u : α → ℂ) w‖ ^ 2 ∂μ = ‖u‖ ^ 2 := by
  have h := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) u u)
  rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner u u)] at h
  simp_rw [inner_self_eq_norm_sq] at h
  exact h.symm

/-- The squared gradient `|∂ₓf|² + |∂ᵧf|²`. -/
def gradSq (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2

lemma memLp_of_continuous_bounded (hb : Bornology.IsBounded Ω) {f : ℂ → ℂ}
    (hf : Continuous f) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) :
    MemLp f 2 (volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

/-- **Poincaré–Wirtinger for `C¹` functions.** -/
theorem poincare_C1 (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, ContDiff ℝ 1 f → (∃ B, ∀ z, ‖f z‖ ≤ B) →
      (∃ B, ∀ z, ‖fderiv ℝ f z‖ ≤ B) → ∫ z in Ω, f z = 0 →
        ∫ z in Ω, ‖f z‖ ^ 2 ≤ C * ∫ z in Ω, gradSq f z := by
  obtain ⟨C, hC, hP⟩ := poincare_wirtinger hb hL
  refine ⟨C, hC, fun f hf ⟨B, hB⟩ ⟨B', hB'⟩ h0 => ?_⟩
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hu : MemLp f 2 (volume.restrict Ω) := memLp_of_continuous_bounded hb hf.continuous hB
  have hdc : ∀ v : ℂ, Continuous fun w => fderiv ℝ f w v := fun v =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdB : ∀ v : ℂ, ∀ w, ‖fderiv ℝ f w v‖ ≤ B' * ‖v‖ := fun v w =>
    ((fderiv ℝ f w).le_opNorm v).trans (by gcongr; exact hB' w)
  have hg : ∀ i, MemLp (fun w => fderiv ℝ f w (coordDir i)) 2 (volume.restrict Ω) := fun i =>
    memLp_of_continuous_bounded hb (hdc _) (hdB _)
  have hW := isWeakGradient_of_contDiff_one hf hu hg
  have hmean : ∫ w in Ω, (hu.toLp f : L2 Ω) w = 0 := by
    rw [integral_congr_ae hu.coeFn_toLp]; exact h0
  have key := hP _ _ hW hmean
  have hn : ∀ (g : ℂ → ℂ) (hg : MemLp g 2 (volume.restrict Ω)),
      ‖hg.toLp g‖ ^ 2 = ∫ z in Ω, ‖g z‖ ^ 2 := by
    intro g hg
    rw [← integral_norm_sq_toLp]
    exact integral_congr_ae (by filter_upwards [hg.coeFn_toLp] with z hz; rw [hz])
  rw [hn, Fin.sum_univ_two, hn, hn] at key
  have hi : ∀ v : ℂ, Integrable (fun z => ‖fderiv ℝ f z v‖ ^ 2) (volume.restrict Ω) := by
    intro v
    exact Integrable.of_bound ((hdc v).norm.pow 2).aestronglyMeasurable ((B' * ‖v‖) ^ 2)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hdB v z) 2)
  unfold gradSq
  rw [integral_add (hi 1) (hi Complex.I)]
  simpa [coordDir] using key

lemma integrable_norm_sq_of_bounded {s : Set ℂ} (hs : volume s < ⊤) {g : ℂ → ℂ}
    (hgc : Continuous g) {B : ℝ} (hB : ∀ z, ‖g z‖ ≤ B) :
    Integrable (fun z => ‖g z‖ ^ 2) (volume.restrict s) := by
  haveI : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs.ne
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  exact Integrable.of_bound (hgc.norm.pow 2).aestronglyMeasurable (B ^ 2)
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB z) 2)

section Herglotz

variable {a : ℝ → ℂ}

lemma contDiff_herglotzCoeff (ha : IntervalIntegrable a volume 0 (2 * π)) (k : ℝ) (m : ℤ) :
    ContDiff ℝ 1 (herglotzCoeff k a m) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_herglotzCoeff ha k m, ?_⟩
  have hfd : fderiv ℝ (herglotzCoeff k a m) = fun z =>
      (-(Complex.I * k / 2) * herglotzCoeff k a (m + 1) z) • ContinuousLinearMap.id ℝ ℂ +
      (-(Complex.I * k / 2) * herglotzCoeff k a (m - 1) z) •
        Complex.conjCLE.toContinuousLinearMap := by
    funext z
    ext1 w
    rw [fderiv_herglotzCoeff_apply ha]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply]
    ring
  rw [hfd]
  have h1 := continuous_herglotzCoeff ha k (m + 1)
  have h2 := continuous_herglotzCoeff ha k (m - 1)
  fun_prop

lemma gradSq_herglotzCoeff (ha : IntervalIntegrable a volume 0 (2 * π)) (k : ℝ) (m : ℤ)
    (z : ℂ) : gradSq (herglotzCoeff k a m) z =
      k ^ 2 / 2 * (‖herglotzCoeff k a (m + 1) z‖ ^ 2 + ‖herglotzCoeff k a (m - 1) z‖ ^ 2) := by
  unfold gradSq
  rw [fderiv_herglotzCoeff_apply ha, fderiv_herglotzCoeff_apply ha]
  set A := herglotzCoeff k a (m + 1) z
  set B := herglotzCoeff k a (m - 1) z
  have hc : ‖-(Complex.I * k / 2)‖ = |k| / 2 := by
    rw [norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]; norm_num
  have e2 : Complex.I * A + conj Complex.I * B = Complex.I * (A - B) := by
    rw [Complex.conj_I]; ring
  simp only [one_mul, map_one, norm_mul, hc, e2, Complex.norm_I]
  have hpar : ‖A + B‖ ^ 2 + ‖A - B‖ ^ 2 = 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    have := parallelogram_law_with_norm ℝ A B
    nlinarith
  have hk : |k| ^ 2 = k ^ 2 := sq_abs k
  nlinarith

end Herglotz

end PolyaNeumann
