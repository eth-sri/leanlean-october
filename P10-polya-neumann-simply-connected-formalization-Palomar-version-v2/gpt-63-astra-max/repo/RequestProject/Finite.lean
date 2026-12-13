module

public import RequestProject.Defs

@[expose] public section

open MeasureTheory

noncomputable section

namespace PolyaNeumann

open scoped ComplexConjugate InnerProductSpace

lemma norm_sq_toLp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let u := hf.toLp f
  have h := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) u u)
  rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner u u)] at h
  simp_rw [inner_self_eq_norm_sq] at h
  rw [h]
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun z : ℂ => ‖z‖ ^ 2))

lemma inner_toLp_pair {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp only [RCLike.inner_apply', hfx, hgx]

lemma integrable_conj_mul_of_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => conj (f x) * g x) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp only [RCLike.inner_apply', hfx, hgx]

lemma norm_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖^2 ≤ μ.real Set.univ * ∫ x, ‖f x‖^2 ∂μ := by
  have h : MemLp (fun _ => (1:ℂ)) 2 μ := memLp_const _
  have hi := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
    (h.toLp _) (hf.toLp _)) 2
  rw [inner_toLp_pair,mul_pow,norm_sq_toLp_eq_integral,norm_sq_toLp_eq_integral] at hi
  simpa using hi

lemma memLp_continuousOn_compact {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ] {A : Set α}
    (hA : IsCompact A) {f : α → ℂ} (hf : Continuous f) : MemLp f 2 (μ.restrict A) := by
  exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (((hf.norm.pow 2).continuousOn).integrableOn_compact hA)

variable {Ω : Set ℂ}

lemma norm_coordDir (i : Fin 2) : ‖coordDir i‖ = 1 := by
  fin_cases i <;> simp [coordDir]

lemma smooth_ibp {f φ : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hφ : TestFunction Ω φ) (v : ℂ) :
    ∫ x, f x * fderiv ℝ φ x v = -∫ x, fderiv ℝ f x v * φ x := by
  obtain ⟨hs,hφc,-⟩ := hφ
  have hfd : Continuous fun w => fderiv ℝ f w v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφd : Continuous fun w => fderiv ℝ φ w v :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hfd.mul hs.continuous).integrable_of_hasCompactSupport (hφc.mul_left))
    ((hf.continuous.mul hφd).integrable_of_hasCompactSupport
      ((hφc.fderiv_apply (𝕜 := ℝ) _).mul_left))
    ((hf.continuous.mul hs.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => (hs.differentiable (by simp)) x)

lemma rayleigh_le {Ω : Set ℂ} {u : L2 Ω} (hu : u ≠ 0)
    {g : Fin 2 → L2 Ω} (hg : IsWeakGradient Ω u g) :
    rayleigh Ω u ≤ ENNReal.ofReal ((∑ i, ‖g i‖ ^ 2) / ‖u‖ ^ 2) := by
  have hsq : ∀ x : L2 Ω, (‖x‖₊ : ENNReal) ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := fun x => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
  refine le_trans (ENNReal.div_le_div_right (show neumannEnergy Ω u ≤ _ from iInf₂_le g hg) _) ?_
  rw [hsq u, ENNReal.ofReal_div_of_pos
    (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  simp [hsq]

end PolyaNeumann
end
