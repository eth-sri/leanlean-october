/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WardDefs

/-! # The right side of the Ward identity for the four-point combination -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

private lemma bpzWCR_integral_comb {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) :
    Integrable (fun a => (((f₁ a : ℝ) : ℂ) + Complex.I * ((f₂ a : ℝ) : ℂ) -
        Complex.I * ((f₃ a : ℝ) : ℂ) + ((f₄ a : ℝ) : ℂ)) / 2) μ ∧
      (((∫ a, f₁ a ∂μ : ℝ) : ℂ) + Complex.I * ((∫ a, f₂ a ∂μ : ℝ) : ℂ) -
          Complex.I * ((∫ a, f₃ a ∂μ : ℝ) : ℂ) + ((∫ a, f₄ a ∂μ : ℝ) : ℂ)) / 2 =
        ∫ a, (((f₁ a : ℝ) : ℂ) + Complex.I * ((f₂ a : ℝ) : ℂ) - Complex.I * ((f₃ a : ℝ) : ℂ) +
          ((f₄ a : ℝ) : ℂ)) / 2 ∂μ := by
  have i₁ := h₁.ofReal; have i₂ := h₂.ofReal.const_mul Complex.I
  have i₃ := h₃.ofReal.const_mul Complex.I; have i₄ := h₄.ofReal
  refine ⟨(((i₁.add i₂).sub i₃).add i₄).div_const _, ?_⟩
  rw [integral_div, integral_add ((i₁.add i₂).sub i₃) i₄, integral_sub (i₁.add i₂) i₃,
    integral_add i₁ i₂, integral_const_mul, integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal]

/-- **The combination of the four Ward right sides.** For the test function `g(x) = x(x-1)/(z-x)`
the combination `(R_{Re,1} + i R_{Im,1} - i R_{Re,i} + R_{Im,i}) / 2` of the right sides of the
real Ward identity equals `(s + 1) (γ² / 4) (J - z (z - 1) D₂)`. -/
theorem bpz_wardRHS_combination {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) :
    ((bpzWardRHS P M γ χ α₁ α₂ α₃ s z Complex.reCLM 1 : ℂ) +
        Complex.I * (bpzWardRHS P M γ χ α₁ α₂ α₃ s z Complex.imCLM 1 : ℂ) -
        Complex.I * (bpzWardRHS P M γ χ α₁ α₂ α₃ s z Complex.reCLM Complex.I : ℂ) +
        (bpzWardRHS P M γ χ α₁ α₂ α₃ s z Complex.imCLM Complex.I : ℂ)) / 2 =
      ((s + 1 : ℝ) : ℂ) * ((γ ^ 2 / 4 : ℝ) : ℂ) *
        ((bpzMomJ P M γ χ α₁ α₂ α₃ s z : ℂ) - z * (z - 1) * bpzMomD2 P M γ χ α₁ α₂ α₃ s z) := by
  let k : ℂ → ℝ := bpzSoftWeight γ χ α₁ α₂ α₃ 0 z
  let H : (ℂ →L[ℝ] ℝ) → ℂ → ℂ → ℂ → ℝ := fun ℓ v x y =>
    (ℓ (bpzG z x) - ℓ (bpzG z y)) * (k x * k y) * bpzKern v (x - y) / 2
  let F : (ℂ →L[ℝ] ℝ) → ℂ → Measure ℂ → ℝ := fun ℓ v m =>
    (s + 1) * ((∫ x, k x ∂m) ^ (-(s + 1) - 1) * (γ ^ 2 * ∫ x, ∫ y, H ℓ v x y ∂m ∂m))
  have hkm : Measurable k := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  have hk0 : ∀ x, 0 ≤ k x := bpzSoftWeight_nonneg (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  have hgood := bpz_singular_integrable_ae (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hχ hα₁ hα₂ hα₃ (by linarith : (1 : ℝ) ≤ s + 1) hz0 hz1
  have hdom := bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hMm hχ hα₁ hα₂ hα₃ (by linarith : (1 : ℝ) ≤ s + 1) hz0 hz1
  have hnoAtoms := gmc_noAtoms_ae P X hX γ hγ hγ2 M hM hMm
  have hregAll := bpz_ae_regular P X hX hγ hγ2 M hM z
  have hpos : ∀ᵐ ω ∂P, 0 < ∫ x, k x ∂M ω := hgood.mono fun ω ⟨_, hpos, hfin⟩ => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hk0) hkm.aestronglyMeasurable]
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  have hk_int : ∀ {m : Measure ℂ}, Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) m → Integrable k m :=
    fun hgi => hgi.mono' hkm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hk0 x)]
      exact le_mul_of_one_le_left (hk0 x) (by linarith [bpz_rpow_neg_two_nonneg (norm_nonneg (x - z))]))
  have hHm : ∀ ℓ v, Measurable (Function.uncurry (H ℓ v)) := fun ℓ v => by
    have hg := bpzWardG_measurable z ℓ
    exact ((((hg.comp measurable_fst).sub (hg.comp measurable_snd)).mul
      ((hkm.comp measurable_fst).mul (hkm.comp measurable_snd))).mul
        ((measurable_bpzKern v).comp (measurable_fst.sub measurable_snd))).div_const _
  have hdbl : ∀ ℓ v, ∃ A : ℝ, 0 ≤ A ∧ ∀ {m : Measure ℂ} [IsFiniteMeasure m],
      (∀ᵐ x ∂m, x ∈ bpzRegular z) → Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) m →
      Integrable (fun p : ℂ × ℂ => H ℓ v p.1 p.2) (m.prod m) ∧
        |∫ x, ∫ y, H ℓ v x y ∂m ∂m| ≤ A * ((∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m) * ∫ x, k x ∂m) := fun ℓ v => by
    obtain ⟨A, hA0, hA⟩ := bpz_g_kern_bound hz0 hz1 ℓ v
    refine ⟨A, hA0, fun {m} _ hreg hgi => ?_⟩
    have hki := hk_int hgi
    have hbi : Integrable (fun p : ℂ × ℂ => A / 2 * ((1 + ‖p.1 - z‖ ^ (-2 : ℝ)) * k p.1 * k p.2 +
        k p.1 * ((1 + ‖p.2 - z‖ ^ (-2 : ℝ)) * k p.2))) (m.prod m) :=
      ((hgi.mul_prod hki).add (hki.mul_prod hgi)).const_mul _
    have hbd : ∀ᵐ p ∂(m.prod m), ‖H ℓ v p.1 p.2‖ ≤
        A / 2 * ((1 + ‖p.1 - z‖ ^ (-2 : ℝ)) * k p.1 * k p.2 +
          k p.1 * ((1 + ‖p.2 - z‖ ^ (-2 : ℝ)) * k p.2)) := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := m) (ν := m)).ae hreg,
        (Measure.quasiMeasurePreserving_snd (μ := m) (ν := m)).ae hreg] with p hp1 hp2
      have hkk := mul_nonneg (hk0 p.1) (hk0 p.2)
      rw [Real.norm_eq_abs, show H ℓ v p.1 p.2 = (ℓ (bpzG z p.1) - ℓ (bpzG z p.2)) * bpzKern v (p.1 - p.2) *
        (k p.1 * k p.2) / 2 by dsimp [H]; ring, abs_div, abs_two, abs_mul, abs_of_nonneg hkk]
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hA p.1 hp1 p.2 hp2) hkk) zero_le_two
      have h2 := mul_nonneg hA0 hkk
      linarith
    have hint := hbi.mono' (hHm ℓ v).aestronglyMeasurable hbd
    refine ⟨hint, ?_⟩
    rw [← integral_prod (fun p : ℂ × ℂ => H ℓ v p.1 p.2) hint, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hbi hbd).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (hgi.mul_prod hki) (hki.mul_prod hgi),
      integral_prod_mul (f := fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) (g := k),
      integral_prod_mul (f := k) (g := fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x)]; ring
  have hFi : ∀ ℓ v, Integrable (fun ω => F ℓ v (M ω)) P := fun ℓ v => by
    obtain ⟨A, hA0, hA⟩ := hdbl ℓ v
    refine (hdom.const_mul ((s + 1) * γ ^ 2 * A)).mono'
      (measurable_const.mul ((((measurable_integral_measure hkm).comp hMm).pow_const _).mul
        (measurable_const.mul (bpz_measurable_double_integral hMm hM.1 hMm hM.1 _ (hHm ℓ v))))).aestronglyMeasurable ?_
    filter_upwards [hregAll, hgood, hpos] with ω hr hg hp
    let _ := hM.1 ω
    have hT := (hA hr hg.1).2
    have hpow : (∫ x, k x ∂M ω) ^ (-(s + 1)) = (∫ x, k x ∂M ω) ^ (-(s + 1) - 1) * ∫ x, k x ∂M ω := by
      rw [← Real.rpow_add_one hp.ne']; ring_nf
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith),
      abs_of_nonneg (Real.rpow_nonneg hp.le _), abs_of_nonneg (sq_nonneg γ)]
    calc _ ≤ (s + 1) * ((∫ x, k x ∂M ω) ^ (-(s + 1) - 1) *
            (γ ^ 2 * (A * ((∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂M ω) * ∫ x, k x ∂M ω)))) := by gcongr
      _ = _ := by rw [hpow]; ring
  obtain ⟨_, _, hD₁⟩ := hdbl Complex.reCLM 1
  obtain ⟨_, _, hD₂⟩ := hdbl Complex.imCLM 1
  obtain ⟨_, _, hD₃⟩ := hdbl Complex.reCLM Complex.I
  obtain ⟨_, _, hD₄⟩ := hdbl Complex.imCLM Complex.I
  have hae : ∀ᵐ ω ∂P, (((F Complex.reCLM 1 (M ω) : ℝ) : ℂ) +
        Complex.I * ((F Complex.imCLM 1 (M ω) : ℝ) : ℂ) -
        Complex.I * ((F Complex.reCLM Complex.I (M ω) : ℝ) : ℂ) +
        ((F Complex.imCLM Complex.I (M ω) : ℝ) : ℂ)) / 2 =
      ((s + 1 : ℝ) : ℂ) * ((γ ^ 2 / 4 : ℝ) : ℂ) *
        ((((∫ x, k x ∂M ω) ^ (-s) : ℝ) : ℂ) - z * (z - 1) *
          ((((∫ x, k x ∂M ω) ^ (-s - 2) : ℝ) : ℂ) * (∫ x, (k x : ℂ) / (z - x) ∂M ω) ^ 2)) := by
    filter_upwards [hnoAtoms, hregAll, hgood, hpos] with ω hno hr hg hp
    let _ := hM.1 ω
    have hki := hk_int hg.1
    have hdi : Integrable (fun x => (k x : ℂ) / (z - x)) (M ω) :=
      hg.1.mono' ((Complex.measurable_ofReal.comp hkm).div
        (measurable_const.sub measurable_id)).aestronglyMeasurable <| hr.mono fun x hx => by
          have hu : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hx.2.2)
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hk0 x), norm_sub_rev z x,
            Real.rpow_neg hu.le, Real.rpow_two, div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right (by rw [← inv_pow]; linarith [sq_nonneg (‖x - z‖⁻¹ - 1 / 2)]) (hk0 x)
    have i₁ := (hD₁ hr hg.1).1; have i₂ := (hD₂ hr hg.1).1
    have i₃ := (hD₃ hr hg.1).1; have i₄ := (hD₄ hr hg.1).1
    have hne : ∀ᵐ p ∂((M ω).prod (M ω)), p.1 ≠ p.2 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl]
      refine Eventually.of_forall fun x => ?_
      rw [ae_iff, show {y : ℂ | ¬((x, y).1 ≠ (x, y).2)} = {x} by ext y; simp [eq_comm]]; exact hno x
    have hpt : ∀ᵐ p ∂((M ω).prod (M ω)), (((H Complex.reCLM 1 p.1 p.2 : ℝ) : ℂ) +
          Complex.I * ((H Complex.imCLM 1 p.1 p.2 : ℝ) : ℂ) -
          Complex.I * ((H Complex.reCLM Complex.I p.1 p.2 : ℝ) : ℂ) +
          ((H Complex.imCLM Complex.I p.1 p.2 : ℝ) : ℂ)) / 2 =
        ((k p.1 : ℂ) * (k p.2 : ℂ) - z * (z - 1) *
          (((k p.1 : ℂ) / (z - p.1)) * ((k p.2 : ℂ) / (z - p.2)))) / 4 := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := M ω) (ν := M ω)).ae hr,
        (Measure.quasiMeasurePreserving_snd (μ := M ω) (ν := M ω)).ae hr, hne] with p hp1 hp2 hxy
      have hxy' : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hxy
      have hzx : z - p.1 ≠ 0 := sub_ne_zero.2 hp1.2.2.symm
      have hzy : z - p.2 ≠ 0 := sub_ne_zero.2 hp2.2.2.symm
      have h1 := bpz_g_kern_combination (z := z) hxy
      have h2 := bpz_g_diff_quot hxy hp1.2.2 hp2.2.2
      have h3 : ((((bpzG z p.1).re - (bpzG z p.2).re) * bpzKern 1 (p.1 - p.2) : ℝ) +
            Complex.I * ((((bpzG z p.1).im - (bpzG z p.2).im) * bpzKern 1 (p.1 - p.2) : ℝ) : ℂ) -
            Complex.I * ((((bpzG z p.1).re - (bpzG z p.2).re) * bpzKern Complex.I (p.1 - p.2) : ℝ) : ℂ) +
            ((((bpzG z p.1).im - (bpzG z p.2).im) * bpzKern Complex.I (p.1 - p.2) : ℝ) : ℂ)) / 2 =
          (1 - z * (z - 1) / ((z - p.1) * (z - p.2))) / 2 := by
        rw [h1, show -(bpzG z p.1 - bpzG z p.2) / (2 * (p.1 - p.2)) =
          -((bpzG z p.1 - bpzG z p.2) / (p.1 - p.2)) / 2 by field_simp, h2]; ring
      dsimp only [H]; simp only [Complex.reCLM_apply, Complex.imCLM_apply]
      push_cast at h3 ⊢
      calc _ = ((k p.1 : ℂ) * (k p.2 : ℂ) / 2) *
            (((((bpzG z p.1).re - (bpzG z p.2).re) * bpzKern 1 (p.1 - p.2) : ℝ) +
              Complex.I * ((((bpzG z p.1).im - (bpzG z p.2).im) * bpzKern 1 (p.1 - p.2) : ℝ) : ℂ) -
              Complex.I * ((((bpzG z p.1).re - (bpzG z p.2).re) * bpzKern Complex.I (p.1 - p.2) : ℝ) : ℂ) +
              ((((bpzG z p.1).im - (bpzG z p.2).im) * bpzKern Complex.I (p.1 - p.2) : ℝ) : ℂ)) / 2) := by
              push_cast; ring
        _ = ((k p.1 : ℂ) * (k p.2 : ℂ) / 2) * ((1 - z * (z - 1) / ((z - p.1) * (z - p.2))) / 2) := by
              rw [h3]
        _ = _ := by field_simp; ring
    have hc : (((∫ x, ∫ y, H Complex.reCLM 1 x y ∂M ω ∂M ω : ℝ) : ℂ) +
          Complex.I * ((∫ x, ∫ y, H Complex.imCLM 1 x y ∂M ω ∂M ω : ℝ) : ℂ) -
          Complex.I * ((∫ x, ∫ y, H Complex.reCLM Complex.I x y ∂M ω ∂M ω : ℝ) : ℂ) +
          ((∫ x, ∫ y, H Complex.imCLM Complex.I x y ∂M ω ∂M ω : ℝ) : ℂ)) / 2 =
        ((((∫ x, k x ∂M ω : ℝ) : ℂ)) ^ 2 - z * (z - 1) * (∫ x, (k x : ℂ) / (z - x) ∂M ω) ^ 2) / 4 := by
      rw [← integral_prod _ i₁, ← integral_prod _ i₂, ← integral_prod _ i₃, ← integral_prod _ i₄,
        (bpzWCR_integral_comb i₁ i₂ i₃ i₄).2, integral_congr_ae hpt, integral_div,
        integral_sub (hki.ofReal.mul_prod hki.ofReal) ((hdi.mul_prod hdi).const_mul _),
        integral_const_mul, integral_prod_mul (f := fun x => (k x : ℂ)) (g := fun x => (k x : ℂ)),
        integral_prod_mul (f := fun x => (k x : ℂ) / (z - x)) (g := fun x => (k x : ℂ) / (z - x)),
        integral_complex_ofReal]; ring
    dsimp only [F]
    rw [show -(s + 1) - 1 = -s - 2 by ring,
      show (∫ x, k x ∂M ω) ^ (-s) = (∫ x, k x ∂M ω) ^ (-s - 2) * (∫ x, k x ∂M ω) ^ 2 by
        rw [← Real.rpow_two, ← Real.rpow_add hp]; ring_nf]
    push_cast at hc ⊢
    linear_combination (((s + 1 : ℝ) : ℂ) * ((∫ x, k x ∂M ω) ^ (-s - 2) : ℝ) * (γ : ℂ) ^ 2) * hc
  have hF₁ := hFi Complex.reCLM 1; have hF₂ := hFi Complex.imCLM 1
  have hF₃ := hFi Complex.reCLM Complex.I; have hF₄ := hFi Complex.imCLM Complex.I
  have ⟨hcomb, hcombEq⟩ := bpzWCR_integral_comb hF₁ hF₂ hF₃ hF₄
  have hJc : Integrable (fun ω => (((∫ x, k x ∂M ω) ^ (-s) : ℝ) : ℂ)) P :=
    (hdom.mono' (((measurable_integral_measure hkm).comp hMm).pow_const _).aestronglyMeasurable <| by
      filter_upwards [hgood, hpos] with ω hg hp
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
        show (∫ x, k x ∂M ω) ^ (-s) = (∫ x, k x ∂M ω) ^ (-(s + 1)) * ∫ x, k x ∂M ω by
          rw [← Real.rpow_add_one hp.ne']; ring_nf]
      exact mul_le_mul_of_nonneg_left (integral_mono (hk_int hg.1) hg.1 fun x =>
        le_mul_of_one_le_left (hk0 x) (by linarith [bpz_rpow_neg_two_nonneg (norm_nonneg (x - z))]))
        (Real.rpow_nonneg hp.le _)).ofReal
  have hc' : ((s + 1 : ℝ) : ℂ) * ((γ ^ 2 / 4 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (by positivity : (s + 1 : ℝ) ≠ 0))
      (by exact_mod_cast (by positivity : (γ ^ 2 / 4 : ℝ) ≠ 0))
  have hD2 : Integrable (fun ω => z * (z - 1) *
      ((((∫ x, k x ∂M ω) ^ (-s - 2) : ℝ) : ℂ) * (∫ x, (k x : ℂ) / (z - x) ∂M ω) ^ 2)) P :=
    (hJc.sub (hcomb.div_const (((s + 1 : ℝ) : ℂ) * ((γ ^ 2 / 4 : ℝ) : ℂ)))).congr <|
      hae.mono fun ω hω => by simp only [Pi.sub_apply]; rw [hω, mul_div_cancel_left₀ _ hc']; ring
  change (((∫ ω, F Complex.reCLM 1 (M ω) ∂P : ℝ) : ℂ) +
      Complex.I * ((∫ ω, F Complex.imCLM 1 (M ω) ∂P : ℝ) : ℂ) -
      Complex.I * ((∫ ω, F Complex.reCLM Complex.I (M ω) ∂P : ℝ) : ℂ) +
      ((∫ ω, F Complex.imCLM Complex.I (M ω) ∂P : ℝ) : ℂ)) / 2 = _
  rw [hcombEq, integral_congr_ae hae, integral_const_mul, integral_sub hJc hD2,
    integral_const_mul, integral_complex_ofReal]; rfl

end DOZZ.Proofs
