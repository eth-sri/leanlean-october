/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.MomentMeas
public import DOZZ.FourPoint.BPZ.WardDefs

/-! # The complex combination of the four real Ward left sides -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- **The combination of the four real Ward left sides.** For the test functions `Re g`, `Im g`
in the directions `1`, `i`, the combination `(L_{Re,1} + i L_{Im,1} - i L_{Re,i} + L_{Im,i}) / 2`
of the left sides `bpzWardLHS` is the explicit combination of the moments `J`, `E₁`, `D₁`. -/
theorem bpz_wardLHS_combination {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) :
    ((bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.reCLM 1 : ℂ) +
        Complex.I * (bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.imCLM 1 : ℂ) -
        Complex.I * (bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.reCLM Complex.I : ℂ) +
        (bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.imCLM Complex.I : ℂ)) / 2 =
      ((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ) * (bpzMomJ P M γ χ α₁ α₂ α₃ s z : ℂ) +
        (((γ * χ / 2 : ℝ) : ℂ) * (2 * z - 1) - ((γ * α₁ / 2 : ℝ) : ℂ) * (z - 1) -
          ((γ * α₂ / 2 : ℝ) : ℂ) * z) * bpzMomE1 P M γ χ α₁ α₂ α₃ s z +
        ((1 - γ * χ / 2 : ℝ) : ℂ) * (z * (z - 1)) * bpzMomD1 P M γ χ α₁ α₂ α₃ s z := by
  let comb : ℝ → ℝ → ℝ → ℝ → ℂ := fun a b c d =>
    ((a : ℂ) + Complex.I * (b : ℂ) - Complex.I * (c : ℂ) + (d : ℂ)) / 2
  let k : ℂ → ℝ := bpzSoftWeight γ χ α₁ α₂ α₃ 0 z
  let g : ℂ → ℝ := fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x
  let F : (ℂ →L[ℝ] ℝ) → ℂ → ℂ → ℝ := fun ℓ v x =>
    fderiv ℝ (fun x => ℓ (bpzG z x) * bpzTildeWeight γ χ α₁ α₂ z x) x v *
      normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ))
  let c₀ : ℂ := ((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ)
  let c₁ : ℂ := ((γ * χ / 2 : ℝ) : ℂ) * (2 * z - 1) - ((γ * α₁ / 2 : ℝ) : ℂ) * (z - 1) -
    ((γ * α₂ / 2 : ℝ) : ℂ) * z
  let c₂ : ℂ := ((1 - γ * χ / 2 : ℝ) : ℂ) * (z * (z - 1))
  have hintComb {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b c d : α → ℝ}
      (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ) :
      comb (∫ t, a t ∂μ) (∫ t, b t ∂μ) (∫ t, c t ∂μ) (∫ t, d t ∂μ) =
        ∫ t, comb (a t) (b t) (c t) (d t) ∂μ := by
    simp only [comb]
    rw [integral_div, integral_add ((ha.ofReal.add (hb.ofReal.const_mul _)).sub (hc.ofReal.const_mul _)) hd.ofReal,
      integral_sub (ha.ofReal.add (hb.ofReal.const_mul _)) (hc.ofReal.const_mul _),
      integral_add ha.ofReal (hb.ofReal.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal]
  have hint3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ : α → ℂ}
      (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
      ∫ t, (c₀ * f₁ t + c₁ * f₂ t + c₂ * f₃ t) ∂μ =
        c₀ * ∫ t, f₁ t ∂μ + c₁ * ∫ t, f₂ t ∂μ + c₂ * ∫ t, f₃ t ∂μ := by
    rw [integral_add ((h₁.const_mul c₀).add (h₂.const_mul c₁)) (h₃.const_mul c₂),
      integral_add (h₁.const_mul c₀) (h₂.const_mul c₁),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hk_le_g (x : ℂ) : k x ≤ g x :=
    le_mul_of_one_le_left (bpzSoftWeight_nonneg 0 z x) (by linarith [bpz_rpow_neg_two_nonneg (norm_nonneg (x - z))])
  have hdiv1 (x : ℂ) : ‖(k x : ℂ) / (z - x)‖ ≤ g x := by
    have hk0 := bpzSoftWeight_nonneg (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z x
    rcases eq_or_ne x z with rfl | hxz
    · simpa [g] using mul_nonneg (by linarith [bpz_rpow_neg_two_nonneg (norm_nonneg (0 : ℂ))]) hk0
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk0, norm_sub_rev z x,
        bpz_rpow_neg_two (norm_nonneg _), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by rw [← inv_pow]; linarith [sq_nonneg (‖x - z‖⁻¹ - 1 / 2)]) hk0
  have hdiv2 (x : ℂ) : ‖(k x : ℂ) / (z - x) ^ 2‖ ≤ g x := by
    have hk0 := bpzSoftWeight_nonneg (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z x
    rcases eq_or_ne x z with rfl | hxz
    · simpa [g] using mul_nonneg (by linarith [bpz_rpow_neg_two_nonneg (norm_nonneg (0 : ℂ))]) hk0
    · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk0, norm_sub_rev z x,
        bpz_rpow_neg_two (norm_nonneg _), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [inv_nonneg.mpr (sq_nonneg ‖x - z‖)]) hk0
  have hFm (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) : Measurable (F ℓ v) :=
    (measurable_fderiv_apply_const ℝ _ v).mul (bpz_measurable_normPlus.pow_const _)
  have hFbd (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ bpzRegular z, |F ℓ v x| ≤ A * g x := by
    obtain ⟨A, hA0, hA⟩ := bpz_g_fderiv_bound (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) hz0 hz1 ℓ v
    exact ⟨A, hA0, fun x hx => by
      have hn : 0 ≤ normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) := Real.rpow_nonneg (bpz_normPlus_pos x).le _
      rw [show F ℓ v x = _ from rfl, abs_mul, abs_of_nonneg hn, show g x = _ from rfl, bpzSoftWeight_zero_eq]
      exact (mul_le_mul_of_nonneg_right (hA x hx) hn).trans_eq (by ring)⟩
  have hq1 : 1 ≤ s + 1 := by linarith
  have hgood : ∀ᵐ ω ∂P, Integrable g (M ω) ∧ 0 < ∫ x, k x ∂M ω ∧ ∀ᵐ x ∂M ω, x ∈ bpzRegular z := by
    filter_upwards [bpz_singular_integrable_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ hq1 hz0 hz1,
      bpz_ae_regular P X hX hγ hγ2 M hM z] with ω ⟨hg, hpos, hfin⟩ hreg
    have h := bpzSoftI_eq_toReal (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 (M ω) z
    rw [bpzSoftI_eq_integral] at h
    exact ⟨hg, h ▸ ENNReal.toReal_pos hpos.ne' hfin.ne, hreg⟩
  have hdom : Integrable (fun ω => (∫ x, k x ∂M ω) ^ (-(s + 1)) * ∫ x, g x ∂M ω) P :=
    bpz_singular_dom_integrable P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃ hq1 hz0 hz1
  have hdom' : Integrable (fun ω => (∫ x, k x ∂M ω) ^ (-s - 1) * ∫ x, g x ∂M ω) P := by
    rwa [show -s - 1 = -(s + 1) by ring]
  have hIm : Measurable fun ω => ∫ x, k x ∂M ω :=
    (measurable_integral_measure (measurable_bpzSoftWeight 0 z)).comp hMm
  have hFout (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
      Integrable (fun ω => (∫ x, k x ∂M ω) ^ (-(s + 1)) * ∫ x, F ℓ v x ∂M ω) P := by
    obtain ⟨A, -, hA⟩ := hFbd ℓ v
    refine (hdom.const_mul A).mono'
      (((hIm.pow_const _).mul ((measurable_integral_measure (hFm ℓ v)).comp hMm)).aestronglyMeasurable)
      (hgood.mono fun ω ⟨hg, hpos, hreg⟩ => ?_)
    have h0 : 0 ≤ (∫ x, k x ∂M ω) ^ (-(s + 1)) := Real.rpow_nonneg hpos.le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, ← Real.norm_eq_abs]
    have h1 := norm_integral_le_of_norm_le (hg.const_mul A)
      (hreg.mono fun x hx => by rw [Real.norm_eq_abs]; exact hA x hx)
    rw [integral_const_mul] at h1
    exact (mul_le_mul_of_nonneg_left h1 h0).trans_eq (by ring)
  have hCout {f : ℂ → ℂ} (hf : Measurable f) (hfg : ∀ x, ‖f x‖ ≤ g x) :
      Integrable (fun ω => (((∫ x, k x ∂M ω) ^ (-s - 1) : ℝ) : ℂ) * ∫ x, f x ∂M ω) P := by
    refine hdom'.mono' ((Complex.measurable_ofReal.comp (hIm.pow_const _)).aestronglyMeasurable.mul
      ((bpz_stronglyMeasurable_integral_measure hf.stronglyMeasurable).comp_measurable hMm).aestronglyMeasurable)
      (hgood.mono fun ω ⟨hg, hpos, -⟩ => ?_)
    have h0 : 0 ≤ (∫ x, k x ∂M ω) ^ (-s - 1) := Real.rpow_nonneg hpos.le _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hg (Eventually.of_forall hfg)) h0
  have hJ : Integrable (fun ω => (((∫ x, k x ∂M ω) ^ (-s) : ℝ) : ℂ)) P :=
    (hdom'.mono' (hIm.pow_const (-s)).aestronglyMeasurable (hgood.mono fun ω ⟨hg, hpos, -⟩ => by
      have hk := hg.mono' (measurable_bpzSoftWeight 0 z).aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (bpzSoftWeight_nonneg 0 z x)]; exact hk_le_g x)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← bpzRpow_pred_mul hpos (-s)]
      exact mul_le_mul_of_nonneg_left (integral_mono hk hg hk_le_g) (Real.rpow_nonneg hpos.le _))).ofReal
  have hkm : Measurable fun x => (k x : ℂ) := Complex.measurable_ofReal.comp (measurable_bpzSoftWeight 0 z)
  have hE := hCout (hkm.div (measurable_const.sub measurable_id)) hdiv1
  have hD := hCout (hkm.div ((measurable_const.sub measurable_id).pow_const 2)) hdiv2
  change comb (∫ ω, (∫ x, k x ∂M ω) ^ (-(s + 1)) * ∫ x, F Complex.reCLM 1 x ∂M ω ∂P)
    (∫ ω, (∫ x, k x ∂M ω) ^ (-(s + 1)) * ∫ x, F Complex.imCLM 1 x ∂M ω ∂P)
    (∫ ω, (∫ x, k x ∂M ω) ^ (-(s + 1)) * ∫ x, F Complex.reCLM Complex.I x ∂M ω ∂P)
    (∫ ω, (∫ x, k x ∂M ω) ^ (-(s + 1)) * ∫ x, F Complex.imCLM Complex.I x ∂M ω ∂P) = _
  rw [hintComb (hFout _ _) (hFout _ _) (hFout _ _) (hFout _ _)]
  rw [integral_congr_ae (hgood.mono fun ω ⟨hg, hpos, hreg⟩ => ?_)]
  · rw [hint3 hJ hE hD, integral_complex_ofReal]; rfl
  · have hFi (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) : Integrable (F ℓ v) (M ω) := by
      obtain ⟨A, -, hA⟩ := hFbd ℓ v
      exact (hg.const_mul A).mono' (hFm ℓ v).aestronglyMeasurable
        (hreg.mono fun x hx => by rw [Real.norm_eq_abs]; exact hA x hx)
    have hki : Integrable (fun x => (k x : ℂ)) (M ω) :=
      (hg.mono' (measurable_bpzSoftWeight 0 z).aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (bpzSoftWeight_nonneg 0 z x)]; exact hk_le_g x)).ofReal
    have hd1 : Integrable (fun x => (k x : ℂ) / (z - x)) (M ω) :=
      hg.mono' (hkm.div (measurable_const.sub measurable_id)).aestronglyMeasurable (Eventually.of_forall hdiv1)
    have hd2 : Integrable (fun x => (k x : ℂ) / (z - x) ^ 2) (M ω) :=
      hg.mono' (hkm.div ((measurable_const.sub measurable_id).pow_const 2)).aestronglyMeasurable (Eventually.of_forall hdiv2)
    have hcmul (r a b c d : ℝ) : comb (r * a) (r * b) (r * c) (r * d) = (r : ℂ) * comb a b c d := by
      simp only [comb]; push_cast; ring
    rw [hcmul, hintComb (hFi _ _) (hFi _ _) (hFi _ _) (hFi _ _)]
    have hinner : ∫ x, comb (F Complex.reCLM 1 x) (F Complex.imCLM 1 x)
        (F Complex.reCLM Complex.I x) (F Complex.imCLM Complex.I x) ∂M ω =
        c₀ * ((∫ x, k x ∂M ω : ℝ) : ℂ) + c₁ * (∫ x, (k x : ℂ) / (z - x) ∂M ω) +
          c₂ * (∫ x, (k x : ℂ) / (z - x) ^ 2 ∂M ω) := by
      rw [← integral_complex_ofReal, ← hint3 hki hd1 hd2]
      refine integral_congr_ae (hreg.mono fun x hx => ?_)
      have hW := bpz_wirtinger_g_tildeWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) hx
      rw [bpz_g_coefficients hx] at hW
      simp only [comb, F, Complex.reCLM_apply, Complex.imCLM_apply, show bpzG = bpzGfun from rfl,
        k, bpzSoftWeight_zero_eq, c₀, c₁, c₂]
      generalize normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) = r
      push_cast at hW ⊢
      linear_combination (r : ℂ) * hW
    rw [hinner, show -(s + 1) = -s - 1 by ring]
    have hIc : (((∫ x, k x ∂M ω) ^ (-s - 1) : ℝ) : ℂ) * ((∫ x, k x ∂M ω : ℝ) : ℂ) =
        (((∫ x, k x ∂M ω) ^ (-s) : ℝ) : ℂ) := by exact_mod_cast bpzRpow_pred_mul hpos (-s)
    linear_combination c₀ * hIc

end DOZZ.Proofs
