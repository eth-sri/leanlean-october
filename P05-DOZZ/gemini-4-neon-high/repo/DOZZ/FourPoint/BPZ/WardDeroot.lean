/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WardMixed
public import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The signed cutoff rooting identity. -/
theorem bpz_cutoff_deroot_real (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (hMm : Measurable M) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ)
    (F : ℂ → Measure ℂ → Measure ℂ → ℝ)
    (hFm : Measurable (fun p : Ω × ℂ => F p.2 (regularizedGMC P Xc γ r p.1) (M p.1)))
    (hFx : ∀ x, Measurable (fun q : Measure ℂ × Measure ℂ => F x q.1 q.2))
    (hint : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
      ∂regularizedGMC P Xc γ r ω ∂P < ⊤) :
    ∫ ω, ∫ x, F x (regularizedGMC P Xc γ r ω) (M ω) ∂regularizedGMC P Xc γ r ω ∂P =
      ∫ x, normPlus x ^ (-4 : ℝ) *
        ∫ ω, F x ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
          ((M ω).withDensity (bpzLimRootDensity γ r x)) ∂P := by
  let _ : IsProbabilityMeasure P := hX.1
  set Mr : Ω → Measure ℂ := fun ω => regularizedGMC P Xc γ r ω
  set T₁ : ℂ → Ω → Measure ℂ := fun x ω => (Mr ω).withDensity (bpzCutRootDensity γ r x)
  set T₂ : ℂ → Ω → Measure ℂ := fun x ω => (M ω).withDensity (bpzLimRootDensity γ r x)
  set Hp : ℂ → Measure ℂ → Measure ℂ → ℝ≥0∞ := fun x m₁ m₂ => ENNReal.ofReal (F x m₁ m₂)
  set Hn : ℂ → Measure ℂ → Measure ℂ → ℝ≥0∞ := fun x m₁ m₂ => ENNReal.ofReal (-F x m₁ m₂)
  have hHpm : Measurable (fun p : Ω × ℂ => Hp p.2 (Mr p.1) (M p.1)) := ENNReal.measurable_ofReal.comp hFm
  have hHnm : Measurable (fun p : Ω × ℂ => Hn p.2 (Mr p.1) (M p.1)) := ENNReal.measurable_ofReal.comp hFm.neg
  have hHpx (x : ℂ) : Measurable (fun q : Measure ℂ × Measure ℂ => Hp x q.1 q.2) := ENNReal.measurable_ofReal.comp (hFx x)
  have hHnx (x : ℂ) : Measurable (fun q : Measure ℂ × Measure ℂ => Hn x q.1 q.2) := ENNReal.measurable_ofReal.comp (hFx x).neg
  have hp := bpz_cutoff_deroot P X hX hγ hγ2 M hM Xc hXc r Hp hHpm hHpx
  have hn := bpz_cutoff_deroot P X hX hγ hγ2 M hM Xc hXc r Hn hHnm hHnx
  have habs : ∀ x m₁ m₂, ENNReal.ofReal |F x m₁ m₂| = Hp x m₁ m₂ + Hn x m₁ m₂ := fun x m₁ m₂ => by
    simp only [Hp, Hn]
    rcases le_total 0 (F x m₁ m₂) with h | h
    · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
  have hVm := measurable_bpz_circle_variance P Xc hXc.1 r
  have hlinM : ∀ (G : Ω × ℂ → ℝ≥0∞), Measurable G → Measurable (fun ω => ∫⁻ x, G (ω, x) ∂Mr ω) := fun G hG => by
    let dens : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * ∫ ω', Xc ω' p.2 r ^ 2 ∂P) * normPlus p.2 ^ (-4 : ℝ))
    have hdm : Measurable dens := ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (((hXc.1 r).const_mul γ).sub ((hVm.comp measurable_snd).const_mul _))).mul
        ((bpz_measurable_normPlus.comp measurable_snd).pow_const _))
    have heq (ω : Ω) : ∫⁻ x, G (ω, x) ∂Mr ω = ∫⁻ x, dens (ω, x) * G (ω, x) := by
      change ∫⁻ x, G (ω, x) ∂(volume.withDensity fun x => dens (ω, x)) = _
      exact lintegral_withDensity_eq_lintegral_mul _ (hdm.comp (measurable_const.prodMk measurable_id))
        (hG.comp (measurable_const.prodMk measurable_id))
    simp_rw [heq]; exact (hdm.mul hG).lintegral_prod_right'
  have hrootM : ∀ (H : ℂ → Measure ℂ → Measure ℂ → ℝ≥0∞),
      Measurable (fun p : Ω × ℂ => H p.2 (Mr p.1) (M p.1)) →
      (∀ x, Measurable (fun q : Measure ℂ × Measure ℂ => H x q.1 q.2)) →
      Measurable (fun x => ∫⁻ ω, H x (T₁ x ω) (T₂ x ω) ∂P) := fun H hHm hHx => by
    simp_rw [fun x => (bpz_cutoff_root_tilt P X hX hγ hγ2 M hM Xc hXc r x (H x) (hHx x)).symm]
    exact (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (((hXc.1 r).const_mul γ).sub
      ((hVm.comp measurable_snd).const_mul _)))).mul hHm).comp measurable_swap).lintegral_prod_right'
  have hApm := hlinM _ hHpm
  have hAnm := hlinM _ hHnm
  have hAp : ∫⁻ ω, ∫⁻ x, Hp x (Mr ω) (M ω) ∂Mr ω ∂P < ⊤ :=
    (lintegral_mono fun ω => lintegral_mono fun x => by rw [habs]; exact le_self_add).trans_lt hint
  have hAn : ∫⁻ ω, ∫⁻ x, Hn x (Mr ω) (M ω) ∂Mr ω ∂P < ⊤ :=
    (lintegral_mono fun ω => lintegral_mono fun x => by rw [habs]; exact le_add_self).trans_lt hint
  have hfinω : ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal |F x (Mr ω) (M ω)| ∂Mr ω < ⊤ :=
    ae_lt_top (hlinM _ (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hFm))) hint.ne
  have hLHS : ∫ ω, ∫ x, F x (Mr ω) (M ω) ∂Mr ω ∂P =
      (∫⁻ ω, ∫⁻ x, Hp x (Mr ω) (M ω) ∂Mr ω ∂P).toReal - (∫⁻ ω, ∫⁻ x, Hn x (Mr ω) (M ω) ∂Mr ω ∂P).toReal := by
    rw [integral_congr_ae (hfinω.mono fun ω hω => integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        ⟨(hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, by rwa [hasFiniteIntegral_iff_norm]; simpa only [Real.norm_eq_abs]⟩),
      integral_sub (integrable_toReal_of_lintegral_ne_top hApm.aemeasurable hAp.ne)
        (integrable_toReal_of_lintegral_ne_top hAnm.aemeasurable hAn.ne),
      integral_toReal hApm.aemeasurable (ae_lt_top hApm hAp.ne),
      integral_toReal hAnm.aemeasurable (ae_lt_top hAnm hAn.ne)]
  set c : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ))
  have hcm : Measurable c := ENNReal.measurable_ofReal.comp (bpz_measurable_normPlus.pow_const _)
  have hBpm' : Measurable fun x => c x * ∫⁻ ω, Hp x (T₁ x ω) (T₂ x ω) ∂P := hcm.mul (hrootM Hp hHpm hHpx)
  have hBnm' : Measurable fun x => c x * ∫⁻ ω, Hn x (T₁ x ω) (T₂ x ω) ∂P := hcm.mul (hrootM Hn hHnm hHnx)
  have hBp : ∫⁻ x, c x * ∫⁻ ω, Hp x (T₁ x ω) (T₂ x ω) ∂P < ⊤ := hp ▸ hAp
  have hBn : ∫⁻ x, c x * ∫⁻ ω, Hn x (T₁ x ω) (T₂ x ω) ∂P < ⊤ := hn ▸ hAn
  have hfinp := ae_lt_top hBpm' hBp.ne
  have hfinn := ae_lt_top hBnm' hBn.ne
  have hTmeas : ∀ (ν : Ω → Measure ℂ) (d : ℂ → ℝ≥0∞), Measurable ν → Measurable d →
      Measurable fun ω => (ν ω).withDensity d := fun ν d hν hd =>
    Measure.measurable_of_measurable_coe _ fun t ht => by
      have h : (fun ω => (ν ω).withDensity d t) = (fun μ : Measure ℂ => ∫⁻ y, t.indicator d y ∂μ) ∘ ν :=
        funext fun ω => by simp [withDensity_apply _ ht, lintegral_indicator ht]
      rw [h]; exact (Measure.measurable_lintegral (hd.indicator ht)).comp hν
  have hRHS : ∫ x, normPlus x ^ (-4 : ℝ) * ∫ ω, F x (T₁ x ω) (T₂ x ω) ∂P =
      (∫⁻ x, c x * ∫⁻ ω, Hp x (T₁ x ω) (T₂ x ω) ∂P).toReal - (∫⁻ x, c x * ∫⁻ ω, Hn x (T₁ x ω) (T₂ x ω) ∂P).toReal := by
    have hcongr : (fun x => normPlus x ^ (-4 : ℝ) * ∫ ω, F x (T₁ x ω) (T₂ x ω) ∂P) =ᵐ[volume]
        fun x => (c x * ∫⁻ ω, Hp x (T₁ x ω) (T₂ x ω) ∂P).toReal - (c x * ∫⁻ ω, Hn x (T₁ x ω) (T₂ x ω) ∂P).toReal := by
      filter_upwards [hfinp, hfinn] with x hxp hxn
      have hc0 : c x ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (bpz_normPlus_pos x) _)).ne'
      have hlt : ∀ {a : ℝ≥0∞}, c x * a < ⊤ → a < ⊤ := fun ha => by
        rcases ENNReal.mul_lt_top_iff.mp ha with h | h | h
        · exact h.2
        · exact absurd h hc0
        · rw [h]; exact ENNReal.zero_lt_top
      have hmeasω : Measurable fun ω => F x (T₁ x ω) (T₂ x ω) := (hFx x).comp
        ((hTmeas Mr _ (regularizedGMC_measurable P X hX Xc hXc γ r) (measurable_bpzCutRootDensity γ r x)).prodMk
          (hTmeas M _ hMm (measurable_bpzLimRootDensity γ r x)))
      have hIω : Integrable (fun ω => F x (T₁ x ω) (T₂ x ω)) P := ⟨hmeasω.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_norm]; simp only [Real.norm_eq_abs, habs]
        rw [lintegral_add_left (ENNReal.measurable_ofReal.comp hmeasω)]
        exact ENNReal.add_lt_top.mpr ⟨hlt hxp, hlt hxn⟩⟩
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIω, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (bpz_normPlus_pos x).le _)]; ring
    rw [integral_congr_ae hcongr,
      integral_sub (integrable_toReal_of_lintegral_ne_top hBpm'.aemeasurable hBp.ne)
        (integrable_toReal_of_lintegral_ne_top hBnm'.aemeasurable hBn.ne),
      integral_toReal hBpm'.aemeasurable hfinp, integral_toReal hBnm'.aemeasurable hfinn]
  change ∫ ω, ∫ x, F x (Mr ω) (M ω) ∂Mr ω ∂P = ∫ x, normPlus x ^ (-4 : ℝ) * ∫ ω, F x (T₁ x ω) (T₂ x ω) ∂P
  rw [hLHS, hRHS, hp, hn]

end DOZZ.Proofs
