/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.UnreflectedC
public import DOZZ.FourPoint.BPZ.StructureConstantGammaCont
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.GMC.Construction.GMCUniqueAe

@[expose] public section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

/-- **The unreflected `γ/2` formula, conditional on the diagonal formula.** -/
theorem bpz_gammaHalf_full_unreflected_formula_of_diag {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hαlo : γ / 2 < α₁) (hαhi : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hdiag : ∀ (M' : Ω → Measure ℂ) (γ' t : ℝ), 0 < γ' → γ' < 2 → IsGMCOf P X γ' M' →
      γ' / 2 < t → t < 2 / γ' → α₂ < Q γ' → α₃ < Q γ' → 2 * Q γ' + γ' / 2 < t + α₂ + α₃ →
      ∀ z ∈ gaussCutPlane, fourPointT P M' γ' μ (-(γ' / 2)) t α₂ α₃ z =
        structureConstant P M' γ' μ (t - γ' / 2) α₂ α₃ *
          (‖gaussFMinus H (gaussParameterA γ' (γ' / 2) t α₂ α₃)
              (gaussParameterB γ' (γ' / 2) t α₂ α₃) (gaussParameterC γ' (γ' / 2) t) z‖ ^ 2 +
            gaussCoefficientRatio (gaussParameterA γ' (γ' / 2) t α₂ α₃)
                (gaussParameterB γ' (γ' / 2) t α₂ α₃) (gaussParameterC γ' (γ' / 2) t) *
              ‖gaussFPlus H (gaussParameterA γ' (γ' / 2) t α₂ α₃)
                (gaussParameterB γ' (γ' / 2) t α₂ α₃) (gaussParameterC γ' (γ' / 2) t) z‖ ^ 2)) :
    let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
    let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
    let c := gaussParameterC γ (γ / 2) α₁
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
            ‖gaussFMinus H a b c z‖ ^ 2 +
          (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re) *
            structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ *
              ‖gaussFPlus H a b c z‖ ^ 2 := by
  intro a b c
  refine bpz_unreflected_of_shift P M γ μ α₁ α₂ α₃ (hdiag M γ α₁ hγ hγ₂ hM hαlo hαhi hα₂ hα₃ hs) ?_
  have hnc : ∀ (M' : Ω → Measure ℂ) (γ' : ℝ), 0 < γ' → γ' < 2 → IsGMCOf P X γ' M' →
      γ' ^ 2 ≠ 2 → γ' / 2 < α₁ → α₁ < 2 / γ' → α₂ < Q γ' → α₃ < Q γ' →
      2 * Q γ' + γ' / 2 < α₁ + α₂ + α₃ →
      gaussCoefficientRatio (gaussParameterA γ' (γ' / 2) α₁ α₂ α₃)
          (gaussParameterB γ' (γ' / 2) α₁ α₂ α₃) (gaussParameterC γ' (γ' / 2) α₁) *
            structureConstant P M' γ' μ (α₁ - γ' / 2) α₂ α₃ =
          -μ * (planarGaussConstant (γ' ^ 2 / 2) (γ' * α₁)).re *
            structureConstant P M' γ' μ (α₁ + γ' / 2) α₂ α₃ := fun M' γ' h0 h2 hM' hne hlo hhi h₂ h₃ hs' => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact bpz_shift_small_gamma hH P X M' γ' μ α₁ α₂ α₃ h0 hlt hμ hlo hhi h₂ h₃ hs' hX hM'
        fun t ht1 ht2 ht3 => hdiag M' γ' t h0 h2 hM' ht1 ht2 h₂ h₃ ht3
    · exact bpz_shift_large_gamma hH P X M' γ' μ α₁ α₂ α₃ h0 h2 hgt hμ hlo hhi h₂ h₃ hs' hX hM'
        (hdiag M' γ' α₁ h0 h2 hM' hlo hhi h₂ h₃ hs')
  by_cases hcrit : γ ^ 2 ≠ 2
  · exact hnc M γ hγ hγ₂ hM hcrit hαlo hαhi hα₂ hα₃ hs
  push Not at hcrit
  have hex : ∀ γ' ∈ Ioo (0 : ℝ) 2, ∃ M' : Ω → Measure ℂ, IsGMCOf P X γ' M' := fun γ' hγ' =>
    let ⟨_, M', -, hM'⟩ := equatorGFF_circle_average_GMC_exists P X hX γ' hγ'.1 hγ'.2; ⟨M', hM'⟩
  let Mfam : ℝ → Ω → Measure ℂ := fun γ' => if h : γ' ∈ Ioo (0 : ℝ) 2 then Classical.choose (hex γ' h) else M
  have hMfam : ∀ γ' ∈ Ioo (0 : ℝ) 2, IsGMCOf P X γ' (Mfam γ') := fun γ' hγ' => by
    simp only [Mfam, hγ', ↓reduceDIte]; exact Classical.choose_spec (hex γ' hγ')
  have hMγ : ∀ᵐ ω ∂P, Mfam γ ω = M ω :=
    equatorGFF_GMC_unique_ae P X hX γ (Mfam γ) M (hMfam γ ⟨hγ, hγ₂⟩) hM
  let L : ℝ → ℝ := fun γ' => gaussCoefficientRatio (gaussParameterA γ' (γ' / 2) α₁ α₂ α₃)
      (gaussParameterB γ' (γ' / 2) α₁ α₂ α₃) (gaussParameterC γ' (γ' / 2) α₁) *
    structureConstant P (Mfam γ') γ' μ (α₁ - γ' / 2) α₂ α₃
  let R : ℝ → ℝ := fun γ' => -μ * (planarGaussConstant (γ' ^ 2 / 2) (γ' * α₁)).re *
    structureConstant P (Mfam γ') γ' μ (α₁ + γ' / 2) α₂ α₃
  have hQa : AnalyticAt ℝ Q γ :=
    (analyticAt_const.div analyticAt_id hγ.ne').add (analyticAt_id.div analyticAt_const two_ne_zero)
  have hρc : ContinuousAt (fun γ' => gaussCoefficientRatio (gaussParameterA γ' (γ' / 2) α₁ α₂ α₃)
      (gaussParameterB γ' (γ' / 2) α₁ α₂ α₃) (gaussParameterC γ' (γ' / 2) α₁)) γ := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := bpz_gauss_args_pos hγ hαlo hαhi hα₂ hα₃ hs
    exact (bpz_analyticAt_gaussCoefficientRatio (by unfold gaussParameterA; fun_prop)
      (by unfold gaussParameterB; fun_prop) (by unfold gaussParameterC; fun_prop)
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).continuousAt
  have hPc : ContinuousAt (fun γ' => (planarGaussConstant (γ' ^ 2 / 2) (γ' * α₁)).re) γ := by
    have hγt1 : γ * α₁ / 2 < 1 := by have := mul_lt_mul_of_pos_left hαhi hγ; rw [mul_div_cancel₀ _ hγ.ne'] at this; linarith
    have hγt0 : γ ^ 2 / 4 < γ * α₁ / 2 := by nlinarith [mul_lt_mul_of_pos_left hαlo hγ]
    have hni : ∀ {x : ℝ} {lo hi : ℤ}, (lo : ℝ) < x → x < hi → hi = lo + 1 → ∀ n : ℤ, x ≠ n :=
      fun hlo' hhi' h1 n hn => by
        have : lo < n := by exact_mod_cast (hn ▸ hlo')
        have : n < hi := by exact_mod_cast (hn ▸ hhi')
        omega
    exact (bpz_analyticAt_re_planarGaussConstant (k := fun γ' => γ' ^ 2 / 2) (β := fun γ' => γ' * α₁) (x₀ := γ)
      (by fun_prop) (by fun_prop)
      (by simpa [mul_div_assoc] using hni (lo := 0) (hi := 1) (by nlinarith [sq_pos_of_pos hγ]) hγt1 rfl)
      (by simpa using hni (lo := -1) (hi := 0) (by push_cast; nlinarith) (by push_cast; nlinarith [sq_pos_of_pos hγ]) rfl)
      (by simpa [mul_div_assoc] using hni (lo := 1) (hi := 2) (by push_cast; linarith) (by push_cast; linarith) rfl)).continuousAt
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hCm := bpz_continuousAt_structureConstant_gamma P X hX Mfam hMfam μ hμ
    (f := fun γ' => α₁ - γ' / 2) (by fun_prop) α₂ α₃ ⟨hγ, hγ₂⟩ (by rw [hQ]; linarith) hα₂ hα₃ (div_pos (by linarith) hγ)
  have hCp := bpz_continuousAt_structureConstant_gamma P X hX Mfam hMfam μ hμ
    (f := fun γ' => α₁ + γ' / 2) (by fun_prop) α₂ α₃ ⟨hγ, hγ₂⟩ (by rw [hQ]; linarith) hα₂ hα₃ (div_pos (by linarith) hγ)
  have hev : L =ᶠ[𝓝[≠] γ] R := by
    have hQc : ContinuousAt Q γ := hQa.continuousAt
    have hdom : ∀ᶠ γ' in 𝓝 γ, 0 < γ' ∧ γ' < 2 ∧ γ' / 2 < α₁ ∧ α₁ < 2 / γ' ∧ α₂ < Q γ' ∧ α₃ < Q γ' ∧
        2 * Q γ' + γ' / 2 < α₁ + α₂ + α₃ := by
      filter_upwards [continuousAt_const.eventually_lt continuousAt_id hγ,
        continuousAt_id.eventually_lt continuousAt_const hγ₂,
        (continuousAt_id.div_const 2).eventually_lt continuousAt_const hαlo,
        continuousAt_const.eventually_lt (continuousAt_const.div continuousAt_id hγ.ne') hαhi,
        continuousAt_const.eventually_lt hQc hα₂, continuousAt_const.eventually_lt hQc hα₃,
        ((hQc.const_mul 2).add (continuousAt_id.div_const 2)).eventually_lt continuousAt_const hs]
        with _ h1 h2 h3 h4 h5 h6 h7 using ⟨h1, h2, h3, h4, h5, h6, h7⟩
    filter_upwards [nhdsWithin_le_nhds hdom, self_mem_nhdsWithin] with γ' ⟨h0, h2, hlo, hhi, h₂, h₃, hs'⟩ hne
    exact hnc (Mfam γ') γ' h0 h2 (hMfam γ' ⟨h0, h2⟩)
      (fun heq => hne ((pow_left_inj₀ h0.le hγ.le two_ne_zero).mp (heq.trans hcrit.symm))) hlo hhi h₂ h₃ hs'
  have hLR := tendsto_nhds_unique (((hρc.mul hCm).tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    (((continuousAt_const.mul hPc).mul hCp).tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [L, R, bpz_structureConstant_congr P hMγ] using hLR

end DOZZ.Proofs
