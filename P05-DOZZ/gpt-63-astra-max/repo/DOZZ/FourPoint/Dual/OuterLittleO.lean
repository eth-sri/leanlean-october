/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Dual.SourceDecouplingBound
public import DOZZ.FourPoint.Reflected.FirstOrderFreezing
public import DOZZ.FourPoint.Reflected.WilliamsParetoIntegral

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! Removing the actual intermediate annulus from the full inverse expectation. -/

/-- The supplied full dual inverse expectation and the actual separated observable differ by
little-o at the fusion scale. Every positivity, finiteness and annular moment input is proved. -/
theorem dual_full_separated_inverse_littleO
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p ξ κ h : ℝ) (hp : 0 < p)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hβ : γ*α₁ < 4) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (hslack : κ < (1-ξ)*(4-γ*α₁)) :
    Tendsto (fun z : ℂ =>
      ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-p) ∂P).toReal-
        (dualSeparatedInverseMoment P M γ α₁ α₂ α₃ p z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal)/‖z‖^κ)
      (𝓝[≠] 0) (𝓝 0) := by
  let s := fun z : ℂ => Real.exp (-h)*‖z‖
  let r := fun z : ℂ => ‖z‖^(1-ξ)
  let I := fun z ω => ∫⁻ x in {x : ℂ | s z ≤ ‖x‖ ∧ ‖x‖ < r z},
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω
  let B := fun z ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  let F := fun z ω => ∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω
  let S := fun z ω => (∫⁻ x in reflected_innerRegion (s z),
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)+
    (∫⁻ x in reflected_outerRegion (r z), ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)
  let R := fun z ω => ENNReal.ofReal p*(I z ω*B z ω^(-(p+1)))
  have ht := (dual_discarded_annulus_rooted_littleO P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ (p+1) ξ κ h (by linarith) hβ hξ1 hslack).const_mul p
  simp only [mul_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ ht
  have hn : Tendsto (‖·‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hpow (v : ℝ) (hv : 0 < v) : Tendsto (‖·‖^v) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hv.ne'] using
      ((Real.continuous_rpow_const hv.le).tendsto 0).comp hn
  have hratio := (hpow ξ hξ).const_mul (Real.exp (-h))
  simp only [mul_zero] at hratio
  obtain ⟨Cb, _, hbi⟩ := dual_outerMass_inverse_moment_uniform P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ p hp.le
  obtain ⟨Cd, _, hdb⟩ := dual_deleted_disk_rooted_bound P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ (p+1) (by linarith) hβ
  filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds zero_lt_one),
    (hpow (1-ξ) (sub_pos.mpr hξ1)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    (hpow ξ hξ).eventually (gt_mem_nhds zero_lt_one),
    hratio.eventually (gt_mem_nhds zero_lt_one)] with z hz0 hz hcut hsmall hsr
  have hz1 : z ≠ 1 := by intro he; simp [he] at hz
  have hr : 0 < r z := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _
  have hsource : ∀ᵐ ω ∂P, 0 < B z ω ∧ F z ω < ⊤ ∧ F z ω = S z ω+I z ω ∧ B z ω ≤ S z ω := by
    /- For every distinct moving insertion, ordinary subcritical charges make the full actual
kernel mass finite on the supplied GMC. This also gives finiteness of all spatial submasses. -/
    have dual_full_kernel_finite_ae :
        ∀ᵐ ω ∂P, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω) < ⊤ := by
      have hfull := reflected_coulombMass_ae_finite P X hX γ hγ hγ₂ M hM
        ![z,0,1] (by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all) ![-2/γ,α₁,α₂] α₃ (by
          intro i
          fin_cases i
          · change -2/γ < _
            rw [neg_div]
            unfold Q
            have hinv : 0 < 2/γ := div_pos (by norm_num) hγ
            have hhalf := half_pos hγ
            linarith
          · exact hα₁
          · exact hα₂) hα₃
      filter_upwards [hfull,
        gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM z,
        gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
        gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1] with ω hf hz h0 h1
      exact dual_kernel_integral_eq_coulombMass γ α₁ α₂ α₃ hγ.ne' z (M ω) hz h0 h1 ▸ hf
    filter_upwards [dual_source_outerMass_positive_finite_ae P X hX γ hγ hγ₂ M hM
      α₁ α₂ α₃ ξ hα₁ hα₂ hα₃ z hz0 hz1 hz.le (by linarith),
      dual_full_kernel_finite_ae,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1,
      reflected_gmc_sphere_null P X hX γ hγ hγ₂ M hM 0 (r z)] with ω hb hf h0 h1 hc
    have he := dual_kernel_separated_split γ α₁ α₂ α₃ _ _ (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz0)) (by
      have hh : s z/r z < 1 := by simpa [s,r,dual_restart_radius_ratio z hz0 h ξ] using hsr
      exact ((div_lt_one hr).mp hh).le) z _ h0 h1 hc
    have hB := dual_outerMass_eq_comparison_region γ α₁ α₂ α₃ ξ hγ.ne' z _ h0 h1 (by
      have he : ‖z‖ = r z*‖z‖^ξ := by
        rw [← Real.rpow_add (norm_pos_iff.mpr hz0), sub_add_cancel, Real.rpow_one]
      refine lt_of_eq_of_lt he ?_
      exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left hsmall hr) (mul_one _)) hc
    refine ⟨hb.1,hf,he,?_⟩
    simp [B, S, hB]
    exact le_add_left le_rfl
  have hmM := gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ₂ M hM
  have hk := (dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal
  have hFm := (Measure.measurable_lintegral hk).comp_aemeasurable hmM
  have hSm : AEMeasurable (S z) P := by
    have hi : MeasurableSet (reflected_innerRegion (s z)) :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    have ho : MeasurableSet (reflected_outerRegion (r z)) :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isClosed_singleton.union isClosed_singleton).measurableSet.compl
    convert ((Measure.measurable_lintegral (hk.indicator hi)).comp_aemeasurable hmM).add ((Measure.measurable_lintegral (hk.indicator ho)).comp_aemeasurable hmM) using 1
    funext ω
    simp only [S, Pi.add_apply, Function.comp_apply, lintegral_indicator hi, lintegral_indicator ho]
  have hSt : (∫⁻ ω, S z ω^(-p) ∂P) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    apply le_trans (lintegral_mono_ae (hsource.mono fun ω hh =>
      ennreal_rpow_antitone_of_nonpos hh.2.2.2 (neg_nonpos.mpr hp.le)))
    exact hbi z ξ hz.le (by linarith)
  have hIB : (∫⁻ ω, I z ω*B z ω^(-(p+1)) ∂P) ≠ ⊤ := by
    have hb := hdb z ξ (r z) hz.le (by linarith) hr hcut.le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)) (by
        refine le_of_le_of_eq (lintegral_mono fun ω => mul_le_mul'
          (dual_discarded_annulus_mass_bound γ α₁ α₂ α₃ h _ z _) le_rfl) ?_
        simp_rw [mul_assoc]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  have hSF : ∀ᵐ ω ∂P, S z ω^(-p) ≤ F z ω^(-p)+R z ω := by
    filter_upwards [hsource] with ω hh
    have hb := reflected_ennreal_inverse_add_bound p hp _ _ (hh.1.trans_le hh.2.2.2).ne' (ne_top_of_le_ne_top hh.2.1.ne
      (le_self_add.trans_eq hh.2.2.1.symm)) (ne_top_of_le_ne_top hh.2.1.ne
      (le_add_self.trans_eq hh.2.2.1.symm))
    rw [← hh.2.2.1] at hb
    exact hb.trans (add_le_add le_rfl (by
      simp only [R, mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (ennreal_rpow_antitone_of_nonpos hh.2.2.2 (by linarith)))))
  have hb := reflected_lintegral_toReal_difference_bound P (F z ·^(-p))
    (S z ·^(-p)) (R z) (hFm.pow_const _) (hSm.pow_const _) (ne_top_of_le_ne_top hSt
      (lintegral_mono_ae (hsource.mono fun ω hh => ennreal_rpow_antitone_of_nonpos
        (le_self_add.trans_eq hh.2.2.1.symm) (neg_nonpos.mpr hp.le)))) hSt (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIB) (hsource.mono fun ω hh => (ennreal_rpow_antitone_of_nonpos
      (le_self_add.trans_eq hh.2.2.1.symm) (neg_nonpos.mpr hp.le)).trans le_self_add) hSF
  dsimp only [R] at hb
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.le] at hb
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) κ)]
  simpa [dualSeparatedInverseMoment, F, S, I, B, s, r, mul_div_assoc] using div_le_div_of_nonneg_right hb (Real.rpow_nonneg (norm_nonneg z) κ)

/-! Actual lateral decoupling is negligible at the prescribed dual fusion exponent. -/

/-- The supplied chaos admits independent lateral copies whose actual signed separated-mass
error is little-o at every exponent below `ξ`. Their radial removal and independence are
proved on the same eventual family of source carriers. -/
theorem dual_full_copied_inverse_littleO
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun v : Ω × (ℂ × ℝ) => Xc v.1 v.2.1 v.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun v : ℂ × ℝ => Xc ω v.1 v.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ q h ξ κ : ℝ) (hq : 0 < q)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hβ : γ*α₁ < 4) (hslack : κ < (1-ξ)*(4-γ*α₁)) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hκ : κ < ξ) :
    ∃ N : ℂ → Ω → Measure ℂ,
      (∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), Measurable (N z) ∧
        IndepFun (originRadialPath Xc) (N z) P ∧
        (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N z ω K < ⊤) ∧
        N z =ᵐ[P] (fun ω => (M ω).withDensity
          (lateralRadialWeight γ (originRadialPath Xc ω)))) ∧
      Tendsto (fun z : ℂ =>
        ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ∂P).toReal-
         (dualCopiedSeparatedInverseMoment P Xc (N z) γ α₁ α₂ α₃ q z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal)/‖z‖^κ)
        (𝓝[≠] 0) (𝓝 0) := by
  /- The supplied chaos admits independent lateral copies whose actual signed separated-mass
error is little-o at every exponent below `ξ`. Their radial removal and independence are
proved on the same eventual family of source carriers. -/
  have dual_source_decoupling_littleO :
      ∃ N : ℂ → Ω → Measure ℂ,
        (∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), Measurable (N z) ∧
          IndepFun (originRadialPath Xc) (N z) P ∧
          (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N z ω K < ⊤) ∧
          N z =ᵐ[P] (fun ω => (M ω).withDensity
            (lateralRadialWeight γ (originRadialPath Xc ω)))) ∧
        Tendsto (fun z : ℂ =>
          ((dualSeparatedInverseMoment P M γ α₁ α₂ α₃ q z
            (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal-
           (dualCopiedSeparatedInverseMoment P Xc (N z) γ α₁ α₂ α₃ q z
            (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal)/‖z‖^κ)
          (𝓝[≠] 0) (𝓝 0) := by
    classical
    obtain ⟨C, hC, hbound⟩ := dual_source_decoupling_bound P X Xc hX hc hm hcont
      γ hγ hγ₂ M hM α₁ α₂ α₃ q hq
    let s := fun z : ℂ => Real.exp (-h)*‖z‖
    let r := fun z : ℂ => ‖z‖^(1-ξ)
    let d := 3*γ^2/2*(q^2+q)
    let valid := fun z => ‖z‖ ≤ 1 ∧ 0 < s z ∧ 0 < r z ∧ r z ≤ 1 ∧
      s z/r z ≤ 1/2 ∧ d*(s z/r z) ≤ 1
    let PropN := fun z (N : Ω → Measure ℂ) => Measurable N ∧
      IndepFun (originRadialPath Xc) N P ∧
      (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧
      N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
      |(dualSeparatedInverseMoment P M γ α₁ α₂ α₃ q z (s z) (r z)).toReal-
        (dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ q z (s z) (r z)).toReal| ≤ C*(s z/r z)
    have hex : ∀ z : ℂ, ∃ N : Ω → Measure ℂ, valid z → PropN z N := by
      intro z
      by_cases hv : valid z
      · grind
      · exact ⟨fun _ => 0, fun hh => (hv hh).elim⟩
    choose N hN using hex
    have hn : Tendsto (‖·‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    have hpow (v : ℝ) (hv : 0 < v) : Tendsto (‖·‖^v) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hv.ne'] using
        ((Real.continuous_rpow_const hv.le).tendsto 0).comp hn
    have hratio : Tendsto (fun z => s z/r z) (𝓝[≠] 0) (𝓝 0) := by
      have ht := (hpow ξ hξ).const_mul (Real.exp (-h))
      simp only [mul_zero] at ht
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (dual_restart_radius_ratio z hz h ξ).symm
    have hdlim := hratio.const_mul d
    simp only [mul_zero] at hdlim
    have hv : ∀ᶠ z : ℂ in 𝓝[≠] 0, valid z := by
      filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds zero_lt_one),
        (hpow _ (sub_pos.mpr hξ1)).eventually (gt_mem_nhds zero_lt_one),
        hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
        hdlim.eventually (gt_mem_nhds zero_lt_one)] with z hz hz1 hr1 hsep ht1
      exact ⟨hz1.le, mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz),
        Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _, hr1.le, hsep.le, ht1.le⟩
    refine ⟨N, ?_, ?_⟩
    · filter_upwards [hv] with z hz
      have hh := hN z hz
      exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
    let f := fun z : ℂ => (dualSeparatedInverseMoment P M γ α₁ α₂ α₃ q z (s z) (r z)).toReal-
      (dualCopiedSeparatedInverseMoment P Xc (N z) γ α₁ α₂ α₃ q z (s z) (r z)).toReal
    have hb : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖(f z : ℂ)‖ ≤
        (C*Real.exp (-h))*‖z‖^ξ := by
      filter_upwards [hv, self_mem_nhdsWithin] with z hz hz0
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hh := (hN z hz).2.2.2.2
      rw [show s z/r z = Real.exp (-h)*‖z‖^ξ from dual_restart_radius_ratio z hz0 h ξ] at hh
      simpa only [mul_assoc] using hh
    exact (isComplexLittleOAtZero_ofReal_iff κ f).mp
      (isComplexLittleOAtZero_of_norm_le_power hκ hb)
  obtain ⟨N, hN, hcopy⟩ := dual_source_decoupling_littleO
  refine ⟨N, hN, ?_⟩
  have ht := (dual_full_separated_inverse_littleO P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ q ξ κ h hq hα₁ hα₂ hα₃ hβ hξ hξ1 hslack).add hcopy
  simp only [zero_add] at ht
  apply ht.congr'
  exact Eventually.of_forall fun z => by ring

/-! Actual lateral decoupling is negligible at the prescribed dual fusion exponent. -/

/-- Almost-sure equality of the lateral plane carriers preserves the full copied observable. -/
theorem dual_copied_inverse_moment_congr
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Xc : Ω → ℂ → ℝ → ℝ) (hAr : AEMeasurable (originRadialPath Xc) P)
    (N₁ N₂ : Ω → Measure ℂ) (he : N₁ =ᵐ[P] N₂)
    (γ α₁ α₂ α₃ q : ℝ) (z : ℂ) (s r : ℝ) :
    dualCopiedSeparatedInverseMoment P Xc N₁ γ α₁ α₂ α₃ q z s r =
      dualCopiedSeparatedInverseMoment P Xc N₂ γ α₁ α₂ α₃ q z s r := by
  let _ : IsProbabilityMeasure (P.map (originRadialPath Xc)) :=
    (Measure.isProbabilityMeasure_map_iff hAr).mpr inferInstance
  have hpair : ∀ᵐ v : Ω × Ω ∂P.prod P, N₁ v.1 = N₂ v.1 ∧ N₁ v.2 = N₂ v.2 := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae he,
      measurePreserving_snd.quasiMeasurePreserving.ae he] with v h₁ h₂
    exact ⟨h₁,h₂⟩
  apply lintegral_congr_ae
  filter_upwards [((measurePreserving_snd (μ := P.map (originRadialPath Xc))
    (ν := P.prod P)).quasiMeasurePreserving.ae hpair)] with v hv
  simp [hv.1, hv.2]

/-! # Exact circle tilts of the supplied dual retained mass -/

/-- Circle tilting of the literal retained mass is exactly the charge shift whenever the
retained region lies outside that circle. No atom assumptions on the underlying measure enter. -/
theorem dual_outerMass_circle_density_shift (γ a m α₁ α₂ α₃ ξ : ℝ)
    (μ : Measure ℂ) (z : ℂ) (hr : 0 < ‖z‖ ^ (1 - ξ))
    (hm : Real.exp (-m) ≤ ‖z‖ ^ (1 - ξ)) :
    dualOuterMass γ α₁ α₂ α₃
      (μ.withDensity (fun x => ENNReal.ofReal
        (Real.exp (γ * a * (Real.log (normPlus x) -
          Real.log (max (Real.exp (-m)) ‖x‖)))))) z ξ =
      dualOuterMass γ (α₁ + a) α₂ α₃ μ z ξ := by
  let D : Set ℂ := {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}
  have hD : MeasurableSet D := (isClosed_le continuous_const continuous_norm).measurableSet
  unfold dualOuterMass
  rw [restrict_withDensity hD,
    coulombMass_eq_lintegral_coulombWeight,
    lintegral_withDensity_eq_lintegral_mul _ (by
      unfold normPlus
      fun_prop) (measurable_coulombWeight _ _ _ _),
    coulombMass_eq_lintegral_coulombWeight]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  have hn := hr.trans_le hx
  simp only [Pi.mul_apply, reflected_circle_density_outside γ a m x hn (hm.trans hx)]
  /- The density changes the first ordinary charge and retains the moving degenerate root. -/
  have hn := norm_pos_iff.mpr (norm_pos_iff.mp hn)
  have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd := div_pos hp hn
  simp only [coulombWeight, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, sub_zero, coulombWeight_rpow_ofReal hd]
  rw [show γ * (α₁ + a) = γ * a + γ * α₁ by ring, Real.rpow_add hd,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos hd _).le]
  ring

/-- Exact Cameron-Martin identification of the inverse outer moment at arbitrary real circle time. -/
theorem dual_outerMass_circle_tilt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (a m α₁ α₂ α₃ ξ q : ℝ) (hm : 0 ≤ m) (z : ℂ)
    (hr : 0 < ‖z‖ ^ (1 - ξ)) (houtside : Real.exp (-m) ≤ ‖z‖ ^ (1 - ξ)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2)) *
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P) =
      ∫⁻ ω, dualOuterMass γ (α₁ + a) α₂ α₃ (M ω) z ξ ^ (-q) ∂P := by
  rw [reflected_lintegral_circleTilt P X hX γ hγ hγ₂ M hM Xc hXc a m hm
    (fun μ => dualOuterMass γ α₁ α₂ α₃ μ z ξ ^ (-q))
    ((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).pow_const (-q))]
  apply lintegral_congr
  intro ω
  rw [dual_outerMass_circle_density_shift γ a m α₁ α₂ α₃ ξ (M ω) z hr houtside]

/-- The tilted retained moment converges to the rho with shifted charge, in the full complex
punctured limit. Choosing `a = 2*(Q-alpha1)` gives the reflected leading coefficient. -/
theorem dual_tilted_outer_inverse_moment_tendsto
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (a α₁ α₂ α₃ ξ q h : ℝ) (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hq : 0 ≤ q)
    (hα₁ : α₁ + a - 2 / γ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    Tendsto (fun z => ∫⁻ ω,
      ENNReal.ofReal (Real.exp (a * Xc ω 0 (-Real.log ‖z‖ + h) -
        (-Real.log ‖z‖ + h) * a ^ 2 / 2)) *
        dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P)
      (nhdsWithin 0 {z : ℂ | z ≠ 0})
      (nhds (∫⁻ ω, rho γ (M ω) (α₁ + a - 2 / γ) α₂ α₃ ^ (-q) ∂P)) := by
  have hn : Tendsto (‖·‖)
      (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  apply (dual_outerMass_inverse_moment_tendsto P X hX γ hγ hγ₂ M hM
    _ α₂ α₃ ξ q hξ hξ₁ hq hα₁ hα₂ hα₃).congr'
  filter_upwards [hn.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz hz0
  have hp := norm_pos_iff.mpr hz0
  refine (dual_outerMass_circle_tilt P X hX γ hγ hγ₂ M hM Xc hXc
    a (-Real.log ‖z‖ + h) α₁ α₂ α₃ ξ q (by
      have hl := Real.log_nonpos hp.le hz.le
      linarith only [hl, hh]) z
    (Real.rpow_pos_of_pos hp _) (le_trans ?_ (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hz.le
        (by linarith : 1 - ξ ≤ 1)))).symm
  have hb : -(-Real.log ‖z‖ + h) ≤ Real.log ‖z‖ := by linarith
  simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hb

/-! Finite actual radial-weighted inverse moments and their signed real expectation interface. -/

/-- The actual dual restart scale at time `-log |z| + h`. -/
def dual_radial_scale {Ω : Type*} (γ ν h : ℝ)
    (Xc : Ω → ℂ → ℝ → ℝ) (z : ℂ) (ω : Ω) : ℝ :=
  Real.exp (γ * Xc ω 0 (-Real.log ‖z‖ + h) -
    γ * ν * (-Real.log ‖z‖ + h) - 2 * (-Real.log ‖z‖))

/-- The actual radial-weighted inverse moment has an integrable real representative, and
its signed real expectation equals the ENNReal expectation converted to real. -/
theorem dual_radial_scale_real_expectation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (ν h s α₁ α₂ α₃ ξ q : ℝ) (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hq : 0 ≤ q)
    (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) :
    Integrable (fun ω => dual_radial_scale γ ν h Xc z ω^s*
      (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal ^(-q)) P ∧
    (∫ ω, dual_radial_scale γ ν h Xc z ω^s*
      (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal ^(-q) ∂P) =
    (∫⁻ ω, ENNReal.ofReal (dual_radial_scale γ ν h Xc z ω^s)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P).toReal := by
  /- Every radial likelihood order and nonnegative outer inverse order is finite at the
actual retained source scale. Cameron-Martin handles the correlation, then the fixed disk gives
finiteness for the shifted charge. -/
  have hf :
      (∫⁻ ω, ENNReal.ofReal (dual_radial_scale γ ν h Xc z ω^s)*
        dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P) < ⊤ := by
    let t := -Real.log ‖z‖
    let m := t+h
    let aTilt := γ*s
    let D := Real.exp (m*aTilt^2/2-s*γ*ν*m-2*s*t)
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr1 : ‖z‖^(1-ξ) ≤ 1 := by
      simpa using Real.rpow_le_rpow hn.le hz (sub_nonneg.mpr hξ1.le)
    have he (ω : Ω) : dual_radial_scale γ ν h Xc z ω^s =
        D*Real.exp (aTilt*Xc ω 0 m-m*aTilt^2/2) := by
      simp only [dual_radial_scale, D, m, t, aTilt, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    have hshift := dual_outerMass_circle_tilt P X hX γ hγ hγ₂ M hM Xc hc
      aTilt m α₁ α₂ α₃ ξ q (by
        have hl := Real.log_nonpos hn.le hz
        linarith only [hl,hh]) z (Real.rpow_pos_of_pos hn _) (by
        have hsmall : -m ≤ Real.log ‖z‖ := by linarith only [hh]
        have hs : Real.exp (-m) ≤ ‖z‖ := by
          simpa [Real.exp_log hn] using Real.exp_le_exp.mpr hsmall
        apply hs.trans
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hn hz
          (by linarith : 1-ξ ≤ 1))
    obtain ⟨C, _, hb⟩ := dual_outerMass_inverse_moment_uniform P X hX γ hγ hγ₂ M hM
      (α₁+aTilt) α₂ α₃ q hq
    have hf :=
      (hb z ξ hz hr1).trans_lt ENNReal.ofReal_lt_top
    have hD : 0 ≤ D := (Real.exp_pos _).le
    simp_rw [he, ENNReal.ofReal_mul hD, mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hshift]
    finiteness
  have hβ : AEMeasurable (fun ω => dual_radial_scale γ ν h Xc z ω) P := by
    exact (((hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp
  have hpow : Measurable (fun x => ENNReal.ofReal (x^s)) := by fun_prop
  have hm := (hpow.comp_aemeasurable hβ).mul (((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).pow_const (-q))
  have hβnonneg (ω : Ω) : 0 ≤ dual_radial_scale γ ν h Xc z ω := (Real.exp_pos _).le
  have hreal (ω : Ω) :
      (ENNReal.ofReal (dual_radial_scale γ ν h Xc z ω^s)*
        dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q)).toReal =
      dual_radial_scale γ ν h Xc z ω^s*
        (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal ^(-q) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (hβnonneg ω) _)]
  constructor
  · simpa [hreal] using integrable_toReal_of_lintegral_ne_top hm hf.ne
  · simpa [hreal] using integral_toReal hm (ae_lt_top' hm hf.ne)

/-! The actual source parameters supply both moment inputs of the signed Pareto estimate. -/

/-- The source retained mass and actual restart scale supply both integrable Pareto weights;
positive finite mass is proved from source moments rather than assumed. -/
theorem dual_source_pareto_weights_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (ν h p α₁ α₂ α₃ ξ : ℝ) (hν : 0 < ν) (hh : 0 ≤ h) (hp : 0 < p)
    (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) :
    let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := dual_radial_scale γ ν h Xc z
    let a := 2*ν/γ
    (∀ᵐ ω ∂P, 0 < A ω) ∧
      Integrable (fun ω => A ω^(-p)*(b ω/A ω)^a) P ∧
      Integrable (fun ω => A ω^(-p)*(b ω/A ω)) P := by
  let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let a := 2*ν/γ
  have hpos :=
    (dual_source_outerMass_positive_finite_ae P X hX γ hγ hγ₂ M hM
      α₁ α₂ α₃ ξ hα₁ hα₂ hα₃ z hz0 hz1 hz (by
        simpa using Real.rpow_le_rpow (norm_nonneg z) hz (sub_nonneg.mpr hξ1.le))).mono
        fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne
  have hβ (ω : Ω) : 0 ≤ dual_radial_scale γ ν h Xc z ω := (Real.exp_pos _).le
  have h0 := (dual_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
    ν h a α₁ α₂ α₃ ξ (p+a) hh hξ hξ1 (add_pos hp (div_pos (mul_pos (by norm_num) hν) hγ)).le z hz0 hz).1
  have h1 := (dual_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
    ν h 1 α₁ α₂ α₃ ξ (p+1) hh hξ hξ1 (by linarith) z hz0 hz).1
  have he0 : -(p+a) = -p-a := by ring
  have he1 : -(p+1) = -p-1 := by ring
  simp only [he0] at h0
  simp only [he1,Real.rpow_one] at h1
  refine ⟨hpos, h0.congr ?_, h1.congr ?_⟩
  · filter_upwards [hpos] with ω hω
    exact (reflected_pareto_parameter_weights p a _ _ hω (hβ ω)).1.symm
  · filter_upwards [hpos] with ω hω
    exact (reflected_pareto_parameter_weights p a _ _ hω (hβ ω)).2.symm

/-! # The first-order restart error is negligible at the dual fusion scale -/

/-- The actual first-order radial error vanishes after division by the dual power,
whenever its explicit radial exponent has the strict source margin. -/
theorem dual_radial_first_order_littleO {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ q h κ : ℝ) (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hq : 0 ≤ q)
    (hslack : κ < 2 + γ * (Q γ - α₁) - γ ^ 2 / 2) :
    Tendsto (fun z =>
      (∫⁻ ω, ENNReal.ofReal (‖z‖ ^ (2 : ℝ) * Real.exp
        (γ * (Xc ω 0 (-Real.log ‖z‖ + h) -
          (Q γ - α₁) * (-Real.log ‖z‖ + h)))) *
          dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P).toReal / ‖z‖ ^ κ)
      (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
  /- The actual first-order restart-weighted inverse moment has deterministic power
2+γ(Q−α₁)−γ²/2. The estimate uses the supplied GMC under its exact circle tilt. -/
  have dual_radial_first_order_bound :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℂ in nhdsWithin 0 {z : ℂ | z ≠ 0},
        (∫⁻ ω, ENNReal.ofReal (‖z‖ ^ (2 : ℝ) * Real.exp
          (γ * (Xc ω 0 (-Real.log ‖z‖ + h) -
            (Q γ - α₁) * (-Real.log ‖z‖ + h)))) *
            dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P) ≤
              ENNReal.ofReal (C * ‖z‖ ^ (2 + γ * (Q γ - α₁) - γ ^ 2 / 2)) := by
    obtain ⟨C₀, hC₀, hb⟩ := dual_outerMass_inverse_moment_uniform
      P X hX γ hγ hγ₂ M hM (α₁ + γ) α₂ α₃ q hq
    let D := Real.exp ((γ ^ 2 / 2 - γ * (Q γ - α₁)) * h)
    refine ⟨D * C₀, mul_pos (Real.exp_pos _) hC₀, ?_⟩
    have hn : Tendsto (‖·‖)
        (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    filter_upwards [hn.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz hz0
    have hp := norm_pos_iff.mpr hz0
    have hr := Real.rpow_le_rpow_of_exponent_ge hp hz.le
      (by linarith : 1 - ξ ≤ 1)
    simp only [Real.rpow_one] at hr
    have he (ω : Ω) : ‖z‖ ^ (2 : ℝ) * Real.exp
        (γ * (Xc ω 0 (-Real.log ‖z‖ + h) - (Q γ - α₁) * (-Real.log ‖z‖ + h))) =
        (D * ‖z‖ ^ (2 + γ * (Q γ - α₁) - γ ^ 2 / 2)) *
          Real.exp (γ * Xc ω 0 (-Real.log ‖z‖ + h) -
            (-Real.log ‖z‖ + h) * γ ^ 2 / 2) := by
      simp [D, Real.rpow_def_of_pos hp]
      simp only [← Real.exp_add]
      congr 1
      ring
    have hs : 0 ≤ D * ‖z‖ ^ (2 + γ * (Q γ - α₁) - γ ^ 2 / 2) := by
      positivity
    simp_rw [he, ENNReal.ofReal_mul hs, mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have ht := dual_outerMass_circle_tilt P X hX γ hγ hγ₂ M hM Xc hXc
      γ (-Real.log ‖z‖ + h) α₁ α₂ α₃ ξ q (by
        have hl := Real.log_nonpos hp.le hz.le
        linarith only [hl, hh]) z (Real.rpow_pos_of_pos hp _) (by
        apply le_trans _ hr
        have he : -(-Real.log ‖z‖ + h) ≤ Real.log ‖z‖ := by linarith
        simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr he)
    rw [ht]
    refine le_of_le_of_eq (mul_le_mul' le_rfl (hb z ξ hz.le
      (by simpa using Real.rpow_le_rpow (norm_nonneg z) hz.le (sub_nonneg.mpr hξ₁.le)))) ?_
    rw [← ENNReal.ofReal_mul hs]
    congr 1
    ring
  let F : ℂ → ℝ := fun z =>
    (∫⁻ ω, ENNReal.ofReal (‖z‖ ^ (2 : ℝ) * Real.exp
      (γ * (Xc ω 0 (-Real.log ‖z‖ + h) -
        (Q γ - α₁) * (-Real.log ‖z‖ + h)))) *
        dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P).toReal
  obtain ⟨C, hC, hb⟩ := dual_radial_first_order_bound
  exact (isComplexLittleOAtZero_ofReal_iff κ F).mp
    (isComplexLittleOAtZero_of_norm_le_power hslack (by
      filter_upwards [hb] with z hz
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hz).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg z) _)))))

/-! The normalized leading Pareto weight has the actual reflected charge-shift limit. -/

/-- On the punctured plane the exponential scale equals the literal quadratic restart. -/
theorem dual_radial_scale_eq_restart {Ω : Type*} (γ ν h : ℝ)
    (Xc : Ω → ℂ → ℝ → ℝ) (z : ℂ) (hz : z ≠ 0) (ω : Ω) :
    dual_radial_scale γ ν h Xc z ω = ‖z‖ ^ (2 : ℝ) *
      Real.exp (γ * (Xc ω 0 (-Real.log ‖z‖ + h) - ν * (-Real.log ‖z‖ + h))) := by
  unfold dual_radial_scale
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz), ← Real.exp_add]
  congr 1
  ring

/-- The leading source moment is an exact norm power times the circle likelihood moment. -/
theorem dual_leading_radial_moment_identity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ ν h : ℝ) (hγ : γ ≠ 0) (Xc : Ω → ℂ → ℝ → ℝ)
    (F : Ω → ℝ≥0∞) (z : ℂ) (hz : z ≠ 0) :
    (∫⁻ ω, ENNReal.ofReal (dual_radial_scale γ ν h Xc z ω^(2*ν/γ))*F ω ∂P) =
      ENNReal.ofReal (‖z‖^((4/γ)*ν)) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp
          (2*ν*Xc ω 0 (-Real.log ‖z‖+h)-(-Real.log ‖z‖+h)*(2*ν)^2/2))*F ω ∂P := by
  have hn := norm_pos_iff.mpr hz
  have he (ω : Ω) : dual_radial_scale γ ν h Xc z ω^(2*ν/γ) =
      ‖z‖^((4/γ)*ν)*Real.exp
        (2*ν*Xc ω 0 (-Real.log ‖z‖+h)-(-Real.log ‖z‖+h)*(2*ν)^2/2) := by
    simp only [dual_radial_scale, ← Real.exp_mul, Real.rpow_def_of_pos hn, ← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [he, ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _), mul_assoc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The normalized leading Pareto expectation has its genuine finite real limit. -/
theorem dual_leading_radial_moment_toReal_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (ν α₁ α₂ α₃ ξ q h : ℝ) (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hq : 0 ≤ q)
    (hα₁ : α₁+2*ν-2/γ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    Tendsto (fun z =>
      (∫⁻ ω, ENNReal.ofReal (dual_radial_scale γ ν h Xc z ω^(2*ν/γ))*
        dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P).toReal / ‖z‖^((4/γ)*ν))
      (𝓝[≠] 0)
      (𝓝 (∫⁻ ω, rho γ (M ω) (α₁+2*ν-2/γ) α₂ α₃ ^(-q) ∂P).toReal) := by
  /- The normalized actual leading moment converges to the reflected rho, independently of
the fixed radial buffer. -/
  have dual_leading_radial_moment_tendsto :
      Tendsto (fun z =>
        (∫⁻ ω, ENNReal.ofReal (dual_radial_scale γ ν h Xc z ω^(2*ν/γ))*
          dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P) /
            ENNReal.ofReal (‖z‖^((4/γ)*ν)))
        (𝓝[≠] 0)
        (𝓝 (∫⁻ ω, rho γ (M ω) (α₁+2*ν-2/γ) α₂ α₃ ^(-q) ∂P)) := by
    apply (dual_tilted_outer_inverse_moment_tendsto P X hX γ hγ hγ₂ M hM Xc hc
      _ α₁ α₂ α₃ ξ q h hh hξ hξ1 hq hα₁ hα₂ hα₃).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 := hz
    rw [dual_leading_radial_moment_identity P γ ν h hγ.ne' Xc _ z hz0]
    symm
    rw [mul_comm (ENNReal.ofReal (‖z‖^((4/γ)*ν)))]
    exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _)).ne' ENNReal.ofReal_ne_top
  simpa [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using (ENNReal.tendsto_toReal (reflected_rho_inverse_expectation_lt_top P X hX γ hγ hγ₂ M hM
    (α₁+2*ν-2/γ) α₂ α₃ q hq).ne).comp (dual_leading_radial_moment_tendsto)

/-! # The actual deleted-disk inverse-expectation error -/

/-! # Relative comparison on the full dual retained region -/

/-- The perturbed kernel factors through the ratio of its two distances. -/
theorem dual_kernel_distance_ratio (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) (hx : 0 < ‖x‖) :
    dualFusionKernel γ α₁ α₂ α₃ z x =
      (‖x - z‖ / ‖x‖) ^ (2 : ℝ) * dualFusionKernel γ α₁ α₂ α₃ 0 x := by
  unfold dualFusionKernel
  rw [sub_zero, Real.div_rpow (norm_nonneg _) hx.le]
  field_simp

/-- On a separated retained region, moving the root gives a relative first-order error. -/
theorem dual_kernel_relative_difference (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) (hx : 0 < ‖x‖) (hz : ‖z‖ ≤ ‖x‖ / 2) :
    |dualFusionKernel γ α₁ α₂ α₃ z x - dualFusionKernel γ α₁ α₂ α₃ 0 x| ≤
      (4 * (‖z‖ / ‖x‖)) * dualFusionKernel γ α₁ α₂ α₃ 0 x := by
  let b := (2 : ℝ)
  let t := ‖x - z‖ / ‖x‖
  have hK : 0 ≤ dualFusionKernel γ α₁ α₂ α₃ 0 x := by unfold dualFusionKernel normPlus; positivity
  rw [dual_kernel_distance_ratio γ α₁ α₂ α₃ z x hx]
  conv_lhs => arg 1; equals (t ^ b - 1) * dualFusionKernel γ α₁ α₂ α₃ 0 x => ring
  rw [abs_mul, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_right
    ((reflected_rpow_near_one b t (by positivity) (by norm_num) (by
      apply (le_div_iff₀ hx).mpr
      have hh := norm_sub_norm_le x z
      linarith only [hh, hz, hx]) (by
      apply (div_le_iff₀ hx).mpr
      linarith only [(norm_sub_le x z), hz, hx])).trans (mul_le_mul_of_nonneg_left (by
      have hn := abs_norm_sub_norm_le (x - z) x
      rw [sub_sub_cancel_left, norm_neg] at hn
      rw [div_sub_one hx.ne', abs_div, abs_of_pos hx]
      exact div_le_div_of_nonneg_right hn hx.le) (by norm_num))) hK

/-! # Relative comparison of the actual retained masses -/

/-- The literal moving and zero masses have two additive comparisons and a common quarter
lower bound. The radius is exactly the outer cutoff. -/
theorem dual_outerMass_relative_comparison (γ α₁ α₂ α₃ ξ : ℝ)
    (hγ : γ ≠ 0) (z : ℂ) (μ : Measure ℂ)
    (hr : 0 < ‖z‖ ^ (1 - ξ)) (hz : ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2)
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    ENNReal.ofReal (1 / 4) * dualRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ ≤
        dualOuterMass γ α₁ α₂ α₃ μ z ξ ∧
    dualOuterMass γ α₁ α₂ α₃ μ z ξ ≤
      dualRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ +
        ENNReal.ofReal (4 * (‖z‖ / ‖z‖ ^ (1 - ξ))) *
          dualRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ ∧
    dualRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ ≤
      dualOuterMass γ α₁ α₂ α₃ μ z ξ +
        ENNReal.ofReal (4 * (‖z‖ / ‖z‖ ^ (1 - ξ))) *
          dualRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) μ := by
  let r : ℝ := ‖z‖ ^ (1 - ξ)
  let d : ℝ := 4 * (‖z‖ / r)
  let D : Set ℂ := {x | r ≤ ‖x‖}
  let K : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)
  let K₀ : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x)
  have hd : 0 ≤ d := by positivity
  have hD : MeasurableSet D := (isClosed_le continuous_const continuous_norm).measurableSet
  have hK : Measurable K := ENNReal.measurable_ofReal.comp (dual_kernel_measurable γ α₁ α₂ α₃ z)
  have hK₀ : Measurable K₀ := ENNReal.measurable_ofReal.comp (dual_kernel_measurable γ α₁ α₂ α₃ 0)
  rw [dual_retainedZero_kernel_integral γ α₁ α₂ α₃ r hγ μ h0 h1,
    dual_outerMass_eq_kernel_integral γ α₁ α₂ α₃ ξ hγ z μ h0 h1 (by linarith)]
  have hp (x : ℂ) (hx : x ∈ D) :
      ENNReal.ofReal (1 / 4) * K₀ x ≤ K x ∧
        K x ≤ K₀ x + ENNReal.ofReal d * K₀ x ∧
          K₀ x ≤ K x + ENNReal.ofReal d * K₀ x := by
    have hn := hr.trans_le hx
    have hsep : ‖z‖ ≤ ‖x‖ / 2 := hz.trans (div_le_div_of_nonneg_right hx (by norm_num))
    have hbase : 0 ≤ dualFusionKernel γ α₁ α₂ α₃ 0 x := by unfold dualFusionKernel normPlus; positivity
    have hmove : 0 ≤ dualFusionKernel γ α₁ α₂ α₃ z x := by unfold dualFusionKernel normPlus; positivity
    have herr : |dualFusionKernel γ α₁ α₂ α₃ z x - dualFusionKernel γ α₁ α₂ α₃ 0 x| ≤
        d * dualFusionKernel γ α₁ α₂ α₃ 0 x := by
      apply (dual_kernel_relative_difference γ α₁ α₂ α₃ z x hn hsep).trans
      apply mul_le_mul_of_nonneg_right _ hbase
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_left (norm_nonneg _) hr hx
    /- The moving retained kernel stays above one quarter of the zero kernel. -/
    have hl : dualFusionKernel γ α₁ α₂ α₃ 0 x / 4 ≤ dualFusionKernel γ α₁ α₂ α₃ z x := by
      have hl : (1 / 4) ≤ (‖x - z‖ / ‖x‖) ^ (2 : ℝ) := by
        calc
          _ = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (1 / 2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        exact Real.rpow_le_rpow (by norm_num) (by
          apply (le_div_iff₀ hn).mpr
          linarith only [(norm_sub_norm_le x z), hsep, hn]) (by positivity)
      rw [dual_kernel_distance_ratio γ α₁ α₂ α₃ z x hn]
      simpa only [div_eq_mul_inv, mul_comm, one_mul] using mul_le_mul_of_nonneg_right hl
        (show 0 ≤ dualFusionKernel γ α₁ α₂ α₃ 0 x by unfold dualFusionKernel normPlus; positivity)
    have hu := le_abs_self (dualFusionKernel γ α₁ α₂ α₃ z x - dualFusionKernel γ α₁ α₂ α₃ 0 x)
    have hv := neg_le_abs (dualFusionKernel γ α₁ α₂ α₃ z x - dualFusionKernel γ α₁ α₂ α₃ 0 x)
    dsimp only [K, K₀]
    refine ⟨?_, ?_, ?_⟩
    · rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      bound
    · rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add hbase (mul_nonneg hd hbase)]
      bound
    · rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add hmove (mul_nonneg hd hbase)]
      bound
  refine ⟨?_, ?_, ?_⟩
  · exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm ▸ setLIntegral_mono' hD fun x hx => (hp x hx).1
  · refine le_of_le_of_eq (setLIntegral_mono' hD fun x hx => (hp x hx).2.1) ?_
    rw [lintegral_add_left hK₀, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine le_of_le_of_eq (setLIntegral_mono' hD fun x hx => (hp x hx).2.2) ?_
    rw [lintegral_add_left hK, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-! # The moving inverse-moment error at the relative cutoff scale -/

/-- The inverse expectation of the actual retained dual mass. -/
def dualOuterMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) (ξ : ℝ) : ℝ :=
  (∫⁻ ω, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-p) ∂P).toReal

/-- The moving error is bounded by `‖z‖/r` times a uniform inverse moment, at the literal
outer radius `r=‖z‖^(1-ξ)`. The estimate does not impose any upper bound on `ξ`. -/
theorem dual_outer_moving_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hp : 0 < p)
    (hα₁ : α₁ - 2 / γ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (ξ : ℝ),
      0 < ‖z‖ ^ (1 - ξ) → ‖z‖ ^ (1 - ξ) ≤ 1 → ‖z‖ ≤ 1 →
      ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2 →
      |dualOuterMoment P M γ α₁ α₂ α₃ p z ξ -
        (∫⁻ ω, (dualRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) (M ω)) ^ (-p) ∂P).toReal| ≤
          C * (‖z‖ / ‖z‖ ^ (1 - ξ)) := by
  obtain ⟨Cs, hCs, hsb⟩ := dual_retainedZero_inverse_moment_uniform
    P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ p hp.le
  obtain ⟨Ct, _, htb⟩ := dual_outerMass_inverse_moment_uniform
    P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ p hp.le
  let A := p * (1 / 4) ^ (-(p + 1))
  have hA : 0 < A := by positivity
  refine ⟨A * 4 * Cs, by positivity, ?_⟩
  intro z ξ hr hr₁ hz₁ hz
  let r := ‖z‖ ^ (1 - ξ)
  let d := 4 * (‖z‖ / r)
  let S : Ω → ℝ≥0∞ := fun ω => dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω)
  let T : Ω → ℝ≥0∞ := fun ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  let R := (ENNReal.ofReal (A * d) * S · ^ (-p))
  have hd : 0 ≤ d := by positivity
  have hm := gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ₂ M hM
  have hRb : (∫⁻ ω, R ω ∂P) ≤ ENNReal.ofReal ((A * 4 * Cs) * (‖z‖ / r)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_of_le_of_eq (mul_le_mul' le_rfl (hsb r hr₁)) ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hA.le hd)]; grind
  have hcomp : ∀ᵐ ω ∂P,
      T ω ^ (-p) ≤ S ω ^ (-p) + R ω ∧ S ω ^ (-p) ≤ T ω ^ (-p) + R ω := by
    filter_upwards [dual_retainedZero_ae_positive_finite P X hX γ hγ hγ₂ M hM
      α₁ α₂ α₃ r hr₁ hα₁ hα₂ hα₃,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1] with ω hpf h0 h1
    obtain ⟨hl, hu, hv⟩ := dual_outerMass_relative_comparison
      γ α₁ α₂ α₃ ξ hγ.ne' z _ hr hz h0 h1
    exact reflected_ennreal_inverse_relative_comparison p d hp hd _ _
      hpf.1.ne' (ne_top_of_le_ne_top hpf.2.ne
        (dual_retainedZero_le_full γ α₁ α₂ α₃ r _)) hl hu hv
  have hh := reflected_lintegral_toReal_difference_bound P (T · ^ (-p))
    (S · ^ (-p)) R (((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable hm).pow_const _) (((dual_retainedZero_measure_measurable γ α₁ α₂ α₃ r).comp_aemeasurable hm).pow_const _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htb z ξ hz₁ hr₁)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsb r hr₁)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRb)
    (hcomp.mono fun _ h => h.1) (hcomp.mono fun _ h => h.2)
  refine le_trans hh ?_
  simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (A * 4 * Cs) * (‖z‖ / r))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hRb

/-! # The actual dual outer inverse-moment correction is negligible -/

/-- The actual retained inverse expectation differs from the full zero inverse expectation
by o(|z|^κ) under the two strict dual outer margins. -/
theorem dual_outer_inverse_moment_littleO {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p ξ κ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hp : 0 < p)
    (hα₁ : α₁ - 2 / γ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hβ : γ * α₁ < 4) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hκξ : κ < ξ)
    (hslack : κ < (1 - ξ) * (4 - γ * α₁))
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    Tendsto (fun z : ℂ =>
      (dualOuterMoment P M γ α₁ α₂ α₃ p z ξ -
        (∫⁻ ω, coulombMass γ (M ω) ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃ ^ (-p) ∂P).toReal) /
          ‖z‖ ^ κ) (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
  /- The retained zero inverse expectation differs from the full zero inverse expectation
by at most the deleted-disk radial power. -/
  have dual_retainedZero_deleted_moment_bound :
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
        |(∫⁻ ω, dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-p) ∂P).toReal -
          (∫⁻ ω, coulombMass γ (M ω) ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃ ^ (-p) ∂P).toReal| ≤
            C * r ^ (4 - γ * α₁) := by
    let e : ℝ := 4 - γ * α₁
    obtain ⟨Cd, hCd, hdb⟩ := dual_retainedZero_deleted_weight_bound
      P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ (p + 1) (by linarith) hβ
    obtain ⟨Cs, _, hsb⟩ := dual_retainedZero_inverse_moment_uniform
      P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ p hp.le
    refine ⟨p * Cd, mul_pos hp hCd, ?_⟩
    intro r hr hr₀
    have hr₁ : r ≤ 1 := by linarith
    let S : Ω → ℝ≥0∞ := fun ω => dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω)
    let F : Ω → ℝ≥0∞ := fun ω => coulombMass γ (M ω) ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃
    let I : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in Metric.ball 0 r,
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂M ω
    let R : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal p * (I ω * S ω ^ (-(p + 1)))
    have hm := gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ₂ M hM
    have hSm : AEMeasurable S P :=
      (dual_retainedZero_measure_measurable γ α₁ α₂ α₃ r).comp_aemeasurable hm
    have hFm : AEMeasurable F P :=
      gmc_coulombMass_aemeasurable P X hX γ hγ hγ₂ M hM _ _ _
    have hSt : (∫⁻ ω, S ω ^ (-p) ∂P) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsb r hr₁)
    have hRb : (∫⁻ ω, R ω ∂P) ≤ ENNReal.ofReal ((p * Cd) * r ^ e) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_of_le_of_eq (mul_le_mul' le_rfl (hdb r hr hr₀)) ?_
      rw [← ENNReal.ofReal_mul hp.le]; congr 1; ring
    have hRt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRb
    have hSF : ∀ᵐ ω ∂P, S ω ^ (-p) ≤ F ω ^ (-p) + R ω := by
      filter_upwards [dual_retainedZero_ae_positive_finite P X hX γ hγ hγ₂ M hM
        α₁ α₂ α₃ r hr₁ hα₁ hα₂ hα₃,
        gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
        gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1] with ω hpf h0 h1
      have he : F ω = S ω + I ω := dual_retainedZero_split γ α₁ α₂ α₃ r hγ.ne' _ h0 h1
      have hsfin : S ω ≠ ⊤ := ne_top_of_le_ne_top hpf.2.ne
        (dual_retainedZero_le_full γ α₁ α₂ α₃ r _)
      have hifin : I ω ≠ ⊤ := ne_top_of_le_ne_top hpf.2.ne (le_add_self.trans_eq he.symm)
      rw [he]
      simpa only [R, mul_assoc] using reflected_ennreal_inverse_add_bound p hp _ _
        hpf.1.ne' hsfin hifin
    have hh := reflected_lintegral_toReal_difference_bound P (S · ^ (-p))
      (F · ^ (-p)) R (hSm.pow_const _) (hFm.pow_const _) hSt (by
        apply ne_top_of_le_ne_top hSt
        exact lintegral_mono fun ω => ennreal_rpow_antitone_of_nonpos
          (dual_retainedZero_le_full γ α₁ α₂ α₃ r _) (neg_nonpos.mpr hp.le)) hRt hSF (Filter.Eventually.of_forall fun ω =>
        (ennreal_rpow_antitone_of_nonpos (dual_retainedZero_le_full γ α₁ α₂ α₃ r _)
          (neg_nonpos.mpr hp.le)).trans le_self_add)
    refine le_trans hh ?_
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRb
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (p * Cd) * r ^ e)] using ht
  obtain ⟨C₁, _, hmove⟩ := dual_outer_moving_moment_bound
    P X M γ α₁ α₂ α₃ p hγ hγ₂ hp hα₁ hα₂ hα₃ hX hM
  obtain ⟨C₂, _, hdel⟩ := dual_retainedZero_deleted_moment_bound
  let l := nhdsWithin 0 {z : ℂ | z ≠ 0}
  have hn : Tendsto (‖·‖) l (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hpow (s : ℝ) (hs : 0 < s) : Tendsto (‖·‖ ^ s) l (nhds 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hs.ne'] using
      ((Real.continuous_rpow_const hs.le).tendsto 0).comp hn
  have hbound : ∀ᶠ z : ℂ in l,
      |dualOuterMoment P M γ α₁ α₂ α₃ p z ξ -
        (∫⁻ ω, coulombMass γ (M ω) ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃ ^ (-p) ∂P).toReal| ≤
          C₁ * ‖z‖ ^ ξ + C₂ * ‖z‖ ^ ((1 - ξ) * (4 - γ * α₁)) := by
    filter_upwards [hn.eventually (gt_mem_nhds zero_lt_one),
      (hpow (1 - ξ) (sub_pos.mpr hξ₁)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (hpow ξ hξ).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with z hz hcut hsmall hz0
    have hpz := norm_pos_iff.mpr hz0
    have hr : 0 < ‖z‖ ^ (1 - ξ) := Real.rpow_pos_of_pos hpz _
    have he : ‖z‖ = ‖z‖ ^ (1 - ξ) * ‖z‖ ^ ξ := by
      rw [← Real.rpow_add hpz, sub_add_cancel, Real.rpow_one]
    have h₁ := hmove z ξ hr (by linarith) hz.le (by
      refine le_of_eq_of_le he ?_
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hsmall.le hr.le) ?_
      ring)
    have h₂ := hdel _ hr hcut.le
    conv at h₁ => rhs; rhs; equals ‖z‖ ^ ξ => grind
    rw [← Real.rpow_mul hpz.le] at h₂
    exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_
    (show Tendsto (fun z => C₁ * (‖z‖ ^ ξ / ‖z‖ ^ κ) +
      C₂ * (‖z‖ ^ ((1 - ξ) * (4 - γ * α₁)) / ‖z‖ ^ κ)) l (nhds 0) by
      simpa using ((reflected_radius_power_ratio_tendsto κ ξ hκξ).const_mul C₁).add
        ((reflected_radius_power_ratio_tendsto κ _ hslack).const_mul C₂))
  filter_upwards [hbound] with z hz
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  exact (div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg z) _)).trans_eq (by ring)

/-! Exact Pareto transport of the Williams reference maximum. -/

/-- Fubini transports the independent maximum in the full signed product expectation.
The two integrability bills are explicit so no total-integral fallback enters the passage. -/
theorem dual_maximum_product_increment_eq_pareto
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (R : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (W : Measure BrownianPath) (hW : IsBrownianReal (fun t p => p t) W)
    (γ ν : ℝ) (hγ : 0 < γ) (hν : 0 < ν) (p : ℝ)
    (A b : Ω → ℝ) (S : Λ → ℝ)
    (hInt : Integrable (fun v =>
      (A v.1+b v.1*(Real.exp (γ*v.2.1)*S v.2.2))^(-p)-A v.1^(-p))
        (P.prod ((brownianMaximumReferenceLaw ν).prod R)))
    (hPareto : Integrable (fun v => ∫ w,
      (A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p) ∂paretoMeasure 1 (2*ν/γ)) (P.prod R)) :
    (∫ v : Ω × (ℝ × Λ),
      (A v.1+b v.1*(Real.exp (γ*v.2.1)*S v.2.2))^(-p)-A v.1^(-p)
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod R)) =
    ∫ v : Ω × Λ, (∫ w,
      (A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p) ∂paretoMeasure 1 (2*ν/γ)) ∂P.prod R := by
  /- Transporting the signed scalar increment retains its genuine real integral, including
Lean's total integral convention when its parameters are not integrable. -/
  have dual_reference_maximum_increment (p A b S : ℝ) :
      (∫ m, ((A+b*S*Real.exp (γ*m))^(-p)-A^(-p)) ∂brownianMaximumReferenceLaw ν) =
        ∫ w, ((A+b*S*w)^(-p)-A^(-p)) ∂paretoMeasure 1 (2*ν/γ) := by
    conv_rhs => lhs; equals (brownianMaximumReferenceLaw ν).map (fun m => Real.exp (γ*m)) =>
      symm
      rw [← brownianPath_globalMaximum_map W hW ν hν,
        AEMeasurable.map_map_of_aemeasurable (by fun_prop)
          (aemeasurable_driftedBrownianMaximum W hW ν hν)]
      exact reflected_brownian_maximum_pareto_law W hW γ ν hγ hν
    rw [integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  rw [integral_prod _ hInt, integral_prod _ hPareto]
  apply integral_congr_ae
  filter_upwards [hInt.prod_right_ae] with ω hω
  rw [integral_prod_symm _ hω]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [← dual_reference_maximum_increment p (A ω) (b ω) (S v)]
  grind

end DOZZ.Proofs
