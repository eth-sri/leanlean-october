/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Assembly.KernelCauchy

/-! Good and bad cutoff masses of bounded nonnegative Borel tests and the cutoff `L¹` Cauchy estimate on a charge interval. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- The Wick weight is jointly measurable in the sample and the point. -/
theorem admissibleLogWickWeight_measurable_joint
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g ε : ℝ) :
    Measurable (fun q : Ω × ℂ => admissibleLogWickWeight P Y g ε q.2 q.1) := by
  have hvar : Measurable (fun q : Ω × ℂ => gaussianVariance P (fun ω => Y ω ε q.2)) :=
    (admissibleLogRegularization_variance_measurable P U dens ε₀ Y hY ε).comp measurable_snd
  have hfield : Measurable (fun q : Ω × ℂ => Y q.1 ε q.2) := hY.measurableAtScale ε
  unfold admissibleLogWickWeight; fun_prop

/-- Cutoff Wick mass of a nonnegative test restricted to an event in sample and point. -/
noncomputable def wickEventMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Measure ℂ) (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (E : Set (Ω × ℂ))
    (f : ℂ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) * admissibleLogWickWeight P Y g (Real.exp (-r)) x ω *
    Set.indicator E (fun _ => (1 : ℝ≥0∞)) (ω, x) ∂μ

theorem wickEventMass_integrand_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g r : ℝ) (E : Set (Ω × ℂ))
    (hE : MeasurableSet E) (f : ℂ → ℝ) (hf : Measurable f) :
    Measurable (fun q : Ω × ℂ => ENNReal.ofReal (f q.2) *
      admissibleLogWickWeight P Y g (Real.exp (-r)) q.2 q.1 *
      Set.indicator E (fun _ => (1 : ℝ≥0∞)) q) :=
  ((ENNReal.measurable_ofReal.comp (hf.comp measurable_snd)).mul
    (admissibleLogWickWeight_measurable_joint P U dens ε₀ Y hY g _)).mul
    (measurable_const.indicator hE)

theorem wickEventMass_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (μ : Measure ℂ) [SFinite μ]
    (g r : ℝ) (E : Set (Ω × ℂ)) (hE : MeasurableSet E) (f : ℂ → ℝ) (hf : Measurable f) :
    Measurable (wickEventMass P μ Y g r E f) :=
  (wickEventMass_integrand_measurable P U dens ε₀ Y hY g r E hE f hf).lintegral_prod_right'

theorem ennDist_measurable {α : Type*} [MeasurableSpace α] {F G : α → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) : Measurable (fun x => ennDist (F x) (G x)) :=
  (hF.sub hG).add (hG.sub hF)

/-- The full cutoff mass of a test on the compact chart `K`. -/
noncomputable abbrev chartMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) (Y : Ω → ℝ → ℂ → ℝ)
    (g r : ℝ) (f : ℂ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  wickEventMass P ((logRegularizationReference U dens).restrict K) Y g r Set.univ f ω

/-- Full cutoff masses of tests with values in `[0, L]` are Cauchy in `L¹(P)` as both cutoffs
vanish, uniformly over such tests and charges in a compact interval admitting barrier
parameters. -/
theorem chartMass_L1_uniform_cauchy_interval
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (gLo gHi a η κ : ℝ) (hgLo : 0 < gLo) (hgLoHi : gLo ≤ gHi) (hga : gHi < a)
    (ha2 : a < 2 * gLo) (hη : 0 < η) (hη1 : η < 1) (hκ : 0 < κ) (hκ2 : κ < 2)
    (hκexp : ∀ g ∈ Icc gLo gHi, g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ)
    (L : ℝ) (hL : 0 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ r s : ℝ, R ≤ r → R ≤ s → ∀ g ∈ Icc gLo gHi, ∀ f : ℂ → ℝ, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ L) →
      ∫⁻ ω, ennDist (chartMass P U dens K Y g r f ω) (chartMass P U dens K Y g s f ω) ∂P <
        ENNReal.ofReal ε := by
  obtain ⟨Cb, hCb, htail⟩ := admissible_coarse_barrier_tail_rate P U dens ε₀ Y hY K hK hKU
  obtain ⟨Cv, _, hvarB⟩ := hY.coarseVarianceBound K hK hKU
  have hσK := admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY K hK hKU
  let τ : ℕ → ℝ≥0∞ := fun N => ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * ((j + N : ℕ) : ℝ) / 16)))
  have hbadlim : Tendsto (fun N => ENNReal.ofReal L * logRegularizationReference U dens K * τ N) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (tendsto_compatible_mixed_double_root_barrier_tail_sum gHi a hga)
      (Or.inr (ENNReal.mul_ne_top (a := ENNReal.ofReal L) ENNReal.ofReal_ne_top hσK))
    rwa [mul_zero] at h
  have hε3 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.mpr (by linarith)
  have hev : ∀ᶠ k₀ : ℕ in atTop, Real.exp (-(k₀ : ℝ)) ≤ ε₀ ∧ Cb < (k₀ : ℝ) ∧
      gHi * Cb ≤ (a - gHi) * (k₀ : ℝ) / 2 ∧ Cv + 1 ≤ (k₀ : ℝ) ∧
      ENNReal.ofReal L * logRegularizationReference U dens K * τ k₀ < ENNReal.ofReal (ε / 3) := by
    obtain ⟨N, hN⟩ := exists_natural_scale_after_covariance_errors (max Cb Cv + 1) 1 1 1 ε₀
      (by positivity) one_pos one_pos one_pos hY.cutoffPositive
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (gHi * Cb) / (a - gHi))
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop N₂, hbadlim.eventually (gt_mem_nhds hε3)] with k₀ hk₀N hk₀N₂ hk₀bad
    have hNk : (N : ℝ) ≤ k₀ := by exact_mod_cast hk₀N
    have hN₂k : (N₂ : ℝ) ≤ k₀ := by exact_mod_cast hk₀N₂
    refine ⟨(Real.exp_le_exp.2 (by linarith)).trans hN.1, by linarith [hN.2.1, le_max_left Cb Cv],
      by linarith [(div_lt_iff₀ (sub_pos.2 hga)).1 (hN₂.trans_le hN₂k)],
      by linarith [hN.2.1, le_max_right Cb Cv], hk₀bad⟩
  obtain ⟨k₀, hk₀cut, hk₀C, hk₀gap, hk₀var, hk₀bad⟩ := hev.exists
  have hvar : ∀ k : ℕ, k₀ ≤ k → ∀ x ∈ K, 1 ≤ gaussianVariance P (fun ω => Y ω (Real.exp (-(k : ℝ))) x) := fun k hk x hx => by
    have hkk : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    linarith [(abs_le.1 (hvarB k ((Real.exp_le_exp.2 (by linarith)).trans hk₀cut) x hx)).1]
  let ν := (logRegularizationReference U dens).restrict K
  let μ := chartPairMeasure U dens K
  let ε' : ℝ := (ε / 3) ^ 2 / (2 * (L ^ 2 + 1))
  obtain ⟨R₁, hR₁⟩ := growingPairKernel_L1_uniform_cauchy P U dens ε₀ Y hY K hK hKU gLo gHi a
    η κ hgLo hgLoHi hga ha2 hη hη1 hκ hκ2 hκexp k₀ hk₀cut hvar ε' (by positivity)
  obtain ⟨R₀, Maj, hMajm, hMajInt, hle⟩ := growingPairKernel_ae_le_integrable_majorant P U dens
    ε₀ Y hY K hK hKU gLo gHi a η κ hgLo hgLoHi hga ha2 hη hη1 hκ hκ2 hκexp k₀
  refine ⟨max R₀ R₁, fun r s hr hs g hg f hf _hf0 hfL => ?_⟩
  let E : ℝ → Set (Ω × ℂ) := fun t => admissibleGrowingBarrierSet Y a k₀ t
  let good : ℝ → Ω → ℝ≥0∞ := fun t => wickEventMass P ν Y g t (E t) f
  let bad : ℝ → Ω → ℝ≥0∞ := fun t => wickEventMass P ν Y g t (E t)ᶜ f
  have hE : ∀ t, MeasurableSet (E t) := fun t => admissibleGrowingBarrierSet_measurable P U dens ε₀ Y hY a k₀ t
  have hJm : ∀ t, Measurable (good t) := fun t => wickEventMass_measurable P U dens ε₀ Y hY ν g t _ (hE t) f hf
  have hBm : ∀ t, Measurable (bad t) := fun t => wickEventMass_measurable P U dens ε₀ Y hY ν g t _ (hE t).compl f hf
  have hKer : ∀ t t', Measurable (growingPairKernel P Y g a k₀ t t') := fun t t' =>
    growingPairKernel_measurable P U dens ε₀ Y hY g a k₀ t t'
  have hffL : ∀ p : ℂ × ℂ, ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) ≤ ENNReal.ofReal L ^ 2 := fun p => by
    rw [pow_two]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hfL _)) (ENNReal.ofReal_le_ofReal (hfL _))
  -- 1. Good mass L¹ Cauchy bound via L² and kernel comparison
  have hgood : ∫⁻ ω, ennDist (good r ω) (good s ω) ∂P < ENNReal.ofReal (ε / 3) := by
    have hmom : ∀ t t', ∫⁻ ω, good t ω * good t' ω ∂P =
        ∫⁻ p, ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) * growingPairKernel P Y g a k₀ t t' p ∂μ := fun t t' => by
      have hFt := wickEventMass_integrand_measurable P U dens ε₀ Y hY g t _ (hE t) f hf
      have hFt' := wickEventMass_integrand_measurable P U dens ε₀ Y hY g t' _ (hE t') f hf
      have hH : Measurable (fun q : Ω × (ℂ × ℂ) =>
          (ENNReal.ofReal (f q.2.1) * admissibleLogWickWeight P Y g (Real.exp (-t)) q.2.1 q.1 *
            Set.indicator (E t) (fun _ => (1 : ℝ≥0∞)) (q.1, q.2.1)) *
          (ENNReal.ofReal (f q.2.2) * admissibleLogWickWeight P Y g (Real.exp (-t')) q.2.2 q.1 *
            Set.indicator (E t') (fun _ => (1 : ℝ≥0∞)) (q.1, q.2.2))) :=
        (hFt.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
          (hFt'.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      calc ∫⁻ ω, good t ω * good t' ω ∂P
          = ∫⁻ ω, ∫⁻ p, (ENNReal.ofReal (f p.1) * admissibleLogWickWeight P Y g (Real.exp (-t)) p.1 ω *
                Set.indicator (E t) (fun _ => 1) (ω, p.1)) *
              (ENNReal.ofReal (f p.2) * admissibleLogWickWeight P Y g (Real.exp (-t')) p.2 ω *
                Set.indicator (E t') (fun _ => 1) (ω, p.2)) ∂μ ∂P := lintegral_congr fun ω => by
            simpa [good, wickEventMass, μ, chartPairMeasure, ν] using (lintegral_prod_mul (μ := ν) (ν := ν)
              (hFt.comp (f := fun x : ℂ => (ω, x)) (measurable_const.prodMk measurable_id)).aemeasurable
              (hFt'.comp (f := fun x : ℂ => (ω, x)) (measurable_const.prodMk measurable_id)).aemeasurable).symm
        _ = ∫⁻ p, ∫⁻ ω, _ ∂P ∂μ := lintegral_lintegral_swap hH.aemeasurable
        _ = _ := lintegral_congr fun p => by
            have hW : Measurable (fun ω => admissibleLogWickWeight P Y g (Real.exp (-t)) p.1 ω *
                admissibleLogWickWeight P Y g (Real.exp (-t')) p.2 ω *
                Set.indicator (E t) (fun _ => (1 : ℝ≥0∞)) (ω, p.1) *
                Set.indicator (E t') (fun _ => (1 : ℝ≥0∞)) (ω, p.2)) :=
              (((admissibleLogWickWeight_measurable_joint P U dens ε₀ Y hY g _).comp (measurable_id.prodMk measurable_const)).mul
                ((admissibleLogWickWeight_measurable_joint P U dens ε₀ Y hY g _).comp (measurable_id.prodMk measurable_const))).mul
                ((measurable_const.indicator (hE t)).comp (measurable_id.prodMk measurable_const)) |>.mul
                ((measurable_const.indicator (hE t')).comp (measurable_id.prodMk measurable_const))
            rw [growingPairKernel, compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel]; simp only [ite_self]
            rw [← lintegral_const_mul _ hW]; exact lintegral_congr fun ω => by ring
    have hcomp : ∀ t₁ t₂ t₃ t₄, ∫⁻ ω, good t₁ ω * good t₂ ω ∂P ≤ ∫⁻ ω, good t₃ ω * good t₄ ω ∂P +
        ENNReal.ofReal L ^ 2 * ∫⁻ p, ennDist (growingPairKernel P Y g a k₀ t₁ t₂ p)
          (growingPairKernel P Y g a k₀ t₃ t₄ p) ∂μ := fun t₁ t₂ t₃ t₄ => by
      have hm34 : Measurable (fun p : ℂ × ℂ => ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
          growingPairKernel P Y g a k₀ t₃ t₄ p) :=
        ((ENNReal.measurable_ofReal.comp (hf.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp (hf.comp measurable_snd))).mul (hKer t₃ t₄)
      rw [hmom t₁ t₂, hmom t₃ t₄, ← lintegral_const_mul _ (ennDist_measurable (hKer t₁ t₂) (hKer t₃ t₄)),
        ← lintegral_add_left hm34]
      refine lintegral_mono fun p => ?_
      have hle' : growingPairKernel P Y g a k₀ t₁ t₂ p ≤ growingPairKernel P Y g a k₀ t₃ t₄ p +
          ennDist (growingPairKernel P Y g a k₀ t₁ t₂ p) (growingPairKernel P Y g a k₀ t₃ t₄ p) :=
        le_add_tsub.trans (add_le_add_right le_self_add _)
      calc _ ≤ ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) * (growingPairKernel P Y g a k₀ t₃ t₄ p +
              ennDist (growingPairKernel P Y g a k₀ t₁ t₂ p) (growingPairKernel P Y g a k₀ t₃ t₄ p)) := by gcongr
        _ = ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) * growingPairKernel P Y g a k₀ t₃ t₄ p +
              ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
                ennDist (growingPairKernel P Y g a k₀ t₁ t₂ p) (growingPairKernel P Y g a k₀ t₃ t₄ p) := by ring
        _ ≤ _ := by gcongr; exact hffL p
    have hABfin : ∫⁻ ω, good r ω * good s ω ∂P ≠ ⊤ := by
      rw [hmom r s]
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal L ^ 2 * ∫⁻ p, Maj p ∂μ)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hMajInt) ?_
      rw [← lintegral_const_mul _ hMajm]
      exact lintegral_mono_ae ((hle r s ((le_max_left _ _).trans hr) ((le_max_left _ _).trans hs) g hg).mono
        fun p hp => mul_le_mul' (hffL p) hp)
    have hsq : ∫⁻ ω, ennDist (good r ω) (good s ω) ^ 2 ∂P ≤
        ENNReal.ofReal L ^ 2 * ∫⁻ p, ennDist (growingPairKernel P Y g a k₀ r r p) (growingPairKernel P Y g a k₀ r s p) ∂μ +
        ENNReal.ofReal L ^ 2 * ∫⁻ p, ennDist (growingPairKernel P Y g a k₀ s s p) (growingPairKernel P Y g a k₀ r s p) ∂μ := by
      have hpt : ∀ ω, ennDist (good r ω) (good s ω) ^ 2 + 2 * (good r ω * good s ω) ≤
          good r ω * good r ω + good s ω * good s ω := fun ω => by
        generalize good r ω = x; generalize good s ω = y
        by_cases hx : x = ⊤; · subst hx; simp
        by_cases hy : y = ⊤; · subst hy; simp
        rcases le_total x y with h | h
        · obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, (add_tsub_cancel_of_le h).symm⟩
          have hd : ennDist x (x + d) = d := by unfold ennDist; rw [tsub_eq_zero_of_le le_self_add, zero_add, ENNReal.add_sub_cancel_left hx]
          rw [hd]; exact le_of_eq (by ring)
        · obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, (add_tsub_cancel_of_le h).symm⟩
          have hd : ennDist (y + d) y = d := by unfold ennDist; rw [tsub_eq_zero_of_le le_self_add, add_zero, ENNReal.add_sub_cancel_left hy]
          rw [hd]; exact le_of_eq (by ring)
      have hABm : Measurable (fun ω => good r ω * good s ω) := (hJm r).mul (hJm s)
      have hAAm : Measurable (fun ω => good r ω * good r ω) := (hJm r).mul (hJm r)
      have hint := lintegral_mono (μ := P) hpt
      rw [lintegral_add_right _ (hABm.const_mul 2), lintegral_add_left hAAm, lintegral_const_mul 2 hABm] at hint
      exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by norm_num) hABfin)).1 <|
        hint.trans <| (add_le_add (hcomp r r r s) (hcomp s s r s)).trans_eq (by ring)
    have hD₁ := hR₁ r r r s ((le_max_right _ _).trans hr) ((le_max_right _ _).trans hr)
      ((le_max_right _ _).trans hr) ((le_max_right _ _).trans hs) g hg
    have hD₂ := hR₁ s s r s ((le_max_right _ _).trans hs) ((le_max_right _ _).trans hs)
      ((le_max_right _ _).trans hr) ((le_max_right _ _).trans hs) g hg
    have hsmall : ∫⁻ ω, ennDist (good r ω) (good s ω) ^ 2 ∂P < ENNReal.ofReal ((ε / 3) ^ 2) :=
      hsq.trans_lt <| (add_le_add (mul_le_mul_right hD₁.le _) (mul_le_mul_right hD₂.le _)).trans_lt <| by
        rw [← ENNReal.ofReal_pow hL, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        dsimp only [ε']
        have hden : 0 < L ^ 2 + 1 := by positivity
        have hlt : L ^ 2 / (L ^ 2 + 1) < 1 := (div_lt_one hden).2 (by linarith)
        have : L ^ 2 * ((ε / 3) ^ 2 / (2 * (L ^ 2 + 1))) + L ^ 2 * ((ε / 3) ^ 2 / (2 * (L ^ 2 + 1))) =
            (ε / 3) ^ 2 * (L ^ 2 / (L ^ 2 + 1)) := by field_simp; ring
        rw [this]; exact (mul_lt_mul_of_pos_left hlt (by positivity)).trans_eq (mul_one _)
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
      (ennDist_measurable (hJm r) (hJm s)).aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, lintegral_const, measure_univ, ENNReal.rpow_two] at hcs
    calc ∫⁻ ω, ennDist (good r ω) (good s ω) ∂P
        ≤ (∫⁻ ω, ennDist (good r ω) (good s ω) ^ 2 ∂P) ^ (1 / 2 : ℝ) := by simpa using hcs
      _ < ENNReal.ofReal ((ε / 3) ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_lt_rpow hsmall (by norm_num)
      _ = ENNReal.ofReal (ε / 3) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
  -- 2. Bad mass L¹ bound via union bound + coarse barrier tail
  have hbad_le : ∀ t, ∫⁻ ω, bad t ω ∂P ≤ ENNReal.ofReal L * logRegularizationReference U dens K * τ k₀ := fun t => by
    rw [show ∫⁻ ω, bad t ω ∂P = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (f x) * admissibleLogWickWeight P Y g (Real.exp (-t)) x ω *
        Set.indicator (E t)ᶜ (fun _ => (1 : ℝ≥0∞)) (ω, x) ∂P ∂ν from
      lintegral_lintegral_swap (wickEventMass_integrand_measurable P U dens ε₀ Y hY g t _ (hE t).compl f hf).aemeasurable]
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal L * τ k₀)
      ((ae_restrict_mem hK.measurableSet).mono fun x hx => ?_)).trans_eq
      (by rw [lintegral_const, Measure.restrict_apply_univ]; ring)
    have hmeasω : Measurable (fun ω => admissibleLogWickWeight P Y g (Real.exp (-t)) x ω *
        Set.indicator (E t)ᶜ (fun _ => (1 : ℝ≥0∞)) (ω, x)) :=
      (admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY g _ x).mul
        ((measurable_const.indicator (hE t).compl).comp (measurable_id.prodMk measurable_const))
    rw [show (∫⁻ ω, ENNReal.ofReal (f x) * admissibleLogWickWeight P Y g (Real.exp (-t)) x ω *
          Set.indicator (E t)ᶜ (fun _ => (1 : ℝ≥0∞)) (ω, x) ∂P) = ENNReal.ofReal (f x) *
          ∫⁻ ω, admissibleLogWickWeight P Y g (Real.exp (-t)) x ω *
            Set.indicator (E t)ᶜ (fun _ => (1 : ℝ≥0∞)) (ω, x) ∂P by
      rw [← lintegral_const_mul _ hmeasω]; exact lintegral_congr fun ω => by ring]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hfL x)) ?_
    let w : Ω → ℝ≥0∞ := fun ω => admissibleLogWickWeight P Y g (Real.exp (-t)) x ω
    let ev : ℕ → Ω → Prop := fun k ω => k₀ ≤ k ∧ (k : ℝ) ≤ t ∧ a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x
    have hev_m : ∀ k, MeasurableSet {ω | ev k ω} := fun k => by
      by_cases hk : k₀ ≤ k ∧ (k : ℝ) ≤ t
      · rw [show {ω | ev k ω} = {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x} by ext; simp [ev, hk]]
        exact measurableSet_lt measurable_const (admissible_field_measurable_sample P U dens ε₀ Y hY _ x)
      · rw [show {ω | ev k ω} = ∅ from Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩]; exact MeasurableSet.empty
    have hiff : ∀ ω, (ω, x) ∈ (E t)ᶜ ↔ ω ∈ {ω | ∃ k, ev k ω} := fun ω => by
      simp [E, admissibleGrowingBarrierSet, ev]
    calc ∫⁻ ω, w ω * Set.indicator (E t)ᶜ (fun _ => (1 : ℝ≥0∞)) (ω, x) ∂P
        = ∫⁻ ω, w ω * Set.indicator {ω | ∃ k, ev k ω} (fun _ => (1 : ℝ≥0∞)) ω ∂P := lintegral_congr fun ω => by
          by_cases h : (ω, x) ∈ (E t)ᶜ
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hiff ω).1 h)]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((hiff ω).2 h'))]
      _ ≤ ∑' k, ∫⁻ ω, w ω * Set.indicator {ω | ev k ω} (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
          lintegral_mul_indicator_exists_le_tsum P w ev fun k =>
            ((admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY g _ x).mul
              (measurable_const.indicator (hev_m k))).aemeasurable
      _ ≤ ∑' k, Set.indicator {k : ℕ | k₀ ≤ k} (fun k => ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * (k : ℝ) / 16)))) k :=
          ENNReal.tsum_le_tsum fun k => by
            by_cases hk : k₀ ≤ k ∧ (k : ℝ) ≤ t
            · rw [Set.indicator_of_mem (show k ∈ {k : ℕ | k₀ ≤ k} from hk.1),
                show {ω | ev k ω} = {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x} by ext; simp [ev, hk]]
              have hkk : (k₀ : ℝ) ≤ k := by exact_mod_cast hk.1
              have hgapk : g * Cb ≤ (a - g) * (k : ℝ) / 2 := by
                have h1 : g * Cb ≤ gHi * Cb := mul_le_mul_of_nonneg_right hg.2 hCb
                have h2 : (a - gHi) * (k₀ : ℝ) ≤ (a - g) * (k : ℝ) :=
                  mul_le_mul (by linarith [hg.2]) hkk (Nat.cast_nonneg _) (by linarith [hg.2, hga])
                linarith
              refine (htail k ((Real.exp_le_exp.2 (by linarith)).trans hk₀cut) (hk₀C.trans_le hkk) x hx
                (Real.exp (-t)) (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith [hk.2])) g a
                (hgLo.trans_le hg.1) (hg.2.trans_lt hga) hgapk).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
              have hsq' : (a - gHi) ^ 2 ≤ (a - g) ^ 2 := pow_le_pow_left₀ (sub_pos.2 hga).le (by linarith [hg.2]) 2
              have := mul_le_mul_of_nonneg_right hsq' (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
              linarith
            · rw [show {ω | ev k ω} = ∅ from Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩]; simp
      _ = τ k₀ := by
          have hinj : Function.Injective (fun j : ℕ => j + k₀) := fun _ _ h => by dsimp only at h; omega
          rw [← hinj.tsum_eq (fun k hk => ⟨k - k₀, by
            have : k₀ ≤ k := by by_contra h; exact hk (Set.indicator_of_notMem h _)
            dsimp only; omega⟩)]
          exact tsum_congr fun j => Set.indicator_of_mem (show k₀ ≤ j + k₀ by omega) _
  -- 3. Combine good + bad parts
  have hsplit : ∀ t ω, chartMass P U dens K Y g t f ω = good t ω + bad t ω := fun t ω => by
    dsimp only [chartMass, good, bad, wickEventMass, ν]
    have hm : Measurable (fun x : ℂ => ENNReal.ofReal (f x) * admissibleLogWickWeight P Y g (Real.exp (-t)) x ω *
        Set.indicator (E t) (fun _ => (1 : ℝ≥0∞)) (ω, x)) :=
      (wickEventMass_integrand_measurable P U dens ε₀ Y hY g t _ (hE t) f hf).comp
        (measurable_const.prodMk measurable_id)
    rw [← lintegral_add_left hm]
    refine lintegral_congr fun x => ?_
    by_cases hx : (ω, x) ∈ E t
    · rw [Set.indicator_of_mem (mem_univ _), Set.indicator_of_mem hx, Set.indicator_of_notMem (by simpa using hx)]; ring
    · rw [Set.indicator_of_mem (mem_univ _), Set.indicator_of_notMem hx, Set.indicator_of_mem hx]; ring
  have hbad_sum : ∫⁻ ω, bad r ω ∂P + ∫⁻ ω, bad s ω ∂P ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
    add_le_add ((hbad_le r).trans hk₀bad.le) ((hbad_le s).trans hk₀bad.le)
  calc ∫⁻ ω, ennDist (chartMass P U dens K Y g r f ω) (chartMass P U dens K Y g s f ω) ∂P
      ≤ ∫⁻ ω, ennDist (good r ω) (good s ω) + (bad r ω + bad s ω) ∂P := lintegral_mono fun ω => by
        rw [hsplit r ω, hsplit s ω]
        have hadd : ∀ a b c d : ℝ≥0∞, ennDist (a + b) (c + d) ≤ ennDist a c + ennDist b d := fun a b c d => by
          unfold ennDist
          exact (add_le_add add_tsub_add_le_tsub_add_tsub add_tsub_add_le_tsub_add_tsub).trans_eq (by ring)
        exact (hadd _ _ _ _).trans (add_le_add le_rfl (ennDist_le_add _ _))
    _ = ∫⁻ ω, ennDist (good r ω) (good s ω) ∂P + (∫⁻ ω, bad r ω ∂P + ∫⁻ ω, bad s ω ∂P) := by
        rw [lintegral_add_left (ennDist_measurable (hJm r) (hJm s)), lintegral_add_left (hBm r)]
    _ < ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hbad_sum) hgood hbad_sum
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

end DOZZ.Assembly
