/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.Tails.LocalizationData
public import DOZZ.FourPoint.ReflectedOuter.MassPerturbation
public import DOZZ.FourPoint.TaylorFundamentalEstimate
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Circle tilt at arbitrary nonnegative real times -/

/-- The circle of radius `e^{-m}` at the origin, written as a repinning circle. -/
theorem reflected_circleMeasure_origin_repin (m : ℝ) :
    circleMeasure 0 (-Real.log ‖(Real.exp (-m) : ℂ)‖) = circleMeasure 0 m := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg]

/-- **The potential of the circle at the origin**:
`∫ G(x,u) dσ_{0,e^{-m}}(u) = log |x|_+ - log max(e^{-m}, |x|)`. -/
theorem reflected_repinPotential_origin (m : ℝ) (hm : 0 ≤ m) (x : ℂ) :
    repinPotential (Real.exp (-m) : ℂ) 0 x =
      Real.log (normPlus x) - Real.log (max (Real.exp (-m)) ‖x‖) := by
  rw [repinPotential_eq _ 0 (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') x, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), zero_sub, norm_neg]
  rw [show repinConst (Real.exp (-m) : ℂ) 0 = 0 by
    unfold repinConst
    rw [reflected_circleMeasure_origin_repin]
    /- On the circle of radius `e^{-m} ≤ 1` the background `log |·|_+` vanishes. -/
    have hae : (fun w => Real.log (normPlus w)) =ᵐ[circleMeasure 0 m] fun _ => 0 := by
      filter_upwards [ae_norm_sub_center_circleMeasure 0 m] with w hw
      rw [sub_zero] at hw
      rw [normPlus, max_eq_left (hw ▸ Real.exp_le_one_iff.mpr (by
          linarith)), Real.log_one]
    rw [integral_congr_ae hae, integral_zero]]
  ring

/-- **Cameron–Martin tilt by the circle average at the origin.** For real `a`, `m ∈ ℕ` and every
measurable functional `H` of the chaos,
`E[e^{a X_m(0) - m a²/2} H(M)] = E[H(e^{γ a Cov(X(·), X_m(0))} M)]`. -/
theorem reflected_lintegral_circleTilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc) (a m : ℝ) (hm : 0 ≤ m) (H : Measure ℂ → ℝ≥0∞)
    (hH : Measurable H) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2)) * H (M ω) ∂P =
      ∫⁻ ω, H ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ * a * (Real.log (normPlus x) - Real.log (max (Real.exp (-m)) ‖x‖))))) ∂P := by
  set a' : ℂ := (Real.exp (-m) : ℂ) with ha'def
  have ha' : a' ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  set L : Ω → ℝ := (a * Xc · 0 m) with hLdef
  have hVar : gaussianVariance P L = a ^ 2 * m := by
    /- The circle average at the origin at radius `e^{-m}` has variance `m`. -/
    have h : gaussianVariance P (fun ω => Xc ω 0 m) = m := by
      have _ := circleMeasure_isProbability 0 m
      unfold gaussianVariance
      rw [isCircleAverage_covariance P X hX Xc hXc 0 0 m m]
      have hinner : ∀ u, ∫ v, gffKernel u v ∂circleMeasure 0 m =
          Real.log (normPlus u) - Real.log (max (Real.exp (-m)) ‖u‖) := fun u => by
        rw [← reflected_repinPotential_origin m hm u, repinPotential, reflected_circleMeasure_origin_repin]
      simp_rw [hinner]
      have hae : (fun u => Real.log (normPlus u) - Real.log (max (Real.exp (-m)) ‖u‖))
          =ᵐ[circleMeasure 0 m] fun _ => m := by
        filter_upwards [ae_norm_sub_center_circleMeasure 0 m] with u hu
        rw [sub_zero] at hu
        rw [normPlus, max_eq_left (hu ▸ Real.exp_le_one_iff.mpr (by
            linarith)), Real.log_one, hu, max_self, Real.log_exp]
        ring
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    simp only [gaussianVariance, gaussianCovariance] at h ⊢
    conv_lhs => arg 2; equals fun ω => a ^ 2 * (Xc ω 0 m * Xc ω 0 m) =>
      funext ω
      simp only [hLdef]
      ring
    rw [integral_const_mul, h]
  obtain ⟨B, hB⟩ := exists_abs_repinPotential_le a' 0 ha'
  set c : BoundedContinuousFunction ℂ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (a * repinPotential a' 0 ·) (continuous_const.mul (continuous_repinPotential a' 0 ha'))
    _ (fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      bound) with hcdef
  have hcx : ∀ x, c x = a * repinPotential a' 0 x := fun x => rfl
  have hK : ∀ r x, gaussianCovariance P (fun ω => Xc ω x r) L =
      a * repinPotentialAvg a' 0 r x := by
    intro r x
    have h := isCircleAverage_covariance P X hX Xc hXc x 0 r m
    rw [← reflected_circleMeasure_origin_repin m] at h
    simp only [gaussianCovariance] at h ⊢
    rw [show repinPotentialAvg a' 0 r x =
        ∫ u, ∫ v, gffKernel u v ∂circleMeasure 0 (-Real.log ‖a'‖) ∂circleMeasure x r from rfl,
      ← h, ← integral_const_mul]
    congr 1
    funext ω
    ring
  have hc : TendstoUniformly (fun (r : ℝ) (x : ℂ) =>
      gaussianCovariance P (fun ω => Xc ω x r) L) c atTop := by
    simp_rw [hK]
    have hu := tendstoUniformly_repinPotential a' 0 ha'
    rw [Metric.tendstoUniformly_iff] at hu ⊢
    intro ε hε
    have hpos : 0 < |a| + 1 := by positivity
    filter_upwards [hu _ (div_pos hε hpos)] with r hr x
    have h1 := hr x
    rw [Real.dist_eq] at h1 ⊢
    rw [hcx, ← mul_sub, abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)) ?_
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    linarith
  have hdens : (fun x => ENNReal.ofReal (Real.exp (γ * c x))) = (fun x => ENNReal.ofReal (Real.exp (γ * a * (Real.log (normPlus x) - Real.log (max (Real.exp (-m)) ‖x‖))))) := by
    funext x
    rw [hcx, reflected_repinPotential_origin m hm x]
    congr 2
    ring
  have hexp : ∀ ω, Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2) =
      Real.exp (L ω - gaussianVariance P L / 2) := fun ω => by
    rw [hVar]
    congr 1
    ring
  simp [hexp, equatorGFF_GMC_tilt P X hX γ hγ hγ2 M hM Xc hXc L (IsGaussianL2Limit.const_mul (isCircleAverage_isGaussianL2Limit P X hX Xc hXc 0 m) a) c hc
    (fun _ μ => H μ) (hH.comp measurable_snd), hdens]

/-! # The freezing input at the actual reflected charge and order

The freezing estimate and the first-order error at charge `α₁ + γ/2` and order `p + 1`. The local
and exterior versions follow from `freezing_annulus_negative_moment_local` and
`freezing_annulus_negative_moment` with their literal thresholds.
-/

/-- The reflected supercritical charge satisfies the full freezing-order threshold. -/
theorem reflected_freezing_margins (γ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ)
    (hα₁ : α₁ < Q γ) (hreflect : Q γ - α₁ < γ / 2)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    Q γ < α₁ + γ / 2 ∧
      0 < (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1 ∧
      α₁ + γ / 2 - Q γ <
        γ * ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1) := by
  have hp : 0 < (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ :=
    div_pos (by linarith) hγ
  have he : γ * ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1) =
      (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) + γ := by
    grind
  refine ⟨?_, by linarith, ?_⟩
  · linarith
  · linarith

/-- The actual local estimate needed for the buffer and the small-maximum error. -/
theorem reflected_freezing_local_input {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hα₁ : α₁ < Q γ)
    (hreflect : Q γ - α₁ < γ / 2)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∫⁻ ω, freezingAnnulusMassLocal γ (α₁ + γ / 2) (M ω) 0 ε (1 / 2) ^
        (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1)) ∂P) ≤
      ENNReal.ofReal (C * ε ^ ((α₁ + γ / 2 - Q γ) ^ 2 / 2)) := by
  obtain ⟨hα, hp, ht⟩ := reflected_freezing_margins γ α₁ α₂ α₃ hγ hα₁ hreflect hs
  obtain ⟨C, ε₀, hC, hε₀, hb⟩ := freezing_annulus_negative_moment_local P M X
    γ (α₁ + γ / 2) _
    (1 / 2) {0} isCompact_singleton hγ hγ₂ hX hM (by norm_num) hα hp ht
  exact ⟨C, ε₀, hC, hε₀, hb 0 (mem_singleton 0)⟩

/-! The retained reflection mass increases with the Williams maximum cutoff. -/

/-- A continuous path which later descends below the deeper level must visit it after the
last visit to the shallower level. -/
theorem reflected_lastExit_le_of_future_below (p : BrownianPath) (H m : ℝ)
    (hHm : H ≤ m) (hH : p (negativeLastExitTime p H) = -H)
    (hb : BddAbove {u : ℝ≥0 | p u = -m})
    (hf : ∃ t : ℝ≥0, negativeLastExitTime p H ≤ t ∧ p t ≤ -m) :
    negativeLastExitTime p H ≤ negativeLastExitTime p m := by
  obtain ⟨t, ht, hp⟩ := hf
  obtain ⟨u, hu, hpu⟩ := intermediate_value_Icc' ht p.continuous.continuousOn ⟨hp, by bound⟩
  exact hu.1.trans (le_csSup hb hpu)

/-- For the actual conditioned path law, the last exit is monotone in each fixed positive
pair of levels. No assertion at an uncountable intersection of null events is needed. -/
theorem reflected_conditioned_lastExit_mono_ae
    {ν : ℝ} {Qν B : Measure BrownianPath} [SFinite B]
    (hQν : IsNegativeConditionedBrownianLaw ν Qν)
    (hB : IsBrownianReal (fun t p => p t) B) (hν : 0 < ν)
    (H m : ℝ≥0) (hH : 0 < H) (hHm : H ≤ m) :
    ∀ᵐ p ∂Qν, negativeLastExitTime p H ≤ negativeLastExitTime p m := by
  have hm := lt_of_lt_of_le hH (by exact_mod_cast hHm)
  filter_upwards [ae_negativeConditionedLevelHitSet_nonempty_bddAbove hQν hB hν H hH,
    ae_negativeConditionedLevelHitSet_nonempty_bddAbove hQν hB hν m hm,
    ae_negativeConditionedPath_above_after_lastExit hQν hB hν m hm] with p hpH hpm hpafter
  apply reflected_lastExit_le_of_future_below p H m (by exact_mod_cast hHm) (negativeLastExitTime_mem_of_nonempty_bddAbove p H hpH.1 hpH.2) hpm.2
  let t := max (negativeLastExitTime p H) (negativeLastExitTime p m) + 1
  refine ⟨t, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le)
  · have hh := hpafter t (lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ zero_lt_one))
    linarith

/-- The variable Williams maximum can be integrated without taking an uncountable
intersection of the fixed-level full-measure events. -/
theorem reflected_conditioned_random_lastExit_squeeze
    (μ : Measure ℝ≥0) [SFinite μ]
    {ν : ℝ} {Qν B : Measure BrownianPath} [SFinite B]
    (hQν : IsNegativeConditionedBrownianLaw ν Qν)
    (hB : IsBrownianReal (fun t p => p t) B) (hν : 0 < ν)
    (H : ℝ≥0) (hH : 0 < H) :
    ∀ᵐ z : ℝ≥0 × BrownianPath ∂μ.prod Qν, H ≤ z.1 →
      negativeLastExitTime z.2 H ≤ negativeLastExitTime z.2 z.1 := by
  let _ : IsProbabilityMeasure Qν := hQν.2.1
  have hleft : Measurable (fun z : ℝ≥0 × BrownianPath => negativeLastExitTime z.2 H) :=
    measurable_negativeLastExitTime_joint.comp (measurable_const.prodMk measurable_snd)
  have hright : Measurable (fun z : ℝ≥0 × BrownianPath => negativeLastExitTime z.2 z.1) :=
    measurable_negativeLastExitTime_joint.comp
      ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd)
  have hs : MeasurableSet {z : ℝ≥0 × BrownianPath | H ≤ z.1 →
      negativeLastExitTime z.2 H ≤ negativeLastExitTime z.2 z.1} := by
    have hh := (measurableSet_le (measurable_const (a := H)) measurable_fst).compl.union (measurableSet_le hleft hright)
    convert hh using 1
    ext z
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
  rw [Measure.ae_prod_iff_ae_ae hs]
  apply ae_of_all μ
  intro m
  by_cases hm : H ≤ m
  · exact (reflected_conditioned_lastExit_mono_ae hQν hB hν H m hH hm).mono
      fun _ h _ => h
  · exact ae_of_all Qν fun _ h => (hm h).elim

/-! The maximum-dependent cut bounds on the actual supplied conditioned carrier. -/

/-- The actual reflection pair supplies the cut sandwich for an independently sampled real
maximum, with the measurable-version transport handling the variable-level null event. -/
theorem reflected_random_reflection_cut_squeeze_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [SFinite μ] (γ ν : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : IsTwoSidedConditionedBrownianProcess P B ν)
    (B₀ : Measure BrownianPath) [SFinite B₀]
    (hB₀ : IsBrownianReal (fun t p => p t) B₀) (hν : 0 < ν)
    (H : ℝ≥0) (hH : 0 < (H : ℝ)) :
    ∀ᵐ v : ℝ × Ω ∂μ.prod P, (H : ℝ) ≤ v.1 →
      twoSidedReflectionCutMass γ H B Z v.2 ≤
        twoSidedReflectionCutMass γ v.1 B Z v.2 ∧
      twoSidedReflectionCutMass γ v.1 B Z v.2 ≤ twoSidedReflectionMass γ B Z v.2 := by
  let f : Ω → BrownianPath := fun ω => (B ω).2
  have hf : AEMeasurable f P := hB.2.1.1
  let f' := hf.mk f
  have hpm : MeasurePreserving Real.toNNReal μ (μ.map Real.toNNReal) :=
    ⟨continuous_real_toNNReal.measurable,rfl⟩
  have hpull := (hpm.prod ⟨hf.measurable_mk,(Measure.map_congr hf.ae_eq_mk).symm⟩).quasiMeasurePreserving.ae (reflected_conditioned_random_lastExit_squeeze (μ.map Real.toNNReal)
    hB.2.1.2 hB₀ hν H hH)
  filter_upwards [hpull,((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P)).ae hf.ae_eq_mk)] with v hv he hvH
  have hl := hv (by
    exact_mod_cast (show (H : ℝ) ≤ max v.1 0 from hvH.trans (le_max_left _ _)))
  change negativeLastExitTime (f' v.2) H ≤
    negativeLastExitTime (f' v.2) (Real.toNNReal v.1) at hl
  change _ = f' _ at he
  rw [← he,Real.coe_toNNReal v.1 (hH.le.trans hvH)] at hl
  exact ⟨(by
      apply lintegral_mono
      intro s
      beta_reduce
      split_ifs with hHs hms
      · exact le_rfl
      · linarith
      · exact zero_le
      · exact le_rfl),
    twoSidedReflectionCutMass_le_mass γ v.1 B Z v.2⟩

/-! # Ordered removal of the reflected maximum cutoff

The actual supplied reflection data satisfy the last-cut bound `DOZZ.reflectionMass_lastCut_bound`.
This proves the `H → ∞` moment limit, which is used after the spatial limit.
-/

/-! Joint measurability of the maximum-dependent reflection cut mass. -/

theorem reflected_williams_variable_cut_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) :
    AEMeasurable (fun v : ℝ × Ω => twoSidedReflectionCutMass γ v.1 B Z v.2) (μ.prod P) := by
  apply ((measurable_williamsCutMassCode γ).comp_aemeasurable
    (measurable_fst.aemeasurable.prodMk ((hB.prodMk hZ).comp_quasiMeasurePreserving
      (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving))).congr
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hfin] with v hv
  exact williamsCutMassCode_eq γ _ _ _ hv

/-! # The actual outer mass retains the freezing annulus -/

/-- On the small annulus separated from the moving insertion, the literal kernel bounds the
radial freezing weight from below, uniformly in the annular radius. -/
theorem reflected_outer_annular_kernel_lower (γ α₁ α₂ α₃ : ℝ) (z x : ℂ)
    (hx : 0 < ‖x‖) (hxh : ‖x‖ < 1 / 2) (hz : ‖z‖ ≤ ‖x‖ / 2) :
    ((1 / 2 : ℝ) ^ (γ ^ 2 / 2) * (2 : ℝ) ^ (-|γ * α₂|)) *
      ‖x‖ ^ (-(γ * (α₁ - γ / 2))) ≤ gammaHalfKernel γ α₁ α₂ α₃ z x := by
  have hk : 0 ≤ γ ^ 2 / 2 := by positivity
  have hd : ‖x‖ / 2 ≤ ‖x - z‖ := by
    have hh := norm_sub_norm_le x z
    linarith only [hh, hz]
  have hd1 : 2⁻¹ ≤ ‖x - 1‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) x
    rw [norm_one, norm_sub_rev] at hh
    norm_num at hh ⊢
    linarith only [hh, hxh]
  have hb := coulombWeight_le_rpow (by norm_num) hd1 (by
    have hh := norm_sub_le x 1
    rw [norm_one] at hh
    linarith only [hh, hxh]) (-γ * α₂)
  have hpow := Real.rpow_le_rpow (by positivity) hd hk
  rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    hx.le] at hpow
  conv_rhs => equals ‖x - z‖ ^ (γ ^ 2 / 2) * ‖x‖ ^ (-(γ * α₁)) * ‖x - 1‖ ^ (-(γ * α₂)) =>
    unfold gammaHalfKernel normPlus
    rw [max_eq_left (by linarith), Real.one_rpow, mul_one,
      Real.rpow_neg hx.le, Real.rpow_neg (lt_of_lt_of_le (by norm_num) hd1).le]
    ring
  conv_lhs => rhs; equals ‖x‖ ^ (γ ^ 2 / 2) * ‖x‖ ^ (-(γ * α₁)) =>
    symm
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hb' : (2 : ℝ) ^ (-|γ * α₂|) ≤ ‖x - 1‖ ^ (-(γ * α₂)) := by
    grind
  have hh' := mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx.le (-(γ * α₁)))) hb'
    (Real.rpow_nonneg (by norm_num) _) (by positivity)
  linarith

/-- The freezing annulus is genuinely included in the actual retained Coulomb mass. -/
theorem reflected_outerMass_freezing_lower (γ α₁ α₂ α₃ ξ : ℝ) (μ : Measure ℂ) (z : ℂ)
    (he : 0 < ‖z‖ ^ (1 - ξ)) (hz : ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2) :
    ENNReal.ofReal ((1 / 2) ^ (γ ^ 2 / 2) * 2 ^ (-|γ * α₂|)) *
      freezingAnnulusMassLocal γ (α₁ - γ / 2) μ 0 (‖z‖ ^ (1 - ξ)) (1 / 2) ≤
        gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ := by
  let E : Set ℂ := {x | ‖z‖ ^ (1 - ξ) < ‖x‖ ∧ ‖x‖ < 1 / 2}
  let D : Set ℂ := {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}
  have hpoint (x : ℂ) (hx : x ∈ E) :
      ENNReal.ofReal ((1 / 2) ^ (γ ^ 2 / 2) * 2 ^ (-|γ * α₂|)) *
        ENNReal.ofReal (‖x‖ ^ (-(γ * (α₁ - γ / 2)))) ≤
          coulombWeight γ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ x := by
    have hn := he.trans hx.1
    have hsep := hz.trans (div_le_div_of_nonneg_right hx.1.le (by norm_num))
    rw [gammaHalfKernel_coulombWeight γ α₁ α₂ α₃ z x (by
      intro hh
      rw [hh] at hsep hn
      linarith only [hsep, hn]) (norm_pos_iff.mp hn) (by
      intro hh
      have hhx := hx.2
      rw [hh, norm_one] at hhx
      norm_num at hhx),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (reflected_outer_annular_kernel_lower γ α₁ α₂ α₃ z x hn hx.2 hsep)
  conv_lhs => rhs; equals ∫⁻ x in E, ENNReal.ofReal (‖x‖ ^ (-(γ * (α₁ - γ / 2)))) ∂μ =>
    simp [freezingAnnulusMassLocal, sub_zero, E]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (setLIntegral_mono' ((measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)) hpoint) ?_
  exact le_of_le_of_eq (lintegral_mono' (Measure.restrict_mono (fun _ hx => hx.1.le) le_rfl) (fun _ => le_rfl)) rfl

/-! The moving kernel on the spatial buffer is bounded by the zero-root kernel. -/

/-- The buffer permits a fixed, arbitrarily large ratio of root distance to integration
radius; its kernel bound depends only on that ratio. -/
theorem reflected_buffer_kernel_upper (γ α₁ α₂ α₃ R : ℝ)
    (z x : ℂ) (hx : 0 < ‖x‖) (hz : ‖z‖ ≤ R*‖x‖) :
    gammaHalfKernel γ α₁ α₂ α₃ z x ≤
      (1+R)^(γ^2/2)*gammaHalfKernel γ α₁ α₂ α₃ 0 x := by
  rw [reflected_kernel_distance_ratio γ α₁ α₂ α₃ z x hx]
  apply mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hx.le) (by
    apply (div_le_iff₀ hx).mpr
    linarith only [(norm_sub_le x z),hz])
    (by positivity))
  unfold gammaHalfKernel normPlus
  positivity

/-- The actual buffer mass is bounded by a fixed multiple of the zero-root mass in the
whole deleted disk, allowing direct reuse of the rooted freezing estimate. -/
theorem reflected_buffer_mass_upper (γ α₁ α₂ α₃ R r : ℝ) (hR : 0 ≤ R)
    (z : ℂ) (μ : Measure ℂ) (U : Set ℂ) (hU : MeasurableSet U)
    (hball : U ⊆ Metric.ball 0 r)
    (hsep : ∀ x ∈ U, 0 < ‖x‖ ∧ ‖z‖ ≤ R*‖x‖) :
    (∫⁻ x in U, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ) ≤
      ENNReal.ofReal ((1+R)^(γ^2/2))*
        ∫⁻ x in Metric.ball 0 r,
          ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono hball le_rfl) (fun _ => le_rfl))
  apply setLIntegral_mono' hU
  intro x hx
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
  exact ENNReal.ofReal_le_ofReal
    (reflected_buffer_kernel_upper γ α₁ α₂ α₃ R z x (hsep x hx).1 (hsep x hx).2)

/-! Removing the intermediate buffer costs its first-order retained-mass moment. -/

theorem reflected_three_mass_inverse_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F I B O : Ω → ℝ≥0∞)
    (hF : AEMeasurable F P) (hI : AEMeasurable I P) (hO : AEMeasurable O P)
    (p : ℝ) (hp : 0 < p)
    (heq : ∀ᵐ ω ∂P, F ω = (I ω+O ω)+B ω)
    (hOf : ∀ᵐ ω ∂P, 0 < O ω) (hFf : ∀ᵐ ω ∂P, F ω ≠ ⊤)
    (hInv : (∫⁻ ω, O ω^(-p) ∂P) < ⊤)
    (hBuffer : (∫⁻ ω, B ω*O ω^(-(p+1)) ∂P) < ⊤) :
    |(∫⁻ ω, F ω^(-p) ∂P).toReal-(∫⁻ ω, (I ω+O ω)^(-p) ∂P).toReal| ≤
      p*(∫⁻ ω, B ω*O ω^(-(p+1)) ∂P).toReal := by
  let S := fun ω => I ω+O ω
  let R := fun ω => ENNReal.ofReal p*(B ω*O ω^(-(p+1)))
  have hS : AEMeasurable S P := hI.add hO
  have hFinv := ne_top_of_le_ne_top hInv.ne
    (lintegral_mono_ae (heq.mono fun ω hω => hω ▸ ennreal_rpow_antitone_of_nonpos
        ((le_add_left le_rfl).trans le_self_add) (neg_nonpos.mpr hp.le)))
  have hR : (∫⁻ ω, R ω ∂P) = ENNReal.ofReal p*(∫⁻ ω, B ω*O ω^(-(p+1)) ∂P) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hGF : ∀ᵐ ω ∂P, S ω^(-p) ≤ F ω^(-p)+R ω := by
    filter_upwards [heq,hOf,hFf] with ω he ho hf
    have hb := reflected_ennreal_inverse_add_bound p hp _ _ (ne_zero_of_lt (ho.trans_le (le_add_left le_rfl))) (ne_top_of_le_ne_top hf (he ▸ le_self_add)) (ne_top_of_le_ne_top hf (he ▸ le_add_left le_rfl))
    rw [← he] at hb
    apply hb.trans
    apply add_le_add_right
    simpa only [R,mul_assoc] using mul_le_mul_right (ennreal_rpow_antitone_of_nonpos (le_add_left le_rfl)
      (by linarith)) (ENNReal.ofReal p*B ω)
  have h := reflected_lintegral_toReal_difference_bound P (F ·^(-p))
    (S ·^(-p)) R (hF.pow_const _) (hS.pow_const _) hFinv (ne_top_of_le_ne_top hInv.ne
      (lintegral_mono fun ω => ennreal_rpow_antitone_of_nonpos
        (le_add_left le_rfl) (neg_nonpos.mpr hp.le))) (hR ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBuffer.ne) (by
      filter_upwards [heq] with ω hω
      exact hω ▸ (ennreal_rpow_antitone_of_nonpos le_self_add (neg_nonpos.mpr hp.le)).trans
        le_self_add) hGF
  rw [hR,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le] at h
  exact h

/-! # The literal retained-region charge shift under a circle tilt -/

/-- Outside the tilting circle, its exponential density is the exact zero-root ratio power. -/
theorem reflected_circle_density_outside (γ a m : ℝ) (x : ℂ)
    (hx : 0 < ‖x‖) (hm : Real.exp (-m) ≤ ‖x‖) :
    Real.exp (γ * a * (Real.log (normPlus x) - Real.log (max (Real.exp (-m)) ‖x‖))) =
      (normPlus x / ‖x‖) ^ (γ * a) := by
  have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [max_eq_right hm, Real.rpow_def_of_pos (div_pos hp hx), Real.log_div hp.ne' hx.ne']
  congr 1
  ring

/-- The density changes the first ordinary charge and retains the moving degenerate root. -/
theorem reflected_coulombWeight_charge_shift (γ a α₁ α₂ α₃ : ℝ) (z x : ℂ)
    (hx : x ≠ 0) :
    ENNReal.ofReal ((normPlus x / ‖x‖) ^ (γ * a)) *
      coulombWeight γ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ x =
        coulombWeight γ ![-γ / 2, α₁ + a, α₂] ![z, 0, 1] α₃ x := by
  have hn := norm_pos_iff.mpr hx
  have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd := div_pos hp hn
  simp only [coulombWeight, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, sub_zero, coulombWeight_rpow_ofReal hd]
  rw [show γ * (α₁ + a) = γ * a + γ * α₁ by ring, Real.rpow_add hd,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos hd _).le]
  ring

/-- Circle tilting of the literal retained mass is exactly the charge shift whenever the
retained region lies outside that circle. No atom assumptions on the underlying measure enter. -/
theorem reflected_outerMass_circle_density_shift (γ a m α₁ α₂ α₃ ξ : ℝ)
    (μ : Measure ℂ) (z : ℂ) (hr : 0 < ‖z‖ ^ (1 - ξ))
    (hm : Real.exp (-m) ≤ ‖z‖ ^ (1 - ξ)) :
    gammaHalfOuterMass γ α₁ α₂ α₃
      (μ.withDensity (fun x => ENNReal.ofReal
        (Real.exp (γ * a * (Real.log (normPlus x) -
          Real.log (max (Real.exp (-m)) ‖x‖)))))) z ξ =
      gammaHalfOuterMass γ (α₁ + a) α₂ α₃ μ z ξ := by
  let D : Set ℂ := {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}
  have hD : MeasurableSet D := (isClosed_le continuous_const continuous_norm).measurableSet
  unfold gammaHalfOuterMass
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
  exact reflected_coulombWeight_charge_shift γ a α₁ α₂ α₃ z x
    (norm_pos_iff.mp hn)

/-- The retained mass is a measurable functional of the measure, with no spatial clipping. -/
theorem reflected_outerMass_measure_measurable (γ α₁ α₂ α₃ ξ : ℝ) (z : ℂ) :
    Measurable (fun μ : Measure ℂ => gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ) := by
  let D : Set ℂ := {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}
  have hD : MeasurableSet D := (isClosed_le continuous_const continuous_norm).measurableSet
  have hh := Measure.measurable_lintegral
    ((measurable_coulombWeight γ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃).indicator hD)
  have he : (fun μ => ∫⁻ x,
      D.indicator (coulombWeight γ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃) x ∂μ) =
      (gammaHalfOuterMass γ α₁ α₂ α₃ · z ξ) := by
    funext μ
    rw [lintegral_indicator hD]
    rfl
  rwa [he] at hh

/-- Exact Cameron-Martin identification of the inverse outer moment at arbitrary real circle time. -/
theorem reflected_outerMass_circle_tilt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (a m α₁ α₂ α₃ ξ q : ℝ) (hm : 0 ≤ m) (z : ℂ)
    (hr : 0 < ‖z‖ ^ (1 - ξ)) (houtside : Real.exp (-m) ≤ ‖z‖ ^ (1 - ξ)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2)) *
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P) =
      ∫⁻ ω, gammaHalfOuterMass γ (α₁ + a) α₂ α₃ (M ω) z ξ ^ (-q) ∂P := by
  rw [reflected_lintegral_circleTilt P X hX γ hγ hγ₂ M hM Xc hXc a m hm
    (fun μ => gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ ^ (-q))
    ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).pow_const (-q))]
  apply lintegral_congr
  intro ω
  rw [reflected_outerMass_circle_density_shift γ a m α₁ α₂ α₃ ξ (M ω) z hr houtside]

/-- The tilted retained moment converges to the rho with shifted charge, in the full complex
punctured limit. Choosing `a = 2*(Q-alpha1)` gives the reflected leading coefficient. -/
theorem reflected_tilted_outer_inverse_moment_tendsto
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (a α₁ α₂ α₃ ξ q h : ℝ) (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hq : 0 ≤ q)
    (hα₁ : α₁ + a - γ / 2 < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    Tendsto (fun z => ∫⁻ ω,
      ENNReal.ofReal (Real.exp (a * Xc ω 0 (-Real.log ‖z‖ + h) -
        (-Real.log ‖z‖ + h) * a ^ 2 / 2)) *
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P)
      (nhdsWithin 0 {z : ℂ | z ≠ 0})
      (nhds (∫⁻ ω, rho γ (M ω) (α₁ + a - γ / 2) α₂ α₃ ^ (-q) ∂P)) := by
  have hn : Tendsto (‖·‖)
      (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  apply (reflected_outerMass_inverse_moment_tendsto P X hX γ hγ hγ₂ M hM
    _ α₂ α₃ ξ q hξ hξ₁ hq hα₁ hα₂ hα₃).congr'
  filter_upwards [hn.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz hz0
  have hp := norm_pos_iff.mpr hz0
  refine (reflected_outerMass_circle_tilt P X hX γ hγ hγ₂ M hM Xc hXc
    a (-Real.log ‖z‖ + h) α₁ α₂ α₃ ξ q (by
      have hl := Real.log_nonpos hp.le hz.le
      linarith only [hl, hh]) z
    (Real.rpow_pos_of_pos hp _) (le_trans ?_ (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hz.le
        (by linarith : 1 - ξ ≤ 1)))).symm
  have hb : -(-Real.log ‖z‖ + h) ≤ Real.log ‖z‖ := by linarith
  simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hb

/-! The normalized leading Pareto weight has the actual reflected charge-shift limit. -/

/-- The actual radial restart scale appearing in the inner mass. -/
def reflected_radial_scale {Ω : Type*} (γ ν h : ℝ)
    (Xc : Ω → ℂ → ℝ → ℝ) (z : ℂ) (ω : Ω) : ℝ :=
  Real.exp (γ*Xc ω 0 (-Real.log ‖z‖+h)-γ*ν*(-Real.log ‖z‖+h)-γ^2/2*(-Real.log ‖z‖))

/-- The leading source moment is an exact norm power times the circle likelihood moment. -/
theorem reflected_leading_radial_moment_identity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ ν h : ℝ) (hγ : γ ≠ 0) (Xc : Ω → ℂ → ℝ → ℝ)
    (F : Ω → ℝ≥0∞) (z : ℂ) (hz : z ≠ 0) :
    (∫⁻ ω, ENNReal.ofReal (reflected_radial_scale γ ν h Xc z ω^(2*ν/γ))*F ω ∂P) =
      ENNReal.ofReal (‖z‖^(γ*ν)) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp
          (2*ν*Xc ω 0 (-Real.log ‖z‖+h)-(-Real.log ‖z‖+h)*(2*ν)^2/2))*F ω ∂P := by
  have hn := norm_pos_iff.mpr hz
  have he (ω : Ω) : reflected_radial_scale γ ν h Xc z ω^(2*ν/γ) =
      ‖z‖^(γ*ν)*Real.exp
        (2*ν*Xc ω 0 (-Real.log ‖z‖+h)-(-Real.log ‖z‖+h)*(2*ν)^2/2) := by
    simp only [reflected_radial_scale, reflected_radial_tilt_identity γ ν _ _ h hγ,
      reflected_log_radius_power _ _ hn]
    congr 2
    ring
  simp_rw [he, ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _), mul_assoc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- A fixed exterior disk makes every nonnegative inverse order of rho integrable, without
a total-charge hypothesis. -/
theorem reflected_rho_inverse_expectation_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ q : ℝ) (hq : 0 ≤ q) :
    (∫⁻ ω, rho γ (M ω) α₁ α₂ α₃ ^(-q) ∂P) < ⊤ := by
  obtain ⟨C, _, hb⟩ := coulomb_inverse_moment_uniform_roots P X hX γ hγ hγ₂ M hM
    (![α₁,α₂] : Fin 2 → ℝ) α₃ q hq
  conv_lhs => equals ∫⁻ ω, coulombMass γ (M ω) ![α₁,α₂] ![0,1] α₃ ^(-q) ∂P =>
    apply lintegral_congr_ae
    exact (gmc_rho_eq_coulombMass_ae P X hX γ hγ hγ₂ M hM α₁ α₂ α₃).mono
      fun ω hω => congrArg (·^(-q)) hω
  exact (hb _ (by
    intro j
    fin_cases j <;> simp)).trans_lt ENNReal.ofReal_lt_top

/-- The normalized leading Pareto expectation has its genuine finite real limit. -/
theorem reflected_leading_radial_moment_toReal_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (ν α₁ α₂ α₃ ξ q h : ℝ) (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hq : 0 ≤ q)
    (hα₁ : α₁+2*ν-γ/2 < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    Tendsto (fun z =>
      (∫⁻ ω, ENNReal.ofReal (reflected_radial_scale γ ν h Xc z ω^(2*ν/γ))*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P).toReal / ‖z‖^(γ*ν))
      (𝓝[≠] 0)
      (𝓝 (∫⁻ ω, rho γ (M ω) (α₁+2*ν-γ/2) α₂ α₃ ^(-q) ∂P).toReal) := by
  /- The normalized actual leading moment converges to the reflected rho, independently of
the fixed radial buffer. -/
  have reflected_leading_radial_moment_tendsto :
      Tendsto (fun z =>
        (∫⁻ ω, ENNReal.ofReal (reflected_radial_scale γ ν h Xc z ω^(2*ν/γ))*
          gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P) /
            ENNReal.ofReal (‖z‖^(γ*ν)))
        (𝓝[≠] 0)
        (𝓝 (∫⁻ ω, rho γ (M ω) (α₁+2*ν-γ/2) α₂ α₃ ^(-q) ∂P)) := by
    apply (reflected_tilted_outer_inverse_moment_tendsto P X hX γ hγ hγ₂ M hM Xc hc
      _ α₁ α₂ α₃ ξ q h hh hξ hξ1 hq hα₁ hα₂ hα₃).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 := hz
    rw [reflected_leading_radial_moment_identity P γ ν h hγ.ne' Xc _ z hz0]
    symm
    rw [mul_comm (ENNReal.ofReal (‖z‖^(γ*ν)))]
    exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _)).ne' ENNReal.ofReal_ne_top
  simpa [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using (ENNReal.tendsto_toReal (reflected_rho_inverse_expectation_lt_top P X hX γ hγ hγ₂ M hM
    (α₁+2*ν-γ/2) α₂ α₃ q hq).ne).comp (reflected_leading_radial_moment_tendsto)

/-! Positive finite retained source masses for the signed Pareto expectations. -/

/-- The actual retained source mass is positive and finite on one full-measure event. -/
theorem reflected_source_outerMass_positive_finite_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ ξ : ℝ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1)
    (hr : ‖z‖^(1-ξ) ≤ 1) :
    ∀ᵐ ω ∂P, 0 < gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ∧
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ < ⊤ := by
  have hfull := reflected_coulombMass_ae_finite P X hX γ hγ hγ₂ M hM
    ![z,0,1] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all) ![-γ/2,α₁,α₂] α₃ (by
      intro i
      fin_cases i
      · change -γ/2 < _
        unfold Q
        have hinv : 0 < 2/γ := div_pos (by norm_num) hγ
        linarith
      · exact hα₁
      · exact hα₂) hα₃
  have hmeas : AEMeasurable (fun ω => gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ) P :=
    (reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)
  obtain ⟨C, _, hb⟩ := reflected_outerMass_inverse_moment_uniform P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ 1 (by norm_num)
  have hInv : (∫⁻ ω, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-(1 : ℝ)) ∂P) < ⊤ :=
    (hb z ξ hz hr).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [hfull, ae_lt_top' (hmeas.pow_const _) hInv.ne] with ω hf hi
  constructor
  · apply pos_iff_ne_zero.mpr
    intro he
    rw [he, ENNReal.zero_rpow_of_neg (by norm_num : -(1 : ℝ) < 0)] at hi
    exact lt_irrefl _ hi
  · have hle : gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ≤
        coulombMass γ (M ω) ![-γ/2,α₁,α₂] ![z,0,1] α₃ := by
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    exact hle.trans_lt hf

/-! Finite actual radial-weighted inverse moments and their signed real expectation interface. -/

/-- The actual radial-weighted inverse moment has an integrable real representative, and
its signed real expectation equals the ENNReal expectation converted to real. -/
theorem reflected_radial_scale_real_expectation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (ν h s α₁ α₂ α₃ ξ q : ℝ) (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hq : 0 ≤ q)
    (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) :
    Integrable (fun ω => reflected_radial_scale γ ν h Xc z ω^s*
      (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal ^(-q)) P ∧
    (∫ ω, reflected_radial_scale γ ν h Xc z ω^s*
      (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal ^(-q) ∂P) =
    (∫⁻ ω, ENNReal.ofReal (reflected_radial_scale γ ν h Xc z ω^s)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P).toReal := by
  /- Every radial likelihood order and nonnegative outer inverse order is finite at the
actual retained source scale. Cameron-Martin handles the correlation, then the fixed disk gives
finiteness for the shifted charge. -/
  have hf :
      (∫⁻ ω, ENNReal.ofReal (reflected_radial_scale γ ν h Xc z ω^s)*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P) < ⊤ := by
    let t := -Real.log ‖z‖
    let m := t+h
    let aTilt := γ*s
    let D := Real.exp (m*aTilt^2/2-s*γ*ν*m-s*γ^2/2*t)
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr1 : ‖z‖^(1-ξ) ≤ 1 := by
      simpa using Real.rpow_le_rpow hn.le hz (sub_nonneg.mpr hξ1.le)
    have he (ω : Ω) : reflected_radial_scale γ ν h Xc z ω^s =
        D*Real.exp (aTilt*Xc ω 0 m-m*aTilt^2/2) := by
      simp only [reflected_radial_scale, D, m, t, aTilt, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    have hshift := reflected_outerMass_circle_tilt P X hX γ hγ hγ₂ M hM Xc hc
      aTilt m α₁ α₂ α₃ ξ q (by
        have hl := Real.log_nonpos hn.le hz
        linarith only [hl,hh]) z (Real.rpow_pos_of_pos hn _) (by
        have hsmall : -m ≤ Real.log ‖z‖ := by linarith only [hh]
        have hs : Real.exp (-m) ≤ ‖z‖ := by
          simpa [Real.exp_log hn] using Real.exp_le_exp.mpr hsmall
        apply hs.trans
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hn hz
          (by linarith : 1-ξ ≤ 1))
    obtain ⟨C, _, hb⟩ := reflected_outerMass_inverse_moment_uniform P X hX γ hγ hγ₂ M hM
      (α₁+aTilt) α₂ α₃ q hq
    have hf :=
      (hb z ξ hz hr1).trans_lt ENNReal.ofReal_lt_top
    have hD : 0 ≤ D := (Real.exp_pos _).le
    simp_rw [he, ENNReal.ofReal_mul hD, mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hshift]
    finiteness
  have hβ : AEMeasurable (fun ω => reflected_radial_scale γ ν h Xc z ω) P := by
    exact (((hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp
  have hpow : Measurable (fun x => ENNReal.ofReal (x^s)) := by fun_prop
  have hm := (hpow.comp_aemeasurable hβ).mul (((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).pow_const (-q))
  have hβnonneg (ω : Ω) : 0 ≤ reflected_radial_scale γ ν h Xc z ω := (Real.exp_pos _).le
  have hreal (ω : Ω) :
      (ENNReal.ofReal (reflected_radial_scale γ ν h Xc z ω^s)*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q)).toReal =
      reflected_radial_scale γ ν h Xc z ω^s*
        (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal ^(-q) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (hβnonneg ω) _)]
  constructor
  · simpa [hreal] using integrable_toReal_of_lintegral_ne_top hm hf.ne
  · simpa [hreal] using integral_toReal hm (ae_lt_top' hm hf.ne)

/-! # Freezing controls the actual first-order shifted outer mass -/

/-! # The actual Gaussian-weighted first-order Pareto error has a strictly higher power -/

/-- The first-order radial likelihood times the actual outer inverse moment has the freezing
power needed for the inner-limit comparison, on the full punctured complex filter. -/
theorem reflected_first_order_radial_error_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h : ℝ) (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hα₁ : α₁ < Q γ) (hreflect : Q γ - α₁ < γ / 2)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℂ in nhdsWithin 0 {z : ℂ | z ≠ 0},
      (∫⁻ ω, ENNReal.ofReal (Real.exp
        (γ * Xc ω 0 (-Real.log ‖z‖ + h) - γ * (Q γ - α₁) * (-Real.log ‖z‖ + h) -
          γ ^ 2 / 2 * (-Real.log ‖z‖))) *
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^
          (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1)) ∂P) ≤
      ENNReal.ofReal (C * ‖z‖ ^ (γ * (Q γ - α₁) +
        (1 - ξ) * ((α₁ + γ / 2 - Q γ) ^ 2 / 2))) := by
  /- Applying the local freezing estimate `reflected_freezing_local_input` to the retained annulus
gives the required extra power for the actual gamma-tilted outer inverse moment. -/
  have reflected_shifted_outer_freezing_bound :
      ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ (z : ℂ) (ξ : ℝ),
        0 < ‖z‖ ^ (1 - ξ) → ‖z‖ ^ (1 - ξ) < ε₀ → ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2 →
        (∫⁻ ω, gammaHalfOuterMass γ (α₁ + γ) α₂ α₃ (M ω) z ξ ^
          (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1)) ∂P) ≤
        ENNReal.ofReal (C * (‖z‖ ^ (1 - ξ)) ^ ((α₁ + γ / 2 - Q γ) ^ 2 / 2)) := by
    let q := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1
    obtain ⟨C₀, ε₀, hC₀, hε₀, hb⟩ := reflected_freezing_local_input P X M γ α₁ α₂ α₃
      hγ hγ₂ hα₁ hreflect hs hX hM
    let c := (1 / 2 : ℝ) ^ (γ ^ 2 / 2) * (2 : ℝ) ^ (-|γ * α₂|)
    have hc : 0 < c := by positivity
    refine ⟨(c ^ (-q) * C₀), ε₀, mul_pos (Real.rpow_pos_of_pos hc _) hC₀, hε₀, ?_⟩
    intro z ξ he he₀ hz
    have hlower (ω : Ω) := reflected_outerMass_freezing_lower γ (α₁ + γ) α₂ α₃ ξ (M ω) z he hz
    have hinv (ω : Ω) : gammaHalfOuterMass γ (α₁ + γ) α₂ α₃ (M ω) z ξ ^ (-q) ≤
        ENNReal.ofReal (c ^ (-q)) *
          freezingAnnulusMassLocal γ (α₁ + γ / 2) (M ω) 0 (‖z‖ ^ (1 - ξ)) (1 / 2) ^ (-q) := by
      have hl := hlower ω
      conv at hl => lhs; rhs; arg 2; equals α₁ + γ / 2 => ring
      have hh : gammaHalfOuterMass γ (α₁ + γ) α₂ α₃ (M ω) z ξ ^ (-q) ≤
          (ENNReal.ofReal c *
            freezingAnnulusMassLocal γ (α₁ + γ / 2) (M ω) 0 (‖z‖ ^ (1 - ξ)) (1 / 2)) ^ (-q) := by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hl (reflected_freezing_margins γ α₁ α₂ α₃ hγ hα₁ hreflect hs).2.1.le)
      rw [ENNReal.mul_rpow_eq_ite] at hh
      simp only [ENNReal.ofReal_ne_zero_iff.mpr hc, ENNReal.ofReal_ne_top, false_and, false_or, ite_false,
        ENNReal.ofReal_rpow_of_pos hc] at hh
      exact hh
    refine le_trans (lintegral_mono hinv) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_of_le_of_eq (mul_le_mul' le_rfl (hb _ he he₀)) ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hc _).le]
    grind
  let ν := Q γ - α₁
  let κ := γ * ν
  let δ := (α₁ + γ / 2 - Q γ) ^ 2 / 2
  let q := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1
  obtain ⟨C₀, ε₀, hC₀, hε₀, hb⟩ := reflected_shifted_outer_freezing_bound
  let D := Real.exp (-γ * ν * h + γ ^ 2 / 2 * h)
  let C := D * C₀
  have hD : 0 < D := Real.exp_pos _
  refine ⟨C, mul_pos hD hC₀, ?_⟩
  let l := nhdsWithin 0 {z : ℂ | z ≠ 0}
  have hn : Tendsto (‖·‖) l (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have ht (s : ℝ) (hs : 0 < s) : Tendsto (‖·‖ ^ s) l (nhds 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hs.ne'] using
      ((Real.continuous_rpow_const hs.le).tendsto 0).comp hn
  filter_upwards [hn.eventually (gt_mem_nhds zero_lt_one),
    (ht _ (sub_pos.mpr hξ₁)).eventually (gt_mem_nhds hε₀),
    (ht ξ hξ).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with z hz hzε hzξ hz0
  have hp := norm_pos_iff.mpr hz0
  have hrad : 0 < ‖z‖ ^ (1 - ξ) := Real.rpow_pos_of_pos hp _
  have hsep : ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2 := by
    have he : ‖z‖ = ‖z‖ ^ (1 - ξ) * ‖z‖ ^ ξ := by
      rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
    refine le_of_eq_of_le he ?_
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hzξ.le hrad.le) ?_
    ring
  have hr : ‖z‖ ≤ ‖z‖ ^ (1 - ξ) := by
    linarith
  have heβ (ω : Ω) : Real.exp
      (γ * Xc ω 0 (-Real.log ‖z‖ + h) - γ * ν * (-Real.log ‖z‖ + h) -
        γ ^ 2 / 2 * (-Real.log ‖z‖)) =
      (D * ‖z‖ ^ κ) * Real.exp
        (γ * Xc ω 0 (-Real.log ‖z‖ + h) - (-Real.log ‖z‖ + h) * γ ^ 2 / 2) := by
    rw [reflected_radial_first_order_tilt_identity]
    have he : Real.exp (-γ * ν * (-Real.log ‖z‖ + h) + γ ^ 2 / 2 * h) = D * ‖z‖ ^ κ := by
      rw [← reflected_log_radius_power κ ‖z‖ hp, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    congr 2
    ring
  have hscale : 0 ≤ D * ‖z‖ ^ κ := mul_nonneg hD.le (Real.rpow_nonneg hp.le _)
  have htilt := reflected_outerMass_circle_tilt P X hX γ hγ hγ₂ M hM Xc hXc
    γ (-Real.log ‖z‖ + h) α₁ α₂ α₃ ξ q (by
      linarith only [(Real.log_nonpos hp.le hz.le), hh]) z hrad (by
      apply le_trans _ hr
      have he : -(-Real.log ‖z‖ + h) ≤ Real.log ‖z‖ := by linarith
      simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr he)
  calc
    _ = ENNReal.ofReal (D * ‖z‖ ^ κ) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * Xc ω 0 (-Real.log ‖z‖ + h) -
          (-Real.log ‖z‖ + h) * γ ^ 2 / 2)) *
          gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro ω
      rw [heβ, ENNReal.ofReal_mul hscale, mul_assoc]
    _ = ENNReal.ofReal (D * ‖z‖ ^ κ) *
        (∫⁻ ω, gammaHalfOuterMass γ (α₁ + γ) α₂ α₃ (M ω) z ξ ^ (-q) ∂P) := by rw [htilt]
    _ ≤ ENNReal.ofReal (D * ‖z‖ ^ κ) * ENNReal.ofReal (C₀ * (‖z‖ ^ (1 - ξ)) ^ δ) :=
      mul_le_mul' le_rfl (hb z ξ hrad hzε hsep)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hscale, ← Real.rpow_mul hp.le]
      have hpow := Real.rpow_add hp κ ((1 - ξ) * δ)
      grind

/-- The actual first-order expectation is negligible at the reflected leading scale. -/
theorem reflected_first_order_radial_error_littleO
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h : ℝ) (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hα₁ : α₁ < Q γ) (hreflect : Q γ - α₁ < γ / 2)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    IsComplexLittleOAtZero (γ * (Q γ - α₁)) (fun z =>
      ((∫⁻ ω, ENNReal.ofReal (Real.exp
        (γ * Xc ω 0 (-Real.log ‖z‖ + h) - γ * (Q γ - α₁) * (-Real.log ‖z‖ + h) -
          γ ^ 2 / 2 * (-Real.log ‖z‖))) *
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^
          (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1)) ∂P).toReal : ℂ)) := by
  obtain ⟨C, hC, hb⟩ := reflected_first_order_radial_error_bound P X hX γ hγ hγ₂ M hM Xc hXc
    α₁ α₂ α₃ ξ h hh hξ hξ₁ hα₁ hreflect hs
  have hpos : 0 < α₁ + γ / 2 - Q γ := by linarith
  have hδ : 0 < (α₁ + γ / 2 - Q γ) ^ 2 / 2 := div_pos (sq_pos_of_pos hpos) (by norm_num)
  apply isComplexLittleOAtZero_of_norm_le_power (C := C) (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hξ₁) hδ))
  filter_upwards [hb] with z hz
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
  rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg z) _))] at hh
  exact hh

/-! The literal full mass splits into inner, intermediate annulus and exterior masses. -/

theorem reflected_three_region_kernel_partition (μ : Measure ℂ) (s r : ℝ)
    (_hs : 0 < s) (hsr : s ≤ r) (h0 : μ {0} = 0) (h1 : μ {1} = 0)
    (hr : μ (Metric.sphere 0 r) = 0) (K : ℂ → ℝ≥0∞) (hK : Measurable K) :
    (∫⁻ x, K x ∂μ) = (∫⁻ x in reflected_innerRegion s, K x ∂μ)+
      (∫⁻ x in {x : ℂ | s ≤ ‖x‖ ∧ ‖x‖ < r}, K x ∂μ)+
      ∫⁻ x in reflected_outerRegion r, K x ∂μ := by
  let U := reflected_innerRegion s
  let V := {x : ℂ | s ≤ ‖x‖ ∧ ‖x‖ < r}
  let W := reflected_outerRegion r
  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hV : MeasurableSet V := (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hW : MeasurableSet W := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_insert.mpr (measurableSet_singleton 1)).compl
  have he : K =ᵐ[μ] (fun x => U.indicator K x+V.indicator K x+W.indicator K x) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0,measure_eq_zero_iff_ae_notMem.mp h1,
      measure_eq_zero_iff_ae_notMem.mp hr] with x hx0 hx1 hxr
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr (by assumption)
    have hxne : ‖x‖ ≠ r := by simpa using hxr
    have hx1' : x ≠ 1 := by assumption
    have hx0' : x ≠ 0 := norm_pos_iff.mp hn
    by_cases hxs : ‖x‖ < s
    · have hUx : x ∈ U := ⟨hn,hxs⟩
      have hVx : x ∉ V := ((not_le.mpr hxs) ·.1)
      have hWx : x ∉ W := ((not_lt.mpr (hxs.le.trans hsr)) ·.1)
      simp [indicator_of_mem hUx,indicator_of_notMem hVx,indicator_of_notMem hWx,add_zero]
    · have hUx : x ∉ U := (hxs ·.2)
      by_cases hxr' : ‖x‖ < r
      · have hVx : x ∈ V := ⟨le_of_not_gt hxs,hxr'⟩
        have hWx : x ∉ W := ((not_lt.mpr hxr'.le) ·.1)
        simp [indicator_of_notMem hUx,indicator_of_mem hVx,indicator_of_notMem hWx,zero_add,add_zero]
      · have hrx : r < ‖x‖ := lt_of_le_of_ne (le_of_not_gt hxr') hxne.symm
        have hVx : x ∉ V := (hxr' ·.2)
        have hWx : x ∈ W := ⟨hrx,by simp [hx0',hx1']⟩
        simp [indicator_of_notMem hUx,indicator_of_notMem hVx,indicator_of_mem hWx,zero_add]
  have hab : Measurable (fun x => U.indicator K x+V.indicator K x) :=
    (hK.indicator hU).add (hK.indicator hV)
  rw [lintegral_congr_ae he,lintegral_add_left hab,
    lintegral_add_left (hK.indicator hU),lintegral_indicator hU,lintegral_indicator hV,
    lintegral_indicator hW]

end DOZZ.Proofs
