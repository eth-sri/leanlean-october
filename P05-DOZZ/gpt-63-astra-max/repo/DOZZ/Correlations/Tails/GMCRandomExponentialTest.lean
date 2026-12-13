/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Reflection.RtheorAnalytic
public import DOZZ.Correlations.Tails.OffCenterPinCopy
public import DOZZ.Correlations.Tails.RandomParameterLimit
public import DOZZ.GMC.BallAnnulus.Ball
public import DOZZ.GMC.WeightedCutoff.LargeBound

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Spatial cutoff limits for compact tests depending on a correlated real parameter. -/

/-- Integrating a compact parameter family preserves its pointwise parameter error bound. -/
theorem parameter_integral_grid_error
    (F : ℝ → BoundedContinuousFunction ℂ ℝ) (K : Set ℂ)
    (hK : MeasurableSet K) (hFK : ∀ t, tsupport (F t) ⊆ K)
    (Lcoef : ℝ → ℝ) (hLcoef : ∀ t, 0 ≤ Lcoef t)
    (hLip : ∀ t u, |t-u| ≤ 1 → ∀ x ∈ K, |F t x - F u x| ≤ Lcoef t * |t-u|)
    (μ : Measure ℂ) (k : ℕ) (t : ℝ) :
    ENNReal.ofReal ‖(∫ x, F t x ∂μ) - ∫ x, F (parameterGrid k t) x ∂μ‖ ≤
      ENNReal.ofReal (1 / (k + 1)) * (ENNReal.ofReal (Lcoef t) * μ K) := by
  have hgrid := parameter_grid_error k t
  have hpoint (x : ℂ) : ENNReal.ofReal |F t x - F (parameterGrid k t) x| ≤
      K.indicator (fun _ => ENNReal.ofReal (Lcoef t * (1 / (k + 1)))) x := by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ((hLip t _ (hgrid.trans ?_) x hx).trans
        (mul_le_mul_of_nonneg_left hgrid (hLcoef t)))
      apply (div_le_one (by positivity)).mpr
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    · rw [Set.indicator_of_notMem hx]
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hFK t h)), image_eq_zero_of_notMem_tsupport
        (fun h => hx (hFK (parameterGrid k t) h)), sub_self, abs_zero, ENNReal.ofReal_zero]
  trans ∫⁻ x, ENNReal.ofReal |F t x - F (parameterGrid k t) x| ∂μ
  · simpa only [Real.norm_eq_abs] using DOZZ.Assembly.ofReal_abs_integral_sub_le_lintegral μ
      _ _ (F t).continuous.measurable
        (F (parameterGrid k t)).continuous.measurable
  refine le_of_le_of_eq (lintegral_mono hpoint) ?_
  rw [lintegral_indicator hK, lintegral_const, Measure.restrict_apply_univ,
    ENNReal.ofReal_mul (hLcoef t)]
  ac_rfl

/-- Deterministic compact-test convergence passes to a correlated parameter family.
The required mixed first-moment bound is exactly on the parameter envelope times the
mass of the compact support. -/
theorem tendstoInMeasure_parameter_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (N : ℕ → Ω → Measure ℂ) (M : Ω → Measure ℂ)
    (hN : ∀ n, Measurable (N n)) (hM : Measurable M)
    (K : Set ℂ) (hK : IsCompact K)
    (hNfin : ∀ n ω, N n ω K < ⊤) (hMfin : ∀ ω, M ω K < ⊤)
    (F : ℝ → BoundedContinuousFunction ℂ ℝ)
    (hF : Measurable (fun p : ℝ × ℂ => F p.1 p.2))
    (hFK : ∀ t, tsupport (F t) ⊆ K)
    (θ : Ω → ℝ) (hθ : Measurable θ)
    (hconv : ∀ t, TendstoInMeasure P (fun n ω => ∫ x, F t x ∂N n ω)
      atTop (fun ω => ∫ x, F t x ∂M ω))
    (Lcoef : ℝ → ℝ) (hLcoef : ∀ t, 0 ≤ Lcoef t)
    (hLip : ∀ t u, |t-u| ≤ 1 → ∀ x ∈ K, |F t x - F u x| ≤ Lcoef t * |t-u|)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbound : ∀ n, ∫⁻ ω, ENNReal.ofReal (Lcoef (θ ω)) * N n ω K ∂P ≤ C)
    (hboundlim : ∫⁻ ω, ENNReal.ofReal (Lcoef (θ ω)) * M ω K ∂P ≤ C) :
    TendstoInMeasure P (fun n ω => ∫ x, F (θ ω) x ∂N n ω)
      atTop (fun ω => ∫ x, F (θ ω) x ∂M ω) := by
  have hleft n :=
    measurable_compact_parameter_integral F hF K hK hFK (N n) (hN n) (hNfin n)
  have hright :=
    measurable_compact_parameter_integral F hF K hK hFK M hM hMfin
  have hgrid k : Measurable (fun ω => parameterGrid k (θ ω)) :=
    ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp
      (Int.measurable_floor.comp (hθ.const_mul _))).div_const _
  apply tendstoInMeasure_random_parameter P
    _ _
      θ hθ hconv _
        _ C hC hbound hboundlim
  · intro k n
    exact ((hleft n |>.comp (hθ.prodMk measurable_id)).sub
      (hleft n |>.comp ((hgrid k).prodMk measurable_id))).norm.ennreal_ofReal.aemeasurable
  · intro k
    exact ((hright.comp ((hgrid k).prodMk measurable_id)).sub
      (hright.comp (hθ.prodMk measurable_id))).norm.ennreal_ofReal.aemeasurable
  · intro k n ω
    exact parameter_integral_grid_error F K hK.measurableSet hFK Lcoef hLcoef hLip _ k _
  · intro k ω
    rw [norm_sub_rev]
    exact parameter_integral_grid_error F K hK.measurableSet hFK Lcoef hLcoef hLip _ k _

/-! Compact exponential tests for the correlated copied-pin parameter. -/

/-- Multiplying a compact test by a bounded continuous coefficient's exponential. -/
def exponentialParameterTest
    (f c : BoundedContinuousFunction ℂ ℝ) (t : ℝ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x * Real.exp (c x * t))
    (f.continuous.mul (c.continuous.mul continuous_const).rexp)
    (‖f‖ * Real.exp (‖c‖ * |t|)) (fun x => by
      rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul (f.norm_coe_le_norm x) (Real.exp_le_exp.mpr ?_)
        (Real.exp_nonneg _) (norm_nonneg _)
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (by
          simpa only [Real.norm_eq_abs] using c.norm_coe_le_norm x) (abs_nonneg t)))

/-! Uniform compact-support cutoff moments used in the correlated pin-weight limit. -/

/-! Integrable products of correlated pin envelopes and compact cutoff masses. -/

/-- Hölder combines an envelope moment with the uniform cutoff and limiting GMC
moments. The same finite bound controls every integer cutoff and the actual limit; no
independence between the envelope and the field is assumed. -/
theorem regularized_mass_envelope_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (γ R : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hR : 0 ≤ R)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (E : Ω → ℝ≥0∞) (hE : AEMeasurable E P)
    (p q : ℝ) (hpq : p.HolderConjugate q) (hqc : q < 4 / γ^2)
    (hEp : (∫⁻ ω, E ω ^ p ∂P) < ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      (∀ n : ℕ, ∫⁻ ω, E ω * regularizedGMC P Xc γ n ω (Metric.closedBall 0 R) ∂P ≤ C) ∧
      (∫⁻ ω, E ω * M ω (Metric.closedBall 0 R) ∂P ≤ C) := by
  /- The weighted cutoff bound `DOZZ.equatorGFF_GMC_weighted_cutoff_bound`, with zero charge,
bounds every compact-support cutoff mass at every integer cutoff and every positive subcritical
order. -/
  have regularized_compact_mass_moment_uniform :
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n : ℕ,
        (∫⁻ ω, (regularizedGMC P Xc γ n ω (Metric.closedBall 0 R)) ^ q ∂P) ≤ C := by
    have hQ : 0 < Q γ := by unfold Q; positivity
    have heq : 2 / γ * (Q γ - 0) = 4 / γ^2 + 1 := by
      unfold Q
      field_simp
      ring
    have hadm : ∀ t ∈ ({(0,q)} : Set (ℝ × ℝ)), t.1 < Q γ ∧ 0 < t.2 ∧
        t.2 < min (4 / γ^2) (2 / γ * (Q γ - t.1)) := by
      intro t ht
      obtain rfl := Set.mem_singleton_iff.mp ht
      exact ⟨hQ, hpq.symm.pos, lt_min hqc (by linarith)⟩
    obtain ⟨C, hC, hbound⟩ := equatorGFF_GMC_weighted_cutoff_bound P X hX γ hγ hγ2 Xc hc
      _ isCompact_singleton hadm {0} isCompact_singleton (R+1) (by linarith)
    refine ⟨ENNReal.ofReal (C * (R+1) ^ (γ*Q γ*q - γ^2*q^2/2)),
      ENNReal.ofReal_lt_top, fun n => ?_⟩
    have ht : Real.log (1 / Real.exp (-n)) = n := by
      simp
    have hb := hbound _ (Set.mem_singleton _) 0 (Set.mem_singleton _)
      _ _ (Real.exp_pos _) (by
        have he : Real.exp (-n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith) le_rfl
    have hmass (ω : Ω) : cutoffWeightedGmcBallMass P Xc γ 0 0 (R+1)
        (Real.exp (-(n : ℝ))) ω = regularizedGMC P Xc γ n ω (Metric.ball 0 (R+1)) := by
      simp only [cutoffWeightedGmcBallMass, ht, mul_zero, Real.rpow_zero,
        ENNReal.ofReal_one, lintegral_one, Measure.restrict_apply_univ]
    simp only [hmass, sub_zero] at hb
    refine (lintegral_mono (fun ω => ENNReal.rpow_le_rpow (measure_mono ?_) hpq.symm.pos.le)).trans hb
    exact Metric.closedBall_subset_ball (by linarith)
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  obtain ⟨B, hB, hb⟩ := regularized_compact_mass_moment_uniform
  have hLm := gmc_bounded_moment_lt_top P X hX γ hγ hγ2 M hM
    (Metric.closedBall 0 R) (Metric.isBounded_closedBall) q hpq.symm.nonneg hqc
  let A : ℝ≥0∞ := (∫⁻ ω, E ω ^ p ∂P) ^ (1/p)
  let D : ℝ≥0∞ := gmcMassMoment P M (Metric.closedBall 0 R) q
  let C : ℝ≥0∞ := A * B ^ (1/q) + A * D ^ (1/q)
  have hA : A < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hEp.ne
  have hDB : B ^ (1/q) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hB.ne
  have hDD : D ^ (1/q) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hLm.ne
  refine ⟨C, ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hA hDB,
    ENNReal.mul_lt_top hA hDD⟩, ?_, ?_⟩
  · intro n
    have hmass : AEMeasurable
        (fun ω => regularizedGMC P Xc γ n ω (Metric.closedBall 0 R)) P :=
      ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp
        (regularizedGMC_measurable P X hX Xc hc γ n)).aemeasurable
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hE hmass
    exact (h.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hb n)
      (by positivity)))).trans (le_add_right le_rfl)
  · have hmass := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
      (Metric.closedBall 0 R) Metric.isClosed_closedBall.measurableSet
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hE hmass
    exact h.trans (le_add_left le_rfl)

/-! Actual GMC cutoff convergence for compact exponential tests with a correlated pin. -/

/-- The actual integer-cutoff GMC converges against a compact exponential test whose
parameter can depend on the same field. Exponential moments of the parameter, combined
with the cutoff moments, give the mixed approximation estimate. -/
theorem gmc_correlated_exponential_test_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f c : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f)
    (θ : Ω → ℝ) (hθ : Measurable θ)
    (hθexp : ∀ l : ℝ, (∫⁻ ω, ENNReal.ofReal (Real.exp (l*|θ ω|)) ∂P) < ⊤) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => ∫ x, f x * Real.exp (c x * θ ω) ∂regularizedGMC P Xc γ n ω)
      atTop (fun ω => ∫ x, f x * Real.exp (c x * θ ω) ∂M ω) := by
  let : IsProbabilityMeasure P := hX.1
  have hcrit : 1 < 4 / γ^2 := (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
  obtain ⟨q, hq1, hqc⟩ := exists_between hcrit
  let p := Real.conjExponent q
  have hpq : p.HolderConjugate q := (Real.HolderConjugate.conjExponent hq1).symm
  have hp := hpq.pos
  let Lcoef : ℝ → ℝ := fun t => ‖f‖ * ‖c‖ * Real.exp (‖c‖ * (|t|+1))
  let E : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Lcoef (θ ω))
  have hEp : (∫⁻ ω, E ω ^ p ∂P) < ⊤ := by
    let B := ‖f‖ * ‖c‖ * Real.exp ‖c‖
    have heq (ω : Ω) : E ω ^ p = ENNReal.ofReal B ^ p *
        ENNReal.ofReal (Real.exp ((p*‖c‖)*|θ ω|)) := by
      conv_lhs => lhs; unfold E
      conv_lhs => lhs; rhs; equals B * Real.exp (‖c‖ * |θ ω|) =>
        simp [Lcoef, B, mul_add, mul_one, Real.exp_add]
        ring
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2
      ring_nf
    simp_rw [heq]
    exact lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne ▸ ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
      (hθexp _)
  obtain ⟨R, hRs⟩ : ∃ R : ℝ, tsupport f ⊆ Metric.closedBall 0 R :=
    hfc.isBounded.subset_closedBall 0
  let R' := max R 0
  let K := Metric.closedBall (0 : ℂ) R'
  have hK : IsCompact K := isCompact_closedBall _ _
  have hFK (t : ℝ) : tsupport (exponentialParameterTest f c t : ℂ → ℝ) ⊆ K :=
    (tsupport_mul_subset_left).trans
      (hRs.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  obtain ⟨C, hC, hcut, hlim⟩ := regularized_mass_envelope_uniform
    P X hX Xc hc γ R' hγ hγ2 (le_max_right _ _) M hM E ((((continuous_abs.measurable.comp hθ).add_const 1).const_mul ‖c‖).exp.const_mul (‖f‖ * ‖c‖) |>.ennreal_ofReal).aemeasurable p q hpq hqc hEp
  obtain ⟨M', hM'm, hM'f, hM'e⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  have hversions (n : ℕ) := exists_everywhere_finite_measure_version P
    (regularizedGMC P Xc γ n) (regularizedGMC_measurable P X hX Xc hc γ n)
      (regularizedGMC_finite_ae P X hX Xc hc γ n)
  choose N hNm hNf hNe using hversions
  have hNmK (n : ℕ) (ω : Ω) : N n ω K < ⊤ := by
    let : IsFiniteMeasure (N n ω) := hNf n ω
    exact measure_lt_top _ _
  have hM'mK (ω : Ω) : M' ω K < ⊤ := by
    let : IsFiniteMeasure (M' ω) := hM'f ω
    exact measure_lt_top _ _
  have hconv (t : ℝ) : TendstoInMeasure P
      (fun n ω => ∫ x, exponentialParameterTest f c t x ∂N n ω)
      atTop (fun ω => ∫ x, exponentialParameterTest f c t x ∂M' ω) := by
    have h := (DOZZ.Assembly.isGMCOf_tendstoInMeasure P X hX Xc hc γ M hM
      (exponentialParameterTest f c t)).comp tendsto_natCast_atTop_atTop
    have hleft (n : ℕ) : (fun ω => ∫ x, exponentialParameterTest f c t x
        ∂regularizedGMC P Xc γ n ω) =ᵐ[P]
        fun ω => ∫ x, exponentialParameterTest f c t x ∂N n ω := by
      filter_upwards [hNe n] with ω hω
      rw [hω]
    apply (h.congr_left hleft).congr_right
    filter_upwards [hM'e] with ω hω
    rw [hω]
  have hcut' (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (Lcoef (θ ω)) * N n ω K ∂P) ≤ C := by
    have heq : (fun ω => ENNReal.ofReal (Lcoef (θ ω)) * N n ω K) =ᵐ[P]
        fun ω => E ω * regularizedGMC P Xc γ n ω K := by
      filter_upwards [hNe n] with ω hω
      rw [hω]
    exact lintegral_congr_ae heq ▸ hcut n
  have h := tendstoInMeasure_parameter_integral P N M' hNm hM'm K hK hNmK hM'mK
    (exponentialParameterTest f c) ((f.continuous.measurable.comp measurable_snd).mul
      ((c.continuous.measurable.comp measurable_snd).mul measurable_fst).exp)
      hFK θ hθ hconv Lcoef (fun t => by positivity)
        (fun t u htu x _ => by
            have hi := exp_parameter_increment _ 0 _ t u (norm_nonneg _)
              (c.norm_coe_le_norm x) htu
            change |f x * Real.exp (c x * t) - f x * Real.exp (c x * u)| ≤ _
            rw [← mul_sub, abs_mul]
            simp only [add_zero, abs_zero] at hi
            exact (mul_le_mul (f.norm_coe_le_norm x)
              hi (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring))
          C hC.ne hcut' (by
            refine lintegral_congr_ae ?_ ▸ hlim
            filter_upwards [hM'e] with ω hω
            rw [hω])
  have hleft (n : ℕ) : (fun ω => ∫ x, exponentialParameterTest f c (θ ω) x ∂N n ω) =ᵐ[P]
      fun ω => ∫ x, f x * Real.exp (c x * θ ω) ∂regularizedGMC P Xc γ n ω := by
    filter_upwards [hNe n] with ω hω
    rw [hω]
    rfl
  exact (h.congr_left hleft).congr_right (by
    filter_upwards [hM'e] with ω hω
    rw [hω]
    rfl)

/-! Retaining actual GFF and GMC witnesses on the independent pin-copy space. -/

theorem tendstoInMeasure_measurePreserving
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (T : Ω' → Ω) (hT : MeasurePreserving T P' P)
    (f : ι → Ω → ℝ) (g : Ω → ℝ) (l : Filter ι) (h : TendstoInMeasure P f l g) :
    TendstoInMeasure P' (fun i ω => f i (T ω)) l (fun ω => g (T ω)) := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => zero_le) (fun i => hT.measure_preimage_le {ω | ε ≤ edist (f i ω) (g ω)})

theorem isEquatorGFF_measurePreserving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P']
    (T : Ω' → Ω) (hT : MeasurePreserving T P' P) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) : IsEquatorGFF P' (X ∘ T) := by
  refine ⟨inferInstance, fun f => ?_⟩
  obtain ⟨hm, v, hv, hl⟩ := hX.2 f
  refine ⟨hm.comp hT.measurable, v, hv, ?_⟩
  erw [← Measure.map_map hm hT.measurable, hT.map_eq, hl]

theorem isCircleAverage_measurePreserving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (T : Ω' → Ω) (hT : MeasurePreserving T P' P)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    IsCircleAverage P' (X ∘ T) (Xc ∘ T) := by
  refine ⟨fun r => (hc.1 r).comp ((hT.measurable.comp measurable_fst).prodMk measurable_snd),
    fun x r => (hc.2.1 x r).comp_measurePreserving hT, ?_⟩
  intro x r f hf
  have heq (n : ℕ) : eLpNorm (fun ω => X (T ω) (f n) - Xc (T ω) x r) 2 P' =
      eLpNorm (fun ω => X ω (f n) - Xc ω x r) 2 P :=
    eLpNorm_comp_measurePreserving ((hX.2 (f n)).1.sub
      ((hc.1 r).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable hT
  simpa [Function.comp_def, heq] using hc.2.2 x r f hf

theorem regularizedGMC_measurePreserving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (T : Ω' → Ω) (hT : MeasurePreserving T P' P)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (γ r : ℝ) (ω : Ω') :
    regularizedGMC P' (Xc ∘ T) γ r ω = regularizedGMC P Xc γ r (T ω) := by
  have hv (x : ℂ) : (∫ ω', Xc (T ω') x r ^ 2 ∂P') = ∫ ω', Xc ω' x r ^ 2 ∂P :=
    hT.map_eq.symm ▸ (integral_map hT.aemeasurable
    (((hc.1 r).comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable).symm
  unfold regularizedGMC
  simp [hv]

theorem isGMCOf_measurePreserving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (T : Ω' → Ω) (hT : MeasurePreserving T P' P)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    IsGMCOf P' (X ∘ T) γ (M ∘ T) := by
  obtain ⟨hf, Xc, hc, hconv⟩ := hM
  refine ⟨fun ω => hf (T ω), Xc ∘ T,
    isCircleAverage_measurePreserving P P' T hT X Xc hX hc, fun f => ?_⟩
  simpa [regularizedGMC_measurePreserving P P' T hT X Xc hc] using tendstoInMeasure_measurePreserving P P' T hT _ _ atTop (hconv f)

/-! The copied-pin compact-test limit on the actual product probability space. -/

/-- Gaussian marginal moments control exponential moments of a pin difference even when
its two operands are correlated. -/
theorem pin_difference_exp_abs_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U V : Ω → ℝ)
    (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V P)
    (hmU : (∫ ω, U ω ∂P) = 0) (hmV : (∫ ω, V ω ∂P) = 0) (l : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (l*|U ω-V ω|)) ∂P) < ⊤ := by
  let a := max l 0
  have hpoint (ω : Ω) : ENNReal.ofReal (Real.exp (l*|U ω-V ω|)) ≤
      ENNReal.ofReal (Real.exp (a*|U ω|)) * ENNReal.ofReal (Real.exp (a*|V ω|)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    trans a * |U ω-V ω|
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (abs_sub _ _) (le_max_right _ _)) ?_
    ring
  exact ((lintegral_mono hpoint).trans
    (gaussian_product_lintegral_exp_abs_le P U V hU hV hmU hmV
      _ _ le_rfl le_rfl a)).trans_lt ENNReal.ofReal_lt_top

/-- Actual source GMC cutoffs converge with the copied pin difference in a compact
exponential test. The source field `Y` may be the translated and re-pinned field; no
independence between that field and the first pin is assumed. -/
theorem actual_copied_pin_test_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (Y : Ω → Distr) (Yc : Ω → ℂ → ℝ → ℝ)
    (hY : IsEquatorGFF P Y) (hYc : IsCircleAverage P Y Yc)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P Y γ N)
    (z : ℂ) (hz : 2 ≤ ‖z‖)
    (f c : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport (f : ℂ → ℝ)) :
    TendstoInMeasure (P.prod P)
      (fun (n : ℕ) q => ∫ x, f x * Real.exp (c x * (Xc q.2 z 0-Xc q.1 z 0))
        ∂regularizedGMC P Yc γ n q.1)
      atTop (fun q => ∫ x, f x * Real.exp (c x * (Xc q.2 z 0-Xc q.1 z 0)) ∂N q.1) := by
  let : IsProbabilityMeasure P := hX.1
  have hfst : MeasurePreserving (Prod.fst : Ω × Ω → Ω) (P.prod P) P := measurePreserving_fst
  have hY' := isEquatorGFF_measurePreserving P (P.prod P) Prod.fst hfst Y hY
  have hYc' := isCircleAverage_measurePreserving P (P.prod P) Prod.fst hfst Y Yc hY hYc
  have hN' := isGMCOf_measurePreserving P (P.prod P) Prod.fst hfst Y hY γ N hN
  have hpin : Measurable (fun ω => Xc ω z 0) :=
    (hc.1 0).comp (measurable_id.prodMk measurable_const)
  obtain ⟨hG, hm⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  have hg := hG.hasGaussianLaw_eval (z, (0 : ℝ))
  have hNlaw : HasLaw (Xc · z 0)
      (gaussianReal 0 (2 * Real.log ‖z‖).toNNReal) P := by
    refine ⟨hg.aemeasurable, ?_⟩
    rw [hg.map_eq_gaussianReal, hm, ← covariance_self hg.aemeasurable,
      offCenter_origin_variance X Xc hX hc z hz]
  have h1 := hNlaw.comp (measurePreserving_fst (μ := P) (ν := P)).hasLaw
  have h2 := hNlaw.comp (measurePreserving_snd (μ := P) (ν := P)).hasLaw
  have h := gmc_correlated_exponential_test_limit (P.prod P) (Y ∘ Prod.fst)
    hY' (Yc ∘ Prod.fst) hYc' γ hγ hγ2 (N ∘ Prod.fst) hN' f c hfc _ ((hpin.comp measurable_snd).sub (hpin.comp measurable_fst))
      (fun l => pin_difference_exp_abs_moment (P.prod P) _ _
        h2.hasGaussianLaw h1.hasGaussianLaw (by simpa using h2.integral_eq) (by simpa using h1.integral_eq) l)
  simp only [regularizedGMC_measurePreserving P _ Prod.fst hfst Y Yc hYc] at h
  assumption

/-! Uniform moments of the actual independent pin times reflection mass. -/

theorem prefactored_reflection_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (K : Set ℂ) (hK : IsCompact K) (hz : ∀ z ∈ K, 2 ≤ ‖z‖)
    (γ b R ν₁ ν₂ : ℝ) (hγ : 0 < γ) (hb : 0 ≤ b)
    (hR : 0 < R) (hRbulk : R < 4/γ^2) (hν₁ : 0 < ν₁)
    (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K, ∀ f : ℝ, 0 ≤ f → f ≤ b →
      ∀ ν : ℝ, ν₁ ≤ ν → ν ≤ ν₂ → ∀ r : ℝ, 0 < r → r ≤ R →
      ∀ B : Ω → BrownianPath × BrownianPath,
        IsTwoSidedConditionedBrownianProcess P B ν → IndepFun B Z P →
        (∫⁻ q : Ω × Ω, (ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*
          Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*twoSidedReflectionMass γ B Z q.1)^r
          ∂P.prod P) ≤ C := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨L,hL,hPin⟩ := actual_prefactor_moment_uniform P X Xc hX hc K hK hz γ b R hb hR
  obtain ⟨D,hD,hRef⟩ := twoSidedReflectionMass_rpow_lintegral_le_compact P γ ν₁ ν₂ R
    hγ hν₁ hR hRbulk Z hZ
  refine ⟨D*L,ENNReal.mul_lt_top hD hL,?_⟩
  intro z hzk f hf hfb ν hνlo hνhi r hr hrR B hB hInd
  let S := fun ω => ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*
    Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))
  have hJbound := hRef ν hνlo hνhi r hr.le hrR B hB hInd
  change (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^ r ∂P) ≤ D at hJbound
  refine le_of_eq_of_le ?_ (mul_le_mul' hJbound (hPin z hzk f hf hfb r hr hrR))
  refine Eq.trans ?_ (lintegral_prod_mul ((twoSidedReflectionMass_aemeasurable_of_lateral P γ B Z
    (aemeasurable_of_twoSidedConditioned hB) hZ).pow_const r) ((((((hc.1 0).comp (measurable_id.prodMk measurable_const)).const_mul γ).sub_const _).exp.const_mul _).ennreal_ofReal.aemeasurable.pow_const r))
  apply lintegral_congr
  intro q
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,mul_comm]

/-! First-order multiplier errors are dominated by a smaller insertion charge. -/

/-- The estimate remains valid at the center, where the singular weight can be infinite.
The vanishing first-order error is handled before multiplying by that weight. -/
theorem first_order_singular_weight_le (γ α C : ℝ) (hγ : γ ≠ 0)
    (hC : 0 ≤ C) (e : ℂ → ℝ) (x : ℂ) (he : |e x| ≤ C * ‖x‖) :
    ENNReal.ofReal |e x| * ENNReal.ofReal ‖x‖^(-γ*α) ≤
      ENNReal.ofReal C * ENNReal.ofReal ‖x‖^(-γ*(α-1/γ)) := by
  by_cases hx : x = 0
  · rw [le_antisymm
      (by simpa [hx, norm_zero, mul_zero] using he) (abs_nonneg _), ENNReal.ofReal_zero, zero_mul]
    exact zero_le
  · refine le_of_le_of_eq (mul_le_mul' (ENNReal.ofReal_le_ofReal he) le_rfl) ?_
    trans ENNReal.ofReal C * ENNReal.ofReal ‖x‖^(1+(-γ*α))
    · rw [ENNReal.ofReal_mul hC, ENNReal.rpow_add _ _ (ne_of_gt (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hx))) ENNReal.ofReal_ne_top,
        ENNReal.rpow_one, mul_assoc]
    grind

/-- Integrating the pointwise estimate gives the exact improved-charge dominating mass. -/
theorem first_order_singular_mass_le (γ α C : ℝ) (hγ : γ ≠ 0)
    (hC : 0 ≤ C) (e : ℂ → ℝ) (ρ : ℝ)
    (he : ∀ x ∈ Metric.ball 0 ρ, |e x| ≤ C * ‖x‖) (μ : Measure ℂ) :
    (∫⁻ x in Metric.ball 0 ρ,
      ENNReal.ofReal |e x| * ENNReal.ofReal ‖x‖^(-γ*α) ∂μ) ≤
      ENNReal.ofReal C * weightedGmcBallMass γ μ (α-1/γ) 0 ρ := by
  calc
    _ ≤ ∫⁻ x in Metric.ball 0 ρ,
        ENNReal.ofReal C * (ENNReal.ofReal ‖x‖)^(-γ*(α-1/γ)) ∂μ := by
      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
      intro x hx
      exact first_order_singular_weight_le γ α C hγ hC e x (he x hx)
    _ = _ := by
      simp [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, weightedGmcBallMass, sub_zero,
        ENNReal.rpow_eq_pow]

/-! Deterministic domination of the copied error by the improved-charge mass. -/

theorem copied_multiplier_error_mass_le
    (K : Set ℂ) (Family : ℂ → Set (ℂ → ℝ))
    (radius supBound derivBound lowerBound : ℝ)
    (hFamily : UniformPositiveC1Family K Family radius supBound derivBound lowerBound)
    (z : ℂ) (hzk : z ∈ K) (hz : 2 ≤ ‖z‖) (F : ℂ → ℝ) (hF : F ∈ Family z)
    (γ α N Nbar ρ : ℝ) (hγ : γ ≠ 0) (hρ : ρ ≤ min radius 1) (μ : Measure ℂ) :
    (∫⁻ x in Metric.ball 0 ρ, ENNReal.ofReal
      |copiedMultiplier z γ N Nbar F x-F z*Real.exp (-4*Real.log ‖z‖)| *
        ENNReal.ofReal ‖x‖^(-γ*α) ∂μ) ≤
      ENNReal.ofReal ((derivBound+supBound*(pinCorrectionEnvelope z γ N Nbar+4))*
        Real.exp (pinCorrectionEnvelope z γ N Nbar+4)) *
          weightedGmcBallMass γ μ (α-1/γ) 0 ρ := by
  have hd := hFamily.2.2.1
  have hs := hFamily.2.1
  have hD : 0 ≤ pinCorrectionEnvelope z γ N Nbar := add_nonneg (mul_nonneg
    (div_nonneg (abs_nonneg _) (offCenter_pin_variance_pos z hz).le)
    (abs_nonneg _)) (sq_nonneg _)
  exact first_order_singular_mass_le γ α _ hγ (by positivity) _ ρ
    (fun x hx => copied_multiplier_local_bound K Family radius supBound derivBound lowerBound
      hFamily z hzk hz F hF γ N Nbar x
      ((show ‖x‖ < ρ from by simpa using hx).le.trans hρ)) μ

/-! The copied multiplier differs from its constant leading weight by a controlled error. -/

theorem actual_copied_localization_comparison
    (μ : Measure ℂ) (z : ℂ) (γ α n nb δ ρ : ℝ) (hδρ : δ ≤ ρ) (hρ1 : ρ ≤ 1)
    (F : ℂ → ℝ) (hFm : Measurable F) (hF : ∀ x, 0 ≤ F x)
    (χ : ℂ → ℝ) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχzero : ∀ x ∉ Metric.ball 0 ρ, χ x = 0)
    (hχone : ∀ x ∈ Metric.ball 0 δ, χ x = 1) :
    (∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ n nb F x)*
      ENNReal.ofReal ‖x‖^(-γ*α) ∂μ) ≤
        ENNReal.ofReal (F z*Real.exp (-4*Real.log ‖z‖))*
          (∫⁻ x in Metric.ball 0 1, ENNReal.ofReal ‖x‖^(-γ*α) ∂μ)+
        (∫⁻ x in Metric.ball 0 ρ, ENNReal.ofReal
          |copiedMultiplier z γ n nb F x-F z*Real.exp (-4*Real.log ‖z‖)| *
            ENNReal.ofReal ‖x‖^(-γ*α) ∂μ) ∧
    ENNReal.ofReal (F z*Real.exp (-4*Real.log ‖z‖))*
        (∫⁻ x in Metric.ball 0 1, ENNReal.ofReal ‖x‖^(-γ*α) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ n nb F x)*
        ENNReal.ofReal ‖x‖^(-γ*α) ∂μ)+
      (∫⁻ x in Metric.ball 0 ρ, ENNReal.ofReal
        |copiedMultiplier z γ n nb F x-F z*Real.exp (-4*Real.log ‖z‖)| *
          ENNReal.ofReal ‖x‖^(-γ*α) ∂μ)+
      ENNReal.ofReal (F z*Real.exp (-4*Real.log ‖z‖))*
        (∫⁻ x in Metric.ball 0 1 \ Metric.ball 0 δ,
          ENNReal.ofReal ‖x‖^(-γ*α) ∂μ) := by
  let c := F z*Real.exp (-4*Real.log ‖z‖)
  let U := copiedMultiplier z γ n nb F
  let k := fun x : ℂ => (ENNReal.ofReal ‖x‖)^(-γ*α)
  let u := fun x => ENNReal.ofReal (U x)*k x
  let v := (ENNReal.ofReal c*k ·)
  let e := fun x => ENNReal.ofReal |U x-c| *k x
  have hU (x : ℂ) : 0 ≤ U x := mul_nonneg (mul_nonneg (hF _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hUm : Measurable U := by
    unfold U copiedMultiplier localPinCoefficient
    fun_prop
  have hk : Measurable k := by fun_prop
  have hpoint (x : ℂ) (_ : x ∈ Metric.ball 0 ρ) : u x ≤ v x+e x ∧ v x ≤ u x+e x := by
    constructor
    · rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg (hF z) (Real.exp_nonneg _)) (abs_nonneg _)]
      exact mul_le_mul'
        (ENNReal.ofReal_le_ofReal (by grind)) le_rfl
    · rw [← add_mul, ← ENNReal.ofReal_add (hU x) (abs_nonneg _)]
      exact mul_le_mul'
        (ENNReal.ofReal_le_ofReal (by grind)) le_rfl
  have h := copied_mass_comparison μ δ ρ hδρ hρ1 χ hχ hχzero hχone u v e (measurable_const.mul hk) ((continuous_abs.measurable.comp (hUm.sub_const c)).ennreal_ofReal.mul hk) hpoint
  rw [show (∫⁻ x, ENNReal.ofReal (χ x)*u x ∂μ) =
      (∫⁻ x, ENNReal.ofReal (χ x*U x)*k x ∂μ) by
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (hχ x).1,mul_assoc],
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact h

/-! One fixed equator GMC model supplies uniform moments for translated models. -/

theorem weighted_moment_model_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (P' : Measure Ω') (X' : Ω' → Distr) (hX' : IsEquatorGFF P' X')
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (M' : Ω' → Measure ℂ) (hM' : IsGMCOf P' X' γ M')
    (α : ℝ) (z : ℂ) (ρ t : ℝ) :
    weightedGmcBallMoment P M γ α z ρ t = weightedGmcBallMoment P' M' γ α z ρ t := by
  exact equatorGFF_GMC_law_transport P X hX P' X' hX' γ hγ hγ2 M hM M' hM'
    (fun _ μ => weightedGmcBallMass γ μ α z ρ ^ t)
    ((Measurable.comp (by
      have hk : Measurable (fun x => ENNReal.ofReal ‖x-z‖^(-γ*α)) :=
        ENNReal.continuous_rpow_const.measurable.comp
          (ENNReal.measurable_ofReal.comp (measurable_id.sub_const z).norm)
      have hb : MeasurableSet (Metric.ball z ρ) := Metric.isOpen_ball.measurableSet
      simpa only [lintegral_indicator hb,
        weightedGmcBallMass, ENNReal.rpow_eq_pow] using Measure.measurable_lintegral (hk.indicator hb)) measurable_snd).pow_const t)

/-! Uniform moments of insertion weights away from their singular center. -/

theorem annular_kernel_le (γ α A ρ : ℝ) (hγ : 0 < γ)
    (hα : 0 ≤ α) (hαA : α ≤ A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (x z : ℂ) (hx : ρ ≤ ‖x-z‖) :
    ENNReal.ofReal ‖x-z‖^(-γ*α) ≤ ENNReal.ofReal (ρ^(-γ*A)) := by
  rw [ENNReal.ofReal_rpow_of_pos (hρ.trans_le hx)]
  apply ENNReal.ofReal_le_ofReal
  exact le_trans (Real.rpow_le_rpow_of_nonpos hρ hx (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) hα)) (Real.rpow_le_rpow_of_exponent_ge hρ hρ1
    (by simpa using neg_le_neg (mul_le_mul_of_nonneg_left hαA hγ.le)))

theorem annular_remainder_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (K : Set ℂ) (hK : IsCompact K) (ρ A b R : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b)
    (hR : 0 < R) (hRbulk : R < 4/γ^2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K, ∀ α r : ℝ,
      0 ≤ α → α ≤ A → 0 < r → r ≤ R →
      ∀ F : ℂ → ℝ, (∀ x, 0 ≤ F x ∧ F x ≤ b) →
      (∫⁻ ω, (∫⁻ x in Metric.ball z 1 \ Metric.ball z ρ,
        ENNReal.ofReal (F x)*ENNReal.ofReal ‖x-z‖^(-γ*α) ∂M ω)^r ∂P) ≤ C := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨D,_,hbound⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ2
    M hM R hRbulk K hK
  let k := ENNReal.ofReal (1+b*ρ^(-γ*A))
  have hkfin : k ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨k^R*(1+ENNReal.ofReal D),ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hR.le hkfin) (by simp),?_⟩
  intro z hzk α r hα hαA hr hrR F hF
  refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow (by
    calc _ ≤ ∫⁻ x in Metric.ball z 1 \ Metric.ball z ρ, k ∂M ω := by
          apply setLIntegral_mono' (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
          intro x hx
          refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (hF x).2)
            (annular_kernel_le γ α A ρ hγ hα hαA hρ hρ1 x z (by simpa [Metric.mem_ball,dist_eq_norm,not_lt] using hx.2))) ?_
          rw [← ENNReal.ofReal_mul hb]
          bound
      _ ≤ k*M ω (Metric.ball z 1) := by
          simpa using mul_le_mul' le_rfl (measure_mono sdiff_subset)) hr.le) ?_
  refine le_of_eq_of_le ?_ (mul_le_mul'
    (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr (by
      bound)) hrR) (by
      have hbig := (hbound z hzk 1 zero_lt_one le_rfl).2
      simp only [Real.rpow_eq_pow,Real.one_rpow,mul_one,gmcMassMoment,ENNReal.rpow_eq_pow] at hbig
      exact (lintegral_rpow_le_measure_add_larger_order P _ (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
        (Metric.ball z 1) Metric.isOpen_ball.measurableSet) hr.le hrR).trans (by bound)))
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le hkfin)

theorem annular_remainder_moment_uniform_models
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (K : Set ℂ) (hK : IsCompact K) (ρ A b R : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b)
    (hR : 0 < R) (hRbulk : R < 4/γ^2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (P' : Measure Ω) (X' : Ω → Distr) (N : Ω → Measure ℂ),
      IsEquatorGFF P' X' → IsGMCOf P' X' γ N →
      ∀ z ∈ K, ∀ α r : ℝ, 0 ≤ α → α ≤ A → 0 < r → r ≤ R →
      ∀ F : ℂ → ℝ, Measurable F → (∀ x, 0 ≤ F x ∧ F x ≤ b) →
      (∫⁻ ω, (∫⁻ x in Metric.ball z 1 \ Metric.ball z ρ,
        ENNReal.ofReal (F x)*(ENNReal.ofReal ‖x-z‖)^(-γ*α) ∂N ω)^r ∂P') ≤ C := by
  obtain ⟨C,hC,hbound⟩ := annular_remainder_moment_uniform
    P X hX γ hγ hγ2 M hM K hK ρ A b R hρ hρ1 hb hR hRbulk
  refine ⟨C,hC,?_⟩
  intro P' X' N hX' hN z hzk α r hα hαA hr hrR F hFm hF
  have hw : Measurable (fun x => ENNReal.ofReal (F x)*
      ENNReal.ofReal ‖x-z‖^(-γ*α)) := by fun_prop
  have hd : MeasurableSet (Metric.ball z 1 \ Metric.ball z ρ) :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  rw [← equatorGFF_GMC_law_transport P X hX P' X' hX' γ hγ hγ2 M hM N hN
    (fun _ μ => (∫⁻ x in Metric.ball z 1 \ Metric.ball z ρ,
      ENNReal.ofReal (F x)*ENNReal.ofReal ‖x-z‖^(-γ*α) ∂μ)^r)
    (Measurable.comp (by
      simpa only [lintegral_indicator hd] using (Measure.measurable_lintegral (hw.indicator hd)).pow_const r) measurable_snd)]
  exact hbound z hzk α r hα hαA hr hrR F hF

/-! Uniform improved-charge moments, retaining the actual correlated multiplier. -/

/-- Uniform envelope and weighted-mass moments give one bound before the translated
GFF/GMC model is selected. Hölder handles their possible correlation. -/
theorem uniform_correlated_improved_charge_moment
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (A g : ℝ) (hg : 0 < g)
    (p q : ℝ) (hpq : p.HolderConjugate q) (L : ℝ≥0∞) (hL : L < ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (Y : Ω → Distr) (N : Ω → Measure ℂ),
      IsEquatorGFF P Y → IsGMCOf P Y γ N →
      ∀ α r : ℝ, |α-1/γ| ≤ A → 0 < r → r*q+g ≤ 4/γ^2 →
        r*q+g ≤ 2/γ*(Q γ-(α-1/γ)) →
        ∀ E : Ω → ℝ≥0∞, AEMeasurable E P → (∫⁻ ω, E ω^(r*p) ∂P) ≤ L →
          (∫⁻ ω, (E ω*weightedGmcBallMass γ (N ω) (α-1/γ) 0 ρ)^r ∂P) ≤ C := by
  /- The uniform grid bound can be chosen before the translated GFF/GMC realization. -/
  have weighted_moment_uniform_models :
      ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (P' : Measure Ω) (X' : Ω → Distr) (M' : Ω → Measure ℂ),
        IsEquatorGFF P' X' → IsGMCOf P' X' γ M' →
        ∀ α t : ℝ, |α| ≤ A → 0 < t → t+g ≤ 4/γ^2 →
          t+g ≤ 2/γ*(Q γ-α) → weightedGmcBallMoment P' M' γ α 0 ρ t ≤ K := by
    obtain ⟨K, hK, hb⟩ := weightedGmcBallMoment_uniform_center P X hX γ hγ hγ2 M hM ρ hρ hρ1 A g hg
    refine ⟨K, hK, ?_⟩
    intro P' X' M' hX' hM' α t hα ht hbulk hins
    rw [← weighted_moment_model_law P X hX P' X' hX' γ hγ hγ2 M hM M' hM' α 0 ρ t]
    exact hb α t hα ht hbulk hins
  obtain ⟨D,hD,hmodels⟩ := weighted_moment_uniform_models
  refine ⟨(L^(1/p)*D^(1/q)),ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hpq.pos.le) hL.ne)
    (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hpq.symm.pos.le) hD.ne),?_⟩
  intro Y N hY hN α r hα hr hbulk hins E hE hEm
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq (hE.pow_const r) ((gmc_weighted_mass_aemeasurable P Y hY γ hγ hγ2 N hN (α-1/γ) 0 ρ).pow_const r)
  change (∫⁻ ω, E ω^r*weightedGmcBallMass γ (N ω) (α-1/γ) 0 ρ ^ r ∂P) ≤ _ at hh
  simp only [← ENNReal.rpow_mul] at hh
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hr.le] using hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hEm (div_nonneg zero_le_one hpq.pos.le)) (ENNReal.rpow_le_rpow (hmodels P Y N hY hN _ _ hα (mul_pos hr hpq.symm.pos) hbulk hins) (div_nonneg zero_le_one hpq.symm.pos.le)))

/-! Samplewise pin removal, with the original equator reference density retained. -/

/-- The original and unpinned second moments at local circle coordinates. -/
theorem local_circle_second_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (hz : 2 ≤ ‖z‖) (p : localCircle) :
    (∫ ω, Xc ω (z+p.val.1) p.val.2 ^ 2 ∂P) =
        p.val.2 + 2 * Real.log ‖z+p.val.1‖ ∧
      (∫ ω, (Xc ω (z+p.val.1) p.val.2 - Xc ω z 0) ^ 2 ∂P) = p.val.2 := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨hG, hm⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  have hmU : (∫ ω, Xc ω (z+p.val.1) p.val.2 - Xc ω z 0 ∂P) = 0 := by
    rw [integral_sub ((hc.2.1 _ _).integrable (by norm_num))
      ((hc.2.1 _ _).integrable (by norm_num)), hm, hm, sub_self]
  have hO := offCenter_circle_self_covariance P X Xc hX hc z hz p
  have hU := offCenter_unpinned_circle_covariance P X Xc hX hc z hz p p
  rw [local_circle_self_potential] at hU
  simp only [covariance, hm] at hO
  simp only [covariance, hmU] at hU
  simp only [sub_zero, ← pow_two] at hO hU
  exact ⟨hO, hU⟩

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.Set
open scoped CompactlySupported

/-! Deterministic compact tests for identifying the translated unpinned GMC. -/

/-- The pin-removal weight applied to a translated compact test is again a compact test. -/
theorem transferred_compact_test (z : ℂ) (γ : ℝ)
    (f : BoundedContinuousFunction ℂ ℝ) (hf : HasCompactSupport f) :
    ∃ g : BoundedContinuousFunction ℂ ℝ, HasCompactSupport g ∧
      ∀ w, g w = f (w-z) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w)) := by
  have hs : HasCompactSupport (fun w => f (w-z)) := by
    have h := hf.comp_homeomorph (Homeomorph.addRight (-z))
    change HasCompactSupport (fun w => f (w + -z)) at h
    simpa only [sub_eq_add_neg] using h
  let gc : C_c(ℂ, ℝ) := ⟨⟨(fun w => f (w-z) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w))), (by
    apply Continuous.mul (f.continuous.comp (continuous_id.sub continuous_const))
    apply Real.continuous_exp.comp
    apply continuous_const.mul
    apply Continuous.log
    · unfold normPlus
      fun_prop
    · intro w
      have h : 0 < normPlus w := by unfold normPlus; positivity
      exact h.ne')⟩, hs.mul_right⟩
  exact ⟨gc.toBoundedContinuousFunction, gc.hasCompactSupport, fun w => rfl⟩

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal

/-! The original insertion mass and its common compact localization. -/

theorem original_localized_mass_comparison
    {Ω : Type*} (M : Ω → Measure ℂ) (z : ℂ) (γ α δ ρ : ℝ) (hρ1 : ρ ≤ 1)
    (F : ℂ → ℝ) (hF : Measurable F)
    (χ : ℂ → ℝ) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχzero : ∀ x ∉ Metric.ball 0 ρ, χ x = 0)
    (hχone : ∀ x ∈ Metric.ball 0 δ, χ x = 1) (ω : Ω) :
    (∫⁻ y, ENNReal.ofReal (χ (y-z)*F y)*ENNReal.ofReal ‖y-z‖^(-γ*α) ∂M ω) ≤
      localSingularMass M F z γ α ω ∧
    localSingularMass M F z γ α ω ≤
      (∫⁻ y, ENNReal.ofReal (χ (y-z)*F y)*ENNReal.ofReal ‖y-z‖^(-γ*α) ∂M ω)+
      (∫⁻ y in Metric.ball z 1 \ Metric.ball z δ,
        ENNReal.ofReal (F y)*(ENNReal.ofReal ‖y-z‖)^(-γ*α) ∂M ω) := by
  let w := fun y => ENNReal.ofReal (F y)*ENNReal.ofReal ‖y-z‖^(-γ*α)
  have hzero (y : ℂ) (hy : y ∉ Metric.ball z 1) : χ (y-z) = 0 := by
    apply hχzero
    intro h
    apply hy
    have hnorm : ‖y-z‖ < ρ := by simpa using h
    simpa only [Metric.mem_ball,dist_eq_norm] using hnorm.trans_le hρ1
  have hone (y : ℂ) (hy : y ∈ Metric.ball z δ) : χ (y-z) = 1 := by
    apply hχone
    simpa only [Metric.mem_ball,dist_zero_right,dist_eq_norm,sub_zero] using hy
  have h := localized_mass_comparison (M ω) z δ _
    (fun y => hχ _) hzero hone w (by fun_prop)
  have hm : localSingularMass M F z γ α ω = ∫⁻ y in Metric.ball z 1, w y ∂M ω := by
    rw [localSingularMass,← lintegral_indicator Metric.isOpen_ball.measurableSet]
    rfl
  rw [show (∫⁻ y, ENNReal.ofReal (χ (y-z))*w y ∂M ω) =
      (∫⁻ y, ENNReal.ofReal (χ (y-z)*F y)*ENNReal.ofReal ‖y-z‖^(-γ*α) ∂M ω) by
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul (hχ (y-z)).1,mul_assoc],
    ← hm] at h
  exact h

theorem actual_prefactor_product (z : ℂ) (hz : 0 < ‖z‖) (f γ n : ℝ) :
    ENNReal.ofReal (Real.exp (γ*n-γ^2*Real.log ‖z‖))*
      ENNReal.ofReal (f*Real.exp (-4*Real.log ‖z‖)) =
    ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*n-γ^2*Real.log ‖z‖)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  conv_rhs => rhs; lhs; rhs; rw [Real.rpow_def_of_pos hz,mul_comm]
  congr 1
  ring

/-! Shifting the stationary lateral chaos to the actual Brownian maximum. -/

/-- Translation to the maximum retains the lateral law and independence of the entire
Brownian path. The maximum time is only AE measurable; a measurable representative is used
in the random-translation theorem `DOZZ.lateralGMC_random_translation` and then replaced by the
literal time on one event. -/
theorem maximum_shift_lateral_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → BrownianPath)
    (hD : AEMeasurable D P) (hB : IsBrownianReal (fun t p => p t) (P.map D))
    (γ : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (hInd : IndepFun D Z P) (ν : ℝ) (hν : 0 < ν) :
    AEMeasurable (fun ω => (Z ω).map
      (fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ))) P ∧
      P.map (fun ω => (Z ω).map
        (fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ))) = P.map Z ∧
      IndepFun D (fun ω => (Z ω).map
        (fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ))) P := by
  have ht :=
    (NNReal.continuous_coe.measurable.comp_aemeasurable
      (aemeasurable_driftedBrownianMaximumTime (P.map D) hB ν hν)).neg
  let T := ht.mk (fun p : BrownianPath => -(driftedBrownianMaximumTime ν p : ℝ))
  have hshift : (fun ω => (Z ω).map
      (· - (driftedBrownianMaximumTime ν (D ω) : ℝ))) =ᵐ[P]
      (fun ω => (Z ω).map (· + T (D ω))) := by
    filter_upwards [ae_of_ae_map hD ht.ae_eq_mk] with ω hω
    change -driftedBrownianMaximumTime ν (D ω) = T (D ω) at hω
    simp only [sub_eq_add_neg, ← hω]
  obtain ⟨hm, hlaw, hi⟩ := lateralGMC_random_translation P γ Z hZ D hD hInd T ht.measurable_mk
  exact ⟨hm.congr hshift.symm, (Measure.map_congr hshift).trans hlaw,
    hi.congr (Filter.EventuallyEq.refl _ _) hshift.symm⟩

/-! Identify the unpinned translated cutoff with a deterministic test of the actual cutoff GMC. -/

/-- The actual cutoff GMC integral, expressed against planar volume. -/
theorem regularized_integral_volume
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (γ r : ℝ) (ω : Ω) (f : ℂ → ℝ) :
    (∫ x, f x ∂regularizedGMC P Xc γ r ω) =
      ∫ x, f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) *
        normPlus x ^ (-4 : ℝ) ∂volume := by
  let : IsProbabilityMeasure P := hX.1
  have hV : Measurable (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) := by
    exact (((hc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  have hD : Measurable (fun x => ENNReal.ofReal
      (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) *
        normPlus x ^ (-4 : ℝ))) := by
    exact ENNReal.measurable_ofReal.comp
      (((((hc.1 r).comp (measurable_const.prodMk measurable_id)).const_mul γ).sub (hV.const_mul _)).exp.mul (by
        unfold normPlus
        fun_prop))
  rw [regularizedGMC, integral_withDensity_eq_integral_toReal_smul hD
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _)
    (Real.rpow_nonneg (by unfold normPlus; positivity) _))]
  ring

/-- On every compact subchart the cutoff pin removal is an exact scalar times an actual GMC test. -/
theorem unpinned_cutoff_test_identity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (hz : 2 ≤ ‖z‖) (γ r ρ : ℝ) (hr : ρ + Real.exp (-r) ≤ 1)
    (f g : BoundedContinuousFunction ℂ ℝ)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ ρ)
    (hg : ∀ w, g w = f (w-z) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w)))
    (ω : Ω) :
    regularizedLogChaosTestMass P (Metric.ball 0 1) (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω (z+x) (Real.log (1/ε)) - Xc ω z 0) γ r ω f =
      Real.exp (-γ * Xc ω z 0) * ∫ w, g w ∂regularizedGMC P Xc γ r ω := by
  rw [regularizedLogChaosTestMass]
  conv_lhs => lhs; equals volume.restrict (Metric.ball 0 1) =>
    rw [logRegularizationReference_restrict_of_subset univ _ _ Metric.isOpen_ball.measurableSet
      (subset_univ _)]
    simp only [logRegularizationReference, Measure.restrict_univ]
    exact gmcReferenceMeasure_restrict_unit_chart _ Metric.isOpen_ball.measurableSet
      (fun x hx => (by simpa using hx : ‖x‖ < 1).le)
  conv_lhs => rhs; simp
  rw [regularized_integral_volume P X Xc hX hc γ r ω g, ← integral_add_left_eq_self (μ := volume)
    (fun w => g w * Real.exp (γ * Xc ω w r - γ ^ 2 / 2 * ∫ ω', Xc ω' w r ^ 2 ∂P) *
      normPlus w ^ (-4 : ℝ)) z,
    ← integral_const_mul, integral_restrict_eq_integral_of_zero_on_compl volume (Metric.ball 0 1)
    Metric.isOpen_ball.measurableSet _ (by
      intro x hx
      have hf0 : f x = 0 := by
        by_contra h
        have hnorm := hf x h
        have hlt : ‖x‖ < 1 := by linarith [Real.exp_pos (-r)]
        exact hx (by simpa using hlt)
      simp [hf0, zero_mul])]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hg (z+x), add_sub_cancel_left]
  by_cases hx : f x = 0
  · simp [hx, zero_mul, mul_zero]
  · let p : localCircle := ⟨(x,r), by grind⟩
    obtain ⟨hO, hU⟩ := local_circle_second_moments P X Xc hX hc z hz p
    rw [hO, hU, show Real.exp (γ * (Xc ω (z + p.val.1) p.val.2 - Xc ω z 0) - γ ^ 2 / 2 * p.val.2) =
        Real.exp (-γ * Xc ω z 0) *
          Real.exp ((γ ^ 2 + 4) * Real.log (normPlus (z + p.val.1))) *
          (Real.exp (γ * Xc ω (z + p.val.1) p.val.2 -
            γ ^ 2 / 2 * (p.val.2 + 2 * Real.log ‖z + p.val.1‖)) *
            normPlus (z + p.val.1) ^ (-4 : ℝ)) by
        rw [Real.rpow_def_of_pos (by unfold normPlus; positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          show normPlus (z + p.val.1) = ‖z + p.val.1‖ by
              apply max_eq_right
              have h := localCircle_exterior z hz p
              linarith [Real.exp_pos (-p.val.2)]]
        congr 1
        ring]
    ring

/-! Copied-pin laws for the literal local cutoff volume integrals. -/

/-- Pin copying preserves the law of every nonnegative compact local Wick integral. -/
theorem copied_cutoff_volume_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (z : ℂ) (hz : 2 ≤ ‖z‖) (γ r ρ : ℝ) (hρ : 0 ≤ ρ)
    (hr : ρ + Real.exp (-r) ≤ 1)
    (f : BoundedContinuousFunction ℂ ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hfs : ∀ x, f x ≠ 0 → ‖x‖ ≤ ρ) :
    P.map (fun ω => ∫ x, f x * Real.exp (γ * Xc ω (z+x) r -
      γ^2/2 * (r+2*Real.log ‖z+x‖)) ∂volume) =
    (P.prod P).map (fun q => ∫ x, f x * Real.exp
      (γ * (Xc q.2 z 0+(Xc q.1 (z+x) r-Xc q.1 z 0)+
        localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0)) -
          γ^2/2 * (r+2*Real.log ‖z+x‖)) ∂volume) := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let K := Metric.closedBall (0 : ℂ) ρ
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  let ν : FiniteMeasure ℂ := ⟨volume.restrict K, ⟨by
    simpa using (isCompact_closedBall (0 : ℂ) ρ).measure_lt_top⟩⟩
  have hr0 : 0 ≤ r := by
    have he : Real.exp (-r) ≤ 1 := by linarith
    have := Real.exp_le_one_iff.mp he
    linarith
  let p : ℂ → localCircle := fun x =>
    if hx : x ∈ K then ⟨(x,r), by
      have hn : ‖x‖ ≤ ρ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
      linarith⟩
    else ⟨(0,r), by simpa using (by linarith)⟩
  have hp : Measurable p := by
    apply Measurable.subtype_mk
    have heq : (fun x => (p x).val) = (fun x : ℂ => if x ∈ K then (x,r) else (0,r)) := by
      funext x
      by_cases hx : x ∈ K
      · simp [p, dite_eq_left hx, ite_eq_left hx]
      · simp [p, dite_eq_right hx, ite_eq_right hx]
    exact heq ▸ Measurable.ite hK (measurable_id.prodMk measurable_const) measurable_const
  have hpx (x : ℂ) (hx : x ∈ K) : (p x).val = (x,r) := by grind
  have hlaw := offCenter_wick_copy_finite_law P X Xc hX hc hm z hz ν p hp γ
    (fun _ : Fin 1 => (f : ℂ → ℝ)) (fun _ => f.continuous.measurable) (fun _ => hf0)
      (fun _ => f.integrable (μ := ν))
  have hsrc : Measurable (fun ω (_ : Fin 1) => ∫ x, f x * Real.exp
      (γ * Xc ω (z+(p x).val.1) (p x).val.2 - γ^2/2 *
        ((p x).val.2+2*Real.log ‖z+(p x).val.1‖).toNNReal) ∂ν) := by
    apply measurable_pi_iff.mpr
    intro i
    have hpv := measurable_subtype_coe.comp hp
    have hh : Measurable (fun q : Ω × ℂ => f q.2 * Real.exp
      (γ * Xc q.1 (z+(p q.2).val.1) (p q.2).val.2 - γ^2/2 *
        ((p q.2).val.2+2*Real.log ‖z+(p q.2).val.1‖).toNNReal)) := by
      have hx : Measurable (fun q : Ω × ℂ => Xc q.1
        (z+(p q.2).val.1) (p q.2).val.2) := hm.comp (measurable_fst.prodMk
        (((measurable_const).add (hpv.fst.comp measurable_snd)).prodMk (hpv.snd.comp measurable_snd)))
      fun_prop
    exact hh.stronglyMeasurable.integral_prod_right.measurable
  have htar : Measurable (fun q (_ : Fin 1) => ∫ x, f x * Real.exp
      (γ * copiedCircle Xc z q (p x) - γ^2/2 *
        ((p x).val.2+2*Real.log ‖z+(p x).val.1‖).toNNReal) ∂ν) := by
    apply measurable_pi_iff.mpr
    intro i
    have hpv := measurable_subtype_coe.comp hp
    have hh : Measurable (fun q : (Ω × Ω) × ℂ => f q.2 * Real.exp
      (γ * copiedCircle Xc z q.1 (p q.2) - γ^2/2 *
        ((p q.2).val.2+2*Real.log ‖z+(p q.2).val.1‖).toNNReal)) := by
      unfold copiedCircle localPinCoefficient
      have h2 (x : ℂ) (r : ℝ) : Measurable (fun q : (Ω × Ω) × ℂ => Xc q.1.2 x r) := hm.comp
        (measurable_fst.snd.prodMk (measurable_const (a := (x,r))))
      fun_prop
    exact hh.stronglyMeasurable.integral_prod_right.measurable
  have h := congrArg (fun μ : Measure (Fin 1 → ℝ) => μ.map (fun v => v 0)) hlaw
  rw [Measure.map_map (measurable_pi_apply 0) hsrc,
    Measure.map_map (measurable_pi_apply 0) htar] at h
  have hv (x : ℂ) (hx : x ∈ K) : 0 ≤ r+2*Real.log ‖z+x‖ := by
    have hn : ‖x‖ ≤ ρ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
    have hx1 : ‖x‖ ≤ 1 := by linarith [Real.exp_pos (-r)]
    have hh := norm_sub_norm_le z (z+x)
    simp only [sub_add_cancel_left, norm_neg] at hh
    have hn1 : 1 ≤ ‖z+x‖ := by linarith
    have hl := Real.log_nonneg hn1
    linarith
  have hzero (x : ℂ) (hx : x ∉ K) : f x = 0 := by
    by_contra hn
    exact hx (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hfs x hn)
  have hsrcEq (ω : Ω) : (∫ x, f x * Real.exp
      (γ*Xc ω (z+(p x).val.1) (p x).val.2 - γ^2/2 *
        ((p x).val.2+2*Real.log ‖z+(p x).val.1‖).toNNReal) ∂ν) =
      ∫ x, f x * Real.exp (γ*Xc ω (z+x) r-γ^2/2*(r+2*Real.log ‖z+x‖)) ∂volume := by
    rw [← integral_restrict_eq_integral_of_zero_on_compl volume K hK _
      (fun x hx => by grind)]
    apply setIntegral_congr_fun hK
    intro x hx
    simp [hpx x hx, Real.coe_toNNReal _ (hv x hx)]
  have htarEq (q : Ω × Ω) : (∫ x, f x * Real.exp
      (γ*copiedCircle Xc z q (p x)-γ^2/2 *
        ((p x).val.2+2*Real.log ‖z+(p x).val.1‖).toNNReal) ∂ν) =
      ∫ x, f x * Real.exp
        (γ*(Xc q.2 z 0+(Xc q.1 (z+x) r-Xc q.1 z 0)+
          localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0)) -
            γ^2/2*(r+2*Real.log ‖z+x‖)) ∂volume := by
    rw [← integral_restrict_eq_integral_of_zero_on_compl volume K hK _
      (fun x hx => by rw [hzero x hx, zero_mul])]
    apply setIntegral_congr_fun hK
    intro x hx
    unfold copiedCircle
    simp [hpx x hx, Real.coe_toNNReal _ (hv x hx)]
  simpa only [Function.comp_def, hsrcEq, htarEq] using h

end DOZZ.Proofs
