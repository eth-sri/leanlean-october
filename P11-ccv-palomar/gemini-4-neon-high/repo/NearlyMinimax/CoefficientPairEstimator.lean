module

public import NearlyMinimax.PairPilotFromScalars
public import NearlyMinimax.PairWindowModel
public import NearlyMinimax.SampleThirds
public import NearlyMinimax.BoundedPairMeanOperators
public import NearlyMinimax.ConditionalLaw
public import NearlyMinimax.ObservationMoments
public import NearlyMinimax.Moments
public import NearlyMinimax.PairUStatistic
public import NearlyMinimax.LocalizationL2
public import NearlyMinimax.StabilizedRatioRisk

@[expose] public section

/-! Coefficient-based pair estimator, two-stage variance/mean analysis, and RMS risk bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace BigOperators
namespace NearlyMinimax
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

private lemma memLp_sections_left {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [NormedAddCommGroup E] {μ : Measure Ω} {M : Measure W} [SFinite μ] [SFinite M]
    {f : Ω × W → E} (hf : MemLp f 2 (μ.prod M)) : ∀ᵐ x ∂μ, MemLp (fun w => f (x, w)) 2 M := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.norm.integrable_sq.prod_right_ae] with x hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).2 hi

private lemma inner_integrable_l2 {W H : Type*} [MeasurableSpace W] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Measure W} {f g : W → H} (hf : MemLp f 2 M) (hg : MemLp g 2 M) :
    Integrable (fun w => ⟪f w, g w⟫) M :=
  (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
    (by filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with w h1 h2; rw [h1, h2])

private lemma inner_integral_sq_le_l2 {W H : Type*} [MeasurableSpace W] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Measure W} {f g : W → H} (hf : MemLp f 2 M) (hg : MemLp g 2 M) :
    (∫ w, ⟪f w, g w⟫ ∂M) ^ 2 ≤ (∫ w, ‖f w‖ ^ 2 ∂M) * (∫ w, ‖g w‖ ^ 2 ∂M) := by
  have h1 : ‖hf.toLp f‖ ^ 2 = ∫ w, ‖f w‖ ^ 2 ∂M := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h => by dsimp only; rw [h, real_inner_self_eq_norm_sq])
  have h2 : ‖hg.toLp g‖ ^ 2 = ∫ w, ‖g w‖ ^ 2 ∂M := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun _ h => by dsimp only; rw [h, real_inner_self_eq_norm_sq])
  have h3 : ⟪hf.toLp f, hg.toLp g⟫ = ∫ w, ⟪f w, g w⟫ ∂M := by
    rw [L2.inner_def]
    exact integral_congr_ae (by filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with _ a b; rw [a, b])
  rw [← h1, ← h2, ← h3]
  have hle : ⟪hf.toLp f, hg.toLp g⟫ ^ 2 ≤ (‖hf.toLp f‖ * ‖hg.toLp g‖) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)) 2
  exact hle.trans_eq (by ring)

private lemma masked_kernel_memLp_and_energy {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {μ : Measure Ω} {ν : Measure W} [IsProbabilityMeasure μ] [SFinite ν]
    {c : Ω → W → H} (hmc : Measurable (fun z : Ω × W => c z.1 z.2))
    {A : W → H →L[ℝ] H} (hmA : Measurable (fun z : W × H => A z.1 z.2))
    {q : W → ℝ} (hmq : Measurable q) (hq : ∀ w, q w ^ 2 = q w)
    (hA : Integrable (fun w => q w * ‖A w‖ ^ 2) ν)
    (hc : ∀ᵐ w ∂ν, q w ≠ 0 → MemLp (fun x => c x w) 2 μ)
    {L : ℝ} (hL : 0 ≤ L) (hE : ∀ᵐ w ∂ν, q w ≠ 0 → (∫ x, ‖c x w‖ ^ 2 ∂μ) ≤ L) :
    MemLp (fun z : (Ω × Ω) × W => q z.2 * ⟪c z.1.1 z.2, A z.2 (c z.1.2 z.2)⟫) 2 ((μ.prod μ).prod ν) ∧
    (∫ z : (Ω × Ω) × W, (q z.2 * ⟪c z.1.1 z.2, A z.2 (c z.1.2 z.2)⟫) ^ 2 ∂(μ.prod μ).prod ν) ≤
      L ^ 2 * ∫ w, q w * ‖A w‖ ^ 2 ∂ν := by
  let c' (x : Ω) (w : W) : H := if q w = 0 then 0 else c x w
  have hmc' : Measurable (fun z : Ω × W => c' z.1 z.2) :=
    Measurable.ite ((hmq.comp measurable_snd) (measurableSet_singleton 0)) measurable_const hmc
  have heq (z : (Ω × Ω) × W) : q z.2 * ⟪c' z.1.1 z.2, A z.2 (c' z.1.2 z.2)⟫ =
      q z.2 * ⟪c z.1.1 z.2, A z.2 (c z.1.2 z.2)⟫ := by
    by_cases h : q z.2 = 0 <;> simp [c', h]
  simp_rw [← heq]
  have hq0 (w : W) : 0 ≤ q w := (hq w).symm ▸ sq_nonneg (q w)
  have hc' : ∀ᵐ w ∂ν, MemLp (fun x => c' x w) 2 μ := hc.mono fun w hw => by
    by_cases h : q w = 0
    · simpa [c', h] using (memLp_const (μ := μ) (p := 2) (0 : H))
    · simpa [c', h] using hw h
  have hE' : ∀ᵐ w ∂ν, (∫ x, ‖c' x w‖ ^ 2 ∂μ) ≤ L := hE.mono fun w hw => by
    by_cases h : q w = 0
    · simpa [c', h] using hL
    · simpa [c', h] using hw h
  have hm : Measurable (fun z : (Ω × Ω) × W => q z.2 * ⟪c' z.1.1 z.2, A z.2 (c' z.1.2 z.2)⟫) :=
    (hmq.comp measurable_snd).mul ((hmc'.comp (measurable_fst.fst.prodMk measurable_snd)).inner
      (hmA.comp (measurable_snd.prodMk (hmc'.comp (measurable_fst.snd.prodMk measurable_snd)))))
  have hsec (w : W) (hw : MemLp (fun x => c' x w) 2 μ) :
      Integrable (fun p : Ω × Ω => (q w * ⟪c' p.1 w, A w (c' p.2 w)⟫) ^ 2) (μ.prod μ) ∧
      (∫ p : Ω × Ω, (q w * ⟪c' p.1 w, A w (c' p.2 w)⟫) ^ 2 ∂μ.prod μ) ≤
        q w * ‖A w‖ ^ 2 * (∫ x, ‖c' x w‖ ^ 2 ∂μ) ^ 2 := by
    have hpt (p : Ω × Ω) : (q w * ⟪c' p.1 w, A w (c' p.2 w)⟫) ^ 2 ≤
        q w * ‖A w‖ ^ 2 * (‖c' p.1 w‖ ^ 2 * ‖c' p.2 w‖ ^ 2) := by
      rw [mul_pow, hq w]
      have h1 := (abs_real_inner_le_norm (c' p.1 w) (A w (c' p.2 w))).trans
        (mul_le_mul_of_nonneg_left ((A w).le_opNorm _) (norm_nonneg _))
      have h2' : ⟪c' p.1 w, A w (c' p.2 w)⟫ ^ 2 ≤ (‖c' p.1 w‖ * (‖A w‖ * ‖c' p.2 w‖)) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h2 : ⟪c' p.1 w, A w (c' p.2 w)⟫ ^ 2 ≤ ‖A w‖ ^ 2 * (‖c' p.1 w‖ ^ 2 * ‖c' p.2 w‖ ^ 2) :=
        h2'.trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left h2 (hq0 w)).trans_eq (by ring)
    have hdom := (hw.norm.integrable_sq.mul_prod hw.norm.integrable_sq).const_mul (q w * ‖A w‖ ^ 2)
    have hms : AEStronglyMeasurable (fun p : Ω × Ω => (q w * ⟪c' p.1 w, A w (c' p.2 w)⟫) ^ 2) (μ.prod μ) :=
      (((hw.aestronglyMeasurable.comp_fst.inner
        ((A w).continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable.comp_snd)).const_mul (q w)).pow 2)
    have hi : Integrable (fun p : Ω × Ω => (q w * ⟪c' p.1 w, A w (c' p.2 w)⟫) ^ 2) (μ.prod μ) :=
      hdom.mono' hms (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt p)
    refine ⟨hi, (integral_mono hi hdom hpt).trans_eq ?_⟩
    rw [integral_const_mul, integral_prod_mul (fun x => ‖c' x w‖ ^ 2) (fun x => ‖c' x w‖ ^ 2)]; ring
  have hsq_int : Integrable (fun z : (Ω × Ω) × W => (q z.2 * ⟪c' z.1.1 z.2, A z.2 (c' z.1.2 z.2)⟫) ^ 2) ((μ.prod μ).prod ν) := by
    refine (integrable_prod_iff' (hm.pow_const 2).aestronglyMeasurable).2 ⟨hc'.mono fun w hw => (hsec w hw).1, ?_⟩
    refine (hA.const_mul (L ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [hc', hE'] with w hw hEw
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hn : (fun p : Ω × Ω => ‖(q w * ⟪c' p.1 w, A w (c' p.2 w)⟫) ^ 2‖) = fun p => (q w * ⟪c' p.1 w, A w (c' p.2 w)⟫) ^ 2 :=
      funext fun _ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hn]; refine (hsec w hw).2.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) hEw 2) (mul_nonneg (hq0 w) (sq_nonneg _))).trans_eq (by ring))
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hsq_int, ?_⟩
  rw [integral_prod_symm _ hsq_int, ← integral_const_mul]
  refine integral_mono_ae hsq_int.integral_prod_right (hA.const_mul _) ?_
  filter_upwards [hc', hE'] with w hw hEw
  exact (hsec w hw).2.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) hEw 2) (mul_nonneg (hq0 w) (sq_nonneg _))).trans_eq (by ring))

private lemma half_pilotMean_facts {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} {M : Measure W} [IsProbabilityMeasure μ] [IsFiniteMeasure M]
    (bar : W → H) (hbarMeas : Measurable bar) (hbar : MemLp bar 2 M)
    {η : Ω → W → H} (hmη : Measurable (fun z : Ω × W => η z.1 z.2))
    (hη : MemLp (fun z : Ω × W => η z.1 z.2) 2 (μ.prod M))
    (hcenter : ∀ᵐ w ∂M, (∫ x, η x w ∂μ) = 0)
    {B : W → H →L[ℝ] H} (hmB : Measurable (fun z : W × H => B z.1 z.2))
    {cB lam : ℝ} (hcB : 0 ≤ cB) (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ cB)
    (hsym : ∀ w a b, ⟪a, B w b⟫ = ⟪B w a, b⟫)
    (htest : ∀ v : W → H, MemLp v 2 M →
      (∫ x, PilotFields.test (M := M) η v x ^ 2 ∂μ) ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M)
    (G : Ω × Ω → ℝ)
    (he : G =ᵐ[μ.prod μ] fun x => (1 / 2) * ∫ w, ⟪bar w + η x.1 w, B w (bar w + η x.2 w)⟫ ∂M) :
    MemLp G 2 (μ.prod μ) ∧
    (∫ x, G x ∂μ.prod μ) = (1 / 2) * ∫ w, ⟪bar w, B w (bar w)⟫ ∂M ∧
    (∫ x, (G x - ∫ z, G z ∂μ.prod μ) ^ 2 ∂μ.prod μ) ≤
      (3 / 4) * lam * cB ^ 2 * (2 * (∫ w, ‖bar w‖ ^ 2 ∂M) + ∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M) := by
  have hop {f : W → H} (hmf : Measurable f) (hf : MemLp f 2 M) :
      MemLp (fun w => B w (f w)) 2 M ∧ (∫ w, ‖B w (f w)‖ ^ 2 ∂M) ≤ cB ^ 2 * ∫ w, ‖f w‖ ^ 2 ∂M := by
    have hm : MemLp (fun w => B w (f w)) 2 M :=
      hf.of_le_mul (c := cB) (hmB.comp (measurable_id.prodMk hmf)).aestronglyMeasurable
        (Eventually.of_forall fun w => ((B w).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound w) (norm_nonneg _)))
    refine ⟨hm, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono hm.norm.integrable_sq (hf.norm.integrable_sq.const_mul _) fun w =>
      (pow_le_pow_left₀ (norm_nonneg _) (((B w).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound w) (norm_nonneg _))) 2).trans_eq (by ring)
  have htest_facts {v : W → H} (hv : MemLp v 2 M) :
      MemLp (PilotFields.test (M := M) η v) 2 μ ∧ (∫ x, PilotFields.test (M := M) η v x ∂μ) = 0 := by
    have hma : AEStronglyMeasurable (PilotFields.test (M := M) η v) μ :=
      ((hη.aestronglyMeasurable.inner hv.aestronglyMeasurable.comp_snd :
        AEStronglyMeasurable (fun z : Ω × W => ⟪η z.1 z.2, v z.2⟫) (μ.prod M))).integral_prod_right'
    have hsq : Integrable (fun x => PilotFields.test (M := M) η v x ^ 2) μ :=
      (hη.norm.integrable_sq.integral_prod_left.mul_const _).mono' (hma.pow 2)
        ((memLp_sections_left hη).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact inner_integral_sq_le_l2 hx hv)
    refine ⟨(memLp_two_iff_integrable_sq hma).2 hsq, ?_⟩
    have hi : Integrable (fun z : Ω × W => ⟪η z.1 z.2, v z.2⟫) (μ.prod M) :=
      inner_integrable_l2 hη (hv.comp_measurePreserving measurePreserving_snd)
    change (∫ x, ∫ w, ⟪η x w, v w⟫ ∂M ∂μ) = 0
    rw [← integral_prod _ hi, integral_prod_symm _ hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hcenter, hη.aestronglyMeasurable.prodMk_right, hη.norm.integrable_sq.prod_left_ae] with w hw hm hisq
    have hηw : MemLp (fun x => η x w) 2 μ := (memLp_two_iff_integrable_sq_norm hm).2 hisq
    calc (∫ x, ⟪η x w, v w⟫ ∂μ) = ∫ x, ⟪v w, η x w⟫ ∂μ := integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)
      _ = ⟪v w, ∫ x, η x w ∂μ⟫ := integral_inner (hηw.integrable (by norm_num)) _
      _ = 0 := by rw [hw]; simp
  let bil (z : Ω × Ω) : ℝ := ∫ w, ⟪η z.1 w, B w (η z.2 w)⟫ ∂M
  have hbil_meas : Measurable bil :=
    ((hmη.comp (measurable_fst.fst.prodMk measurable_snd)).inner
      (hmB.comp (measurable_snd.prodMk (hmη.comp (measurable_fst.snd.prodMk measurable_snd))))).stronglyMeasurable.integral_prod_right'.measurable
  have hbil_sec (y : Ω) (hy : MemLp (η y) 2 M) :
      (∫ x, bil (x, y) ^ 2 ∂μ) ≤ lam * cB ^ 2 * ∫ w, ‖η y w‖ ^ 2 ∂M := by
    have hmy : Measurable (η y) := hmη.comp (measurable_const.prodMk measurable_id)
    simpa only [PilotFields.test, bil, mul_assoc] using
      (htest (fun w => B w (η y w)) (hop hmy hy).1).trans (mul_le_mul_of_nonneg_left (hop hmy hy).2 hlam)
  have hbil_sq : Integrable (fun z => bil z ^ 2) (μ.prod μ) := by
    refine (integrable_prod_iff' (hbil_meas.pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact (memLp_sections_left hη).mono fun y hy =>
        (htest_facts (hop (hmη.comp (measurable_const.prodMk measurable_id)) hy).1).1.integrable_sq
    · refine (hη.norm.integrable_sq.integral_prod_left.const_mul (lam * cB ^ 2)).mono'
        (hbil_meas.pow_const 2).aestronglyMeasurable.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [memLp_sections_left hη] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simpa only [norm_pow, Real.norm_eq_abs, sq_abs] using hbil_sec y hy
  have hbil_L2 : MemLp bil 2 (μ.prod μ) := (memLp_two_iff_integrable_sq hbil_meas.aestronglyMeasurable).2 hbil_sq
  have hbil_E : (∫ z, bil z ^ 2 ∂μ.prod μ) ≤ lam * cB ^ 2 * ∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M := by
    rw [integral_prod_symm _ hbil_sq]
    exact (integral_mono_ae hbil_sq.integral_prod_right (hη.norm.integrable_sq.integral_prod_left.const_mul _)
      ((memLp_sections_left hη).mono fun y hy => hbil_sec y hy)).trans_eq
      (by rw [integral_const_mul, integral_prod _ hη.norm.integrable_sq])
  have hbil_mean : (∫ z, bil z ∂μ.prod μ) = 0 := by
    rw [integral_prod_symm _ (hbil_L2.integrable (by norm_num))]
    exact integral_eq_zero_of_ae ((memLp_sections_left hη).mono fun y hy =>
      (htest_facts (hop (hmη.comp (measurable_const.prodMk measurable_id)) hy).1).2)
  let v := fun w => B w (bar w)
  have hv := hop hbarMeas hbar
  let fl (z : Ω × Ω) : ℝ := PilotFields.test (M := M) η v z.1 + PilotFields.test (M := M) η v z.2 + bil z
  have hfl_L2 : MemLp fl 2 (μ.prod μ) :=
    (((htest_facts hv.1).1.comp_measurePreserving measurePreserving_fst).add
      ((htest_facts hv.1).1.comp_measurePreserving measurePreserving_snd)).add hbil_L2
  have hfl_mean : (∫ z, fl z ∂μ.prod μ) = 0 := by
    have h1 := ((htest_facts hv.1).1.integrable (by norm_num)).comp_fst μ
    have h2 := ((htest_facts hv.1).1.integrable (by norm_num)).comp_snd μ
    have h3 := hbil_L2.integrable (by norm_num)
    have ha := integral_add (h1.add h2) h3; have hb := integral_add h1 h2
    simp only [Pi.add_apply] at ha hb
    change (∫ z : Ω × Ω, PilotFields.test (M := M) η v z.1 + PilotFields.test (M := M) η v z.2 + bil z ∂μ.prod μ) = 0
    rw [ha, hb, integral_fun_fst, integral_fun_snd, (htest_facts hv.1).2, hbil_mean]; simp
  have hfl_E : (∫ z, fl z ^ 2 ∂μ.prod μ) ≤
      3 * lam * cB ^ 2 * (2 * (∫ w, ‖bar w‖ ^ 2 ∂M) + ∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M) := by
    have h1 := (htest_facts hv.1).1.integrable_sq.comp_fst μ
    have h2 := (htest_facts hv.1).1.integrable_sq.comp_snd μ
    have hle := integral_mono hfl_L2.integrable_sq (((h1.add h2).add hbil_sq).const_mul 3) fun z =>
      show fl z ^ 2 ≤ 3 * (PilotFields.test (M := M) η v z.1 ^ 2 + PilotFields.test (M := M) η v z.2 ^ 2 + bil z ^ 2) by
        dsimp [fl]; nlinarith [sq_nonneg (PilotFields.test (M := M) η v z.1 - PilotFields.test (M := M) η v z.2),
          sq_nonneg (PilotFields.test (M := M) η v z.1 - bil z), sq_nonneg (PilotFields.test (M := M) η v z.2 - bil z)]
    have ha := integral_add (h1.add h2) hbil_sq; have hb := integral_add h1 h2
    simp only [Pi.add_apply] at ha hb hle
    rw [integral_const_mul, ha, hb,
      integral_fun_fst (μ := μ) (ν := μ) (fun x => PilotFields.test (M := M) η v x ^ 2),
      integral_fun_snd (μ := μ) (ν := μ) (fun x => PilotFields.test (M := M) η v x ^ 2)] at hle
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hle
    have ht := (htest v hv.1).trans (mul_le_mul_of_nonneg_left hv.2 hlam)
    nlinarith only [hle, ht, hbil_E]
  let c0 : ℝ := ∫ w, ⟪bar w, B w (bar w)⟫ ∂M
  have hGae : G =ᵐ[μ.prod μ] fun z => (1 / 2) * (fl z + c0) := by
    filter_upwards [he, (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (memLp_sections_left hη),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (memLp_sections_left hη)] with z hGz hx hy
    have hBy : MemLp (fun w => B w (η z.2 w)) 2 M := (hop (hmη.comp (measurable_const.prodMk measurable_id)) hy).1
    have h0 := inner_integrable_l2 hbar hv.1; have h1 := inner_integrable_l2 hx hv.1
    have h2 := inner_integrable_l2 hy hv.1; have h3 := inner_integrable_l2 hx hBy
    have ha := integral_add ((h0.add h1).add h2) h3
    have hb := integral_add (h0.add h1) h2; have hc := integral_add h0 h1
    simp only [Pi.add_apply] at ha hb hc
    have hpt : (fun w => ⟪bar w + η z.1 w, B w (bar w + η z.2 w)⟫) =
        fun w => ⟪bar w, B w (bar w)⟫ + ⟪η z.1 w, v w⟫ + ⟪η z.2 w, v w⟫ + ⟪η z.1 w, B w (η z.2 w)⟫ := funext fun w => by
      dsimp [v]; rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym w (bar w) (η z.2 w), real_inner_comm (B w (bar w)) (η z.2 w)]; ring
    rw [hGz, hpt, ha, hb, hc]
    dsimp [fl, c0, PilotFields.test, bil]; ring
  have hGL2 : MemLp G 2 (μ.prod μ) := ((hfl_L2.add (memLp_const c0)).const_mul (1 / 2)).ae_eq hGae.symm
  have hGm : (∫ x, G x ∂μ.prod μ) = (1 / 2) * c0 := by
    rw [integral_congr_ae hGae, integral_const_mul, integral_add (hfl_L2.integrable (by norm_num)) (integrable_const _), hfl_mean]; simp
  refine ⟨hGL2, hGm, ?_⟩
  have hsq_ae : (fun x => (G x - ∫ z, G z ∂μ.prod μ) ^ 2) =ᵐ[μ.prod μ] fun x => (1 / 4) * fl x ^ 2 :=
    hGae.mono fun x hx => by dsimp only; rw [hx, hGm]; ring
  rw [integral_congr_ae hsq_ae, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hfl_E (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq (by ring)

def fieldPairAverage {P Ω E : Type*} (n : ℕ) (weight : ℝ) (G : P → E × E → ℝ)
    (X : Fin n → Ω → E) (z : P × Ω) : ℝ :=
  PairUStatistic.pairAverage n (fun w => weight / 4 * (G z.1 w + G z.1 w.swap)) (fun i => X i z.2)

theorem fieldPairAverage_measurable {P Ω E : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
    [MeasurableSpace E] (n : ℕ) (weight : ℝ) {G : P → E × E → ℝ}
    (hmG : Measurable (fun z : P × (E × E) => G z.1 z.2)) (X : Fin n → Ω → E) (hX : ∀ i, Measurable (X i)) :
    Measurable (fieldPairAverage n weight G X) := by
  unfold fieldPairAverage PairUStatistic.pairAverage
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_) _
  exact ((hmG.comp (measurable_fst.prodMk (((hX i).comp measurable_snd).prodMk ((hX j).comp measurable_snd)))).add
    (hmG.comp (measurable_fst.prodMk (((hX j).comp measurable_snd).prodMk ((hX i).comp measurable_snd))))).const_mul _

private lemma fieldPairAverage_memLp_and_centered_sq {P Ω E I : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace I] [MeasurableSingletonClass I]
    {π : Measure P} {ν : Measure Ω} {μ : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) (X : Fin n → Ω → E) (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν μ)
    (label : E → I) (hlabel : Measurable label) {G : P → E × E → ℝ}
    (hmG : Measurable (fun z : P × (E × E) => G z.1 z.2))
    (hG : MemLp (fun z : P × (E × E) => G z.1 z.2) 2 (π.prod (μ.prod μ)))
    (hsupport : ∀ p x y, label x ≠ label y → G p (x, y) = 0)
    {weight cap bound d c : ℝ} (hw : 0 < weight) (hcap : 0 ≤ cap)
    (hmass : ∀ i, μ.real (label ⁻¹' {i}) ≤ cap) (hbound : weight * cap ≤ bound)
    (hmean2 : MemLp (fun p => weight / 2 * ∫ z, G p z ∂μ.prod μ) 2 π)
    (hmean : (∫ p, (weight / 2 * ∫ z, G p z ∂μ.prod μ - c) ^ 2 ∂π) ≤ d) :
    MemLp (fieldPairAverage n weight G X) 2 (π.prod ν) ∧
    (∫ z, (fieldPairAverage n weight G X z - c) ^ 2 ∂π.prod ν) ≤
      2 * (bound / (n : ℝ) + weight / (2 * (n : ℝ) * (n - 1 : ℕ))) *
        (weight * ∫ z : P × (E × E), G z.1 z.2 ^ 2 ∂π.prod (μ.prod μ)) + 2 * d := by
  let sym (p : P) (w : E × E) : ℝ := weight / 4 * (G p w + G p w.swap)
  have hsymL2 : MemLp (fun z : P × (E × E) => sym z.1 z.2) 2 (π.prod (μ.prod μ)) :=
    (hG.add (hG.comp_measurePreserving ((MeasurePreserving.id π).prod Measure.measurePreserving_swap))).const_mul (weight / 4)
  have hT_L2 : MemLp (fieldPairAverage n weight G X) 2 (π.prod ν) := by
    unfold fieldPairAverage; simp only [PairUStatistic.pairAverage_eq_orderedPairs]
    apply MemLp.const_mul
    apply memLp_finsetSum
    intro p hp
    exact hsymL2.comp_measurePreserving ((MeasurePreserving.id π).prod (PairUStatistic.pair_measurePreserving X hind hX (Finset.mem_filter.mp hp).2))
  refine ⟨hT_L2, ?_⟩
  let L (p : P) : ℝ := weight / 2 * ∫ z, G p z ∂μ.prod μ
  have h1 : MemLp (fun z : P × Ω => fieldPairAverage n weight G X z - L z.1) 2 (π.prod ν) :=
    hT_L2.sub (hmean2.comp_measurePreserving measurePreserving_fst)
  have h2 : MemLp (fun z : P × Ω => L z.1 - c) 2 (π.prod ν) :=
    (hmean2.sub (memLp_const c)).comp_measurePreserving measurePreserving_fst
  have hsplit := integral_mono (hT_L2.sub (memLp_const c)).integrable_sq
    ((h1.integrable_sq.const_mul 2).add (h2.integrable_sq.const_mul 2)) fun z =>
    show (fieldPairAverage n weight G X z - c) ^ 2 ≤ 2 * (fieldPairAverage n weight G X z - L z.1) ^ 2 + 2 * (L z.1 - c) ^ 2 by
      nlinarith [sq_nonneg ((fieldPairAverage n weight G X z - L z.1) - (L z.1 - c))]
  have ha := integral_add (h1.integrable_sq.const_mul 2) (h2.integrable_sq.const_mul 2)
  simp only [Pi.add_apply, Pi.sub_apply] at ha hsplit
  rw [ha, integral_const_mul, integral_const_mul,
    integral_fun_fst (μ := π) (ν := ν) (fun p => (L p - c) ^ 2), integral_prod _ h1.integrable_sq] at hsplit
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hsplit
  have hsec : ∀ᵐ p ∂π, (∫ x, (fieldPairAverage n weight G X (p, x) - L p) ^ 2 ∂ν) ≤
      (bound / (n : ℝ) + weight / (2 * (n : ℝ) * (n - 1 : ℕ))) * (weight * ∫ z, G p z ^ 2 ∂μ.prod μ) := by
    filter_upwards [memLp_sections_left hG] with p hp
    have hmGp : Measurable (G p) := hmG.comp (measurable_const.prodMk measurable_id)
    have hSp : MemLp (sym p) 2 (μ.prod μ) :=
      (hp.add (hp.comp_measurePreserving Measure.measurePreserving_swap)).const_mul _
    have hmeanS : (∫ z, sym p z ∂μ.prod μ) = L p := by
      have ha := integral_add (hp.integrable (by norm_num)) ((hp.comp_measurePreserving Measure.measurePreserving_swap).integrable (by norm_num))
      simp only [Function.comp_def] at ha
      simp only [sym, L]; rw [integral_const_mul, ha, integral_prod_swap (G p)]; ring
    have hE_S : (∫ z, sym p z ^ 2 ∂μ.prod μ) ≤ weight ^ 2 / 4 * ∫ z, G p z ^ 2 ∂μ.prod μ := by
      have hi1 := hp.integrable_sq; have hi2 := (hp.comp_measurePreserving Measure.measurePreserving_swap).integrable_sq
      have hle := integral_mono hSp.integrable_sq ((hi1.add hi2).const_mul (weight ^ 2 / 8)) fun z => by
        dsimp [sym]; have := sq_nonneg (G p z - G p z.swap); have := mul_le_mul_of_nonneg_left (show (G p z + G p z.swap) ^ 2 ≤ 2 * (G p z ^ 2 + G p z.swap ^ 2) by nlinarith) (by positivity : 0 ≤ weight ^ 2 / 16); nlinarith
      have ha := integral_add hi1 hi2; simp only [Pi.add_apply, Function.comp_def] at ha hle
      rw [integral_const_mul, ha, integral_prod_swap (fun z => G p z ^ 2)] at hle; linarith
    have hrow : (∫ x, PairUStatistic.rowIntegral (μ := μ) (sym p) x ^ 2 ∂μ) ≤ cap * ∫ z, sym p z ^ 2 ∂μ.prod μ := by
      refine (integral_mono_ae (PairUStatistic.rowIntegral_sq_integrable hSp) (hSp.integrable_sq.integral_prod_left.const_mul cap) ?_).trans_eq
        (by rw [integral_const_mul, integral_prod _ hSp.integrable_sq])
      filter_upwards [memLp_sections_left hSp] with x hx
      let S := label ⁻¹' {label x}
      have hS : MeasurableSet S := (measurableSet_singleton _).preimage hlabel
      have hsup (y : E) (hy : label x ≠ label y) : sym p (x, y) = 0 := by
        simp [sym, hsupport p x y hy, hsupport p y x hy.symm]
      have he1 : S.indicator (fun y => sym p (x, y)) = fun y => sym p (x, y) := funext fun y => by
        by_cases hy : y ∈ S
        · exact indicator_of_mem hy _
        · rw [indicator_of_notMem hy]; exact (hsup y (by simpa [S, ne_comm] using hy)).symm
      have he2 : S.indicator (fun y => sym p (x, y) ^ 2) = fun y => sym p (x, y) ^ 2 := funext fun y => by
        by_cases hy : y ∈ S
        · exact indicator_of_mem hy _
        · rw [indicator_of_notMem hy, hsup y (by simpa [S, ne_comm] using hy)]; norm_num
      calc PairUStatistic.rowIntegral (μ := μ) (sym p) x ^ 2 = (∫ y in S, sym p (x, y) ∂μ) ^ 2 := by rw [← integral_indicator hS, he1]; rfl
        _ ≤ (μ.restrict S).real univ * ∫ y in S, sym p (x, y) ^ 2 ∂μ := LocalizationL2.integral_sq_le_mass_mul_integral_sq (hx.restrict S)
        _ = μ.real S * ∫ y, sym p (x, y) ^ 2 ∂μ := by simp only [Measure.real, Measure.restrict_apply_univ]; rw [← integral_indicator hS, he2]
        _ ≤ cap * ∫ y, sym p (x, y) ^ 2 ∂μ := mul_le_mul_of_nonneg_right (hmass (label x)) (integral_nonneg fun _ => sq_nonneg _)
    have hmSp : Measurable (sym p) := (hmGp.add (hmGp.comp measurable_swap)).const_mul _
    have hv := PairUStatistic.pairAverage_centered_sq_le hn X hind hX hmSp hSp (fun x y => by simp [sym, add_comm])
    rw [hmeanS] at hv
    have hv1 : (4 / (n : ℝ)) * (∫ x, PairUStatistic.rowIntegral (μ := μ) (sym p) x ^ 2 ∂μ) +
        (2 / ((n : ℝ) * (n - 1 : ℕ))) * (∫ z, sym p z ^ 2 ∂μ.prod μ) ≤
        (4 / (n : ℝ) * cap + 2 / ((n : ℝ) * (n - 1 : ℕ))) * (∫ z, sym p z ^ 2 ∂μ.prod μ) := by
      have := mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ 4 / (n : ℝ)); nlinarith
    have hv' : (∫ x, (fieldPairAverage n weight G X (p, x) - L p) ^ 2 ∂ν) ≤
        (4 / (n : ℝ) * cap + 2 / ((n : ℝ) * (n - 1 : ℕ))) * (weight ^ 2 / 4 * ∫ z, G p z ^ 2 ∂μ.prod μ) :=
      hv.trans (hv1.trans (mul_le_mul_of_nonneg_left hE_S (by positivity)))
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hm0 : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hscale : (4 / (n : ℝ) * cap + 2 / ((n : ℝ) * (n - 1 : ℕ))) * (weight ^ 2 / 4) =
        (weight * cap / (n : ℝ) + weight / (2 * (n : ℝ) * (n - 1 : ℕ))) * weight := by field_simp; ring
    refine hv'.trans ?_; rw [← mul_assoc, hscale, mul_assoc]
    exact mul_le_mul_of_nonneg_right (add_le_add (div_le_div_of_nonneg_right hbound hn0.le) le_rfl)
      (mul_nonneg hw.le (integral_nonneg fun _ => sq_nonneg _))
  have hint := integral_mono_ae h1.integrable_sq.integral_prod_left
    ((hG.integrable_sq.integral_prod_left.const_mul weight).const_mul _) hsec
  rw [integral_const_mul, integral_const_mul, ← integral_prod _ hG.integrable_sq] at hint
  linarith

private lemma observationPair_integral_conditioning {d : ℕ} (C : ModelConstants d)
    (θ : RegressionParameter d) (hθ : Admissible C θ)
    (g : Observation d × Observation d → ℝ) (hg : Integrable g ((observationLaw θ).prod (observationLaw θ))) :
    (∫ z, g z ∂(observationLaw θ).prod (observationLaw θ)) =
      ∫ x : Covariate d × Covariate d,
        ∫ u : ℝ × ℝ, g ((x.1, θ.regression x.1 + u.1), (x.2, θ.regression x.2 + u.2))
          ∂(θ.errors x.1).prod (θ.errors x.2) ∂(designLaw θ).prod (designLaw θ) := by
  have := observationLaw_isProbability C θ hθ; have := designLaw_isProbability C θ hθ
  have ho := measurePreserving_finTwoArrow (observationLaw θ)
  have hd := measurePreserving_finTwoArrow (designLaw θ)
  calc _ = ∫ z : Fin 2 → Observation d, g (z 0, z 1) ∂sampleLaw θ 2 := (ho.integral_comp' g).symm
    _ = ∫ x : Fin 2 → Covariate d, ∫ u, g ((x 0, θ.regression (x 0) + u 0), (x 1, θ.regression (x 1) + u 1))
          ∂conditionalErrorLaw θ x ∂designVectorLaw θ 2 :=
        sampleLaw_integral_conditioning C θ hθ _ (ho.integrable_comp_of_integrable hg)
    _ = ∫ x : Fin 2 → Covariate d, ∫ u : ℝ × ℝ, g ((x 0, θ.regression (x 0) + u.1), (x 1, θ.regression (x 1) + u.2))
          ∂(θ.errors (x 0)).prod (θ.errors (x 1)) ∂designVectorLaw θ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact (measurePreserving_piFinTwo (fun i : Fin 2 => θ.errors (x i))).integral_comp'
          (fun u : ℝ × ℝ => g ((x 0, θ.regression (x 0) + u.1), (x 1, θ.regression (x 1) + u.2)))
    _ = _ := hd.integral_comp' (fun x : Covariate d × Covariate d =>
        ∫ u : ℝ × ℝ, g ((x.1, θ.regression x.1 + u.1), (x.2, θ.regression x.2 + u.2)) ∂(θ.errors x.1).prod (θ.errors x.2))

private lemma conditional_pairScoreOperator_integral (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (fun u : ℝ => u) 2 μ) (hν : MemLp (fun u : ℝ => u) 2 ν)
    (hmμ : (∫ u : ℝ, u ∂μ) = 0) (hmν : (∫ u : ℝ, u ∂ν) = 0)
    {V : ℝ} (h2μ : (∫ u : ℝ, u ^ 2 ∂μ) = V) (h2ν : (∫ u : ℝ, u ^ 2 ∂ν) = V)
    (f f' : ℝ) (a b : PairVector) :
    (∫ z : ℝ × ℝ, ⟪a, pairScoreOperator V (f + z.1) (f' + z.2) b⟫ ∂μ.prod ν) =
      ⟪a, InnerProductSpace.rankOne ℝ (pairResponseVector f f') (pairResponseVector f f') b⟫ := by
  let Y (u : ℝ) := f + u; let Y' (u : ℝ) := f' + u
  have hY : MemLp Y 2 μ := (memLp_const f).add hμ; have hY' : MemLp Y' 2 ν := (memLp_const f').add hν
  have hi := hY.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2); have hi' := hY'.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hm : (∫ u, Y u ∂μ) = f := by rw [integral_add (integrable_const _) (hμ.integrable (by norm_num)), hmμ]; simp
  have hm' : (∫ u, Y' u ∂ν) = f' := by rw [integral_add (integrable_const _) (hν.integrable (by norm_num)), hmν]; simp
  have h2 := response_second_moment_of_centered_error hμ hmμ h2μ f
  have h2' := response_second_moment_of_centered_error hν hmν h2ν f'
  have h0 := (hY'.integrable_sq.comp_snd μ).const_mul (a 0 * b 0)
  have h1 := (hY.integrable_sq.comp_fst ν).const_mul (a 1 * b 1)
  have h2i := (hi.mul_prod hi').const_mul (a 0 * b 1 + a 1 * b 0)
  have h3 := (hi'.comp_snd μ).const_mul (a 0 * b 2 + a 2 * b 0)
  have h4 := (hi.comp_fst ν).const_mul (a 1 * b 2 + a 2 * b 1)
  have h5 : Integrable (fun _ : ℝ × ℝ => a 2 * b 2) (μ.prod ν) := integrable_const _
  have h6 : Integrable (fun _ : ℝ × ℝ => V * (a 0 * b 0 + a 1 * b 1)) (μ.prod ν) := integrable_const _
  have ha0 := integral_add h0 h1; have ha1 := integral_add (h0.add h1) h2i
  have ha2 := integral_add ((h0.add h1).add h2i) h3; have ha3 := integral_add (((h0.add h1).add h2i).add h3) h4
  have ha4 := integral_add ((((h0.add h1).add h2i).add h3).add h4) h5
  have ha5 := integral_sub (((((h0.add h1).add h2i).add h3).add h4).add h5) h6
  simp only [Pi.add_apply, Pi.sub_apply] at ha0 ha1 ha2 ha3 ha4 ha5
  simp_rw [pairScoreOperator_inner_polynomial]
  rw [ha5, ha4, ha3, ha2, ha1, ha0]
  have hs0 : (∫ z : ℝ × ℝ, Y' z.2 ^ 2 ∂μ.prod ν) = f' ^ 2 + V := by
    calc _ = ∫ x, Y' x ^ 2 ∂ν := by
          simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using
            integral_fun_snd (μ := μ) (ν := ν) (fun x => Y' x ^ 2)
      _ = _ := h2'
  have hs1 : (∫ z : ℝ × ℝ, Y z.1 ^ 2 ∂μ.prod ν) = f ^ 2 + V := by
    calc _ = ∫ x, Y x ^ 2 ∂μ := by
          simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using
            integral_fun_fst (μ := μ) (ν := ν) (fun x => Y x ^ 2)
      _ = _ := h2
  simp only [integral_const_mul, integral_fun_snd, integral_fun_fst, integral_prod_mul,
    hm, hm', hs0, hs1, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const,
    InnerProductSpace.inner_right_rankOne_apply, pairResponseVector_inner]
  rw [real_inner_comm b (pairResponseVector f f'), pairResponseVector_inner]; ring

def responseOperatorEnergyBound {d : ℕ} (C : ModelConstants d) : ℝ :=
  12 * responseFourthBound C + 6 + 8 * C.varianceUpper ^ 2

def pairRateSquaredConstant {d : ℕ} (C : ModelConstants d) (Cp c a : ℝ) : ℝ :=
  (2 / a ^ 2) *
    ((4 * responseOperatorEnergyBound C * C.densityUpper + 8 * C.varianceUpper ^ 2 * C.densityUpper) *
      (4 * (C.densityUpper / c + 1 / c ^ 2) * (1 + Cp) ^ 4) +
    (3 * (2 * C.holderBound ^ 2 + 1) ^ 2 + 6 * C.varianceUpper ^ 2) *
      (2 * C.densityUpper * (1 + Cp) ^ 4) + C.densityUpper ^ 2 / 2)

theorem pairRateSquaredConstant_pos {d : ℕ} (C : ModelConstants d)
    {Cp c a : ℝ} (hCp : 0 ≤ Cp) (hc : 0 < c) (ha : 0 < a) :
    0 < pairRateSquaredConstant C Cp c a := by
  have := C.one_lt_densityUpper; have := responseFourthBound_pos C
  unfold pairRateSquaredConstant responseOperatorEnergyBound; positivity

theorem observationPairScoreOperator_measurable_apply {d : ℕ} (V : ℝ) :
    Measurable (fun z : (Observation d × Observation d) × PairVector => pairScoreOperator V z.1.1.2 z.1.2.2 z.2) := by
  have hv : Continuous (fun z : (Observation d × Observation d) × PairVector => pairResponseVector z.1.1.2 z.1.2.2) :=
    pairResponseVector_continuous.comp (continuous_fst.fst.snd.prodMk continuous_fst.snd.snd)
  have hi : Continuous (fun z : (Observation d × Observation d) × PairVector => ⟪pairResponseVector z.1.1.2 z.1.2.2, z.2⟫) :=
    hv.inner continuous_snd
  have hs : Continuous (fun z : (Observation d × Observation d) × PairVector =>
      ⟪pairResponseVector z.1.1.2 z.1.2.2, z.2⟫ • pairResponseVector z.1.1.2 z.1.2.2) := hi.smul hv
  simpa only [pairScoreOperator, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    InnerProductSpace.rankOne_apply, starRingEnd_apply, star_trivial, Pi.sub_def, Pi.smul_def, Function.comp_def] using
    (hs.sub ((pairNoiseOperator.continuous.comp continuous_snd).const_smul V)).measurable

def coefficientPairNumeratorKernel {Ω : Type*} {d : ℕ} (k : ℕ) (hk : 0 < k)
    (c : Ω → Covariate d × Covariate d → PairVector) (p : Ω × Ω) (z : Observation d × Observation d) : ℝ :=
  sameLabelKernel (regularObservationLabel k hk) z *
    ⟪c p.1 (z.1.1, z.2.1), InnerProductSpace.rankOne ℝ (pairResponseVector z.1.2 z.2.2)
      (pairResponseVector z.1.2 z.2.2) (c p.2 (z.1.1, z.2.1))⟫

def coefficientPairDenominatorKernel {Ω : Type*} {d : ℕ} (k : ℕ) (hk : 0 < k)
    (c : Ω → Covariate d × Covariate d → PairVector) (p : Ω × Ω) (z : Observation d × Observation d) : ℝ :=
  sameLabelKernel (regularObservationLabel k hk) z * ⟪c p.1 (z.1.1, z.2.1), pairNoiseOperator (c p.2 (z.1.1, z.2.1))⟫

theorem coefficientPairNumeratorKernel_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (k : ℕ) (hk : 0 < k)
    {c : Ω → Covariate d × Covariate d → PairVector}
    (hmc : Measurable (fun z : Ω × (Covariate d × Covariate d) => c z.1 z.2)) :
    Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) => coefficientPairNumeratorKernel k hk c z.1 z.2) := by
  have hmc' : Measurable (fun z : Ω × (Observation d × Observation d) => c z.1 (z.2.1.1, z.2.2.1)) :=
    hmc.comp (measurable_fst.prodMk ((measurable_fst.fst.prodMk measurable_snd.fst).comp measurable_snd))
  have h1 : Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) =>
      sameLabelKernel (regularObservationLabel k hk) z.2) :=
    (sameLabelKernel_measurable _ (regularObservationLabel_measurable k hk)).comp measurable_snd
  have hv : Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) =>
      pairResponseVector z.2.1.2 z.2.2.2) :=
    pairResponseVector_continuous.measurable.comp (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)
  have hc1 : Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) => c z.1.1 (z.2.1.1, z.2.2.1)) :=
    hmc'.comp (measurable_fst.fst.prodMk measurable_snd)
  have hc2 : Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) => c z.1.2 (z.2.1.1, z.2.2.1)) :=
    hmc'.comp (measurable_fst.snd.prodMk measurable_snd)
  have heq : (fun z : (Ω × Ω) × (Observation d × Observation d) => coefficientPairNumeratorKernel k hk c z.1 z.2) =
      fun z => sameLabelKernel (regularObservationLabel k hk) z.2 *
        (⟪c z.1.1 (z.2.1.1, z.2.2.1), pairResponseVector z.2.1.2 z.2.2.2⟫ *
          ⟪pairResponseVector z.2.1.2 z.2.2.2, c z.1.2 (z.2.1.1, z.2.2.1)⟫) :=
    funext fun z => by simp only [coefficientPairNumeratorKernel, InnerProductSpace.inner_right_rankOne_apply]
  rw [heq]; exact h1.mul ((hc1.inner hv).mul (hv.inner hc2))

theorem coefficientPairDenominatorKernel_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (k : ℕ) (hk : 0 < k)
    {c : Ω → Covariate d × Covariate d → PairVector}
    (hmc : Measurable (fun z : Ω × (Covariate d × Covariate d) => c z.1 z.2)) :
    Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) => coefficientPairDenominatorKernel k hk c z.1 z.2) := by
  have hmc' : Measurable (fun z : Ω × (Observation d × Observation d) => c z.1 (z.2.1.1, z.2.2.1)) :=
    hmc.comp (measurable_fst.prodMk ((measurable_fst.fst.prodMk measurable_snd.fst).comp measurable_snd))
  have h1 : Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) =>
      sameLabelKernel (regularObservationLabel k hk) z.2) :=
    (sameLabelKernel_measurable _ (regularObservationLabel_measurable k hk)).comp measurable_snd
  have h2 : Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) =>
      ⟪c z.1.1 (z.2.1.1, z.2.2.1), pairNoiseOperator (c z.1.2 (z.2.1.1, z.2.2.1))⟫) :=
    (hmc'.comp (measurable_fst.fst.prodMk measurable_snd)).inner
      (pairNoiseOperator.continuous.measurable.comp (hmc'.comp (measurable_fst.snd.prodMk measurable_snd)))
  exact h1.mul h2

private theorem coefficientPairScoreKernel_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (k : ℕ) (hk : 0 < k) (σ2 : ℝ)
    {c : Ω → Covariate d × Covariate d → PairVector}
    (hmc : Measurable (fun z : Ω × (Covariate d × Covariate d) => c z.1 z.2)) :
    Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) =>
      sameLabelKernel (regularObservationLabel k hk) z.2 *
        ⟪c z.1.1 (z.2.1.1, z.2.2.1), pairScoreOperator σ2 z.2.1.2 z.2.2.2 (c z.1.2 (z.2.1.1, z.2.2.1))⟫) := by
  have heq : (fun z : (Ω × Ω) × (Observation d × Observation d) =>
      sameLabelKernel (regularObservationLabel k hk) z.2 *
        ⟪c z.1.1 (z.2.1.1, z.2.2.1), pairScoreOperator σ2 z.2.1.2 z.2.2.2 (c z.1.2 (z.2.1.1, z.2.2.1))⟫) =
      fun z => coefficientPairNumeratorKernel k hk c z.1 z.2 - σ2 * coefficientPairDenominatorKernel k hk c z.1 z.2 := by
    funext z; simp only [coefficientPairNumeratorKernel, coefficientPairDenominatorKernel, pairScoreOperator,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_right, inner_smul_right]; ring
  rw [heq]
  exact (coefficientPairNumeratorKernel_measurable k hk hmc).sub ((coefficientPairDenominatorKernel_measurable k hk hmc).const_mul σ2)

def coefficientPairEstimator {d n : ℕ} (C : ModelConstants d) (k : ℕ) (hk : 0 < k)
    (c : (Fin (threeBlockSize n) → Observation d) → Covariate d × Covariate d → PairVector)
    (hmc : Measurable (fun z : (Fin (threeBlockSize n) → Observation d) × (Covariate d × Covariate d) => c z.1 z.2)) :
    Estimator d n :=
  threeBlockEstimator
    (stabilizedRatio C.varianceLower C.varianceUpper (1 / 4)
      (fieldPairAverage (threeBlockSize n) ((k : ℝ) ^ d) (coefficientPairNumeratorKernel k hk c)
        (fun (i : Fin (threeBlockSize n)) (x : Fin (threeBlockSize n) → Observation d) => x i))
      (fieldPairAverage (threeBlockSize n) ((k : ℝ) ^ d) (coefficientPairDenominatorKernel k hk c)
        (fun (i : Fin (threeBlockSize n)) (x : Fin (threeBlockSize n) → Observation d) => x i)))
    (stabilizedRatio_measurable C.varianceLower C.varianceUpper (1 / 4)
      (fieldPairAverage_measurable (threeBlockSize n) ((k : ℝ) ^ d)
        (G := coefficientPairNumeratorKernel k hk c) (coefficientPairNumeratorKernel_measurable k hk hmc)
        (fun (i : Fin (threeBlockSize n)) (x : Fin (threeBlockSize n) → Observation d) => x i)
        fun i => measurable_pi_apply i)
      (fieldPairAverage_measurable (threeBlockSize n) ((k : ℝ) ^ d)
        (G := coefficientPairDenominatorKernel k hk c) (coefficientPairDenominatorKernel_measurable k hk hmc)
        (fun (i : Fin (threeBlockSize n)) (x : Fin (threeBlockSize n) → Observation d) => x i)
        fun i => measurable_pi_apply i))

private lemma regular_score_operator_energy_le {d : ℕ} (C : ModelConstants d)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (k : ℕ) (hk : 0 < k) :
    Integrable (fun z : Observation d × Observation d => sameLabelKernel (regularObservationLabel k hk) z *
      ‖pairScoreOperator θ.variance z.1.2 z.2.2‖ ^ 2) ((observationLaw θ).prod (observationLaw θ)) ∧
    (∫ z, sameLabelKernel (regularObservationLabel k hk) z * ‖pairScoreOperator θ.variance z.1.2 z.2.2‖ ^ 2
      ∂(observationLaw θ).prod (observationLaw θ)) ≤ responseOperatorEnergyBound C * (C.densityUpper / (k : ℝ) ^ d) := by
  have := observationLaw_isProbability C θ hθ
  let lab := regularObservationLabel (d := d) k hk
  have hlab := regularObservationLabel_measurable (d := d) k hk
  have hr4 := observationLaw_response_fourth_integrable C θ hθ
  let G4 := labelLocalizedKernel lab (fun x => x.2 ^ 4)
  have hG4 := labelLocalizedKernel_integrable (observationLaw θ) lab hlab _ hr4
  have hG4s : Integrable (fun z : Observation d × Observation d => G4 z.swap) ((observationLaw θ).prod (observationLaw θ)) :=
    integrable_swap_iff.mpr hG4
  have hqint := (sameLabelKernel_memLp (observationLaw θ) lab hlab).integrable (by norm_num)
  have hdom := ((hG4.const_mul 6).add (hG4s.const_mul 6)).add (hqint.const_mul (6 + 8 * θ.variance ^ 2))
  have hpt (z : Observation d × Observation d) : sameLabelKernel lab z * ‖pairScoreOperator θ.variance z.1.2 z.2.2‖ ^ 2 ≤
      6 * G4 z + 6 * G4 z.swap + (6 + 8 * θ.variance ^ 2) * sameLabelKernel lab z := by
    by_cases he : lab z.1 = lab z.2
    · have hb := pairScoreOperator_norm_sq_le θ.variance z.1.2 z.2.2
      simp only [sameLabelKernel, he, ite_true, G4, labelLocalizedKernel, Prod.fst_swap, Prod.snd_swap, one_mul]; nlinarith
    · simp [sameLabelKernel, G4, labelLocalizedKernel, he, Ne.symm he]
  have hmeas : Measurable (fun z : Observation d × Observation d => sameLabelKernel lab z * ‖pairScoreOperator θ.variance z.1.2 z.2.2‖ ^ 2) :=
    (sameLabelKernel_measurable _ hlab).mul
      (((pairScoreOperator_continuous θ.variance).measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd)).norm.pow_const 2)
  have hint : Integrable (fun z : Observation d × Observation d => sameLabelKernel lab z * ‖pairScoreOperator θ.variance z.1.2 z.2.2‖ ^ 2)
      ((observationLaw θ).prod (observationLaw θ)) :=
    hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by unfold sameLabelKernel; split_ifs <;> norm_num) (sq_nonneg _))]; exact hpt z)
  refine ⟨hint, ?_⟩
  have hle := integral_mono hint hdom hpt
  have ha1 := integral_add ((hG4.const_mul 6).add (hG4s.const_mul 6)) (hqint.const_mul (6 + 8 * θ.variance ^ 2))
  have ha2 := integral_add (hG4.const_mul 6) (hG4s.const_mul 6)
  simp only [Pi.add_apply] at ha1 ha2 hle
  rw [ha1, ha2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_swap G4, sameLabelKernel_integral (observationLaw θ) lab hlab] at hle
  have hup := labelLocalizedKernel_integral_le (observationLaw θ) lab hlab _ hr4 (responseFourthBound C) fun i => by
    rw [regularObservationLabel_mass C θ hθ k hk i, regularObservationLabel_fiber k hk i]
    exact observationLaw_localized_fourth_integral_le C θ hθ _ ((measurableSet_singleton i).preimage (regular_grid_cell_measurable k hk))
  have hmass : 0 ≤ regularGridCollisionMass θ k hk := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hVsq : θ.variance ^ 2 ≤ C.varianceUpper ^ 2 := pow_le_pow_left₀ (C.varianceLower_pos.le.trans hθ.2.2.2.2.2.1) hθ.2.2.2.2.2.2.1 2
  dsimp only [lab] at hle hup
  simp_rw [regularObservationLabel_mass C θ hθ k hk] at hle hup
  have h1 : (∫ z, sameLabelKernel lab z * ‖pairScoreOperator θ.variance z.1.2 z.2.2‖ ^ 2 ∂(observationLaw θ).prod (observationLaw θ)) ≤
      (12 * responseFourthBound C + 6 + 8 * θ.variance ^ 2) * regularGridCollisionMass θ k hk := by
    change (∫ z, G4 z ∂(observationLaw θ).prod (observationLaw θ)) ≤ responseFourthBound C * regularGridCollisionMass θ k hk at hup
    change _ ≤ 6 * (∫ z, G4 z ∂(observationLaw θ).prod (observationLaw θ)) + 6 * (∫ z, G4 z ∂(observationLaw θ).prod (observationLaw θ)) +
      (6 + 8 * θ.variance ^ 2) * regularGridCollisionMass θ k hk at hle; linarith
  exact h1.trans ((mul_le_mul_of_nonneg_right (by unfold responseOperatorEnergyBound; linarith) hmass).trans
    (mul_le_mul_of_nonneg_left (regularGridCollisionMass_upper C θ hθ k hk) (by have := responseFourthBound_pos C; unfold responseOperatorEnergyBound; positivity)))

private lemma pair_rate_algebra_le {d n k : ℕ} (C : ModelConstants d) (hn : 6 ≤ n) (hk : 0 < k)
    {Cp W Bbase b sSq dVar : ℝ} (hCp : 0 ≤ Cp) (hW : 0 ≤ W) (hB0 : 0 ≤ Bbase)
    (hBle : Bbase ≤ C.densityUpper * (2 * Cp ^ 2 + Cp * W))
    (hsSq : sSq ≤ 4 * (C.densityUpper / (threeBlockSize n : ℝ) + (k : ℝ) ^ d / (2 * (threeBlockSize n : ℝ) * (threeBlockSize n - 1 : ℕ))) *
        ((2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * responseOperatorEnergyBound C * C.densityUpper) +
      3 * (Cp ^ 2 * W / (n : ℝ)) * (2 * C.holderBound ^ 2 + 1) ^ 2 * Bbase + 2 * ((C.densityUpper / 2) * b ^ 2) ^ 2)
    (hdVar : dVar ≤ 8 * (C.densityUpper / (threeBlockSize n : ℝ) + (k : ℝ) ^ d / (2 * (threeBlockSize n : ℝ) * (threeBlockSize n - 1 : ℕ))) *
        ((2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * C.densityUpper) + 6 * (Cp ^ 2 * W / (n : ℝ)) * Bbase) :
    (2 / (1 / 4 : ℝ) ^ 2) * (sSq + C.varianceUpper ^ 2 * dVar) ≤
      pairRateSquaredConstant C Cp (1 / 4) (1 / 4) * (b ^ 2 + pairFluctuationScale (d := d) n k * (1 + W)) ^ 2 := by
  let m := threeBlockSize n
  let evalC : ℝ := C.densityUpper / (m : ℝ) + (k : ℝ) ^ d / (2 * (m : ℝ) * (m - 1 : ℕ))
  let F := 2 * Cp ^ 2 + 2 * Cp * W; let lam := Cp ^ 2 * W / (n : ℝ)
  let t : ℝ := pairFluctuationScale (d := d) n k; let R : ℝ := t * (1 + W); let P : ℝ := 1 + Cp
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkp : 0 < (k : ℝ) ^ d := pow_pos (by exact_mod_cast hk) d
  have hpp : 0 ≤ C.densityUpper := by linarith [C.one_lt_densityUpper]
  have ht0 : 0 ≤ t := pairFluctuationScale_nonneg n k; have hR0 : 0 ≤ R := mul_nonneg ht0 (by positivity)
  have hEB0 : 0 ≤ responseOperatorEnergyBound C := by have := responseFourthBound_pos C; unfold responseOperatorEnergyBound; positivity
  have ht_sq : 1 / (n : ℝ) + (k : ℝ) ^ d / (n : ℝ) ^ 2 ≤ t ^ 2 := by
    have ha : ((Real.sqrt (n : ℝ))⁻¹) ^ 2 = 1 / (n : ℝ) := by rw [inv_pow, Real.sq_sqrt hn0.le, one_div]
    have hb : (Real.sqrt ((k : ℝ) ^ d) / (n : ℝ)) ^ 2 = (k : ℝ) ^ d / (n : ℝ) ^ 2 := by rw [div_pow, Real.sq_sqrt hkp.le]
    dsimp [t, pairFluctuationScale]; nlinarith [mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (n : ℝ))) (div_nonneg (Real.sqrt_nonneg ((k : ℝ) ^ d)) hn0.le)]
  have hevalC : evalC ≤ (C.densityUpper / (1 / 4) + 1 / (1 / 4 : ℝ) ^ 2) * t ^ 2 := by
    have hm2 := threeBlockSize_two_le hn; have hfr := threeBlockSize_fraction hn
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1 : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
    have hden : (1 / 4 : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ 2 * (m : ℝ) * (m - 1 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hfr 2; have h2 := mul_le_mul_of_nonneg_left hm1 hm0.le; nlinarith
    have h1 := div_le_div_of_nonneg_left hpp (by positivity : (0 : ℝ) < (1 / 4) * n) hfr
    have h2 := div_le_div_of_nonneg_left hkp.le (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ 2 * (n : ℝ) ^ 2) hden
    have hA : 0 ≤ C.densityUpper / (1 / 4) + 1 / (1 / 4 : ℝ) ^ 2 := by positivity
    calc evalC ≤ C.densityUpper / ((1 / 4) * n) + (k : ℝ) ^ d / ((1 / 4 : ℝ) ^ 2 * (n : ℝ) ^ 2) := add_le_add h1 h2
      _ = (C.densityUpper / (1 / 4)) * (1 / (n : ℝ)) + (1 / (1 / 4 : ℝ) ^ 2) * ((k : ℝ) ^ d / (n : ℝ) ^ 2) := by ring
      _ ≤ (C.densityUpper / (1 / 4) + 1 / (1 / 4 : ℝ) ^ 2) * (1 / (n : ℝ) + (k : ℝ) ^ d / (n : ℝ) ^ 2) := by
          nlinarith [mul_nonneg (show 0 ≤ C.densityUpper / (1 / 4) by positivity) (show 0 ≤ (k : ℝ) ^ d / (n : ℝ) ^ 2 by positivity),
            mul_nonneg (show 0 ≤ 1 / (1 / 4 : ℝ) ^ 2 by positivity) (show 0 ≤ 1 / (n : ℝ) by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left ht_sq hA
  have hF2 : F ^ 2 ≤ 4 * P ^ 4 * (1 + W) ^ 2 :=
    (pow_le_pow_left₀ (by dsimp [F]; positivity) (show F ≤ 2 * P ^ 2 * (1 + W) by dsimp [F, P]; nlinarith [sq_nonneg Cp, mul_nonneg (sq_nonneg Cp) hW]) 2).trans_eq (by ring)
  have hEF : evalC * F ^ 2 ≤ 4 * (C.densityUpper / (1 / 4) + 1 / (1 / 4 : ℝ) ^ 2) * P ^ 4 * R ^ 2 :=
    (mul_le_mul hevalC hF2 (sq_nonneg F) (by positivity)).trans_eq (by dsimp [R]; ring)
  have hLamB : lam * Bbase ≤ 2 * C.densityUpper * P ^ 4 * R ^ 2 := by
    have hBb : Bbase ≤ 2 * C.densityUpper * P ^ 2 * (1 + W) :=
      (hBle.trans (mul_le_mul_of_nonneg_left (show 2 * Cp ^ 2 + Cp * W ≤ 2 * P ^ 2 * (1 + W) by
        dsimp [P]; nlinarith [sq_nonneg Cp, mul_nonneg hCp hW, mul_nonneg (sq_nonneg P) hW]) hpp)).trans_eq (by ring)
    have hLm : lam ≤ P ^ 2 * W / (n : ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [P]; nlinarith) hW) hn0.le
    have h1n : 1 / (n : ℝ) ≤ t ^ 2 := by linarith [ht_sq, show 0 ≤ (k : ℝ) ^ d / (n : ℝ) ^ 2 by positivity]
    calc lam * Bbase ≤ (P ^ 2 * W / (n : ℝ)) * (2 * C.densityUpper * P ^ 2 * (1 + W)) := mul_le_mul hLm hBb hB0 (by positivity)
      _ = (2 * C.densityUpper * P ^ 4) * (W * (1 + W)) * (1 / (n : ℝ)) := by ring
      _ ≤ (2 * C.densityUpper * P ^ 4) * (1 + W) ^ 2 * t ^ 2 := by
          have : 0 ≤ 2 * C.densityUpper * P ^ 4 := by dsimp [P]; positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) this) h1n (by positivity) (by positivity)
      _ = _ := by dsimp [R]; ring
  have htotal : sSq + C.varianceUpper ^ 2 * dVar ≤
      (4 * responseOperatorEnergyBound C * C.densityUpper + 8 * C.varianceUpper ^ 2 * C.densityUpper) * (evalC * F ^ 2) +
      (3 * (2 * C.holderBound ^ 2 + 1) ^ 2 + 6 * C.varianceUpper ^ 2) * (lam * Bbase) +
      (C.densityUpper ^ 2 / 2) * b ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hdVar (sq_nonneg C.varianceUpper)
    change sSq ≤ 4 * evalC * (F ^ 2 * responseOperatorEnergyBound C * C.densityUpper) +
      3 * lam * (2 * C.holderBound ^ 2 + 1) ^ 2 * Bbase + 2 * ((C.densityUpper / 2) * b ^ 2) ^ 2 at hsSq
    change C.varianceUpper ^ 2 * dVar ≤ C.varianceUpper ^ 2 * (8 * evalC * (F ^ 2 * C.densityUpper) + 6 * lam * Bbase) at h1
    nlinarith only [hsSq, h1]
  have hER := mul_le_mul_of_nonneg_left hEF (by positivity : 0 ≤ 4 * responseOperatorEnergyBound C * C.densityUpper + 8 * C.varianceUpper ^ 2 * C.densityUpper)
  have hLR := mul_le_mul_of_nonneg_left hLamB (by positivity : 0 ≤ 3 * (2 * C.holderBound ^ 2 + 1) ^ 2 + 6 * C.varianceUpper ^ 2)
  have hsR : R ^ 2 ≤ (b ^ 2 + R) ^ 2 := pow_le_pow_left₀ hR0 (le_add_of_nonneg_left (sq_nonneg b)) 2
  have hsb : b ^ 4 ≤ (b ^ 2 + R) ^ 2 := by simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg b) (le_add_of_nonneg_right hR0) 2
  have hCR := mul_le_mul_of_nonneg_left hsR (by dsimp [P]; positivity : 0 ≤ (4 * responseOperatorEnergyBound C * C.densityUpper +
    8 * C.varianceUpper ^ 2 * C.densityUpper) * (4 * (C.densityUpper / (1 / 4) + 1 / (1 / 4 : ℝ) ^ 2) * P ^ 4) +
    (3 * (2 * C.holderBound ^ 2 + 1) ^ 2 + 6 * C.varianceUpper ^ 2) * (2 * C.densityUpper * P ^ 4))
  have hCb := mul_le_mul_of_nonneg_left hsb (by positivity : 0 ≤ C.densityUpper ^ 2 / 2)
  unfold pairRateSquaredConstant; rw [mul_assoc (2 / (1 / 4 : ℝ) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  dsimp only [P] at hER hLR hCR; linarith only [htotal, hER, hLR, hCR, hCb]

theorem coefficientPairEstimator_rms_bound {d n : ℕ} (C : ModelConstants d)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (hn : 6 ≤ n)
    (k : ℕ) (hk : 0 < k)
    (c : (Fin (threeBlockSize n) → Observation d) → Covariate d × Covariate d → PairVector)
    (hmc : Measurable (fun z : (Fin (threeBlockSize n) → Observation d) × (Covariate d × Covariate d) => c z.1 z.2))
    (bar : Covariate d × Covariate d → PairVector)
    (η : (Fin (threeBlockSize n) → Observation d) → Covariate d × Covariate d → PairVector)
    (Cp W b : ℝ) (heq : c = pairPilotCoefficient bar η)
    (hp : PairPilotAssumptions θ k hk (sampleLaw θ (threeBlockSize n)) bar η Cp W (Cp ^ 2 * W / (n : ℝ)))
    (hfirst : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, bar w 0 = 1)
    (hresidual : ∀ᵐ w ∂regularPairDesignMeasure θ k hk,
      |⟪bar w, pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤ b) :
    meanSquaredRisk (coefficientPairEstimator C k hk c hmc) θ ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (pairRateSquaredConstant C Cp (1 / 4) (1 / 4)) *
        (b ^ 2 + pairFluctuationScale (d := d) n k * (1 + W))) := by
  let m := threeBlockSize n
  let μ := sampleLaw θ m; let M := regularPairDesignMeasure θ k hk; let lam := Cp ^ 2 * W / (n : ℝ)
  have := observationLaw_isProbability C θ hθ; have := sampleLaw_isProbability C θ hθ m
  have := designLaw_isProbability C θ hθ; have := regularPairDesignMeasure_isFinite C θ hθ k hk
  have hkp : 0 < (k : ℝ) ^ d := pow_pos (by exact_mod_cast hk) d
  have hpp : 0 ≤ C.densityUpper := by linarith [C.one_lt_densityUpper]
  have hCp := hp.constantNonnegative; have hW := hp.budgetNonnegative; have hlam := hp.lamNonnegative
  have hmp_cov : MeasurePreserving (fun z : Observation d × Observation d => (z.1.1, z.2.1))
      ((observationLaw θ).prod (observationLaw θ)) ((designLaw θ).prod (designLaw θ)) :=
    (observationLaw_fst_measurePreserving C θ hθ).prod (observationLaw_fst_measurePreserving C θ hθ)
  have hmc_obs : Measurable (fun z : (Fin m → Observation d) × (Observation d × Observation d) => c z.1 (z.2.1.1, z.2.2.1)) :=
    hmc.comp (measurable_fst.prodMk ((measurable_fst.fst.prodMk measurable_snd.fst).comp measurable_snd))
  have hmq : Measurable (sameLabelKernel (regularObservationLabel (d := d) k hk)) :=
    sameLabelKernel_measurable _ (regularObservationLabel_measurable k hk)
  have hqsq (z : Observation d × Observation d) : sameLabelKernel (regularObservationLabel k hk) z ^ 2 =
      sameLabelKernel (regularObservationLabel k hk) z := by unfold sameLabelKernel; split_ifs <;> norm_num
  let F := 2 * Cp ^ 2 + 2 * Cp * W
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hc_sec : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ), sameLabelKernel (regularGridCell k hk) w ≠ 0 → MemLp (fun x => c x w) 2 μ := by
    rw [heq]; exact hp.noiseSection.mono fun w hw hs => (memLp_const (bar w)).add (hw hs)
  have hc_en : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ), sameLabelKernel (regularGridCell k hk) w ≠ 0 → (∫ x, ‖c x w‖ ^ 2 ∂μ) ≤ F := by
    rw [heq]; filter_upwards [hp.noiseSection, hp.barBound, hp.noiseEnergy] with w hs hb he hq
    have hT := ((memLp_const (bar w)).add (hs hq)).norm.integrable_sq
    have hle := integral_mono hT ((integrable_const (2 * ‖bar w‖ ^ 2)).add ((hs hq).norm.integrable_sq.const_mul 2)) fun x => by
      have h1 := pow_le_pow_left₀ (norm_nonneg (bar w + η x w)) (norm_add_le (bar w) (η x w)) 2
      change ‖bar w + η x w‖ ^ 2 ≤ 2 * ‖bar w‖ ^ 2 + 2 * ‖η x w‖ ^ 2
      nlinarith [sq_nonneg (‖bar w‖ - ‖η x w‖)]
    have ha := integral_add (integrable_const (2 * ‖bar w‖ ^ 2)) ((hs hq).norm.integrable_sq.const_mul 2)
    simp only [Pi.add_apply] at ha hle
    rw [ha, integral_const, integral_const_mul] at hle
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hb hq) 2
    dsimp [F, pairPilotCoefficient]; linarith [he hq]
  have hA_score := regular_score_operator_energy_le C θ hθ k hk
  have hA_noise : Integrable (fun z : Observation d × Observation d => sameLabelKernel (regularObservationLabel k hk) z * ‖pairNoiseOperator‖ ^ 2)
      ((observationLaw θ).prod (observationLaw θ)) ∧
      (∫ z, sameLabelKernel (regularObservationLabel k hk) z * ‖pairNoiseOperator‖ ^ 2 ∂(observationLaw θ).prod (observationLaw θ)) ≤
        4 * (C.densityUpper / (k : ℝ) ^ d) := by
    refine ⟨((sameLabelKernel_memLp (observationLaw θ) _ (regularObservationLabel_measurable k hk)).integrable (by norm_num)).mul_const _, ?_⟩
    rw [integral_mul_const, sameLabelKernel_integral (observationLaw θ) _ (regularObservationLabel_measurable k hk)]
    simp_rw [regularObservationLabel_mass C θ hθ k hk]
    change regularGridCollisionMass θ k hk * ‖pairNoiseOperator‖ ^ 2 ≤ _
    have hN : ‖pairNoiseOperator‖ ^ 2 ≤ 4 := by have h := pow_le_pow_left₀ (norm_nonneg _) pairNoiseOperator_norm_le 2; norm_num at h; exact h
    have hmc0 : 0 ≤ regularGridCollisionMass θ k hk := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (mul_le_mul_of_nonneg_left hN hmc0).trans (by have := regularGridCollisionMass_upper C θ hθ k hk; linarith)
  let Gscore (p : (Fin m → Observation d) × (Fin m → Observation d)) (z : Observation d × Observation d) : ℝ :=
    sameLabelKernel (regularObservationLabel k hk) z * ⟪c p.1 (z.1.1, z.2.1), pairScoreOperator θ.variance z.1.2 z.2.2 (c p.2 (z.1.1, z.2.1))⟫
  let Gnoise := coefficientPairDenominatorKernel k hk c
  have hGscore := masked_kernel_memLp_and_energy hmc_obs (observationPairScoreOperator_measurable_apply (d := d) θ.variance)
    hmq hqsq hA_score.1 (hmp_cov.quasiMeasurePreserving.ae hc_sec) hF0 (hmp_cov.quasiMeasurePreserving.ae hc_en)
  have hGnoise := masked_kernel_memLp_and_energy hmc_obs
    (pairNoiseOperator.continuous.measurable.comp (measurable_snd : Measurable (fun z : (Observation d × Observation d) × PairVector => z.2)))
    hmq hqsq hA_noise.1 (hmp_cov.quasiMeasurePreserving.ae hc_sec) hF0 (hmp_cov.quasiMeasurePreserving.ae hc_en)
  have hbar_M : MemLp bar 2 M := MemLp.of_bound hp.barMeasurable.aestronglyMeasurable Cp (regularPairDesignMeasure_ae_of_supported θ k hk hp.barBound)
  have hη_secM := regularPairDesignMeasure_ae_of_supported θ k hk hp.noiseSection
  have hη_enM := regularPairDesignMeasure_ae_of_supported θ k hk hp.noiseEnergy
  have hη_L2 : MemLp (fun z : (Fin m → Observation d) × (Covariate d × Covariate d) => η z.1 z.2) 2 (μ.prod M) := by
    refine (memLp_two_iff_integrable_sq_norm hp.noiseMeasurable.aestronglyMeasurable).2 ?_
    have hm2 : AEStronglyMeasurable (fun z : (Fin m → Observation d) × (Covariate d × Covariate d) => ‖η z.1 z.2‖ ^ 2) (μ.prod M) :=
      hp.noiseMeasurable.aestronglyMeasurable.norm.pow 2
    refine (integrable_prod_iff' hm2).2 ⟨hη_secM.mono fun _ hw => hw.norm.integrable_sq,
      (integrable_const (Cp * W)).mono' hm2.norm.prod_swap.integral_prod_right' (hη_enM.mono fun w hw => by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        simpa only [Function.comp_def, Prod.swap_prod_mk, norm_pow, Real.norm_eq_abs, sq_abs] using hw)⟩
  let Bbase : ℝ := 2 * (∫ w, ‖bar w‖ ^ 2 ∂M) + ∫ z : (Fin m → Observation d) × (Covariate d × Covariate d), ‖η z.1 z.2‖ ^ 2 ∂μ.prod M
  have hBbase_le : Bbase ≤ C.densityUpper * (2 * Cp ^ 2 + Cp * W) := by
    have hbarE : (∫ w, ‖bar w‖ ^ 2 ∂M) ≤ Cp ^ 2 * M.real univ := by
      simpa only [integral_const, smul_eq_mul, mul_comm] using integral_mono_ae hbar_M.norm.integrable_sq (integrable_const (Cp ^ 2))
        ((regularPairDesignMeasure_ae_of_supported θ k hk hp.barBound).mono fun w hw => pow_le_pow_left₀ (norm_nonneg _) hw 2)
    have hηE : (∫ z : (Fin m → Observation d) × (Covariate d × Covariate d), ‖η z.1 z.2‖ ^ 2 ∂μ.prod M) ≤ Cp * W * M.real univ := by
      rw [integral_prod_symm _ hη_L2.norm.integrable_sq]
      exact (integral_mono_ae hη_L2.norm.integrable_sq.integral_prod_right (integrable_const _) hη_enM).trans_eq (by simp [integral_const, mul_comm])
    have hmass := (regularPairDesignMeasure_mass_bounds C θ hθ k hk).2
    have h1 := mul_le_mul_of_nonneg_left hmass (sq_nonneg Cp); have h2 := mul_le_mul_of_nonneg_left hmass (mul_nonneg hCp hW)
    dsimp [Bbase]; nlinarith
  let Lscore (p : (Fin m → Observation d) × (Fin m → Observation d)) : ℝ := (k : ℝ) ^ d / 2 * ∫ z, Gscore p z ∂(observationLaw θ).prod (observationLaw θ)
  let Lnoise (p : (Fin m → Observation d) × (Fin m → Observation d)) : ℝ := (k : ℝ) ^ d / 2 * ∫ z, Gnoise p z ∂(observationLaw θ).prod (observationLaw θ)
  have hLscore_ae : Lscore =ᵐ[μ.prod μ] fun p => (1 / 2) * ∫ w, ⟪bar w + η p.1 w, boundedPairRegressionOperator C θ w (bar w + η p.2 w)⟫ ∂M := by
    filter_upwards [(hGscore.1.integrable (by norm_num)).prod_right_ae] with p hip
    dsimp [Lscore]; rw [observationPair_integral_conditioning C θ hθ _ hip]
    have hcond : (∫ x : Covariate d × Covariate d, ∫ u : ℝ × ℝ, Gscore p ((x.1, θ.regression x.1 + u.1), (x.2, θ.regression x.2 + u.2))
        ∂(θ.errors x.1).prod (θ.errors x.2) ∂(designLaw θ).prod (designLaw θ)) =
        ∫ x, sameLabelKernel (regularGridCell k hk) x * ⟪c p.1 x, InnerProductSpace.rankOne ℝ
          (pairResponseVector (θ.regression x.1) (θ.regression x.2)) (pairResponseVector (θ.regression x.1) (θ.regression x.2)) (c p.2 x)⟫
        ∂(designLaw θ).prod (designLaw θ) := by
      refine integral_congr_ae ?_
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := designLaw θ) (ν := designLaw θ)).ae hθ.2.2.2.2.2.2.2,
        (Measure.quasiMeasurePreserving_snd (μ := designLaw θ) (ν := designLaw θ)).ae hθ.2.2.2.2.2.2.2] with x hx hx'
      change (∫ u : ℝ × ℝ, sameLabelKernel (regularGridCell k hk) x *
        ⟪c p.1 x, pairScoreOperator θ.variance (θ.regression x.1 + u.1) (θ.regression x.2 + u.2) (c p.2 x)⟫
        ∂(θ.errors x.1).prod (θ.errors x.2)) = _
      rw [integral_const_mul, conditional_pairScoreOperator_integral _ _
        ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hx.2.1) ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hx'.2.1)
        hx.2.2.2.1 hx'.2.2.2.1 hx.2.2.2.2.1 hx'.2.2.2.2.1]
    rw [hcond]
    have hM := regularPairDesignMeasure_integral C θ hθ k hk (fun w => ⟪c p.1 w,
      InnerProductSpace.rankOne ℝ (pairResponseVector (θ.regression w.1) (θ.regression w.2))
        (pairResponseVector (θ.regression w.1) (θ.regression w.2)) (c p.2 w)⟫)
    simp only [smul_eq_mul] at hM
    calc (k : ℝ) ^ d / 2 * (∫ x, sameLabelKernel (regularGridCell k hk) x * ⟪c p.1 x, InnerProductSpace.rankOne ℝ
            (pairResponseVector (θ.regression x.1) (θ.regression x.2)) (pairResponseVector (θ.regression x.1) (θ.regression x.2)) (c p.2 x)⟫
            ∂(designLaw θ).prod (designLaw θ))
        = (1 / 2) * ((k : ℝ) ^ d * ∫ x, sameLabelKernel (regularGridCell k hk) x * ⟪c p.1 x, InnerProductSpace.rankOne ℝ
            (pairResponseVector (θ.regression x.1) (θ.regression x.2)) (pairResponseVector (θ.regression x.1) (θ.regression x.2)) (c p.2 x)⟫
            ∂(designLaw θ).prod (designLaw θ)) := by ring
      _ = (1 / 2) * ∫ w, ⟪c p.1 w, InnerProductSpace.rankOne ℝ (pairResponseVector (θ.regression w.1) (θ.regression w.2))
            (pairResponseVector (θ.regression w.1) (θ.regression w.2)) (c p.2 w)⟫ ∂M := by rw [← hM]
      _ = _ := congrArg _ (integral_congr_ae ((boundedPairRegressionOperator_eq_ae C θ hθ k hk).mono fun w hw => by
            simp only [heq, pairPilotCoefficient, hw]))
  have hLnoise_ae : Lnoise =ᵐ[μ.prod μ] fun p => (1 / 2) * ∫ w, ⟪bar w + η p.1 w, pairNoiseOperator (bar w + η p.2 w)⟫ ∂M := by
    filter_upwards [(hGnoise.1.integrable (by norm_num)).prod_right_ae] with p hip
    dsimp [Lnoise, Gnoise, coefficientPairDenominatorKernel]
    rw [observationPair_integral_conditioning C θ hθ _ hip]
    have hcond : (∫ x : Covariate d × Covariate d, ∫ u : ℝ × ℝ,
        sameLabelKernel (regularObservationLabel k hk) ((x.1, θ.regression x.1 + u.1), (x.2, θ.regression x.2 + u.2)) *
          ⟪c p.1 (x.1, x.2), pairNoiseOperator (c p.2 (x.1, x.2))⟫
        ∂(θ.errors x.1).prod (θ.errors x.2) ∂(designLaw θ).prod (designLaw θ)) =
        ∫ x, sameLabelKernel (regularGridCell k hk) x * ⟪c p.1 x, pairNoiseOperator (c p.2 x)⟫ ∂(designLaw θ).prod (designLaw θ) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        change (∫ _u : ℝ × ℝ, sameLabelKernel (regularGridCell k hk) x * ⟪c p.1 x, pairNoiseOperator (c p.2 x)⟫
          ∂(θ.errors x.1).prod (θ.errors x.2)) = _; simp)
    rw [hcond]
    have hM := regularPairDesignMeasure_integral C θ hθ k hk (fun w => ⟪c p.1 w, pairNoiseOperator (c p.2 w)⟫)
    simp only [smul_eq_mul, heq, pairPilotCoefficient] at hM ⊢; rw [hM]; ring
  have hSmean := half_pilotMean_facts bar hp.barMeasurable hbar_M hp.noiseMeasurable hη_L2 hp.noiseCentered
    (boundedPairRegressionOperator_measurable_apply C θ hθ) (by positivity) hlam
    (boundedPairRegressionOperator_norm_le C θ) (boundedPairRegressionOperator_symmetric C θ) hp.linearTest Lscore hLscore_ae
  have hNmean := half_pilotMean_facts bar hp.barMeasurable hbar_M hp.noiseMeasurable hη_L2 hp.noiseCentered
    (pairNoiseOperator.continuous.measurable.comp (measurable_snd : Measurable (fun z : (Covariate d × Covariate d) × PairVector => z.2)))
    (by norm_num : (0 : ℝ) ≤ 2) hlam
    (fun _ => pairNoiseOperator_norm_le) (fun _ a b => by rw [← real_inner_comm (pairNoiseOperator a) b, pairNoiseOperator_inner, pairNoiseOperator_inner]; ring)
    hp.linearTest Lnoise hLnoise_ae
  have hbias_sq : (∫ p, Lscore p ∂μ.prod μ) ^ 2 ≤ ((C.densityUpper / 2) * b ^ 2) ^ 2 := by
    rw [hSmean.2.1]
    have h0 : 0 ≤ (1 / 2) * ∫ w, ⟪bar w, boundedPairRegressionOperator C θ w (bar w)⟫ ∂M :=
      mul_nonneg (by norm_num) (integral_nonneg fun w => by
        change 0 ≤ ⟪bar w, InnerProductSpace.rankOne ℝ _ _ (bar w)⟫
        rw [InnerProductSpace.inner_right_rankOne_apply, real_inner_comm (bar w)]; exact mul_self_nonneg _)
    have hOp : MemLp (fun w => boundedPairRegressionOperator C θ w (bar w)) 2 M :=
      hbar_M.of_le_mul (c := 2 * C.holderBound ^ 2 + 1)
        ((boundedPairRegressionOperator_measurable_apply C θ hθ).comp (measurable_id.prodMk hp.barMeasurable)).aestronglyMeasurable
        (Eventually.of_forall fun w => ((boundedPairRegressionOperator C θ w).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (boundedPairRegressionOperator_norm_le C θ w) (norm_nonneg _)))
    have hup := integral_mono_ae (inner_integrable_l2 hbar_M hOp) (integrable_const (b ^ 2)) (by
      filter_upwards [boundedPairRegressionOperator_eq_ae C θ hθ k hk, hresidual] with w hw hr
      rw [hw, InnerProductSpace.inner_right_rankOne_apply, real_inner_comm (bar w)]
      have hSq := pow_le_pow_left₀ (abs_nonneg _) hr 2
      rw [sq_abs] at hSq; simpa only [pow_two] using hSq)
    simp only [integral_const, smul_eq_mul] at hup
    have hle : (1 / 2) * ∫ w, ⟪bar w, boundedPairRegressionOperator C θ w (bar w)⟫ ∂M ≤ (C.densityUpper / 2) * b ^ 2 :=
      (mul_le_mul_of_nonneg_left (hup.trans (mul_le_mul_of_nonneg_right (regularPairDesignMeasure_mass_bounds C θ hθ k hk).2 (sq_nonneg b))) (by norm_num)).trans_eq (by ring)
    exact pow_le_pow_left₀ h0 hle 2
  have hfloor : 2 * (1 / 4 : ℝ) ≤ ∫ p, Lnoise p ∂μ.prod μ := by
    rw [hNmean.2.1]
    have hOp : MemLp (fun w => pairNoiseOperator (bar w)) 2 M :=
      hbar_M.of_le_mul (c := 2) (pairNoiseOperator.continuous.measurable.comp hp.barMeasurable).aestronglyMeasurable
        (Eventually.of_forall fun w => (pairNoiseOperator.le_opNorm _).trans (mul_le_mul_of_nonneg_right pairNoiseOperator_norm_le (norm_nonneg _)))
    have hlow := integral_mono_ae (integrable_const (1 : ℝ)) (inner_integrable_l2 hbar_M hOp) (hfirst.mono fun w hw => by
      dsimp only; rw [pairNoiseOperator_inner, hw]; nlinarith [sq_nonneg (bar w 1)])
    simp only [integral_const, smul_eq_mul, mul_one] at hlow
    linarith [(regularPairDesignMeasure_mass_bounds C θ hθ k hk).1]
  have hind := iIndepFun_pi (μ := fun _ : Fin m => observationLaw θ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hX := fun i : Fin m => measurePreserving_eval (fun _ : Fin m => observationLaw θ) i
  have hmGscore : Measurable (fun z : ((Fin m → Observation d) × (Fin m → Observation d)) × (Observation d × Observation d) => Gscore z.1 z.2) :=
    coefficientPairScoreKernel_measurable k hk θ.variance hmc
  have hmGnoise : Measurable (fun z : ((Fin m → Observation d) × (Fin m → Observation d)) × (Observation d × Observation d) => Gnoise z.1 z.2) :=
    coefficientPairDenominatorKernel_measurable k hk hmc
  let X : Fin m → (Fin m → Observation d) → Observation d := fun i x => x i
  have hSv := fieldPairAverage_memLp_and_centered_sq (threeBlockSize_two_le hn) X hind hX
    (regularObservationLabel k hk) (regularObservationLabel_measurable k hk) hmGscore hGscore.1
    (fun p x y hxy => by simp [Gscore, sameLabelKernel, hxy]) hkp (div_nonneg hpp hkp.le)
    (fun i => by rw [regularObservationLabel_mass C θ hθ k hk i]; exact regularGridProbability_cap C θ hθ k hk i)
    (by rw [mul_div_cancel₀ _ hkp.ne']) hSmean.1 hSmean.2.2
  have hNv := fieldPairAverage_memLp_and_centered_sq (threeBlockSize_two_le hn) X hind hX
    (regularObservationLabel k hk) (regularObservationLabel_measurable k hk) hmGnoise hGnoise.1
    (fun p x y hxy => by simp [Gnoise, coefficientPairDenominatorKernel, sameLabelKernel, hxy]) hkp (div_nonneg hpp hkp.le)
    (fun i => by rw [regularObservationLabel_mass C θ hθ k hk i]; exact regularGridProbability_cap C θ hθ k hk i)
    (by rw [mul_div_cancel₀ _ hkp.ne']) hNmean.1 hNmean.2.2
  let S := fieldPairAverage m ((k : ℝ) ^ d) Gscore X
  let D := fieldPairAverage m ((k : ℝ) ^ d) Gnoise X
  let N := fieldPairAverage m ((k : ℝ) ^ d) (coefficientPairNumeratorKernel k hk c) X
  have hNS : ∀ z, N z - θ.variance * D z = S z := fun z => by
    dsimp [N, D, S, X, fieldPairAverage, PairUStatistic.pairAverage]
    rw [mul_left_comm θ.variance, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    have hpt (w : Observation d × Observation d) : coefficientPairNumeratorKernel k hk c z.1 w - θ.variance * Gnoise z.1 w = Gscore z.1 w := by
      simp only [coefficientPairNumeratorKernel, Gnoise, coefficientPairDenominatorKernel, Gscore, pairScoreOperator,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_right, inner_smul_right]; ring
    have h1 := hpt (z.2 i, z.2 j); have h2 := hpt (z.2 j, z.2 i); rw [← h1, ← h2]; ring
  have hmS : Measurable S := fieldPairAverage_measurable m ((k : ℝ) ^ d) (G := Gscore) hmGscore X fun i => measurable_pi_apply i
  have hmD : Measurable D := fieldPairAverage_measurable m ((k : ℝ) ^ d) (G := Gnoise) hmGnoise X fun i => measurable_pi_apply i
  have hmN : Measurable N := by
    have : N = fun z => S z + θ.variance * D z := funext fun z => by linarith [hNS z]
    rw [this]; exact hmS.add (hmD.const_mul _)
  have hSv1 : MemLp S 2 ((μ.prod μ).prod μ) := hSv.1
  have hNv1 : MemLp D 2 ((μ.prod μ).prod μ) := hNv.1
  have hratio := stabilized_ratio_lintegral_mse_le ((μ.prod μ).prod μ) hmN hmD
    (show MemLp (fun z => N z - θ.variance * D z) 2 ((μ.prod μ).prod μ) by simpa only [hNS] using hSv1)
    hNv1 (by norm_num : (0 : ℝ) < 1 / 4)
    hθ.2.2.2.2.2.1 hθ.2.2.2.2.2.2.1 (C.varianceLower_pos.le.trans hθ.2.2.2.2.2.1) hfloor
  simp_rw [hNS] at hratio
  have hS_sq : (∫ z, S z ^ 2 ∂(μ.prod μ).prod μ) ≤ 2 * (∫ z, (S z - ∫ p, Lscore p ∂μ.prod μ) ^ 2 ∂(μ.prod μ).prod μ) +
      2 * (∫ p, Lscore p ∂μ.prod μ) ^ 2 := by
    have hsc := hSv1.sub (memLp_const (∫ p, Lscore p ∂μ.prod μ))
    have h := integral_mono hSv1.integrable_sq ((hsc.integrable_sq.const_mul 2).add (integrable_const (2 * (∫ p, Lscore p ∂μ.prod μ) ^ 2))) fun z => by
      dsimp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]
      nlinarith [sq_nonneg (S z - 2 * ∫ p, Lscore p ∂μ.prod μ)]
    have ha := integral_add (hsc.integrable_sq.const_mul 2) (integrable_const (2 * (∫ p, Lscore p ∂μ.prod μ) ^ 2))
    simp only [Pi.add_apply] at ha h; rw [ha, integral_const_mul] at h; simpa using h
  have hEscore : (k : ℝ) ^ d * (∫ z : ((Fin m → Observation d) × (Fin m → Observation d)) × (Observation d × Observation d),
      Gscore z.1 z.2 ^ 2 ∂(μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ))) ≤
      F ^ 2 * responseOperatorEnergyBound C * C.densityUpper :=
    ((mul_le_mul_of_nonneg_left (hGscore.2.trans (mul_le_mul_of_nonneg_left hA_score.2 (sq_nonneg F))) hkp.le).trans_eq (by field_simp))
  have hEnoise : (k : ℝ) ^ d * (∫ z : ((Fin m → Observation d) × (Fin m → Observation d)) × (Observation d × Observation d),
      Gnoise z.1 z.2 ^ 2 ∂(μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ))) ≤
      4 * F ^ 2 * C.densityUpper :=
    ((mul_le_mul_of_nonneg_left (hGnoise.2.trans (mul_le_mul_of_nonneg_left hA_noise.2 (sq_nonneg F))) hkp.le).trans_eq (by field_simp))
  have heval0 : 0 ≤ C.densityUpper / (m : ℝ) + (k : ℝ) ^ d / (2 * (m : ℝ) * (m - 1 : ℕ)) := by positivity
  have hsSq : (∫ z, S z ^ 2 ∂(μ.prod μ).prod μ) ≤
      4 * (C.densityUpper / (m : ℝ) + (k : ℝ) ^ d / (2 * (m : ℝ) * (m - 1 : ℕ))) * (F ^ 2 * responseOperatorEnergyBound C * C.densityUpper) +
      3 * lam * (2 * C.holderBound ^ 2 + 1) ^ 2 * Bbase + 2 * ((C.densityUpper / 2) * b ^ 2) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hEscore (by positivity : 0 ≤ 2 * (C.densityUpper / (m : ℝ) + (k : ℝ) ^ d / (2 * (m : ℝ) * (m - 1 : ℕ))))
    have h2 : (∫ z, (S z - ∫ p, Lscore p ∂μ.prod μ) ^ 2 ∂(μ.prod μ).prod μ) ≤
        2 * (C.densityUpper / (m : ℝ) + (k : ℝ) ^ d / (2 * (m : ℝ) * (m - 1 : ℕ))) *
          ((k : ℝ) ^ d * ∫ z : ((Fin m → Observation d) × (Fin m → Observation d)) × (Observation d × Observation d),
            Gscore z.1 z.2 ^ 2 ∂(μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ))) +
        2 * (3 / 4 * lam * (2 * C.holderBound ^ 2 + 1) ^ 2 * Bbase) := hSv.2
    nlinarith only [hS_sq, hbias_sq, h1, h2]
  have hdVar : (∫ z, (D z - ∫ p, Lnoise p ∂μ.prod μ) ^ 2 ∂(μ.prod μ).prod μ) ≤
      8 * (C.densityUpper / (m : ℝ) + (k : ℝ) ^ d / (2 * (m : ℝ) * (m - 1 : ℕ))) * (F ^ 2 * C.densityUpper) + 6 * lam * Bbase := by
    have h1 := mul_le_mul_of_nonneg_left hEnoise (by positivity : 0 ≤ 2 * (C.densityUpper / (m : ℝ) + (k : ℝ) ^ d / (2 * (m : ℝ) * (m - 1 : ℕ))))
    have h2 : (∫ z, (D z - ∫ p, Lnoise p ∂μ.prod μ) ^ 2 ∂(μ.prod μ).prod μ) ≤
        2 * (C.densityUpper / (m : ℝ) + (k : ℝ) ^ d / (2 * (m : ℝ) * (m - 1 : ℕ))) *
          ((k : ℝ) ^ d * ∫ z : ((Fin m → Observation d) × (Fin m → Observation d)) × (Observation d × Observation d),
            Gnoise z.1 z.2 ^ 2 ∂(μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ))) +
        2 * (3 / 4 * lam * 2 ^ 2 * Bbase) := hNv.2
    nlinarith only [h1, h2]
  have hnum := pair_rate_algebra_le (k := k) C hn hk hCp hW (by dsimp [Bbase]; positivity) hBbase_le hsSq hdVar
  unfold coefficientPairEstimator; rw [threeBlockEstimator_risk_eq C θ hθ]
  have hrms := ENNReal.rpow_le_rpow (hratio.trans (ENNReal.ofReal_mono hnum)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hC0 := (pairRateSquaredConstant_pos C hCp (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 4)).le
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC0 (sq_nonneg _)) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul hC0, Real.sqrt_sq (add_nonneg (sq_nonneg b) (mul_nonneg (pairFluctuationScale_nonneg n k) (by positivity)))] at hrms
  dsimp only [N, D, Gnoise, X, m, μ] at hrms
  exact hrms

theorem minimaxRMS_le_of_estimator_rms {d n : ℕ} (C : ModelConstants d)
    (T : Estimator d n) {B : ℝ≥0∞}
    (hT : ∀ θ : RegressionParameter d, Admissible C θ → meanSquaredRisk T θ ^ (1 / 2 : ℝ) ≤ B) :
    minimaxRMS C n ≤ B := by
  refine (ENNReal.rpow_le_rpow (minimaxRisk_le_worstCaseRisk C T) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  let φ := ENNReal.orderIsoRpow (1 / 2 : ℝ) (by norm_num)
  change φ (⨆ θ : {θ : RegressionParameter d // Admissible C θ}, meanSquaredRisk T θ.val) ≤ B
  rw [φ.map_iSup]; exact iSup_le fun θ => hT θ.val θ.property

end NearlyMinimax
