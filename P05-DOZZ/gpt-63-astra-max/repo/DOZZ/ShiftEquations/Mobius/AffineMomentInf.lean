/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.KahaneLimitFieldNegativePower
public import DOZZ.ShiftEquations.Mobius.RepinField

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# The repinned chaos is the GMC of the repinned field

The regularized chaos of the repinned circle averages is, sample by sample, a tilt of the
regularized chaos of `X` at the shifted cutoff (`integral_regularizedGMC_repinCircle`). The tilt
weights converge uniformly to those of the repinned chaos, the regularized total masses have
bounded expectation, and the regularized chaos of `X` converges to `M` in probability against
bounded continuous tests. Hence the repinned regularized chaos converges to the repinned chaos.
-/

/-- Multiplying a family converging in measure by a fixed real random variable preserves the
convergence. -/
theorem tendstoInMeasure_const_mul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {l : Filter ι} (E : Ω → ℝ) (hE : Measurable E) {F : ι → Ω → ℝ}
    {G : Ω → ℝ} (hF : TendstoInMeasure P F l G) :
    TendstoInMeasure P (fun i ω => E ω * F i ω) l (fun ω => E ω * G ω) := by
  rw [tendstoInMeasure_iff_norm] at hF ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  let T : ℕ → Set Ω := fun n => {ω | n < |E ω|}
  have hTmeas (n : ℕ) : MeasurableSet (T n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hE)
  have hTinter : (⋂ n, T n) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt |E ω|
    exact ⟨n, (lt_asymm hn)⟩
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := T)
      (fun n => (hTmeas n).nullMeasurableSet) (fun n m hnm ω hω =>
        lt_of_le_of_lt (by exact_mod_cast hnm) (show m < |E ω| from hω)) ⟨0, measure_ne_top P _⟩
    rwa [hTinter, measure_empty] at h)) (δ / 2)
    (ENNReal.div_pos_iff.mpr ⟨hδ.ne', by simp⟩)
  let K := (N : ℝ) + 1
  have hK : 0 < K := by positivity
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hF (ε / K) (div_pos hε hK))) (δ / 2)
    (ENNReal.div_pos_iff.mpr ⟨hδ.ne', by simp⟩)] with i hi
  have hsubset : {ω | ε ≤ ‖E ω * F i ω - E ω * G ω‖} ⊆
      {ω | K < |E ω|} ∪ {ω | ε / K ≤ ‖F i ω - G ω‖} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hnot
    have : ‖E ω * F i ω - E ω * G ω‖ < ε := by
      rw [← mul_sub, norm_mul, Real.norm_eq_abs]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hnot.1 (norm_nonneg _)) ?_
      refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left hnot.2 hK) ?_
      field_simp
    exact (not_le.mpr this) hω
  refine le_trans (measure_mono hsubset) ?_
  refine le_trans (measure_union_le _ _) ?_
  exact le_of_le_of_eq (add_le_add (by
    refine le_trans (measure_mono fun ω (hω : K < |E ω|) => ?_) (hN N le_rfl)
    show (N : ℝ) < |E ω|
    linarith) hi) (ENNReal.add_halves δ)

/-- **Error term.** Two families of uniformly close bounded continuous weights have regularized
chaos integrals that are close in probability, uniformly in the cutoff. -/
theorem tendstoInMeasure_regularizedGMC_integral_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc) (γ : ℝ) (u : ℝ → ℂ → ℝ) (v : ℂ → ℝ)
    (hu : ∀ r, Continuous (u r)) (hv : Continuous v) (Cu Cv : ℝ)
    (hub : ∀ r x, |u r x| ≤ Cu) (hvb : ∀ x, |v x| ≤ Cv)
    (huni : ∀ ε > 0, ∀ᶠ r in atTop, ∀ x, |u r x - v x| ≤ ε) (s : ℝ → ℝ) :
    TendstoInMeasure P (fun r ω => ∫ x, u r x ∂regularizedGMC P Xc γ (s r) ω -
      ∫ x, v x ∂regularizedGMC P Xc γ (s r) ω) atTop (fun _ => 0) := by
  have _ := hX.1
  set R : ℝ≥0∞ := gmcReferenceMeasure univ with hRdef
  have hRfin : R ≠ ⊤ := gmcReferenceMeasure_univ_ne_top
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  by_cases hτtop : τ = ⊤
  · exact Eventually.of_forall fun r => hτtop ▸ le_top
  have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ.ne' hτtop
  set η : ℝ := ε * (τ.toReal / (R.toReal + 1)) with hηdef
  have hη : 0 < η := by positivity
  filter_upwards [huni η hη] with r hr
  set μ : Ω → Measure ℂ := fun ω => regularizedGMC P Xc γ (s r) ω with hμ
  have hfin := regularizedGMC_finite_ae P X hX Xc hXc γ (s r)
  have hmass : Measurable fun ω => μ ω univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp
      (regularizedGMC_measurable P X hX Xc hXc γ (s r))
  have hsub : {ω | ε ≤ ‖(∫ x, u r x ∂μ ω - ∫ x, v x ∂μ ω) - 0‖} ⊆
      {ω | ¬ IsFiniteMeasure (μ ω)} ∪ {ω | ENNReal.ofReal (ε / η) ≤ μ ω univ} := by
    intro ω hω
    by_cases hF : IsFiniteMeasure (μ ω)
    · right
      have hiu : Integrable (u r) (μ ω) := Integrable.of_bound (hu r).aestronglyMeasurable Cu
        (ae_of_all _ fun x => by exact hub r x)
      have hiv : Integrable v (μ ω) := Integrable.of_bound hv.aestronglyMeasurable Cv
        (ae_of_all _ fun x => by exact hvb x)
      have hD : |∫ x, u r x ∂μ ω - ∫ x, v x ∂μ ω| ≤ η * (μ ω univ).toReal := by
        rw [← integral_sub hiu hiv]
        refine le_trans abs_integral_le_integral_abs ?_
        refine le_of_le_of_eq (integral_mono (hiu.sub hiv).abs (integrable_const η) hr) ?_
        rw [integral_const, smul_eq_mul, mul_comm, measureReal_def]
      have hm : μ ω univ ≠ ⊤ := measure_ne_top _ _
      have hω' : ε ≤ |∫ x, u r x ∂μ ω - ∫ x, v x ∂μ ω| := by
        simpa using hω
      change _ ≤ μ ω univ
      rw [ENNReal.ofReal_le_iff_le_toReal hm, div_le_iff₀ hη]
      linarith
    · left
      exact hF
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_union_le _ _) ?_
  rw [show P {ω | ¬ IsFiniteMeasure (μ ω)} = 0 from ae_iff.mp hfin, zero_add]
  refine le_trans (meas_ge_le_lintegral_div hmass.aemeasurable
    (ENNReal.ofReal_pos.mpr (div_pos hε hη)).ne' ENNReal.ofReal_ne_top) ?_
  rw [hμ, regularizedGMC_lintegral_eq_reference P X hX Xc hXc γ _ univ
    MeasurableSet.univ, ← hRdef, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos
    (div_pos hε hη), inv_div]
  rw [hηdef, mul_div_cancel_left₀ _ hε.ne']
  refine le_of_eq_of_le (b := ENNReal.ofReal (R.toReal * (τ.toReal / (R.toReal + 1)))) ?_ ?_
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hRfin]
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_toReal hτtop)
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-- Circle averages of the repinning potential. -/
def repinPotentialAvg (a b : ℂ) (s : ℝ) (x : ℂ) : ℝ :=
  ∫ u, repinPotential a b u ∂circleMeasure x s

theorem abs_repinPotentialAvg_le (a b : ℂ) (ha : a ≠ 0) {B : ℝ}
    (hB : ∀ x, |repinPotential a b x| ≤ B) (s : ℝ) (x : ℂ) :
    |repinPotentialAvg a b s x| ≤ B := by
  have integrable_repinPotential_circle : Integrable (repinPotential a b) (circleMeasure x s) := by
    have _ := circleMeasure_isProbability x s
    obtain ⟨B, hB⟩ := exists_abs_repinPotential_le a b ha
    exact Integrable.of_bound (continuous_repinPotential a b ha).aestronglyMeasurable B
      (ae_of_all _ fun u => hB u)
  have _ := circleMeasure_isProbability x s
  refine le_trans abs_integral_le_integral_abs ?_
  refine le_of_le_of_eq (integral_mono (integrable_repinPotential_circle).abs (integrable_const B)
    hB) ?_
  simp

theorem continuous_repinPotentialAvg (a b : ℂ) (ha : a ≠ 0) (s : ℝ) :
    Continuous (repinPotentialAvg a b s) := by
  have _ := circleMeasure_isProbability 0 s
  have hc := continuous_repinPotential a b ha
  refine (LipschitzWith.of_dist_le_mul (K := ⟨‖a‖⁻¹ + 1, (by positivity)⟩) fun x x' => ?_).continuous
  have hrep : ∀ y, repinPotentialAvg a b s y = ∫ u, repinPotential a b (u + y) ∂circleMeasure 0 s :=
    fun y => by
      unfold repinPotentialAvg
      rw [show circleMeasure y s = (circleMeasure 0 s).map (· + y) by
          have h := circleMeasure_map_affine 1 y one_ne_zero 0 s
          simp only [one_mul, mul_zero, zero_add, norm_one, Real.log_one, sub_zero] at h
          exact h.symm, integral_map (by fun_prop) hc.aestronglyMeasurable]
  have hint : ∀ y, Integrable (fun u => repinPotential a b (u + y)) (circleMeasure 0 s) :=
    fun y => by
      obtain ⟨B, hB⟩ := exists_abs_repinPotential_le a b ha
      exact Integrable.of_bound (hc.comp (continuous_id.add continuous_const)).aestronglyMeasurable
        B (ae_of_all _ fun u => hB _)
  rw [Real.dist_eq, hrep, hrep, ← integral_sub (hint x) (hint x'), dist_eq_norm]
  calc |∫ u, (repinPotential a b (u + x) - repinPotential a b (u + x')) ∂circleMeasure 0 s|
      ≤ ∫ u, |repinPotential a b (u + x) - repinPotential a b (u + x')| ∂circleMeasure 0 s :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _u, (‖a‖⁻¹ + 1) * ‖x - x'‖ ∂circleMeasure 0 s := by
        refine integral_mono ((hint x).sub (hint x')).abs (integrable_const _) fun u => ?_
        have := abs_repinPotential_sub_le a b ha (u + x) (u + x')
        rwa [show u + x - (u + x') = x - x' by ring] at this
    _ = (‖a‖⁻¹ + 1) * ‖x - x'‖ := by simp

/-- The exponential tilt weights converge uniformly. -/
theorem eventually_abs_exp_repinPotentialAvg_sub_le (a b : ℂ) (ha : a ≠ 0) (γ : ℝ) :
    ∀ ε > 0, ∀ᶠ s in atTop, ∀ x, |Real.exp (γ ^ 2 * repinPotentialAvg a b s x) -
      Real.exp (γ ^ 2 * repinPotential a b x)| ≤ ε := by
  intro ε hε
  obtain ⟨B, hB⟩ := exists_abs_repinPotential_le a b ha
  set κ := γ ^ 2 + 1 with hκ
  have hκpos : 0 < κ := by positivity
  set A := Real.exp (γ ^ 2 * B) with hA
  have hA0 : 0 < A := Real.exp_pos _
  set δ := min (1 / κ) (ε / (2 * κ * A)) with hδ
  have hu := tendstoUniformly_repinPotential a b ha
  rw [Metric.tendstoUniformly_iff] at hu
  filter_upwards [hu δ (lt_min (by positivity) (by positivity))] with s hs x
  have hdist : |repinPotentialAvg a b s x - repinPotential a b x| < δ := by
    have := hs x
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this
  conv_lhs => rhs; lhs; rhs; equals γ ^ 2 * repinPotential a b x + γ ^ 2 * (repinPotentialAvg a b s x - repinPotential a b x) =>
    ring
  rw [Real.exp_add, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine le_trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB x)) (sq_nonneg γ))) (Real.abs_exp_sub_one_le ?_) (abs_nonneg _) (Real.exp_pos _).le) ?_
  · rw [abs_mul, abs_of_nonneg (sq_nonneg γ)]
    trans κ * δ
    · exact mul_le_mul (by linarith) hdist.le (abs_nonneg _) hκpos.le
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (min_le_left _ _) hκpos.le) ?_
    field_simp
  trans A * (2 * (κ * δ))
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ two_pos.le) hA0.le
    rw [abs_mul, abs_of_nonneg (sq_nonneg γ)]
    bound
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hκpos.le) two_pos.le) hA0.le) ?_
  field_simp

/-- A constant family converges in measure to its constant. -/
theorem tendstoInMeasure_zero_const {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (l : Filter ι) : TendstoInMeasure P (fun (_ : ι) (_ : Ω) => (0 : ℝ)) l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp only [sub_self, norm_zero]
  have : {x : Ω | ε ≤ 0} = ∅ := by
    ext x
    simpa using hε
  simp only [this, measure_empty]
  exact tendsto_const_nhds

/-- **The repinned chaos is the GMC of the repinned field.** -/
theorem isGMCOf_repinChaos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (M : Ω → Measure ℂ) (hMfin : ∀ ω, IsFiniteMeasure (M ω))
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (hconv : ∀ f : BoundedContinuousFunction ℂ ℝ, TendstoInMeasure P
      (fun r ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) atTop (fun ω => ∫ x, f x ∂M ω))
    (a b : ℂ) (ha : a ≠ 0) :
    IsGMCOf P (repinField X (fun ω => Xc ω b (-Real.log ‖a‖)) a b) γ
      (repinChaos M (Xc · b (-Real.log ‖a‖)) a b γ
        (∫ ω, Xc ω b (-Real.log ‖a‖) ^ 2 ∂P)) := by
  have _ := hX.1
  set L : Ω → ℝ := (Xc · b (-Real.log ‖a‖)) with hLdef
  set VL : ℝ := ∫ ω, L ω ^ 2 ∂P with hVL
  have hLmeas : Measurable L :=
    (hXc.1 (-Real.log ‖a‖)).comp (measurable_id.prodMk measurable_const)
  refine ⟨fun ω => isFiniteMeasure_repinChaos M L a b ha γ VL ω, repinCircle Xc L a b,
    isCircleAverage_repinField P X Xc a b hX hXc ha, fun f => ?_⟩
  obtain ⟨B, hB⟩ := exists_abs_repinPotential_le a b ha
  set W : ℝ := (‖a‖ + ‖b‖ + 1) ^ (4 : ℝ) / ‖a‖ ^ 2 with hW
  set E : Ω → ℝ := fun ω => Real.exp (-γ * L ω - γ ^ 2 / 2 * VL) with hE
  have hEmeas : Measurable E :=
    Real.measurable_exp.comp ((hLmeas.const_mul (-γ)).sub measurable_const)
  have hK : ∀ s x, ∫ ω', Xc ω' x s * L ω' ∂P = repinPotentialAvg a b s x := fun s x =>
    isCircleAverage_covariance P X hX Xc hXc x b s (-Real.log ‖a‖)
  set u : ℝ → ℂ → ℝ := fun r x => f (affineInv a b x) *
    Real.exp (γ ^ 2 * repinPotentialAvg a b (r - Real.log ‖a‖) x) * repinWeight a b x with hu
  set v : ℂ → ℝ := fun x => f (affineInv a b x) *
    Real.exp (γ ^ 2 * repinPotential a b x) * repinWeight a b x with hv
  have hid : ∀ r ω, ∫ y, f y ∂regularizedGMC P (repinCircle Xc L a b) γ r ω =
      E ω * ∫ x, u r x ∂regularizedGMC P Xc γ (r - Real.log ‖a‖) ω := fun r ω => by
    /- **The repinned regularized chaos, sample by sample.** Integrating against the regularized
chaos of the repinned circle averages is integrating against the regularized chaos of `X` at
the shifted cutoff, after the change of variables `x = ψ y` and a tilt. -/
    have integral_regularizedGMC_repinCircle (hL2 : MemLp L 2 P) (a b : ℂ) (ha : a ≠ 0) (γ r : ℝ)
        (ω : Ω) (f : ℂ → ℝ) :
        ∫ y, f y ∂regularizedGMC P (repinCircle Xc L a b) γ r ω =
          Real.exp (-γ * L ω - γ ^ 2 / 2 * ∫ ω', L ω' ^ 2 ∂P) *
            ∫ x, f (affineInv a b x) *
              Real.exp (γ ^ 2 * ∫ ω', Xc ω' x (r - Real.log ‖a‖) * L ω' ∂P) * repinWeight a b x
              ∂regularizedGMC P Xc γ (r - Real.log ‖a‖) ω := by
      rw [integral_regularizedGMC_eq P _ γ r (measurable_repinCircle Xc L hXc.1 hLmeas a b r) ω,
        integral_regularizedGMC_eq P Xc γ _ (hXc.1 _) ω]
      have hcv : ∀ G : ℂ → ℝ, ∫ x, G x = ‖a‖ ^ 2 * ∫ y, G (a * y + b) := fun G => by
        rw [affinePush_integral_comp a b ha G]
        field_simp
      conv_rhs => rw [hcv, ← mul_assoc, ← integral_const_mul]
      congr 1
      funext y
      simp only [repinCircle, integral_sub_sq_eq (hXc.2.1 _ _) hL2]
      unfold repinWeight
      rw [affineInv_affine a b ha y]
      have hp1 : 0 < normPlus (a * y + b) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (normPlus_pos' _) _
      set V := ∫ ω', Xc ω' (a * y + b) (r - Real.log ‖a‖) ^ 2 ∂P
      set C := ∫ ω', Xc ω' (a * y + b) (r - Real.log ‖a‖) * L ω' ∂P
      set VL := ∫ ω', L ω' ^ 2 ∂P
      conv_lhs => lhs; lhs; rhs; equals (-γ * L ω - γ ^ 2 / 2 * VL) + (γ * Xc ω (a * y + b) (r - Real.log ‖a‖) - γ ^ 2 / 2 * V) +
        γ ^ 2 * C =>
        ring
      rw [Real.exp_add, Real.exp_add]
      field_simp
    rw [integral_regularizedGMC_repinCircle (hXc.2.1 b _) a b ha γ
      r ω f]
    simp_rw [hK]
    rfl
  have hlim : ∀ ω, ∫ y, f y ∂repinChaos M L a b γ VL ω = E ω * ∫ x, v x ∂M ω := (integral_repinChaos M L a b ha γ VL · f.continuous)
  have hWnn : 0 ≤ W := by positivity
  have hwb : ∀ x, |repinWeight a b x| ≤ W := fun x => by
    rw [abs_of_pos (repinWeight_pos a b ha x)]
    exact repinWeight_le a b ha x
  have hexpb : ∀ t, |t| ≤ B → |Real.exp (γ ^ 2 * t)| ≤ Real.exp (γ ^ 2 * B) := fun t ht => by
    simpa using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self t).trans ht)
      (sq_nonneg γ))
  have hfb : ∀ y, |f y| ≤ ‖f‖ := fun y => by
    exact f.norm_coe_le_norm y
  have hcont_fi : Continuous fun x => f (affineInv a b x) :=
    f.continuous.comp (continuous_affineInv a b)
  have hv_cont : Continuous v := (hcont_fi.mul (continuous_const.mul
    (continuous_repinPotential a b ha)).rexp).mul (continuous_repinWeight a b ha)
  have hu_cont : ∀ r, Continuous (u r) := fun r => (hcont_fi.mul (continuous_const.mul
    (continuous_repinPotentialAvg a b ha _)).rexp).mul (continuous_repinWeight a b ha)
  have hbound : ∀ (t : ℝ) (x : ℂ), |t| ≤ B →
      |f (affineInv a b x) * Real.exp (γ ^ 2 * t) * repinWeight a b x| ≤
        ‖f‖ * Real.exp (γ ^ 2 * B) * W := fun t x ht => by
    rw [abs_mul, abs_mul]
    bound
  have hv_bd : ∀ x, |v x| ≤ ‖f‖ * Real.exp (γ ^ 2 * B) * W := fun x => hbound _ x (hB x)
  have hu_bd : ∀ r x, |u r x| ≤ ‖f‖ * Real.exp (γ ^ 2 * B) * W := fun r x =>
    hbound _ x (abs_repinPotentialAvg_le a b ha hB _ x)
  have hshift : Tendsto (· - Real.log ‖a‖) atTop atTop :=
    tendsto_atTop_atTop.2 fun c => ⟨c + Real.log ‖a‖, fun r hr => by linarith⟩
  have huni : ∀ ε > 0, ∀ᶠ r in atTop, ∀ x, |u r x - v x| ≤ ε := by
    intro ε hε
    have hfW : 0 < ‖f‖ * W + 1 := by positivity
    filter_upwards [hshift.eventually (eventually_abs_exp_repinPotentialAvg_sub_le a b ha γ
      _ (div_pos hε hfW))] with r hr x
    have hx := hr x
    conv_lhs => rhs; equals f (affineInv a b x) * repinWeight a b x *
      (Real.exp (γ ^ 2 * repinPotentialAvg a b (r - Real.log ‖a‖) x) -
        Real.exp (γ ^ 2 * repinPotential a b x)) =>
      ring
    rw [abs_mul, abs_mul]
    refine le_trans (mul_le_mul (mul_le_mul (hfb _) (hwb x) (abs_nonneg _) (norm_nonneg _)) hx
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) hWnn)) ?_
    rw [mul_div_assoc', div_le_iff₀ hfW]
    linarith
  set V : BoundedContinuousFunction ℂ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup v
    hv_cont _ (fun x => by exact hv_bd x) with hVdef
  have h1 : TendstoInMeasure P (fun r ω => ∫ x, v x ∂regularizedGMC P Xc γ
      (r - Real.log ‖a‖) ω) atTop (fun ω => ∫ x, v x ∂M ω) := (hconv V).comp hshift
  have h2 := tendstoInMeasure_regularizedGMC_integral_sub P X hX Xc hXc γ u v hu_cont hv_cont
    _ _ hu_bd hv_bd huni (fun r => r - Real.log ‖a‖)
  have h2' := tendstoInMeasure_sub P _ _ _ _ (tendstoInMeasure_zero_const P atTop) h2
  have h3 := tendstoInMeasure_sub P _ _ _ _ h1 h2'
  have h4 := tendstoInMeasure_const_mul E hEmeas h3
  refine (h4.congr_left fun r => ae_of_all _ fun ω => ?_).congr_right (ae_of_all _ fun ω => ?_)
  · rw [hid r ω]
    ring
  · change _ = ∫ x, f x ∂repinChaos M L a b γ VL ω
    rw [hlim ω]
    ring

/-!
# Coulomb moments under affine maps

For `ψ(y) = a y + b` with `a ≠ 0` and the zero-mode exponent `s = (∑ αₖ - 2Q)/γ`,
`E[I_{ψz}^{-s}] = |a|^{γ S s / 2} E[I_z^{-s}]`, `S = ∑ αₖ`.

The repinned model `(X̂, M̂)` has the law of `(X, M)` (law transport), and the Coulomb mass of `M̂`
at the roots `z` is `e^{-γL - γ² Var L/2}` times a deterministic reweighting of `M`. A
Cameron–Martin tilt by `γ s L` removes the random factor, and the deterministic identities
`c(ψy) = d(y) + κ`, `w(ψy) = e^{4d(y)}`, `Var L = 2κ` and `γ² + 4 = 2γQ` turn the reweighted mass
into the Coulomb mass at the roots `ψ z`, up to the constant `|a|^{γS/2} e^{γ²(1+s)κ}`.
-/

/-- The background ratio through the affine map is the exponential of the defect. -/
theorem repinWeight_affine (a b : ℂ) (ha : a ≠ 0) (y : ℂ) :
    repinWeight a b (a * y + b) = Real.exp (4 * affineDefect a b y) := by
  have hy := normPlus_pos' y
  have hψ := normPlus_pos' (a * y + b)
  unfold repinWeight affineDefect
  rw [affineInv_affine a b ha y]
  conv_rhs => rhs; equals Real.log (normPlus (a * y + b) ^ 4 / (normPlus y ^ 4 * ‖a‖ ^ 2)) =>
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [Real.exp_log (by positivity), Real.rpow_neg hy.le, Real.rpow_neg hψ.le]
  norm_cast
  field_simp

/-- **The Coulomb weight through an affine map**, away from the roots. -/
theorem coulombWeight_affine {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (a b : ℂ)
    (ha : a ≠ 0) {y : ℂ} (hyz : ∀ k, y ≠ z k) :
    coulombWeight γ α (fun k => a * z k + b) 0 (a * y + b) =
      ENNReal.ofReal (Real.exp (γ * (∑ k, α k) * (affineDefect a b y - Real.log ‖a‖ / 2))) *
        coulombWeight γ α z 0 y := by
  have hy := normPlus_pos' y
  have hψ := normPlus_pos' (a * y + b)
  set t : ℝ := normPlus (a * y + b) / (‖a‖ * normPlus y) with htdef
  have ht : 0 < t := by positivity
  have hfac : ∀ k, normPlus (a * y + b) / ‖a * y + b - (a * z k + b)‖ =
      t * (normPlus y / ‖y - z k‖) := fun k => by
    have hk := norm_pos_iff.mpr (sub_ne_zero.mpr (hyz k))
    conv_lhs => rhs; rhs; equals a * (y - z k) => ring
    rw [norm_mul, htdef]
    field_simp
  unfold coulombWeight
  simp only [ENNReal.rpow_eq_pow, mul_zero, ENNReal.rpow_zero, mul_one]
  simp_rw [hfac, ENNReal.ofReal_mul ht.le]
  rw [Finset.prod_congr rfl fun k _ => ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top _, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_congr rfl fun k _ => ENNReal.ofReal_rpow_of_pos ht,
    ← ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.rpow_pos_of_pos ht _).le,
    ← Real.rpow_sum_of_pos ht, ← Finset.mul_sum, Real.rpow_def_of_pos ht, show Real.log t = affineDefect a b y - Real.log ‖a‖ / 2 by
    unfold affineDefect
    rw [htdef, Real.log_div hψ.ne' (by positivity), Real.log_mul (norm_pos_iff.mpr ha).ne' hy.ne']
    ring]
  ring_nf

theorem affine_affineInv (a b : ℂ) (ha : a ≠ 0) (x : ℂ) : a * affineInv a b x + b = x := by
  unfold affineInv
  field_simp
  ring

/-- Gaussian `L²` limits of test evaluations are closed under scaling. -/
theorem IsGaussianL2Limit.const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distr} {L : Ω → ℝ} (hL : IsGaussianL2Limit P X L) (c : ℝ) :
    IsGaussianL2Limit P X (fun ω => c * L ω) := by
  obtain ⟨hLm, f, hf⟩ := hL
  refine ⟨hLm.const_mul c, (c • f ·), ?_⟩
  have h : ∀ n, (fun ω => c * L ω - X ω (c • f n)) = fun ω => c • (L ω - X ω (f n)) :=
    fun n => by
      funext ω
      rw [map_smul, smul_eq_mul, smul_eq_mul]
      ring
  simp_rw [h]
  have heq : ∀ n, eLpNorm (fun ω => c • (L ω - X ω (f n))) 2 P =
      ‖c‖ₑ * eLpNorm (fun ω => L ω - X ω (f n)) 2 P := fun n =>
    eLpNorm_const_smul c _ 2 P
  simp_rw [heq]
  simpa using ENNReal.Tendsto.const_mul hf (Or.inr enorm_ne_top)

/-!
# Coulomb moments under affine maps, with a charge at infinity

The affine moment identity of `AffineMoment` extended to Coulomb masses with a charge `αinf`
at infinity. Through `ψ(y) = a y + b` the background factor `|x|_+^{γ αinf}` picks up
`exp (γ αinf (d(y) + log|a|/2))`, so the defect exponent becomes `γ (∑αₖ + αinf)` and the
zero-mode exponent is `s = (∑αₖ + αinf - 2Q)/γ`. The same repinning, law transport and
Cameron–Martin tilt give `E[I_{ψz}^{-s}] = |a|^{γ (∑αₖ - αinf) s/2} E[I_z^{-s}]`; in particular
translations preserve the moments.
-/

/-- The zero-mode exponent `(∑αₖ + αinf - 2Q)/γ` with a charge at infinity. -/
def infSExp {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (αinf : ℝ) : ℝ :=
  ((∑ k, α k) + αinf - 2 * Q γ) / γ

/-- The charge at infinity contributes the extra factor `|x|_+^{γ αinf}`. -/
private theorem coulombWeight_inf_eq {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf : ℝ) (x : ℂ) :
    coulombWeight γ α z αinf x =
      coulombWeight γ α z 0 x * ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * αinf) := by
  unfold coulombWeight
  simp

/-- A power of the background weight through the affine map picks up the defect. -/
private theorem rpow_normPlus_affine (a b : ℂ) (y : ℂ) (e : ℝ) :
    ENNReal.rpow (ENNReal.ofReal (normPlus (a * y + b))) e =
      ENNReal.ofReal (Real.exp (e * (affineDefect a b y + Real.log ‖a‖ / 2))) *
        ENNReal.rpow (ENNReal.ofReal (normPlus y)) e := by
  have hy := normPlus_pos' y
  have hψ := normPlus_pos' (a * y + b)
  simp only [ENNReal.rpow_eq_pow]
  conv_lhs => arg 1; arg 1; equals Real.exp (affineDefect a b y + Real.log ‖a‖ / 2) * normPlus y =>
    conv_rhs => lhs; rhs; equals Real.log (normPlus (a * y + b) / normPlus y) =>
      rw [Real.log_div hψ.ne' hy.ne']
      unfold affineDefect
      ring
    rw [Real.exp_log (by positivity)]
    field_simp
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm e]

/-- **The Coulomb weight with a charge at infinity through an affine map**, off the roots. -/
theorem coulombWeight_affine_inf {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ)
    (a b : ℂ) (ha : a ≠ 0) {y : ℂ} (hyz : ∀ k, y ≠ z k) :
    coulombWeight γ α (a * z · + b) αinf (a * y + b) =
      ENNReal.ofReal (Real.exp (γ * ((∑ k, α k) + αinf) * affineDefect a b y -
        γ * ((∑ k, α k) - αinf) * (Real.log ‖a‖ / 2))) * coulombWeight γ α z αinf y := by
  rw [coulombWeight_inf_eq, coulombWeight_inf_eq γ α z αinf y,
    coulombWeight_affine γ α z a b ha hyz, rpow_normPlus_affine a b y (γ * αinf)]
  conv_rhs => lhs; equals ENNReal.ofReal (Real.exp (γ * (∑ k, α k) * (affineDefect a b y - Real.log ‖a‖ / 2))) *
    ENNReal.ofReal (Real.exp (γ * αinf * (affineDefect a b y + Real.log ‖a‖ / 2))) =>
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  ring

/-- The Coulomb mass of the repinned chaos is a tilted reweighting of `M`. -/
theorem lintegral_coulombWeight_repinChaos_inf {Ω : Type*} (M : Ω → Measure ℂ) (L : Ω → ℝ)
    (a b : ℂ) (ha : a ≠ 0) (γ V : ℝ) (ω : Ω) {N : ℕ} (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf : ℝ) :
    ∫⁻ x, coulombWeight γ α z αinf x ∂repinChaos M L a b γ V ω =
      ENNReal.ofReal (Real.exp (-γ * L ω - γ ^ 2 / 2 * V)) *
        ∫⁻ x, coulombWeight γ α z αinf (affineInv a b x) *
          ENNReal.ofReal (Real.exp (γ ^ 2 * repinPotential a b x) * repinWeight a b x) ∂M ω := by
  have hc := continuous_repinPotential a b ha
  have hw := continuous_repinWeight a b ha
  unfold repinChaos
  have hcw : Measurable fun x => coulombWeight γ α z αinf (affineInv a b x) :=
    (measurable_coulombWeight γ α z αinf).comp (continuous_affineInv a b).measurable
  rw [lintegral_map (measurable_coulombWeight γ α z αinf) (continuous_affineInv a b).measurable,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hcw,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  rw [Real.exp_add, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

/-- **The reweighting identity with a charge at infinity.** -/
theorem coulombWeight_repin_identity_inf {N : ℕ} (γ : ℝ) (hγ : 0 < γ) (α : Fin N → ℝ)
    (z : Fin N → ℂ) (αinf : ℝ) (a b : ℂ) (ha : a ≠ 0) {x : ℂ} (hx : ∀ k, x ≠ a * z k + b) :
    coulombWeight γ α z αinf (affineInv a b x) *
        ENNReal.ofReal (Real.exp (γ ^ 2 * (1 + infSExp γ α αinf) * repinPotential a b x) *
          repinWeight a b x) =
      ENNReal.ofReal (‖a‖ ^ (γ * ((∑ k, α k) - αinf) / 2) *
        Real.exp (γ ^ 2 * (1 + infSExp γ α αinf) * repinKappa a b)) *
        coulombWeight γ α (a * z · + b) αinf x := by
  set y := affineInv a b x with hydef
  have hxy := (affine_affineInv a b ha x).symm
  have hexp : γ ^ 2 * (1 + infSExp γ α αinf) + 4 = γ * ((∑ k, α k) + αinf) := by
    unfold infSExp Q
    field_simp
    ring
  rw [hxy, coulombWeight_affine_inf γ α z αinf a b ha (fun k h => hx k (by rw [hxy, h])), repinPotential_affine a b ha y,
    repinWeight_affine a b ha y, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_comm (ENNReal.ofReal _) (coulombWeight _ _ _ _ _)]
  congr 2
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr ha), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  linear_combination (affineDefect a b y) * hexp

/-- **Coulomb moments with a charge at infinity under affine maps**:
`E[I_{ψz}^{-s}] = |a|^{γ (∑αₖ - αinf) s/2} E[I_z^{-s}]`, `s = (∑αₖ + αinf - 2Q)/γ`. -/
theorem coulombMass_affine_moment_inf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {N : ℕ} (α : Fin N → ℝ) (z : Fin N → ℂ)
    (αinf : ℝ) (a b : ℂ) (ha : a ≠ 0) :
    ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α (a * z · + b) αinf)
        (-infSExp γ α αinf) ∂P =
      ENNReal.ofReal (‖a‖ ^ (γ * ((∑ k, α k) - αinf) * infSExp γ α αinf / 2)) *
        ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) (-infSExp γ α αinf) ∂P := by
  have _ := hX.1
  obtain ⟨hMfin, Xc, hXc, hconv⟩ := id hM
  set s := infSExp γ α αinf with hs
  set S := ∑ k, α k with hS
  set L : Ω → ℝ := (Xc · b (-Real.log ‖a‖)) with hLdef
  set VL : ℝ := ∫ ω, L ω ^ 2 ∂P with hVLdef
  set κ := repinKappa a b with hκ
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hLmeas : Measurable L :=
    (hXc.1 (-Real.log ‖a‖)).comp (measurable_id.prodMk measurable_const)
  have hVL : VL = 2 * κ := by
    have h := isCircleAverage_covariance P X hX Xc hXc b b (-Real.log ‖a‖) (-Real.log ‖a‖)
    rw [repin_selfEnergy a b ha] at h
    rw [hVLdef, ← h]
    simp only [gaussianCovariance, pow_two]
    rfl
  set J : Measure ℂ → ℝ≥0∞ := fun μ => ∫⁻ x, coulombWeight γ α z αinf (affineInv a b x) *
    ENNReal.ofReal (Real.exp (γ ^ 2 * repinPotential a b x) * repinWeight a b x) ∂μ with hJ
  have hcw : Measurable fun x => coulombWeight γ α z αinf (affineInv a b x) :=
    (measurable_coulombWeight γ α z αinf).comp (continuous_affineInv a b).measurable
  have hc := continuous_repinPotential a b ha
  have hw := continuous_repinWeight a b ha
  have hJmeas : Measurable J :=
    Measure.measurable_lintegral (hcw.mul (ENNReal.measurable_ofReal.comp (by fun_prop)))
  -- Step 1: the repinned model has the law of the original one
  have hlaw := equatorGFF_GMC_law_transport P X hX P (repinField X L a b)
    (isEquatorGFF_repinField P X Xc a b hX hXc ha) γ hγ hγ2 M hM (repinChaos M L a b γ VL)
    (isGMCOf_repinChaos P X hX γ M hMfin Xc hXc hconv a b ha)
    (fun _ μ => ENNReal.rpow (∫⁻ x, coulombWeight γ α z αinf x ∂μ) (-s))
    (by
      simpa using ((Measure.measurable_lintegral (measurable_coulombWeight γ α z αinf)).comp
        measurable_snd).pow_const _)
  -- Step 2: the repinned mass is a random multiple of `J M`
  have h2 : ∀ ω, ENNReal.rpow (∫⁻ x, coulombWeight γ α z αinf x ∂repinChaos M L a b γ VL ω) (-s) =
      ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
        (ENNReal.ofReal (Real.exp (γ * s * L ω)) * ENNReal.rpow (J (M ω)) (-s)) := by
    intro ω
    rw [lintegral_coulombWeight_repinChaos_inf M L a b ha γ VL ω α z αinf, ENNReal.rpow_eq_pow, inversionMoment_mul_rpow
          (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.rpow_eq_pow]
    congr 3
    ring
  -- Step 3: the Cameron–Martin tilt by `γ s L`
  set L2 : Ω → ℝ := (γ * s * L ·) with hL2def
  have hL2 : IsGaussianL2Limit P X L2 :=
    IsGaussianL2Limit.const_mul (isCircleAverage_isGaussianL2Limit P X hX Xc hXc b
      (-Real.log ‖a‖)) (γ * s)
  obtain ⟨B, hB⟩ := exists_abs_repinPotential_le a b ha
  set c2 : BoundedContinuousFunction ℂ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (γ * s * repinPotential a b ·) (continuous_const.mul hc) _
    (fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      bound) with hc2def
  have hc2x : ∀ x, c2 x = γ * s * repinPotential a b x := fun x => rfl
  have hK : ∀ r x, gaussianCovariance P (fun ω => Xc ω x r) L2 =
      γ * s * repinPotentialAvg a b r x := by
    intro r x
    have h := isCircleAverage_covariance P X hX Xc hXc x b r (-Real.log ‖a‖)
    simp only [gaussianCovariance] at h ⊢
    rw [show repinPotentialAvg a b r x =
        ∫ u, ∫ v, gffKernel u v ∂circleMeasure b (-Real.log ‖a‖) ∂circleMeasure x r from rfl,
      ← h, ← integral_const_mul]
    congr 1
    funext ω
    ring
  have hc2 : TendstoUniformly (fun (r : ℝ) (x : ℂ) =>
      gaussianCovariance P (fun ω => Xc ω x r) L2) c2 atTop := by
    simp_rw [hK]
    have hu := tendstoUniformly_repinPotential a b ha
    rw [Metric.tendstoUniformly_iff] at hu ⊢
    intro ε hε
    have hpos : 0 < |γ * s| + 1 := by positivity
    filter_upwards [hu _ (div_pos hε hpos)] with r hr x
    have h1 := hr x
    rw [Real.dist_eq] at h1 ⊢
    rw [hc2x, ← mul_sub, abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)) ?_
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    linarith
  have hH : Measurable fun q : (TestFn → ℝ) × Measure ℂ => ENNReal.rpow (J q.2) (-s) := by
    simpa using (hJmeas.comp measurable_snd).pow_const _
  have htilt := equatorGFF_GMC_tilt P X hX γ hγ hγ2 M hM Xc hXc L2 hL2 c2 hc2
    (fun _ μ => ENNReal.rpow (J μ) (-s)) hH
  -- Step 4: the tilted reweighted mass is a constant multiple of the Coulomb mass at `ψ z`
  set K : ℝ := ‖a‖ ^ (γ * (S - αinf) / 2) * Real.exp (γ ^ 2 * (1 + s) * κ) with hKdef
  have hKpos : 0 < K := by positivity
  have h4 : ∀ᵐ ω ∂P, J ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ * c2 x))) =
      ENNReal.ofReal K * coulombMass γ (M ω) α (a * z · + b) αinf := by
    have hatoms : ∀ᵐ ω ∂P, ∀ k, M ω {a * z k + b} = 0 :=
      ae_all_iff.2 fun k => gmc_atomless_of_isGMCOf P X hX γ hγ hγ2 M hM _
    filter_upwards [hatoms] with ω hω
    have hD : Measurable fun x => ENNReal.ofReal (Real.exp (γ * c2 x)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul c2.continuous.measurable))
    have hI : Measurable fun x => coulombWeight γ α z αinf (affineInv a b x) *
        ENNReal.ofReal (Real.exp (γ ^ 2 * repinPotential a b x) * repinWeight a b x) :=
      hcw.mul (ENNReal.measurable_ofReal.comp (by fun_prop))
    simp only [hJ, lintegral_withDensity_eq_lintegral_mul _ hD hI,
      coulombMass_eq_lintegral_coulombWeight, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    have hnull : M ω (⋃ k, {a * z k + b}) = 0 := measure_iUnion_null hω
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    have hxk : ∀ k, x ≠ a * z k + b := fun k h => hx (Set.mem_iUnion.2 ⟨k, h⟩)
    rw [hKdef, ← coulombWeight_repin_identity_inf γ hγ α z αinf a b ha hxk]
    simp only [Pi.mul_apply, hc2x]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
    congr 4
    ring
  -- Step 5: collect the constants
  have hfac : ∀ ω, ENNReal.ofReal (Real.exp (γ * s * L ω)) =
      ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
        ENNReal.ofReal (Real.exp (L2 ω - gaussianVariance P L2 / 2)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show gaussianVariance P L2 = (γ * s) ^ 2 * VL by
      simp [gaussianVariance, gaussianCovariance, hL2def, hVLdef, ← integral_const_mul]
      congr 1
      funext ω
      ring]
    congr 2
    ring
  calc ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α (a * z · + b) αinf) (-s) ∂P
      = (ENNReal.ofReal (‖a‖ ^ (γ * (S - αinf) * s / 2)) *
          (ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
            (ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
              ENNReal.rpow (ENNReal.ofReal K) (-s)))) *
          ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α (a * z · + b) αinf) (-s) ∂P := by
        conv_rhs => arg 1; equals 1 =>
          rw [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos hKpos,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hapos _).le, ← ENNReal.ofReal_one]
          congr 1
          rw [Real.rpow_def_of_pos hapos, Real.rpow_def_of_pos hKpos, hKdef,
            Real.log_mul (Real.rpow_pos_of_pos hapos _).ne' (Real.exp_pos _).ne',
            Real.log_rpow hapos, Real.log_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
            Real.exp_eq_one_iff, hVL]
          ring
        rw [one_mul]
    _ = ENNReal.ofReal (‖a‖ ^ (γ * (S - αinf) * s / 2)) *
          ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) (-s) ∂P := by
        conv_rhs => arg 2; equals ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
          (ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
            (ENNReal.rpow (ENNReal.ofReal K) (-s) *
              ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α (a * z · + b) αinf) (-s) ∂P)) =>
          calc ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) (-s) ∂P
              = ∫⁻ ω, ENNReal.rpow (∫⁻ x, coulombWeight γ α z αinf x ∂repinChaos M L a b γ VL ω) (-s)
                  ∂P := hlaw
            _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
                  (ENNReal.ofReal (Real.exp (γ * s * L ω)) * ENNReal.rpow (J (M ω)) (-s)) ∂P := by
                simp_rw [h2]
            _ = ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
                  (ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
                    ∫⁻ ω, ENNReal.ofReal (Real.exp (L2 ω - gaussianVariance P L2 / 2)) *
                      ENNReal.rpow (J (M ω)) (-s) ∂P) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                congr 1
                simp_rw [hfac, mul_assoc]
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            _ = _ := by
                rw [htilt]
                congr 2
                have hne : (ENNReal.ofReal K).rpow (-s) ≠ ⊤ := by
                  rw [ENNReal.rpow_eq_pow]
                  exact ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hKpos).ne'
                    ENNReal.ofReal_ne_top
                rw [← lintegral_const_mul' _ _ hne]
                apply lintegral_congr_ae
                filter_upwards [h4] with ω hω
                rw [hω, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow,
                  inversionMoment_mul_rpow (ENNReal.ofReal_pos.mpr hKpos).ne' ENNReal.ofReal_ne_top]
        ring

end DOZZ.Proofs
