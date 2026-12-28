module

public import DOZZ.ShiftEquations.Gluing.CoefficientAlgebra
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.SharpMoments.PaleyZygmund
import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω ι : Type*} [MeasurableSpace Ω] {X : Ω → Distr} {P : Measure Ω} (hX : IsEquatorGFF P X)
  (γ : ℝ) {a : ℂ} {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (b : ℂ) {l : Filter ι}
  (ha : a ≠ 0)

/-- Multiplying a family converging in measure by a fixed real random variable preserves the
convergence. -/
theorem tendstoInMeasure_const_mul [IsFiniteMeasure P] {E : Ω → ℝ} (hE : Measurable E) {F : ι → Ω → ℝ} {G : Ω → ℝ} (hF : TendstoInMeasure P F l G) :
    TendstoInMeasure P (fun i ω => E ω * F i ω) l (fun ω => E ω * G ω) := by
  rw [tendstoInMeasure_iff_norm] at hF ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  let T (n : ℕ) := {ω | (n : ℝ) < |E ω|}
  have hTmeas (n : ℕ) : MeasurableSet (T n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hE)
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (by
      have h := tendsto_measure_iInter_atTop  (s := T)
        (fun n => (hTmeas n).nullMeasurableSet) (fun n m hnm ω hω =>
                       lt_of_le_of_lt (by gcongr) (show _ < |E ω| from hω)) ⟨0, measure_ne_top P _⟩
      rwa [show (⋂ n, T n) = ∅ by
          ext ω
          simp
          obtain ⟨n, hn⟩ := exists_nat_gt (|E ω|)
          exact ⟨n, fun h => (lt_asymm hn) h⟩, measure_empty] at h)) (δ / 2)
    (ENNReal.div_pos_iff.mpr ⟨hδ.ne', by simp⟩)
  let K  := (N : ℝ) + 1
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
      exact ((mul_le_mul_of_nonneg_right hnot.1 (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hnot.2 hK)).trans_eq (by field_simp)
    grind
  exact ((measure_mono hsubset).trans (measure_union_le _ _)).trans ((add_le_add (by
      refine le_trans (measure_mono fun ω hω => ?_) (hN N le_rfl)
      grind) hi).trans_eq (ENNReal.add_halves δ))

include hX hXc in
/-- **Error term.** Two families of uniformly close bounded continuous weights have regularized
chaos integrals that are close in probability, uniformly in the cutoff. -/
theorem tendstoInMeasure_regularizedGMC_integral_sub (u : ℝ → ℂ → ℝ) {v : ℂ → ℝ} (hu : ∀ r, Continuous (u r)) (hv : Continuous v) {Cu Cv : ℝ} (hub : ∀ r x, |u r x| ≤ Cu) (hvb : ∀ x, |v x| ≤ Cv) (huni : ∀ ε > 0, ∀ᶠ r in atTop, ∀ x, |u r x - v x| ≤ ε) (s : ℝ → ℝ) :
    TendstoInMeasure P (fun r ω => ∫ x, u r x ∂regularizedGMC P Xc γ (s r) ω -
      ∫ x, v x ∂regularizedGMC P Xc γ (s r) ω) atTop (fun _ => 0) := by
  set R : ℝ≥0∞ := gmcReferenceMeasure univ with hRdef
  have hRfin  := gmcReferenceMeasure_univ_ne_top
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  by_cases hτtop : τ = ⊤
  · simp_all
  have hτr  := ENNReal.toReal_pos hτ.ne' hτtop
  set η : ℝ := ε * (τ.toReal / (R.toReal + 1)) with hηdef
  have hητ : R * ENNReal.ofReal (η / ε) ≤ τ := by
    rw [hηdef, mul_div_cancel_left₀ _ hε.ne']
    calc _
        = ENNReal.ofReal (R.toReal * (τ.toReal / (R.toReal + 1))) := by
          simp_all
      _ ≤ ENNReal.ofReal τ.toReal := by
          apply ENNReal.ofReal_le_ofReal
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          linarith
      _ = τ := ENNReal.ofReal_toReal hτtop
  filter_upwards [huni η (by positivity)] with r hr
  set μ : Ω → Measure ℂ :=  regularizedGMC P Xc γ _  with hμ
  have hmass : Measurable fun ω => μ ω univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp
      (regularizedGMC_measurable γ _ hX hXc)
  have hsub : {ω | ε ≤ ‖ ∫ x, u r x ∂μ ω - ∫ x, v x ∂μ ω  - 0‖} ⊆
      {ω | ¬ IsFiniteMeasure (μ ω)} ∪ {ω | ENNReal.ofReal (ε / η) ≤ μ ω univ} := by
    intro ω hω
    by_cases hF : IsFiniteMeasure (μ ω)
    · right
      have hiu : Integrable (u r) (μ ω) := Integrable.of_bound (by fun_prop) Cu
        (ae_of_all _ fun x => by simp_all)
      have hiv : Integrable v (μ ω) := Integrable.of_bound hv.aestronglyMeasurable Cv
        (ae_of_all _ fun x => by simp_all)
      have hD : |∫ x, u r x ∂μ ω - ∫ x, v x ∂μ ω| ≤ η * (μ ω univ).toReal := by
        rw [← integral_sub hiu hiv]
        exact (abs_integral_le_integral_abs.trans (integral_mono (by fun_prop) (integrable_const η) hr)).trans_eq (by simp [mul_comm, measureReal_def])
      have hω' : ε ≤ |∫ x, u r x ∂μ ω - ∫ x, v x ∂μ ω| := by
        simp_all
      change ENNReal.ofReal _ ≤ _
      rw [ENNReal.ofReal_le_iff_le_toReal (by simp), div_le_iff₀ (by positivity)]
      linarith
    grind
  exact (((measure_mono hsub).trans (measure_union_le ..)).trans_eq (by rw [ae_iff.mp (regularizedGMC_finite_ae P X hX Xc hXc γ (s r)), zero_add])).trans (((meas_ge_le_lintegral_div hmass.aemeasurable
(by positivity) ENNReal.ofReal_ne_top).trans_eq (by
rw [hμ, regularizedGMC_lintegral_eq_reference γ hX hXc (s r) MeasurableSet.univ, ← hRdef, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos
(by positivity), inv_div])).trans hητ)

/-- Circle averages of the repinning potential. -/
def repinPotentialAvg (a b : ℂ) (s : ℝ) (x : ℂ) : ℝ :=
  ∫ u, repinPotential a b u ∂circleMeasure x s

include ha in
theorem continuous_repinPotentialAvg {s : ℝ} :
    Continuous (repinPotentialAvg a b s) := by
  have _ := circleMeasure_isProbability 0 s
  have hc := continuous_repinPotential b ha
  refine (LipschitzWith.of_dist_le_mul (K := ⟨‖a‖⁻¹ + 1, by positivity⟩) fun x x' => ?_).continuous
  have hrep : ∀ y, repinPotentialAvg .. = _ :=
    fun y => by
      unfold repinPotentialAvg
      rw [show circleMeasure y s = (circleMeasure 0 s).map (fun u => u + y) by
          have h := circleMeasure_map_affine y one_ne_zero 0 s
          simp_all, integral_map (by fun_prop) hc.aestronglyMeasurable]
  have hint y : Integrable (fun u => repinPotential a b (u + y)) (circleMeasure 0 s) := by
         obtain ⟨B, hB⟩ := exists_abs_repinPotential_le b ha
         exact Integrable.of_bound (by fun_prop)
           B (ae_of_all _ fun u => by simp_all)
  rw [Real.dist_eq, hrep, hrep, ← integral_sub (hint x) (hint x'), dist_eq_norm]
  calc |∫ u, (repinPotential a b (u + x) - repinPotential a b (u + x')) ∂circleMeasure 0 s| ≤ ∫ _u, (‖a‖⁻¹ + 1) * ‖x - x'‖ ∂circleMeasure 0 s := abs_integral_le_integral_abs.trans (by
          refine integral_mono (by fun_prop) (integrable_const _) fun u => ?_
          have := abs_repinPotential_sub_le a b ha (u + x) (u + x')
          simp_all)
    _ = (‖a‖⁻¹ + 1) * ‖x - x'‖ := by simp

/-- A constant family converges in measure to its constant. -/
theorem tendstoInMeasure_zero_const : TendstoInMeasure P (fun _ _ => (0 : ℝ)) l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp
  grind [measure_empty, tendsto_const_nhds]

include hX hXc ha

/-- **The repinned chaos is the GMC of the repinned field.** -/
theorem isGMCOf_repinChaos {M : Ω → Measure ℂ} (hMfin : ∀ ω, IsFiniteMeasure (M ω)) (hconv : ∀ f : BoundedContinuousFunction ℂ ℝ, TendstoInMeasure P
      (fun r ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) atTop (fun ω => ∫ x, f x ∂M ω)) :
    IsGMCOf P (repinField X (fun ω => Xc ω b (-Real.log ‖a‖)) a b) γ
      (repinChaos M (fun ω => Xc ω b (-Real.log ‖a‖)) a b γ
        (∫ ω, Xc ω b (-Real.log ‖a‖) ^ 2 ∂P)) := by
  have _ := hX.1
  set L : Ω → ℝ := fun ω => Xc ω b _ with hLdef
  set VL : ℝ := ∫ ω, L ω ^ 2 ∂P with hVL
  have hLmeas : Measurable L :=
    (hXc.1 _).comp (measurable_id.prodMk measurable_const)
  refine ⟨fun ω => (by
      obtain ⟨C, hC⟩ := exists_abs_repinPotential_le  b ha
      unfold repinChaos
      have : IsFiniteMeasure ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (-γ * L ω -
          γ ^ 2 / 2 * VL + γ ^ 2 * repinPotential a b x) * repinWeight a b x)) := by
        refine isFiniteMeasure_withDensity_ofReal (HasFiniteIntegral.of_bounded (C :=
          Real.exp (|-γ * L ω - γ ^ 2 / 2 * VL| + γ ^ 2 * C) *
            ((‖a‖ + ‖b‖ + 1) ^ (4 : ℝ) / ‖a‖ ^ 2)) (ae_of_all _ fun x => ?_))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
          (repinWeight_pos  b ha x).le)]
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) (repinWeight_le  b ha x)
          (repinWeight_pos  b ha x).le (by positivity)
        have h1 := le_abs_self (-γ * L ω - γ ^ 2 / 2 * VL)
        have h2 : _ ≤ γ ^ 2 * C :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC x)) (sq_nonneg γ)
        linarith
      infer_instance), repinCircle Xc L a b,
    isCircleAverage_repinField P X Xc a b hX hXc ha, fun f => ?_⟩
  obtain ⟨B, hB⟩ := exists_abs_repinPotential_le (a := a) b ha
  set W : ℝ := (‖a‖ + ‖b‖ + 1) ^ (4 : ℝ) / ‖a‖ ^ 2 with hW
  set E : Ω → ℝ := fun ω => Real.exp (-γ * L ω - γ ^ 2 / 2 * VL) with hE
  have hK s x : ∫ ω', _ * L ω' ∂P = repinPotentialAvg a b s x := isCircleAverage_covariance (P := P) (X := X) (Xc := Xc) hX x hXc s b _
  set u : ℝ → ℂ → ℝ := fun r x => f (affineInv a b x) *
    Real.exp (γ ^ 2 * repinPotentialAvg a b (r - Real.log ‖a‖) x) * repinWeight a b x with hu
  set v : ℂ → ℝ := fun x => f (affineInv a b x) *
    Real.exp (γ ^ 2 * repinPotential a b x) * repinWeight a b x with hv
  have hid : ∀ r ω, ∫ y, f y ∂regularizedGMC P _ γ r ω =
      E ω * ∫ x, u r x ∂regularizedGMC P Xc γ (r - Real.log ‖a‖) ω := fun r ω => by
    rw [show ∫ y, f y ∂regularizedGMC P _ γ r ω = Real.exp (-γ * L ω - γ ^ 2 / 2 * ∫ ω', L ω' ^ 2 ∂P) * ∫ x, f (affineInv a b x) * Real.exp (γ ^ 2 * ∫ ω', Xc ω' x (r - Real.log ‖a‖) * L ω' ∂P) * repinWeight a b x ∂regularizedGMC P Xc γ _ ω by
        rw [integral_regularizedGMC_eq γ r ω P (measurable_repinCircle Xc L hXc.1 hLmeas a b r),
          integral_regularizedGMC_eq (Xc := Xc) γ _ ω P (hXc.1 _)]
        have hcv : ∀ G : ℂ → ℝ, ∫ x, G x = ‖a‖ ^ 2 * ∫ y, G _ := fun G => by
          rw [affinePush_integral_comp a b ha G]
          field_simp
        conv_rhs => rw [hcv, ← mul_assoc, ← integral_const_mul]
        congr 1
        funext y
        simp only [repinCircle]
        rw [integral_sub_sq_eq (hXc.2.1 _ _) (hXc.right.left b _)]
        unfold repinWeight
        rw [affineInv_affine (a := a) b ha y]
        have hp1 : 0 < normPlus (a * y + b) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (normPlus_pos _) _
        set V := ∫ ω', Xc ω' _ _ ^ 2 ∂P
        set C := ∫ ω', Xc ω' _ _ * L ω' ∂P
        set VL := ∫ ω', L ω' ^ 2 ∂P
        rw [show γ * (Xc ω _ _ - L ω) - γ ^ 2 / 2 * (V - 2 * C + VL) =
             -γ * L ω - γ ^ 2 / 2 * VL  + (γ * Xc ω _ _ - γ ^ 2 / 2 * V) +
              γ ^ 2 * C by ring, Real.exp_add, Real.exp_add]
        field_simp]
    grind
  have hlim ω : _ = E ω * ∫ x, v x ∂_ := integral_repinChaos (a := a) b ha γ ω M L VL f.continuous
  have hwb : ∀ x, |_| ≤ W := fun x => by
    rw [abs_of_pos (repinWeight_pos (a := a) b ha x)]
    apply repinWeight_le <;> assumption
  have hexpb : ∀ t, _ ≤ B → |Real.exp (_ * t)| ≤ Real.exp (γ ^ 2 * B) := fun t ht => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self t).trans ht)
      (sq_nonneg γ))
  have hfb : ∀ y, |f y| ≤ ‖f‖ := fun y => by
    rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm y
  have hcont_fi : Continuous fun x => f _ :=
    f.continuous.comp (continuous_affineInv (a := a) b)
  have hv_cont : Continuous v := (hcont_fi.mul ((continuous_const.mul
    (continuous_repinPotential (a := a) b ha)).rexp)).mul (continuous_repinWeight (a := a) b ha)
  have hbound : ∀ (t : ℝ) (x : ℂ), |t| ≤ B →
      |f (affineInv a b x) * Real.exp (γ ^ 2 * t) * repinWeight a b x| ≤
        ‖f‖ * Real.exp (γ ^ 2 * B) * W := fun t x ht => by
    rw [abs_mul, abs_mul]
    bound
  have hv_bd x : |v x| ≤ _ := hbound _ x (hB x)
  have hshift : Tendsto (fun r  => r - Real.log ‖a‖) atTop atTop :=
    tendsto_atTop_atTop.2 fun c => ⟨c + Real.log _, fun r hr => by linarith⟩
  set V : BoundedContinuousFunction ℂ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup v
    hv_cont _ (fun x => by rw [Real.norm_eq_abs]; exact hv_bd x) with hVdef
  have h4 := tendstoInMeasure_const_mul (E := E) (by fun_prop) (tendstoInMeasure_sub (P := P) _ _ ((hconv V).comp hshift) (tendstoInMeasure_sub (P := P) _ _ (tendstoInMeasure_zero_const (P := P) (l := atTop)) (tendstoInMeasure_regularizedGMC_integral_sub (P := P) (X := X) (Xc := Xc) (v := v) hX γ hXc u (fun r => (hcont_fi.mul ((continuous_const.mul
                                                                                                                                                                                                                                                                               (continuous_repinPotentialAvg (a := a) b ha)).rexp)).mul (continuous_repinWeight (a := a) b ha)) hv_cont (fun r x =>
                                                                                                                                                                                                                                      hbound _ x (by
      have _ := circleMeasure_isProbability x ((r - Real.log ‖a‖) : ℝ)
      exact (abs_integral_le_integral_abs.trans (integral_mono (show Integrable _ _ by
          have _ := circleMeasure_isProbability x ((r - Real.log ‖a‖) : ℝ)
          obtain ⟨B, hB⟩ := exists_abs_repinPotential_le (a := a) b ha
          exact Integrable.of_bound (continuous_repinPotential (a := a) b ha).aestronglyMeasurable B
            (ae_of_all _ fun u => by simp_all)).abs (integrable_const B)
    hB)).trans_eq (by simp))) hv_bd (by
                                                                                                                                                                                                                                            intro ε hε
                                                                                                                                                                                                                                            filter_upwards [hshift.eventually ((show ∀ ε > 0, ∀ᶠ s in atTop, ∀ x, |Real.exp (γ ^ 2 * repinPotentialAvg a b s x) - Real.exp (γ ^ 2 * repinPotential a b x)| ≤ ε by
                                                                                                                                                                                                                                                intro ε hε
                                                                                                                                                                                                                                                obtain ⟨B, hB⟩ := exists_abs_repinPotential_le (a := a) b ha
                                                                                                                                                                                                                                                set κ := γ ^ 2 + 1 with hκ
                                                                                                                                                                                                                                                have hκpos : 0 < κ := by positivity
                                                                                                                                                                                                                                                set A := Real.exp (γ ^ 2 * B) with hA
                                                                                                                                                                                                                                                have hA0 : 0 < A := Real.exp_pos _
                                                                                                                                                                                                                                                set δ := min (1 / κ) (ε / (2 * κ * A)) with hδ
                                                                                                                                                                                                                                                have hu := tendstoUniformly_repinPotential (a := a) b ha
                                                                                                                                                                                                                                                rw [Metric.tendstoUniformly_iff] at hu
                                                                                                                                                                                                                                                filter_upwards [hu δ (lt_min (by positivity) (by positivity))] with s hs x
                                                                                                                                                                                                                                                have hdist : |repinPotentialAvg a b s x - repinPotential a b x| < δ := by
                                                                                                                                                                                                                                                  have := hs x
                                                                                                                                                                                                                                                  rw [Real.dist_eq, abs_sub_comm] at this
                                                                                                                                                                                                                                                  assumption
                                                                                                                                                                                                                                                have hsmall : |γ ^ 2 * (repinPotentialAvg a b s x - repinPotential a b x)| ≤ 1 := by
                                                                                                                                                                                                                                                  rw [abs_mul, abs_of_nonneg (sq_nonneg γ)]
                                                                                                                                                                                                                                                  exact (mul_le_mul (by linarith) hdist.le (abs_nonneg _) hκpos.le).trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hκpos.le).trans_eq (by field_simp))
                                                                                                                                                                                                                                                have hexp := Real.abs_exp_sub_one_le hsmall
                                                                                                                                                                                                                                                have hcB  :=
                                                                                                                                                                                                                                                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB x)) (sq_nonneg γ))
                                                                                                                                                                                                                                                rw [show γ ^ 2 * repinPotentialAvg a b s x =
                                                                                                                                                                                                                                                    γ ^ 2 * repinPotential a b x + γ ^ 2 * (repinPotentialAvg a b s x - repinPotential a b x)
                                                                                                                                                                                                                                                  by ring, Real.exp_add, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
                                                                                                                                                                                                                                                calc Real.exp _ *
                                                                                                                                                                                                                                                      |Real.exp _ - 1| ≤ A * (2 * (κ * δ)) := (mul_le_mul hcB hexp (abs_nonneg _) (Real.exp_pos _).le).trans (by
                                                                                                                                                                                                                                                        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ two_pos.le) hA0.le
                                                                                                                                                                                                                                                        rw [abs_mul, abs_of_nonneg (sq_nonneg γ)]
                                                                                                                                                                                                                                                        bound)
                                                                                                                                                                                                                                                  _ ≤ ε := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                                                                                                                                                                                                                                                        (mul_le_mul_of_nonneg_left (min_le_right _ _) hκpos.le) two_pos.le) hA0.le).trans_eq (by field_simp))
                                                                                                                                                                                                                                              (ε / (‖f‖ * W + 1)) (div_pos hε (by positivity)))] with r hr x
                                                                                                                                                                                                                                            have hx := hr x
                                                                                                                                                                                                                                            rw [show u r x - v x = f _ * repinWeight a b x *
                                                                                                                                                                                                                                                (Real.exp _ -
                                                                                                                                                                                                                                                  Real.exp (γ ^ 2 * repinPotential a b x)) by ring,
                                                                                                                                                                                                                                              abs_mul, abs_mul]
                                                                                                                                                                                                                                            exact (mul_le_mul (mul_le_mul (hfb _) (hwb x) (abs_nonneg _) (norm_nonneg _)) hx
                                                                                                                                                                                                                                                    (abs_nonneg _) (by positivity)).trans (by
                                                                                                                                                                                                                                                    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                                                                                                                                                                                                                                                    nlinarith)) fun r => r - Real.log ‖a‖)))
  simp_all

end DOZZ.Proofs
