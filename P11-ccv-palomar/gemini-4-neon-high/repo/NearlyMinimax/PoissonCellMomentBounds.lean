module

public import NearlyMinimax.FairCellSigns
public import NearlyMinimax.FiniteSigmaProbability
public import NearlyMinimax.EvenCellPairs
public import NearlyMinimax.FactorialSeriesTail
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable

theorem polynomial_count_factor_le (k r : ℕ) : (k : ℝ) ^ r ≤ ((2 : ℝ) ^ r) ^ k := by
  have hk : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  simpa only [← pow_mul, Nat.mul_comm] using pow_le_pow_left₀ (Nat.cast_nonneg k) hk r

abbrev partitionFieldFiber (H : Type*) (n : ℕ) := (Fin n → H) × ((Fin n → Fin 2) → Fin 2)
abbrev partitionFieldMark (H : Type*) := Σ n : ℕ, partitionFieldFiber H n
abbrev CellMomentQuadruple (j : ℕ) := {q : Fin 4 → Fin j // Function.Injective q}

theorem cellMomentQuadruple_card_le (j : ℕ) : Fintype.card (CellMomentQuadruple j) ≤ j ^ 4 := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_subtype_le fun q : Fin 4 → Fin j => Function.Injective q

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

def partitionFieldFiberLaw (μ : Measure H) (n : ℕ) : Measure (partitionFieldFiber H n) :=
  (Measure.pi fun _ : Fin n => μ).prod (cellSignLaw (Fin n → Fin 2))

instance partitionFieldFiberLaw_probability (μ : Measure H) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (partitionFieldFiberLaw μ n) := by unfold partitionFieldFiberLaw; infer_instance

def poissonCellFieldLaw (μ : Measure H) (r : ℝ≥0) : Measure (partitionFieldMark H) :=
  Measure.sum fun n => ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / n.factorial) •
    (partitionFieldFiberLaw μ n).map (Sigma.mk n)

instance poissonCellFieldLaw_probability (μ : Measure H) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    IsProbabilityMeasure (poissonCellFieldLaw μ r) := by
  constructor
  simp only [poissonCellFieldLaw, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul]
  have hm (n : ℕ) : (partitionFieldFiberLaw μ n).map (Sigma.mk n) Set.univ = 1 := by
    rw [Measure.map_apply (measurable_sigma_mk_actual n) MeasurableSet.univ]; simp
  simp_rw [hm, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hasSum_one_poissonMeasure r).summable,
    (hasSum_one_poissonMeasure r).tsum_eq]; simp

theorem poissonCellFieldLaw_measurable (μ : Measure H) : Measurable (poissonCellFieldLaw μ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [poissonCellFieldLaw, Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul]
  exact Measurable.ennreal_tsum fun n => (ENNReal.measurable_ofReal.comp
    (((measurable_coe_nnreal_real.neg.exp).mul (measurable_coe_nnreal_real.pow_const n)).div_const _)).mul_const _

instance partitionFieldMark_standardBorel [StandardBorelSpace H] :
    StandardBorelSpace (partitionFieldMark H) := sigma_standardBorel_actual

def partitionFieldPattern (ρ : H → X → Fin 2) {n : ℕ} (h : Fin n → H) (x : X) : Fin n → Fin 2 := fun i => ρ (h i) x
def partitionFieldFiberValue (ρ : H → X → Fin 2) {n : ℕ} (z : partitionFieldFiber H n) (x : X) : ℝ :=
  fairSignValue (z.2 (partitionFieldPattern ρ z.1 x))
def poissonCellFieldValue (ρ : H → X → Fin 2) (z : partitionFieldMark H) (x : X) : ℝ :=
  partitionFieldFiberValue ρ z.2 x

theorem poissonCellFieldValue_abs (ρ : H → X → Fin 2) (z : partitionFieldMark H) (x : X) :
    |poissonCellFieldValue ρ z x| = 1 := fairSignValue_abs _

private theorem partitionFieldPattern_measurable (ρ : H → X → Fin 2) (hρ : Measurable (Function.uncurry ρ)) (n : ℕ) :
    Measurable (fun z : (Fin n → H) × X => partitionFieldPattern ρ z.1 z.2) :=
  Measurable.of_eval fun i => by
    have he : Measurable (fun z : (Fin n → H) × X => (z.1 i, z.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact hρ.comp he

private theorem partitionFieldFiberValue_measurable (ρ : H → X → Fin 2) (hρ : Measurable (Function.uncurry ρ)) (n : ℕ) :
    Measurable (fun z : partitionFieldFiber H n × X => partitionFieldFiberValue ρ z.1 z.2) := by
  have hp : Measurable (fun z : partitionFieldFiber H n × X => partitionFieldPattern ρ z.1.1 z.2) :=
    (partitionFieldPattern_measurable ρ hρ n).comp (measurable_fst.fst.prodMk measurable_snd)
  refine (Measurable.of_discrete : Measurable fairSignValue).comp fun s hs => ?_
  have he : (fun z : partitionFieldFiber H n × X => z.1.2 (partitionFieldPattern ρ z.1.1 z.2)) ⁻¹' s =
      ⋃ i, ((fun z : partitionFieldFiber H n × X => partitionFieldPattern ρ z.1.1 z.2) ⁻¹' {i}) ∩
        ((fun z : partitionFieldFiber H n × X => z.1.2 i) ⁻¹' s) := by ext z; simp
  rw [he]; exact MeasurableSet.iUnion fun i => (hp (measurableSet_singleton i)).inter ((measurable_fst.snd.eval) hs)

private theorem poissonCellFieldValue_measurable_fixed (ρ : H → X → Fin 2) (hρ : Measurable (Function.uncurry ρ)) (x : X) :
    Measurable (fun z : partitionFieldMark H => poissonCellFieldValue ρ z x) :=
  measurable_sigma_of_fibers _ fun n => (partitionFieldFiberValue_measurable ρ hρ n).comp (measurable_id.prodMk measurable_const)

theorem poissonCellFieldValue_measurable [StandardBorelSpace H] [StandardBorelSpace X]
    (ρ : H → X → Fin 2) (hρ : Measurable (Function.uncurry ρ)) :
    Measurable (fun z : partitionFieldMark H × X => poissonCellFieldValue ρ z.1 z.2) := by
  letI : TopologicalSpace H := (upgradeStandardBorel H).toTopologicalSpace
  letI : BorelSpace H := (upgradeStandardBorel H).toBorelSpace
  letI : TopologicalSpace X := (upgradeStandardBorel X).toTopologicalSpace
  letI : BorelSpace X := (upgradeStandardBorel X).toBorelSpace
  letI : BorelSpace (partitionFieldMark H) := sigma_borelSpace_actual
  letI : BorelSpace (Σ n : ℕ, partitionFieldFiber H n × X) := sigma_borelSpace_actual
  exact (measurable_sigma_of_fibers (fun z : Σ n : ℕ, partitionFieldFiber H n × X => partitionFieldFiberValue ρ z.2.1 z.2.2)
    (partitionFieldFiberValue_measurable ρ hρ)).comp Homeomorph.sigmaProdDistrib.measurable

private theorem poissonCellField_integral_series (μ : Measure H) [IsProbabilityMeasure μ]
    (r : ℝ≥0) (f : partitionFieldMark H → ℝ) (hf : Measurable f) (hfbound : ∀ z, |f z| ≤ 1) :
    (∫ z, f z ∂poissonCellFieldLaw μ r) =
      ∑' n, (Real.exp (-r) * (r : ℝ) ^ n / n.factorial) * ∫ z, f ⟨n, z⟩ ∂partitionFieldFiberLaw μ n := by
  have hi : Integrable f (poissonCellFieldLaw μ r) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hfbound z)
  rw [poissonCellFieldLaw, integral_sum_measure hi]
  refine tsum_congr fun n => ?_
  rw [integral_smul_measure, integral_map (measurable_sigma_mk_actual n).aemeasurable hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal (show 0 ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial by positivity), smul_eq_mul]

private theorem poisson_weighted_power_hasSum (r : ℝ≥0) (p : ℝ) :
    HasSum (fun n : ℕ => (Real.exp (-r) * (r : ℝ) ^ n / n.factorial) * p ^ n) (Real.exp (-(r : ℝ) * (1 - p))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * p)).mul_left (Real.exp (-(r : ℝ))) using 1
  · ext n; rw [mul_pow]; ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]; congr 1; ring

def partitionSameProbability (μ : Measure H) (ρ : H → X → Fin 2) (x y : X) : ℝ :=
  ∫ h, if ρ h x = ρ h y then (1 : ℝ) else 0 ∂μ

theorem poissonCellField_covariance (μ : Measure H) [IsProbabilityMeasure μ]
    (r : ℝ≥0) (ρ : H → X → Fin 2) (hρ : Measurable (Function.uncurry ρ)) (x y : X) :
    (∫ z, poissonCellFieldValue ρ z x * poissonCellFieldValue ρ z y ∂poissonCellFieldLaw μ r) =
      Real.exp (-(r : ℝ) * (1 - partitionSameProbability μ ρ x y)) := by
  rw [poissonCellField_integral_series μ r (fun z => poissonCellFieldValue ρ z x * poissonCellFieldValue ρ z y)
    ((poissonCellFieldValue_measurable_fixed ρ hρ x).mul (poissonCellFieldValue_measurable_fixed ρ hρ y))
    fun z => by simp only [abs_mul, poissonCellFieldValue_abs, mul_one, le_rfl]]
  have hfib (n : ℕ) : (∫ z, partitionFieldFiberValue ρ z x * partitionFieldFiberValue ρ z y ∂partitionFieldFiberLaw μ n) =
      partitionSameProbability μ ρ x y ^ n := by
    have hm : Measurable (fun z : partitionFieldFiber H n => partitionFieldFiberValue ρ z x * partitionFieldFiberValue ρ z y) :=
      ((partitionFieldFiberValue_measurable ρ hρ n).comp (measurable_id.prodMk measurable_const)).mul
        ((partitionFieldFiberValue_measurable ρ hρ n).comp (measurable_id.prodMk measurable_const))
    have hi : Integrable _ (partitionFieldFiberLaw μ n) := Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by simp only [Real.norm_eq_abs, abs_mul, partitionFieldFiberValue, fairSignValue_abs, mul_one, le_rfl])
    rw [partitionFieldFiberLaw, integral_prod _ hi]; simp only [partitionFieldFiberValue, cellSign_covariance]
    have he (h : Fin n → H) : (if partitionFieldPattern ρ h x = partitionFieldPattern ρ h y then (1 : ℝ) else 0) =
        ∏ i : Fin n, if ρ (h i) x = ρ (h i) y then (1 : ℝ) else 0 := by
      rw [Fintype.prod_boole]; simp only [partitionFieldPattern, funext_iff]; split_ifs <;> rfl
    simp_rw [he]; rw [integral_fintype_prod_eq_pow (fun h => if ρ h x = ρ h y then (1 : ℝ) else 0)]; simp only [Fintype.card_fin, partitionSameProbability]
  simp only [poissonCellFieldValue, hfib]
  exact (poisson_weighted_power_hasSum r (partitionSameProbability μ ρ x y)).tsum_eq

theorem poissonCellField_product_moment_abs_le_two_pairs
    (μ : Measure H) [IsProbabilityMeasure μ] (r : ℝ≥0)
    (ρ : H → X → Fin 2) (hρ : Measurable (Function.uncurry ρ))
    (j : ℕ) (hj : 4 ≤ j) (U : Fin j → X) :
    |∫ z, ∏ l, poissonCellFieldValue ρ z (U l) ∂poissonCellFieldLaw μ r| ≤
      ∑ q : CellMomentQuadruple j, Real.exp (-(r : ℝ) / 2 *
        ((1 - partitionSameProbability μ ρ (U (q.val 0)) (U (q.val 1))) +
          (1 - partitionSameProbability μ ρ (U (q.val 2)) (U (q.val 3))))) := by
  let same (a b : X) (h : H) : ℝ := if ρ h a = ρ h b then 1 else 0
  have hm_same (a b : X) : Measurable (same a b) := Measurable.ite
    (measurableSet_eq_fun (hρ.comp (measurable_id.prodMk measurable_const)) (hρ.comp (measurable_id.prodMk measurable_const)))
    measurable_const measurable_const
  have hi_same (a b : X) : Integrable (same a b) μ :=
    Integrable.of_bound (hm_same a b).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun h => by dsimp [same]; split_ifs <;> norm_num)
  let evenF (n : ℕ) (h : Fin n → H) : ℝ :=
    if ∀ p : Fin n → Fin 2, Even ((Finset.univ.filter fun l => partitionFieldPattern ρ h (U l) = p).card) then 1 else 0
  let bothF (n : ℕ) (a b c e : X) (h : Fin n → H) : ℝ :=
    if partitionFieldPattern ρ h a = partitionFieldPattern ρ h b ∧ partitionFieldPattern ρ h c = partitionFieldPattern ρ h e then 1 else 0
  have hm_even (n : ℕ) : Measurable (evenF n) := by
    let F : (Fin j → Fin n → Fin 2) → ℝ := fun p => if ∀ c, Even ((Finset.univ.filter fun l => p l = c).card) then 1 else 0
    exact (measurable_of_finite F).comp (Measurable.of_eval fun l => (partitionFieldPattern_measurable ρ hρ n).comp (measurable_id.prodMk measurable_const))
  have hm_both (n : ℕ) (a b c e : X) : Measurable (bothF n a b c e) := Measurable.ite
    ((measurableSet_eq_fun ((partitionFieldPattern_measurable ρ hρ n).comp (measurable_id.prodMk measurable_const))
      ((partitionFieldPattern_measurable ρ hρ n).comp (measurable_id.prodMk measurable_const))).inter
     (measurableSet_eq_fun ((partitionFieldPattern_measurable ρ hρ n).comp (measurable_id.prodMk measurable_const))
      ((partitionFieldPattern_measurable ρ hρ n).comp (measurable_id.prodMk measurable_const))))
    measurable_const measurable_const
  let evenM (z : partitionFieldMark H) : ℝ := evenF z.1 z.2.1
  let bothM (a b c e : X) (z : partitionFieldMark H) : ℝ := bothF z.1 a b c e z.2.1
  have hm_evenM : Measurable evenM := measurable_sigma_of_fibers _ fun n => (hm_even n).comp measurable_fst
  have hm_bothM (a b c e : X) : Measurable (bothM a b c e) := measurable_sigma_of_fibers _ fun n => (hm_both n a b c e).comp measurable_fst
  have heq : (∫ z, ∏ l, poissonCellFieldValue ρ z (U l) ∂poissonCellFieldLaw μ r) = ∫ z, evenM z ∂poissonCellFieldLaw μ r := by
    rw [poissonCellField_integral_series μ r _ (Finset.measurable_prod _ fun l _ => poissonCellFieldValue_measurable_fixed ρ hρ (U l))
      (fun z => by simp only [Finset.abs_prod, poissonCellFieldValue_abs, Finset.prod_const_one, le_rfl]),
      poissonCellField_integral_series μ r _ hm_evenM (fun z => by dsimp [evenM, evenF]; split_ifs <;> norm_num)]
    refine tsum_congr fun n => congrArg _ ?_
    have hi : Integrable (fun z : partitionFieldFiber H n => ∏ l, partitionFieldFiberValue ρ z (U l)) (partitionFieldFiberLaw μ n) :=
      Integrable.of_bound (Finset.measurable_prod _ fun l _ => (partitionFieldFiberValue_measurable ρ hρ n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => by simp only [Real.norm_eq_abs, Finset.abs_prod, partitionFieldFiberValue, fairSignValue_abs, Finset.prod_const_one, le_rfl])
    change (∫ z, ∏ l, partitionFieldFiberValue ρ z (U l) ∂partitionFieldFiberLaw μ n) = ∫ z, evenF n z.1 ∂partitionFieldFiberLaw μ n
    rw [partitionFieldFiberLaw, integral_prod _ hi, integral_fun_fst]
    simp only [partitionFieldFiberValue, cellSign_product_moment, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; rfl
  rw [heq, abs_of_nonneg (integral_nonneg fun z => by dsimp [evenM, evenF]; split_ifs <;> norm_num)]
  have hi_e : Integrable evenM (poissonCellFieldLaw μ r) :=
    Integrable.of_bound hm_evenM.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by dsimp [evenM, evenF]; split_ifs <;> norm_num)
  have hi_b (q : CellMomentQuadruple j) : Integrable (bothM (U (q.val 0)) (U (q.val 1)) (U (q.val 2)) (U (q.val 3))) (poissonCellFieldLaw μ r) :=
    Integrable.of_bound (hm_bothM _ _ _ _).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by dsimp [bothM, bothF]; split_ifs <;> norm_num)
  have hpt (z : partitionFieldMark H) : evenM z ≤ ∑ q : CellMomentQuadruple j, bothM (U (q.val 0)) (U (q.val 1)) (U (q.val 2)) (U (q.val 3)) z := by
    dsimp [evenM, evenF, bothM, bothF]; split_ifs with heven
    · obtain ⟨a, _, b, _, c, _, e, _, hba, hca, hcb, hea, heb, hec, hab, hce⟩ :=
        even_cells_two_disjoint_pairs (Finset.univ : Finset (Fin j)) (fun l => partitionFieldPattern ρ z.2.1 (U l)) (by simpa using hj) heven
      let q : CellMomentQuadruple j := ⟨![a, b, c, e], fun i l hil => by fin_cases i <;> fin_cases l <;> simp_all⟩
      have hq : (if partitionFieldPattern ρ z.2.1 (U (q.val 0)) = partitionFieldPattern ρ z.2.1 (U (q.val 1)) ∧
          partitionFieldPattern ρ z.2.1 (U (q.val 2)) = partitionFieldPattern ρ z.2.1 (U (q.val 3)) then (1 : ℝ) else 0) = 1 := by
        simp [q, hab.symm, hce.symm]
      calc (1 : ℝ) = _ := hq.symm
        _ ≤ _ := Finset.single_le_sum (f := fun q : CellMomentQuadruple j =>
          if partitionFieldPattern ρ z.2.1 (U (q.val 0)) = partitionFieldPattern ρ z.2.1 (U (q.val 1)) ∧
            partitionFieldPattern ρ z.2.1 (U (q.val 2)) = partitionFieldPattern ρ z.2.1 (U (q.val 3)) then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ q)
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  refine (integral_mono hi_e (integrable_finsetSum Finset.univ fun q _ => hi_b q) hpt).trans ?_
  rw [integral_finsetSum Finset.univ fun q _ => hi_b q]
  refine Finset.sum_le_sum fun q _ => ?_
  set a := U (q.val 0); set b := U (q.val 1); set c := U (q.val 2); set e := U (q.val 3)
  have hint_b : (∫ z, bothM a b c e z ∂poissonCellFieldLaw μ r) =
      Real.exp (-(r : ℝ) * (1 - ∫ h, same a b h * same c e h ∂μ)) := by
    rw [poissonCellField_integral_series μ r _ (hm_bothM a b c e) (fun z => by dsimp [bothM, bothF]; split_ifs <;> norm_num)]
    have hf (n : ℕ) : (∫ z : partitionFieldFiber H n, bothM a b c e ⟨n, z⟩ ∂partitionFieldFiberLaw μ n) =
        (∫ h, same a b h * same c e h ∂μ) ^ n := by
      change (∫ z : (Fin n → H) × ((Fin n → Fin 2) → Fin 2), bothF n a b c e z.1 ∂(Measure.pi fun _ => μ).prod (cellSignLaw (Fin n → Fin 2))) = _
      rw [integral_fun_fst]; simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      have he (h : Fin n → H) : bothF n a b c e h = ∏ i : Fin n, same a b (h i) * same c e (h i) := by
        have hh (w : H) : same a b w * same c e w = if ρ w a = ρ w b ∧ ρ w c = ρ w e then (1 : ℝ) else 0 := by
          dsimp [same]; split_ifs <;> norm_num <;> aesop
        simp_rw [hh]; dsimp [bothF]; rw [Fintype.prod_boole]; simp only [partitionFieldPattern, funext_iff, forall_and]
      simp_rw [he]; rw [integral_fintype_prod_eq_pow (fun h => same a b h * same c e h)]; simp only [Fintype.card_fin]
    simp_rw [hf]; exact (poisson_weighted_power_hasSum r _).tsum_eq
  rw [hint_b]; apply Real.exp_le_exp.mpr
  have hp : Integrable (fun h => same a b h * same c e h) μ :=
    Integrable.of_bound ((hm_same a b).mul (hm_same c e)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun h => by dsimp [same]; split_ifs <;> norm_num)
  have hle := integral_mono hp (((hi_same a b).add (hi_same c e)).div_const 2) fun h => by
    dsimp [same]; split_ifs <;> norm_num
  rw [integral_div] at hle
  change (∫ h, same a b h * same c e h ∂μ) ≤ (∫ h, same a b h + same c e h ∂μ) / 2 at hle
  rw [integral_add (hi_same a b) (hi_same c e)] at hle
  change (∫ h, same a b h * same c e h ∂μ) ≤ (partitionSameProbability μ ρ a b + partitionSameProbability μ ρ c e) / 2 at hle
  nlinarith only [hle, r.coe_nonneg]

end NearlyMinimax
