module

public import NearlyMinimax.ElementaryUpper
public import NearlyMinimax.LowSmoothnessWindows
public import NearlyMinimax.LowMixtureLaw
public import NearlyMinimax.PathRisk
public import NearlyMinimax.PaperGoals

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology BigOperators

namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

private lemma patch_expected_score_energy_measurable {α : Type*} [MeasurableSpace α]
    (n : ℕ) (a V η z : ℝ) (g w : α → Fin n → ℝ)
    (hg : ∀ i, Measurable fun x => g x i) (hw : ∀ i, Measurable fun x => w x i) :
    Measurable fun x => patchExpectedScoreEnergy n a V η (g x) (w x) z := by
  have hq (u : ℝ) (i : Fin n) (y : Fin 3) : Measurable fun x => ternaryMass a (g x i + η * w x i * u) V y :=
    ternaryMass_measurable_comp _ _ _ (by fun_prop) _
  have hprod (s : Finset (Fin n)) (u : ℝ) (y : Fin n → Fin 3) :
      Measurable fun x => ∏ i ∈ s, ternaryMass a (g x i + η * w x i * u) V (y i) :=
    Finset.measurable_prod _ fun i _ => hq u i (y i)
  refine Finset.measurable_sum _ fun y _ => (hprod Finset.univ z y).mul ((?_ : Measurable fun x => patchObservableScore n a V η (g x) (w x) y z).pow_const 2)
  have hcorr : Measurable fun x => ∑ i, (w x i) ^ 2 * patchVarianceTerm n a V η (g x) (w x) y z i :=
    Finset.measurable_sum _ fun i _ => ((hw i).pow_const 2).mul ((hprod (Finset.univ.erase i) z y).const_mul _)
  exact ((((hprod Finset.univ 1 y).const_mul (1 / 2)).add ((hprod Finset.univ (-1) y).const_mul (1 / 2))).sub
    (hprod Finset.univ 0 y) |>.sub (hcorr.const_mul (η ^ 2))).div (hprod Finset.univ z y)

private lemma iid_design_full_patch_score_energy_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) (A : Set α) (hA : MeasurableSet A)
    (a V η z ρ c : ℝ) (g w : (Fin n → α) → Fin n → ℝ)
    (hg : ∀ i, Measurable fun x => g x i) (hwmeas : ∀ i, Measurable fun x => w x i)
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hc : 0 < c) (hz : z ∈ Icc (-1 : ℝ) 1) (hmean : n * μ.real A ≤ 1)
    (hwzero : ∀ x i, x i ∉ A → w x i = 0) (hw : ∀ x i, x i ∈ A → |w x i| ≤ 1)
    (hreg : ∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ i, x i ∈ A → |g x i + η * w x i * u| ≤ ρ)
    (hq : ∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ i, x i ∈ A → ∀ y,
      0 ≤ ternaryMass a (g x i + η * w x i * u) V y ∧ ternaryMass a (g x i + η * w x i * u) V y ≤ 1)
    (hlower : ∀ x i, x i ∈ A → ∀ y, c ≤ ternaryMass a (g x i + η * w x i * z) V y)
    (hp : ∀ x i y, 0 < ternaryMass a (g x i + η * w x i * z) V y) :
    (∫ x : Fin n → α, patchExpectedScoreEnergy n a V η (g x) (w x) z ∂Measure.pi fun _ : Fin n => μ) ≤
      ternaryScoreExponentialConstant a ρ c ^ 2 * Real.exp (ternaryScoreExponentialConstant a ρ c) *
        η ^ 4 * (n * μ.real A) ^ 2 := by
  let K := ternaryScoreExponentialConstant a ρ c
  let e : ℕ → ℝ := fun k => if 2 ≤ k then K ^ k * η ^ 4 else 0
  have hK : 0 ≤ K := by dsimp [K, ternaryScoreExponentialConstant]; positivity
  have hpoint (x : Fin n → α) : patchExpectedScoreEnergy n a V η (g x) (w x) z ≤ e (designPatchCount n A x) := by
    let S := Finset.univ.filter fun i : Fin n => x i ∈ A
    have hS (i : Fin n) : i ∈ S ↔ x i ∈ A := by simp [S]
    dsimp only [e, designPatchCount]; unfold patchExpectedScoreEnergy
    split_ifs with hcnt
    · change 2 ≤ S.card at hcnt
      have hsq (y : Fin n → Fin 3) : (patchObservableScore n a V η (g x) (w x) y z) ^ 2 ≤ K ^ S.card * η ^ 4 := by
        let eqv := S.equivFin.symm
        have hrestr : patchObservableScore n a V η (g x) (w x) y z =
            patchObservableScore S.card a V η (fun i => g x (eqv i)) (fun i => w x (eqv i)) (fun i => y (eqv i)) z := by
          let O : ℝ := ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, ternaryMass a (g x i) V (y i)
          have hO : O ≠ 0 := (Finset.prod_pos fun i hi => by
            simpa [hwzero x i fun h => (Finset.mem_sdiff.mp hi).2 ((hS i).mpr h)] using hp x i (y i)).ne'
          have hfac (u : ℝ) : patchResponseProduct n a V η (g x) (w x) y u =
              O * patchResponseProduct S.card a V η (fun i => g x (eqv i)) (fun i => w x (eqv i)) (fun i => y (eqv i)) u := by
            unfold patchResponseProduct; rw [← Finset.prod_sdiff (Finset.subset_univ S)]
            refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => by
              simp [hwzero x i fun h => (Finset.mem_sdiff.mp hi).2 ((hS i).mpr h)]) ?_
            rw [Finset.prod_subtype S fun _ => Iff.rfl]; exact (Fintype.prod_equiv eqv _ _ fun _ => rfl).symm
          have hratio (m : ℕ) (g' w' : Fin m → ℝ) (y' : Fin m → Fin 3)
              (hp' : ∀ i, 0 < ternaryMass a (g' i + η * w' i * z) V (y' i)) :
              patchObservableScore m a V η g' w' y' z =
                symmetricDifference (patchResponseProduct m a V η g' w' y') / patchResponseProduct m a V η g' w' y' z -
                η ^ 2 * ∑ i, (w' i) ^ 2 * (ternaryVarianceDerivative a (y' i) / ternaryMass a (g' i + η * w' i * z) V (y' i)) := by
            unfold patchObservableScore patchScoreNumerator; rw [sub_div]
            simp_rw [mul_div_assoc, Finset.sum_div, mul_div_assoc]
            refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_))
            unfold patchVarianceTerm patchResponseProduct
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            exact mul_div_mul_right _ _ (Finset.prod_pos fun k _ => hp' k).ne'
          rw [hratio n (g x) (w x) y (fun i => hp x i (y i)), hratio S.card _ _ _ fun i => hp x (eqv i) (y (eqv i))]
          refine congrArg₂ (· - ·) ?_ (congrArg _ ?_)
          · unfold symmetricDifference; simp only [sub_div, add_div, mul_div_assoc]
            simp_rw [hfac, mul_div_mul_left _ _ hO]
          · rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hwzero x i fun h => hi ((hS i).mpr h)],
              Finset.sum_subtype S fun _ => Iff.rfl]
            exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
        rw [hrestr]
        let M := (2 * ρ + a) / a ^ 2
        have hs := patch_score_square_bound S.card a V η z M (2 / a ^ 2) (1 / a ^ 2) c
          (fun i => g x (eqv i)) (fun i => w x (eqv i)) (fun i => y (eqv i)) (by omega) hz
          (by dsimp [M]; positivity) (by positivity) (by positivity) hc
          (fun i => hw x (eqv i) ((hS _).mp (eqv i).property))
          (fun u hu i => (abs_of_nonneg (hq x u hu (eqv i) ((hS _).mp (eqv i).property) (y (eqv i))).1).trans_le
            (hq x u hu (eqv i) ((hS _).mp (eqv i).property) (y (eqv i))).2)
          (fun u hu i => ternary_mean_derivative_abs_bound a _ ρ ha hρ (hreg x u hu (eqv i) ((hS _).mp (eqv i).property)) (y (eqv i)))
          (fun i => ternary_mean_second_derivative_abs_bound a ha (y (eqv i)))
          (fun i => ternary_variance_derivative_abs_bound a ha (y (eqv i)))
          (fun i => hlower x (eqv i) ((hS _).mp (eqv i).property) (y (eqv i)))
        rw [show M ^ 2 + 2 / a ^ 2 + 1 / a ^ 2 = M ^ 2 + 3 / a ^ 2 by ring] at hs
        simpa [K, ternaryScoreExponentialConstant, M] using score_bound_exponential_absorption S.card (M ^ 2 + 3 / a ^ 2) c η _ (by omega) hc hs
      refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hsq y) (Finset.prod_nonneg fun i _ => (hp x i (y i)).le)).trans_eq ?_
      rw [← Finset.sum_mul]; change (∑ y, patchResponseProduct n a V η (g x) (w x) y z) * _ = _
      rw [patch_response_normalized n a V η (g x) (w x) z ha.ne', one_mul]
    · change ¬2 ≤ S.card at hcnt
      refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
      have h0 : patchObservableScore n a V η (g x) (w x) y z = 0 := by
        rcases (by omega : S.card = 0 ∨ S.card = 1) with h0 | h1
        · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
          simp [patchObservableScore, patch_score_cancel_zero n a V η (g x) (w x) y z fun i => hwzero x i fun h => by simpa [hSe] using (hS i).mpr h]
        · obtain ⟨i, hSi⟩ := Finset.card_eq_one.mp h1
          simp [patchObservableScore, patch_score_cancel_singleton n a V η (g x) (w x) y z ha.ne' i fun k hk =>
            hwzero x k fun h => hk (by simpa [hSi] using (hS k).mpr h)]
      rw [h0]; ring
  have he : Integrable (fun x : Fin n → α => e (designPatchCount n A x)) (Measure.pi fun _ : Fin n => μ) :=
    Integrable.of_bound ((measurable_of_countable e).comp (design_patch_count_measurable n A hA)).aestronglyMeasurable
      (∑ k ∈ Finset.range (n + 1), |e k|) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact Finset.single_le_sum (f := fun k => |e k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (design_patch_count_le n A x))))
  have hint : Integrable (fun x => patchExpectedScoreEnergy n a V η (g x) (w x) z) (Measure.pi fun _ : Fin n => μ) :=
    he.mono' (patch_expected_score_energy_measurable n a V η z g w hg hwmeas).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (Finset.prod_nonneg fun i _ => (hp x i (y i)).le) (sq_nonneg _))]
        exact hpoint x)
  exact (integral_mono hint he hpoint).trans
    (iid_design_collision_energy_bound μ n A hA K η e hK hmean (by simp [e]) (by simp [e]) fun k hk => by simp [e, hk])

private lemma finite_experiment_integrated_deriv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (m n : ℕ) (a v η ρ M : ℝ)
    (f : α → (Fin m → Fin 3) → Fin n → ℝ) (T : α → (Fin n → Fin 3) → ℝ)
    (hf : Measurable f) (hT : Measurable T)
    (hfB : ∀ᵐ x ∂μ, ‖f x‖ ≤ ρ) (hTB : ∀ᵐ x ∂μ, ‖T x‖ ≤ M) :
    let rawD (t : ℝ) (x : α) := ∑ ξ, (activationProductPriorDerivative m t ξ *
      (∑ y, finiteResponseLikelihood m n a (v - η ^ 2 * t) (f x) ξ y * T x y) +
      activationProductPrior m t ξ * (∑ y, ((∑ i, finiteResponseVarianceTerm m n a (v - η ^ 2 * t) (f x) ξ y i) * (-η ^ 2)) * T x y))
    (∀ t, Integrable (rawD t) μ ∧ HasDerivAt (fun u => ∫ x, finiteExperimentExpectation m n a v η u (f x) (T x) ∂μ) (∫ x, rawD t x ∂μ) t) ∧
    Continuous (fun t => ∫ x, rawD t x ∂μ) ∧
    (∀ t x, (∀ ξ y, 0 < finiteResponseLikelihood m n a (v - η ^ 2 * t) (f x) ξ y) →
      rawD t x = ∑ ξ, activationProductPrior m t ξ * ∑ y, finiteResponseLikelihood m n a (v - η ^ 2 * t) (f x) ξ y *
        T x y * finiteExperimentScore m n a (v - η ^ 2 * t) η (f x) ξ y) := by
  dsimp only
  let rawDF (t : ℝ) (f' : (Fin m → Fin 3) → Fin n → ℝ) (T' : (Fin n → Fin 3) → ℝ) :=
    ∑ ξ, (activationProductPriorDerivative m t ξ * (∑ y, finiteResponseLikelihood m n a (v - η ^ 2 * t) f' ξ y * T' y) +
      activationProductPrior m t ξ * (∑ y, ((∑ i, finiteResponseVarianceTerm m n a (v - η ^ 2 * t) f' ξ y i) * (-η ^ 2)) * T' y))
  have hraw (t : ℝ) (f' : (Fin m → Fin 3) → Fin n → ℝ) (T' : (Fin n → Fin 3) → ℝ) :
      HasDerivAt (fun u => finiteExperimentExpectation m n a v η u f' T') (rawDF t f' T') t := by
    have hV : HasDerivAt (fun u : ℝ => v - η ^ 2 * u) (-η ^ 2) t :=
      ((hasDerivAt_const t v).sub ((hasDerivAt_id t).const_mul (η ^ 2))).congr_deriv (by ring)
    exact HasDerivAt.fun_sum fun ξ _ => (activation_product_prior_hasDerivAt m t ξ).mul
      (HasDerivAt.fun_sum fun y _ => (HasDerivAt.comp (h₂ := fun W => finiteResponseLikelihood m n a W f' ξ y) t
        (finite_response_variance_hasDerivAt m n a (v - η ^ 2 * t) f' ξ y) hV).mul_const (T' y))
  have htm (y : Fin 3) : Continuous fun z : ℝ × ℝ => ternaryMass a z.1 z.2 y := by fin_cases y <;> simp [ternaryMass] <;> fun_prop
  let Data := ℝ × (((Fin m → Fin 3) → Fin n → ℝ) × ((Fin n → Fin 3) → ℝ))
  have hLcont (ξ : Fin m → Fin 3) (y : Fin n → Fin 3) :
      Continuous fun z : Data => finiteResponseLikelihood m n a (v - η ^ 2 * z.1) z.2.1 ξ y :=
    continuous_finsetProd _ fun i _ => (htm (y i)).comp ((by fun_prop : Continuous fun z : Data => z.2.1 ξ i).prodMk (by fun_prop))
  have hVcont (ξ : Fin m → Fin 3) (y : Fin n → Fin 3) (i : Fin n) :
      Continuous fun z : Data => finiteResponseVarianceTerm m n a (v - η ^ 2 * z.1) z.2.1 ξ y i :=
    (continuous_finsetProd _ fun k _ => (htm (y k)).comp ((by fun_prop : Continuous fun z : Data => z.2.1 ξ k).prodMk (by fun_prop))).const_mul _
  have hFcont : Continuous fun z : Data => finiteExperimentExpectation m n a v η z.1 z.2.1 z.2.2 :=
    continuous_finsetSum _ fun ξ _ =>
      ((continuous_iff_continuousAt.mpr fun t => (activation_product_prior_hasDerivAt m t ξ).continuousAt).comp continuous_fst).mul
        (continuous_finsetSum _ fun y _ => (hLcont ξ y).mul ((continuous_apply y).comp (continuous_snd.comp continuous_snd)))
  have hDcont : Continuous fun z : Data => rawDF z.1 z.2.1 z.2.2 :=
    continuous_finsetSum _ fun ξ _ => Continuous.add
      ((continuous_finsetSum _ fun j _ => (continuous_finsetProd _ fun k _ =>
        (continuous_iff_continuousAt.mpr fun t => (activation_prior_hasDerivAt t (ξ k)).continuousAt).comp continuous_fst).const_mul _).mul
        (continuous_finsetSum _ fun y _ => (hLcont ξ y).mul ((continuous_apply y).comp (continuous_snd.comp continuous_snd))))
      (((continuous_iff_continuousAt.mpr fun t => (activation_product_prior_hasDerivAt m t ξ).continuousAt).comp continuous_fst).mul
        (continuous_finsetSum _ fun y _ => ((continuous_finsetSum _ fun i _ => hVcont ξ y i).mul_const _).mul
          ((continuous_apply y).comp (continuous_snd.comp continuous_snd))))
  have hbox (R : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ (t : ℝ) (f' : (Fin m → Fin 3) → Fin n → ℝ) (T' : (Fin n → Fin 3) → ℝ),
      |t| ≤ R → ‖f'‖ ≤ R → ‖T'‖ ≤ R → ‖finiteExperimentExpectation m n a v η t f' T'‖ ≤ B ∧ ‖rawDF t f' T'‖ ≤ B := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Data) R).exists_bound_of_continuousOn (hFcont.prodMk hDcont).continuousOn
    refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun t f' T' ht hf' hT' => ?_⟩
    exact norm_prod_le_iff.mp ((hC (t, (f', T')) (by
      rw [mem_closedBall, dist_zero_right]
      exact norm_prod_le_iff.mpr ⟨by simpa only [Real.norm_eq_abs] using ht, norm_prod_le_iff.mpr ⟨hf', hT'⟩⟩)).trans (le_max_right _ _))
  have hFields (t : ℝ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ max (|t| + 1) (max ρ M) ∧ ‖T x‖ ≤ max (|t| + 1) (max ρ M) := by
    filter_upwards [hfB, hTB] with x hfx hTx
    exact ⟨hfx.trans ((le_max_left ρ M).trans (le_max_right _ _)), hTx.trans ((le_max_right ρ M).trans (le_max_right _ _))⟩
  have huR (t u : ℝ) (hu : u ∈ ball t 1) : |u| ≤ max (|t| + 1) (max ρ M) := by
    have hut : |u - t| < 1 := by simpa only [mem_ball, Real.dist_eq] using hu
    exact (by linarith [abs_sub_abs_le_abs_sub u t] : |u| ≤ |t| + 1).trans (le_max_left _ _)
  refine ⟨fun t => ?_, continuous_iff_continuousAt.mpr fun t => ?_, fun t x hpos => (hraw t (f x) (T x)).unique (finite_experiment_observable_score_hasDerivAt m n a v η t (f x) (T x) hpos)⟩
  · obtain ⟨B, _, hB⟩ := hbox (max (|t| + 1) (max ρ M))
    have hFint : Integrable (fun x => finiteExperimentExpectation m n a v η t (f x) (T x)) μ :=
      Integrable.of_bound (hFcont.measurable.comp (measurable_const.prodMk (hf.prodMk hT))).aestronglyMeasurable B
        ((hFields t).mono fun x hx => (hB t (f x) (T x) ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)) hx.1 hx.2).1)
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun u x => finiteExperimentExpectation m n a v η u (f x) (T x)) (F' := fun u x => rawDF u (f x) (T x))
      (bound := fun _ => B) (s := ball t 1) (ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun u => (hFcont.measurable.comp (measurable_const.prodMk (hf.prodMk hT))).aestronglyMeasurable)
      hFint (hDcont.measurable.comp (measurable_const.prodMk (hf.prodMk hT))).aestronglyMeasurable
      ((hFields t).mono fun x hx u hu => (hB u (f x) (T x) (huR t u hu) hx.1 hx.2).2)
      (integrable_const B) (Eventually.of_forall fun x u _ => hraw u (f x) (T x))
  · obtain ⟨B, _, hB⟩ := hbox (max (|t| + 1) (max ρ M))
    have hDu (x : α) : ContinuousAt (fun u => rawDF u (f x) (T x)) t :=
      (hDcont.comp (continuous_id.prodMk (continuous_const (y := (f x, T x))))).continuousAt
    exact continuousAt_of_dominated (F := fun u x => rawDF u (f x) (T x)) (bound := fun _ => B)
      (Eventually.of_forall fun u => (hDcont.measurable.comp (measurable_const.prodMk (hf.prodMk hT))).aestronglyMeasurable)
      (Filter.eventually_of_mem (ball_mem_nhds t zero_lt_one) fun u hu => (hFields t).mono fun x hx => (hB u (f x) (T x) (huR t u hu) hx.1 hx.2).2)
      (integrable_const B) (Eventually.of_forall hDu)

set_option maxHeartbeats 1000000 in
theorem paper_low_smoothness {d : ℕ} (C : ModelConstants d) : LowSmoothnessClaim C := by
  intro hs
  obtain ⟨A₀, _, hupper⟩ := elementary_minimax_rms_low_smoothness_upper C hs
  have hlower : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * lowSmoothnessScale C.smoothness d n) ≤ minimaxRMS C n := by
    by_cases hd : (d : ℝ) ≤ 4 * C.smoothness
    · obtain ⟨c, hc, hb⟩ := parametric_minimax_lower C
      refine ⟨c, hc, fun n hn => ?_⟩
      have hden : 0 < (d : ℝ) + 4 * C.smoothness := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith [C.smoothness_pos]
      have hexp : -(4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) ≤ -(1 / 2 : ℝ) :=
        neg_le_neg ((le_div_iff₀ hden).mpr (by nlinarith))
      rw [show lowSmoothnessScale C.smoothness d n = (n : ℝ) ^ (-(1 / 2 : ℝ)) from
        max_eq_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) hexp)]
      exact hb n hn
    · have hd' : 4 * C.smoothness ≤ (d : ℝ) := le_of_not_ge hd
      obtain ⟨P⟩ := lowSmoothnessTernaryConstants_exists C
      let Kexp := ternaryScoreExponentialConstant P.a P.ρ P.c
      let Q := (40 : ℝ) ^ d * Kexp ^ 2 * Real.exp Kexp
      let Mf := (2 : ℝ) ^ d + 2
      let Hf := (2 : ℝ) ^ d + 68 * (2 : ℝ) ^ d * (d + 1)
      have hQ : 0 ≤ Q := by dsimp [Q, Kexp, ternaryScoreExponentialConstant]; positivity
      have hMf : 0 < Mf := by dsimp [Mf]; positivity
      have hHf : 0 < Hf := by dsimp [Hf]; positivity
      let b := min (min (min (min 1 (P.ρ / Mf)) (Real.sqrt P.ρ)) (C.holderBound / Hf)) (1 / (Q + 1))
      have hb : 0 < b := lt_min (lt_min (lt_min (lt_min zero_lt_one (div_pos P.ρ_pos hMf)) (Real.sqrt_pos.mpr P.ρ_pos))
        (div_pos C.holderBound_pos hHf)) (div_pos zero_lt_one (by linarith))
      have hb1 : b ≤ 1 := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
      have hbfield : Mf * b ≤ P.ρ := by
        have h1 : b ≤ P.ρ / Mf := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
        nlinarith [(le_div_iff₀ hMf).mp h1]
      have hbvar : b ^ 2 ≤ P.ρ := by
        have h1 : b ≤ Real.sqrt P.ρ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
        nlinarith [Real.sq_sqrt P.ρ_pos.le, Real.sqrt_nonneg P.ρ]
      have hbhold : Hf * b ≤ C.holderBound := by
        have h1 : b ≤ C.holderBound / Hf := (min_le_left _ _).trans (min_le_right _ _)
        nlinarith [(le_div_iff₀ hHf).mp h1]
      have hbscore : Q * b ^ 4 ≤ 1 := by
        have h1 : b ≤ 1 / (Q + 1) := min_le_right _ _
        have hq := (le_div_iff₀ (by linarith : 0 < Q + 1)).mp h1
        have hb4 : b ^ 4 ≤ b := (by ring : b ^ 4 = b ^ 3 * b).trans_le ((mul_le_mul_of_nonneg_right (pow_le_one₀ hb.le hb1) hb.le).trans_eq (one_mul b))
        exact (mul_le_mul_of_nonneg_left hb4 hQ).trans (by nlinarith)
      refine ⟨b ^ 2 / (3 * (5 : ℝ) ^ (2 * C.smoothness)), div_pos (pow_pos hb 2) (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)), fun n hn => ?_⟩
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hden : 0 < (d : ℝ) + 4 * C.smoothness := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith [C.smoothness_pos]
      have hscaleEq : lowSmoothnessScale C.smoothness d n = (n : ℝ) ^ (-4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) := by
        have hexp : -(1 / 2 : ℝ) ≤ -(4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) := neg_le_neg ((div_le_iff₀ hden).mpr (by nlinarith))
        simpa only [lowSmoothnessScale, show -(4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) = -4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness) by ring] using
          max_eq_right (Real.rpow_le_rpow_of_exponent_le hnR hexp)
      rw [hscaleEq]
      let k := lowSmoothnessGrid d C.smoothness n
      have hk4 : 4 ≤ k := lowSmoothnessGrid_ge_four (d := d) C.smoothness_pos hnR
      have hk1 : 1 ≤ k := by omega
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hround := lowSmoothnessGrid_rounding (d := d) C.smoothness_pos hnR
      let η := b / (k : ℝ) ^ C.smoothness
      have hη : 0 ≤ η := by positivity
      have hηb : η ≤ b := div_le_self hb.le (Real.one_le_rpow (by exact_mod_cast hk1) C.smoothness_pos.le)
      have hfield : ((2 : ℝ) ^ d + 2) * η ≤ P.ρ := (mul_le_mul_of_nonneg_left hηb (by positivity)).trans hbfield
      have hvar : η ^ 2 ≤ P.ρ := (pow_le_pow_left₀ hη hηb 2).trans hbvar
      have hmean : n * (2 / (k : ℝ)) ^ d ≤ 1 := by
        have hpd : 1 ≤ 2 / ((d : ℝ) + 4 * C.smoothness) * d := by rw [div_mul_eq_mul_div]; exact (le_div_iff₀ hden).2 (by linarith)
        have hxp : (n : ℝ) ≤ (n : ℝ) ^ (2 / ((d : ℝ) + 4 * C.smoothness) * d) := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR hpd
        have hgrid := pow_le_pow_left₀ (by positivity) hround.1 d
        rw [mul_pow, ← Real.rpow_mul_natCast hn0.le] at hgrid
        have hxp' : (n : ℝ) * (4 : ℝ) ^ d ≤ (4 : ℝ) ^ d * (n : ℝ) ^ (2 / ((d : ℝ) + 4 * C.smoothness) * d) := by
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left hxp (by positivity : 0 ≤ (4 : ℝ) ^ d)
        have hbud : (n : ℝ) * (2 : ℝ) ^ d ≤ (k : ℝ) ^ d :=
          (mul_le_mul_of_nonneg_left (by gcongr; norm_num : (2 : ℝ) ^ d ≤ (4 : ℝ) ^ d) hn0.le).trans (hxp'.trans hgrid)
        rw [div_pow, ← mul_div_assoc]; exact (div_le_iff₀ (pow_pos hkpos d)).2 (by simpa only [one_mul] using hbud)
      have hbudget : Q * n ^ 2 * η ^ 4 / (k : ℝ) ^ d ≤ 1 := by
        have hbase : (n : ℝ) ^ (2 / ((d : ℝ) + 4 * C.smoothness)) ≤ k := by linarith [hround.1, Real.rpow_pos_of_pos hn0 (2 / ((d : ℝ) + 4 * C.smoothness))]
        have hpow : (n : ℝ) ^ (2 : ℕ) ≤ (k : ℝ) ^ ((d : ℝ) + 4 * C.smoothness) := by
          have hh := Real.rpow_le_rpow (Real.rpow_pos_of_pos hn0 _).le hbase hden.le
          rw [← Real.rpow_mul hn0.le, div_mul_cancel₀ _ hden.ne', Real.rpow_two] at hh; exact hh
        have hnum : (n : ℝ) ^ 2 * η ^ 4 / (k : ℝ) ^ d ≤ b ^ 4 := by
          have hid : (n : ℝ) ^ 2 * η ^ 4 / (k : ℝ) ^ d = b ^ 4 * ((n : ℝ) ^ 2 / (k : ℝ) ^ ((d : ℝ) + 4 * C.smoothness)) := by
            have hp4 : ((k : ℝ) ^ C.smoothness) ^ (4 : ℕ) = (k : ℝ) ^ (4 * C.smoothness) := by
              rw [← Real.rpow_mul_natCast hkpos.le]; congr 1; norm_num; ring
            dsimp [η]; rw [div_pow, hp4, Real.rpow_add hkpos, Real.rpow_natCast]; field_simp
          rw [hid]; simpa only [mul_one] using mul_le_mul_of_nonneg_left ((div_le_one (Real.rpow_pos_of_pos hkpos _)).2 hpow) (by positivity : 0 ≤ b ^ 4)
        exact (show Q * n ^ 2 * η ^ 4 / (k : ℝ) ^ d = Q * ((n : ℝ) ^ 2 * η ^ 4 / (k : ℝ) ^ d) by ring).trans_le
          ((mul_le_mul_of_nonneg_left hnum hQ).trans hbscore)
      have hsep : b ^ 2 / (5 : ℝ) ^ (2 * C.smoothness) * (n : ℝ) ^ (-4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) ≤ η ^ 2 := by
        have hup := Real.rpow_le_rpow hkpos.le hround.2 (mul_nonneg zero_le_two C.smoothness_pos.le)
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (Real.rpow_pos_of_pos hn0 _).le, ← Real.rpow_mul hn0.le,
          show 2 / ((d : ℝ) + 4 * C.smoothness) * (2 * C.smoothness) = 4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness) by ring] at hup
        have hh := div_le_div_of_nonneg_left (sq_nonneg b) (Real.rpow_pos_of_pos hkpos _) hup
        rw [show η ^ 2 = b ^ 2 / (k : ℝ) ^ (2 * C.smoothness) by
          dsimp [η]; rw [div_pow, ← Real.rpow_mul_natCast hkpos.le]; congr 2; norm_num; ring]
        refine (show _ = b ^ 2 / ((5 : ℝ) ^ (2 * C.smoothness) * (n : ℝ) ^ (4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness))) by
          rw [show -4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness) = -(4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) by ring, Real.rpow_neg hn0.le]; ring).trans_le hh
      have hsep3 : b ^ 2 / (3 * (5 : ℝ) ^ (2 * C.smoothness)) * (n : ℝ) ^ (-4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) ≤ η ^ 2 / 3 := by
        have := div_le_div_of_nonneg_right hsep (by norm_num : (0 : ℝ) ≤ 3)
        linarith [show b ^ 2 / (3 * (5 : ℝ) ^ (2 * C.smoothness)) * (n : ℝ) ^ (-4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) =
          (b ^ 2 / (5 : ℝ) ^ (2 * C.smoothness) * (n : ℝ) ^ (-4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness))) / 3 by ring]
      refine (ENNReal.ofReal_le_ofReal hsep3).trans ?_
      -- Now prove ENNReal.ofReal (η ^ 2 / 3) ≤ minimaxRMS C n
      have hη3 : 0 ≤ η ^ 2 / 3 := by positivity
      suffices hlow : ENNReal.ofReal (η ^ 2 / 3) ^ 2 ≤ minimaxRisk C n by
        have h := ENNReal.rpow_le_rpow hlow (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← ENNReal.rpow_natCast_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h
      haveI := cubeVolume_isProbability d
      let μ := Measure.pi fun _ : Fin n => cubeVolume d
      let m := (k + 1) ^ d
      let eqv : Fin m ≃ (Fin d → Fin (k + 1)) := (Fintype.equivFinOfCardEq (by simp [m])).symm
      let win (j : Fin m) : Covariate d → ℝ := gridTensorWindow d k (eqv j)
      let pat (j : Fin m) : Set (Covariate d) := gridPatch d k (eqv j)
      let gField (ξ : Fin m → Fin 3) (x : Covariate d) : ℝ := η * ∑ j, win j x * ternaryValue 1 (ξ j)
      have hgField_eq (ξ : Fin m → Fin 3) : gField ξ = gridPriorField d k η (fun j => ξ (eqv.symm j)) :=
        funext fun x => congrArg (η * ·) (Fintype.sum_equiv eqv _ _ fun j => by simp [win])
      have hgField_cont (ξ : Fin m → Fin 3) : Continuous (gField ξ) := by rw [hgField_eq]; exact gridPriorField_continuous ..
      have hgField_abs (ξ : Fin m → Fin 3) (x : Covariate d) : |gField ξ x| ≤ (2 : ℝ) ^ d * η := by
        rw [hgField_eq]; exact gridPriorField_abs_bound _ _ _ hη _ x
      let W (x : Fin n → Covariate d) : Fin n → Fin m → ℝ := fun i j => win j (x i)
      let Fsample (x : Fin n → Covariate d) : (Fin m → Fin 3) → Fin n → ℝ := fun ξ i => gField ξ (x i)
      have hFsample_eq (x : Fin n → Covariate d) : Fsample x = latentRegression m n η (fun _ => 0) (W x) :=
        funext fun ξ => funext fun i => by simp [Fsample, latentRegression, gField, W]
      have hFsample_meas : Measurable Fsample :=
        Measurable.of_eval fun ξ => Measurable.of_eval fun i => (hgField_cont ξ).measurable.comp (measurable_pi_apply i)
      have hFsample_coord (ξ : Fin m → Fin 3) (i : Fin n) : Measurable fun x => Fsample x ξ i :=
        (hgField_cont ξ).measurable.comp (measurable_pi_apply i)
      have hFsample_norm (x : Fin n → Covariate d) : ‖Fsample x‖ ≤ (2 : ℝ) ^ d * η :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ξ => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
          by simpa only [Fsample, Real.norm_eq_abs] using hgField_abs ξ (x i)
      have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin n → Covariate d) (ξ : Fin m → Fin 3) (i : Fin n) (y : Fin 3) :
          0 < ternaryMass P.a (Fsample x ξ i) (P.v - η ^ 2 * t) y :=
        P.c_pos.trans_le ((P.path_legality η t _ ht hvar ((hgField_abs ξ (x i)).trans (by nlinarith))).2.2.1 y)
      have hLpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin n → Covariate d) (ξ : Fin m → Fin 3) (y : Fin n → Fin 3) :
          0 < finiteResponseLikelihood m n P.a (P.v - η ^ 2 * t) (Fsample x) ξ y :=
        Finset.prod_pos fun i _ => hpos t ht x ξ i (y i)
      let fullE (t : ℝ) (ξ : Fin m → Fin 3) (x : Fin n → Covariate d) : ℝ :=
        ∑ y, finiteResponseLikelihood m n P.a (P.v - η ^ 2 * t) (Fsample x) ξ y *
          finiteExperimentScore m n P.a (P.v - η ^ 2 * t) η (Fsample x) ξ y ^ 2
      let priorE (t : ℝ) : ℝ := ∑ ξ, activationProductPrior m t ξ * ∫ x, fullE t ξ x ∂μ
      have hfullE_jmeas (ξ : Fin m → Fin 3) : Measurable fun z : ℝ × (Fin n → Covariate d) => fullE z.1 ξ z.2 := by
        have htm (y : Fin 3) : Continuous fun p : ℝ × ℝ => ternaryMass P.a p.1 p.2 y := by fin_cases y <;> simp [ternaryMass] <;> fun_prop
        have hq (ξ' : Fin m → Fin 3) (i : Fin n) (y : Fin 3) :
            Measurable fun z : ℝ × (Fin n → Covariate d) => ternaryMass P.a (Fsample z.2 ξ' i) (P.v - η ^ 2 * z.1) y :=
          (htm y).measurable.comp (((hFsample_coord ξ' i).comp measurable_snd).prodMk (by fun_prop))
        have hL (ξ' : Fin m → Fin 3) (y : Fin n → Fin 3) :
            Measurable fun z : ℝ × (Fin n → Covariate d) => finiteResponseLikelihood m n P.a (P.v - η ^ 2 * z.1) (Fsample z.2) ξ' y :=
          Finset.measurable_prod _ fun i _ => hq ξ' i (y i)
        have hU (y : Fin n → Fin 3) (i : Fin n) :
            Measurable fun z : ℝ × (Fin n → Covariate d) => finiteResponseVarianceTerm m n P.a (P.v - η ^ 2 * z.1) (Fsample z.2) ξ y i :=
          (Finset.measurable_prod _ fun l _ => hq ξ l (y l)).const_mul _
        have hD (y : Fin n → Fin 3) (j : Fin m) :
            Measurable fun z : ℝ × (Fin n → Covariate d) => latentDifference m j
              (fun ξ' => finiteResponseLikelihood m n P.a (P.v - η ^ 2 * z.1) (Fsample z.2) ξ' y) ξ :=
          (((hL (Function.update ξ j 2) y).const_mul (1 / 2)).add ((hL (Function.update ξ j 0) y).const_mul (1 / 2))).sub (hL (Function.update ξ j 1) y)
        exact Finset.measurable_sum _ fun y _ => (hL ξ y).mul
          ((((Finset.measurable_sum _ fun j _ => hD y j).sub ((Finset.measurable_sum _ fun i _ => hU y i).const_mul (η ^ 2))).div (hL ξ y)).pow_const 2)
      have hfullE_int_and_bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          (∀ ξ, Integrable (fullE t ξ) μ) ∧ priorE t ≤ Q * n ^ 2 * η ^ 4 / (k : ℝ) ^ d := by
        have hcoord_all (ξ : Fin m → Fin 3) (j : Fin m) :
            let g := fun x => latentRegressionWithout m n η (fun _ => 0) (W x) ξ j
            let w := fun x i => W x i j
            let z := ternaryValue 1 (ξ j)
            Integrable (fun x => patchExpectedScoreEnergy n P.a (P.v - η ^ 2 * t) η (g x) (w x) z) μ ∧
            (∫ x, patchExpectedScoreEnergy n P.a (P.v - η ^ 2 * t) η (g x) (w x) z ∂μ) ≤
              Kexp ^ 2 * Real.exp Kexp * η ^ 4 * (n * (2 / (k : ℝ)) ^ d) ^ 2 := by
          dsimp only
          let g := fun x => latentRegressionWithout m n η (fun _ => 0) (W x) ξ j
          let w := fun x i => W x i j
          let z := ternaryValue 1 (ξ j)
          have hz : z ∈ Icc (-1 : ℝ) 1 := abs_le.mp (ternaryValue_one_abs_le (ξ j))
          have hw_le (x : Fin n → Covariate d) (i : Fin n) : |w x i| ≤ 1 := by
            dsimp [w, W, win]; rw [abs_of_nonneg (gridTensorWindow_nonneg ..)]; exact gridTensorWindow_le_one ..
          have hreg (x : Fin n → Covariate d) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) (i : Fin n) : |g x i + η * w x i * u| ≤ P.ρ := by
            have hdiff : |u - z| ≤ 2 := by have := abs_sub_le u 0 z; simp only [sub_zero, zero_sub, abs_neg] at this; linarith [abs_le.mpr hu, ternaryValue_one_abs_le (ξ j)]
            have heq : g x i + η * w x i * u = gField ξ (x i) + η * w x i * (u - z) := by
              rw [show gField ξ (x i) = latentRegression m n η (fun _ => 0) (W x) ξ i by simp [gField, latentRegression, W],
                latent_regression_decomposition]; dsimp [g, w, z]; ring
            rw [heq]
            have hterm : |η * w x i * (u - z)| ≤ 2 * η := by
              rw [abs_mul, abs_mul, abs_of_nonneg hη]
              nlinarith [hw_le x i, hdiff, abs_nonneg (w x i), abs_nonneg (u - z),
                mul_nonneg (sub_nonneg.mpr (hw_le x i)) (abs_nonneg (u - z))]
            exact ((abs_add_le _ _).trans (by nlinarith [hgField_abs ξ (x i)])).trans hfield
          have hleg (x : Fin n → Covariate d) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) (i : Fin n) :=
            P.path_legality η t (g x i + η * w x i * u) ht hvar (hreg x u hu i)
          have hp' (x : Fin n → Covariate d) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) (i : Fin n) (y : Fin 3) :
              0 < ternaryMass P.a (g x i + η * w x i * u) (P.v - η ^ 2 * t) y := P.c_pos.trans_le ((hleg x u hu i).2.2.1 y)
          have hw_meas (i : Fin n) : Measurable fun x => w x i := ((gridTensorWindow_continuous d k (eqv j)).comp (continuous_apply i)).measurable
          have hg_meas (i : Fin n) : Measurable fun x => g x i :=
            measurable_const.add ((Finset.measurable_sum _ fun l _ => (((gridTensorWindow_continuous d k (eqv l)).comp (continuous_apply i)).measurable).mul_const _).const_mul _)
          have hint : Integrable (fun x => patchExpectedScoreEnergy n P.a (P.v - η ^ 2 * t) η (g x) (w x) z) μ := by
            refine Integrable.of_bound (patch_expected_score_energy_measurable n P.a (P.v - η ^ 2 * t) η z g w hg_meas hw_meas).aestronglyMeasurable
              (Kexp ^ n * η ^ 4) (Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (Finset.prod_nonneg fun i _ => (hp' x z hz i (y i)).le) (sq_nonneg _))]
            exact patch_expected_score_energy_bound n P.a (P.v - η ^ 2 * t) η z P.ρ P.c (g x) (w x) hn P.a_pos P.ρ_pos.le P.c_pos hz
              (hw_le x) (hreg x) (fun u hu i y => ⟨(hp' x u hu i y).le, ternary_mass_le_one P.a _ _ P.a_pos.ne' (fun b => (hp' x u hu i b).le) y⟩)
              (fun i y => (hleg x z hz i).2.2.1 y)
          have hvol : (cubeVolume d).real (pat j) ≤ (2 / (k : ℝ)) ^ d := gridPatch_cube_probability_bound d k (eqv j) (by omega)
          have hbnd := iid_design_full_patch_score_energy_bound (cubeVolume d) n (pat j) (gridPatch_measurable d k (eqv j))
            P.a (P.v - η ^ 2 * t) η z P.ρ P.c g w hg_meas hw_meas P.a_pos P.ρ_pos.le P.c_pos hz
            ((mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg n)).trans hmean)
            (fun x i hi => gridTensorWindow_zero_outside_patch d k (eqv j) (x i) hi)
            (fun x i _ => hw_le x i) (fun x u hu i _ => hreg x u hu i)
            (fun x u hu i _ y => ⟨(hp' x u hu i y).le, ternary_mass_le_one P.a _ _ P.a_pos.ne' (fun b => (hp' x u hu i b).le) y⟩)
            (fun x i _ y => (hleg x z hz i).2.2.1 y) (fun x i y => hp' x z hz i y)
          exact ⟨hint, hbnd.trans (by gcongr)⟩
        have hpoint (ξ : Fin m → Fin 3) (x : Fin n → Covariate d) :
            fullE t ξ x ≤ (5 : ℝ) ^ d * ∑ j, patchExpectedScoreEnergy n P.a (P.v - η ^ 2 * t) η
              (latentRegressionWithout m n η (fun _ => 0) (W x) ξ j) (fun i => W x i j) (ternaryValue 1 (ξ j)) := by
          have hpart (i : Fin n) : (∑ j, W x i j ^ 2) = 1 :=
            (Fintype.sum_equiv eqv (fun j => W x i j ^ 2) (fun j => gridTensorWindow d k j (x i) ^ 2) fun _ => rfl).trans
              (gridTensorWindow_square_partition d k (x i))
          have hdeg (j : Fin m) : (Finset.univ.filter fun l : Fin m =>
              ¬Disjoint (Finset.univ.filter fun i => x i ∈ pat j) (Finset.univ.filter fun i => x i ∈ pat l)).card ≤ 5 ^ d := by
            rw [Finset.card_equiv eqv (t := Finset.univ.filter fun l =>
              ¬Disjoint (Finset.univ.filter fun i => x i ∈ gridPatch d k (eqv j)) (Finset.univ.filter fun i => x i ∈ gridPatch d k l))
              fun _ => by simp [pat]]
            exact grid_observed_patch_degree d k n x (eqv j)
          have h := latent_full_score_variance_bound m n P.a (P.v - η ^ 2 * t) η (fun _ => 0) (W x) ξ
            (fun j => Finset.univ.filter fun i => x i ∈ pat j) (5 ^ d)
            (fun j i hi => gridTensorWindow_zero_outside_patch d k (eqv j) (x i) fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            hpart hdeg P.a_pos.ne' fun i y => by simpa [hFsample_eq] using hpos t ht x ξ i y
          simp_rw [ternary_index_product_integral] at h
          have hcoord (j : Fin m) : (∑ y, (∏ i, ternaryMass P.a (latentRegression m n η (fun _ => 0) (W x) ξ i) (P.v - η ^ 2 * t) (y i)) *
              finiteCoordinateScore m n P.a (P.v - η ^ 2 * t) η (latentRegression m n η (fun _ => 0) (W x)) (W x) ξ y j ^ 2) =
              patchExpectedScoreEnergy n P.a (P.v - η ^ 2 * t) η (latentRegressionWithout m n η (fun _ => 0) (W x) ξ j)
                (fun i => W x i j) (ternaryValue 1 (ξ j)) := by
            unfold patchExpectedScoreEnergy
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [latent_coordinate_score_eq_patch]
            exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => by rw [latent_regression_decomposition])
          simp_rw [hcoord, ← hFsample_eq] at h
          rw [Nat.cast_pow, Nat.cast_ofNat] at h
          exact h
        have hfullInt (ξ : Fin m → Fin 3) : Integrable (fullE t ξ) μ :=
          ((integrable_finsetSum _ fun j _ => (hcoord_all ξ j).1).const_mul ((5 : ℝ) ^ d)).mono'
            ((hfullE_jmeas ξ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hLpos t ht x ξ y).le (sq_nonneg _))]
              exact hpoint ξ x)
        refine ⟨hfullInt, ?_⟩
        let B := (5 : ℝ) ^ d * m * (Kexp ^ 2 * Real.exp Kexp * η ^ 4 * (n * (2 / (k : ℝ)) ^ d) ^ 2)
        have hξB (ξ : Fin m → Fin 3) : (∫ x, fullE t ξ x ∂μ) ≤ B := by
          calc (∫ x, fullE t ξ x ∂μ) ≤ ∫ x, (5 : ℝ) ^ d * ∑ j, patchExpectedScoreEnergy n P.a (P.v - η ^ 2 * t) η
                (latentRegressionWithout m n η (fun _ => 0) (W x) ξ j) (fun i => W x i j) (ternaryValue 1 (ξ j)) ∂μ :=
                integral_mono (hfullInt ξ) ((integrable_finsetSum _ fun j _ => (hcoord_all ξ j).1).const_mul _) (hpoint ξ)
            _ = (5 : ℝ) ^ d * ∑ j, ∫ x, patchExpectedScoreEnergy n P.a (P.v - η ^ 2 * t) η
                (latentRegressionWithout m n η (fun _ => 0) (W x) ξ j) (fun i => W x i j) (ternaryValue 1 (ξ j)) ∂μ := by
                rw [integral_const_mul, integral_finsetSum _ fun j _ => (hcoord_all ξ j).1]
            _ ≤ B := by
                rw [show B = (5 : ℝ) ^ d * ((m : ℝ) * (Kexp ^ 2 * Real.exp Kexp * η ^ 4 * (n * (2 / (k : ℝ)) ^ d) ^ 2)) by dsimp [B]; ring]
                refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => (hcoord_all ξ j).2).trans_eq (by simp)) (by positivity)
        have hpr : priorE t ≤ B :=
          (Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (hξB ξ) (Finset.prod_nonneg fun _ _ => activation_prior_nonnegative t ht.1 ht.2 _)).trans_eq
            (by rw [← Finset.sum_mul]; change (∑ ξ, activationProductPrior m t ξ) * B = B; rw [activation_product_prior_normalized, one_mul])
        have hm : (m : ℝ) ≤ (2 * (k : ℝ)) ^ d := by
          simpa only [m, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
            pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ k + 1) (by exact_mod_cast (by omega : k + 1 ≤ 2 * k) : (k : ℝ) + 1 ≤ 2 * k) d
        refine hpr.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)).trans_eq ?_)
        dsimp [Q]
        rw [show (40 : ℝ) ^ d = 5 ^ d * ((2 : ℝ) ^ d) ^ 3 by rw [show (40 : ℝ) = 5 * 2 ^ 3 by norm_num, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 3 d]]
        simp only [mul_pow, div_pow]; field_simp [hkpos.ne']
      rw [minimaxRisk_eq_inf_bounded C n]
      refine le_iInf fun T => ?_
      have hWtop : worstCaseRisk C T.val ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun θ => boundedEstimator_risk_le_diameter C T θ.val θ.property)
      rw [← ENNReal.ofReal_pow hη3 2, ENNReal.ofReal_le_iff_le_toReal hWtop]
      let r := Real.sqrt ((worstCaseRisk C T.val).toReal)
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      suffices hsepT : η ^ 2 ≤ 3 * r by
        have := pow_le_pow_left₀ hη3 (show η ^ 2 / 3 ≤ r by linarith) 2
        rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at this
      let Tenc : (Fin n → Covariate d) → (Fin n → Fin 3) → ℝ := fun x y => T.val.val (encodeDesignResponse P.a (x, y))
      have hTenc_m : Measurable Tenc := Measurable.of_eval fun y => (T.val.property.comp (encodeDesignResponse_measurable P.a)).comp (measurable_id.prodMk measurable_const)
      have hTenc_B (x : Fin n → Covariate d) : ‖Tenc x‖ ≤ effectiveVarianceUpper C :=
        (pi_norm_le_iff_of_nonneg (C.varianceLower_pos.le.trans (effective_variance_interval_nondegenerate C).le)).mpr fun y => by
          change |T.val.val (encodeDesignResponse P.a (x, y))| ≤ _; rw [abs_of_nonneg (C.varianceLower_pos.le.trans (T.property _).1)]; exact (T.property _).2
      obtain ⟨hIraw, hIcont, hIscore⟩ := finite_experiment_integrated_deriv μ m n P.a P.v η ((2 : ℝ) ^ d * η) (effectiveVarianceUpper C)
        Fsample Tenc hFsample_meas hTenc_m (Eventually.of_forall hFsample_norm) (Eventually.of_forall hTenc_B)
      let mFun (t : ℝ) := ∫ x, finiteExperimentExpectation m n P.a P.v η t (Fsample x) (Tenc x) ∂μ
      let mDeriv (t : ℝ) := ∫ x, ∑ ξ, activationProductPrior m t ξ * ∑ y, finiteResponseLikelihood m n P.a (P.v - η ^ 2 * t) (Fsample x) ξ y *
        Tenc x y * finiteExperimentScore m n P.a (P.v - η ^ 2 * t) η (Fsample x) ξ y ∂μ
      have hmd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt mFun (mDeriv t) t :=
        (hIraw t).2.congr_deriv (integral_congr_ae (μ := μ) (Eventually.of_forall fun x => hIscore t x (hLpos t ht x)))
      have hmdInt : IntervalIntegrable mDeriv volume 0 1 :=
        (hIcont.continuousOn.congr fun t ht => (integral_congr_ae (μ := μ) (Eventually.of_forall fun x => hIscore t x (hLpos t ht x))).symm).intervalIntegrable_of_Icc zero_le_one
      have hsnInt : IntervalIntegrable (fun t => Real.sqrt (priorE t)) volume 0 1 := by
        have hpm : Measurable priorE := Finset.measurable_sum _ fun ξ _ =>
          ((continuous_iff_continuousAt.mpr fun t => (activation_product_prior_hasDerivAt m t ξ).continuousAt).measurable).mul
            (hfullE_jmeas ξ).stronglyMeasurable.integral_prod_right'.measurable
        have hon : IntegrableOn (fun t => Real.sqrt (priorE t)) (uIcc (0 : ℝ) 1) volume := by
          rw [uIcc_of_le zero_le_one]
          exact Integrable.of_bound (Real.continuous_sqrt.measurable.comp hpm).aestronglyMeasurable
            (Real.sqrt (Q * n ^ 2 * η ^ 4 / (k : ℝ) ^ d)) (by
              filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
              rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact Real.sqrt_le_sqrt (hfullE_int_and_bound t ht).2)
        exact intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one |>.mpr (by rwa [uIcc_of_le zero_le_one] at hon)
      -- Build the augmented probability measure at each t ∈ [0,1]
      have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          |mDeriv t| ≤ r * Real.sqrt (priorE t) ∧ |mFun t - (P.v - η ^ 2 * t)| ≤ r := by
        let Marks := (Fin m → Fin 3) × (Fin n → Fin 3)
        let wt (x : Fin n → Covariate d) (z : Marks) : ℝ :=
          activationProductPrior m t z.1 * finiteResponseLikelihood m n P.a (P.v - η ^ 2 * t) (Fsample x) z.1 z.2
        have hwt_nn (x : Fin n → Covariate d) (z : Marks) : 0 ≤ wt x z :=
          finite_experiment_joint_nonnegative m n P.a (P.v - η ^ 2 * t) t (Fsample x) ht.1 ht.2 (fun ξ i y => (hpos t ht x ξ i y).le) z.1 z.2
        have hwt_m (z : Marks) : Measurable fun x => wt x z :=
          (Finset.measurable_prod _ fun i _ => ternaryMass_measurable_comp _ _ _ (hFsample_coord z.1 i) (z.2 i)).const_mul _
        let ker : Kernel (Fin n → Covariate d) Marks :=
          { toFun := fun x => ∑ z : Marks, ENNReal.ofReal (wt x z) • Measure.dirac z
            measurable' := Measure.measurable_of_measurable_coe _ fun _ _ => by
              simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
              exact Finset.measurable_sum _ fun z _ => (ENNReal.measurable_ofReal.comp (hwt_m z)).mul_const _ }
        have : IsMarkovKernel ker := ⟨fun x => ⟨by
          change (∑ z : Marks, ENNReal.ofReal (wt x z) • Measure.dirac z) Set.univ = 1
          simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
          rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hwt_nn x z]
          dsimp only [Marks, wt]; rw [Fintype.sum_prod_type, finite_experiment_joint_normalized m n P.a (P.v - η ^ 2 * t) t (Fsample x) P.a_pos.ne', ENNReal.ofReal_one]⟩⟩
        let ν : Measure ((Fin n → Covariate d) × Marks) := μ.compProd ker
        have hker_int (x : Fin n → Covariate d) (H : Marks → ℝ) :
            (∫ z, H z ∂ker x) = ∑ ξ, activationProductPrior m t ξ * ∑ y, finiteResponseLikelihood m n P.a (P.v - η ^ 2 * t) (Fsample x) ξ y * H (ξ, y) := by
          change (∫ z, H z ∂∑ z' : Marks, ENNReal.ofReal (wt x z') • Measure.dirac z') = _
          rw [integral_finsetSum_measure fun z _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
          simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
          dsimp only [Marks, wt]; rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ξ _ => ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [ENNReal.toReal_ofReal (hwt_nn x (ξ, y))]; ring
        have hν_int (H : (Fin n → Covariate d) × Marks → ℝ) (hH : Integrable H ν) :
            (∫ z, H z ∂ν) = ∫ x, ∑ ξ, activationProductPrior m t ξ * ∑ y, finiteResponseLikelihood m n P.a (P.v - η ^ 2 * t) (Fsample x) ξ y * H (x, ξ, y) ∂μ := by
          rw [Measure.integral_compProd hH]; simp_rw [hker_int]
        let liftT : (Fin n → Covariate d) × Marks → ℝ := fun z => Tenc z.1 z.2.2
        let liftS : (Fin n → Covariate d) × Marks → ℝ := fun z => finiteExperimentScore m n P.a (P.v - η ^ 2 * t) η (Fsample z.1) z.2.1 z.2.2
        have hTm : Measurable liftT := (T.val.property.comp (encodeDesignResponse_measurable P.a)).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
        have hTLp : MemLp liftT 2 ν := MemLp.of_bound hTm.aestronglyMeasurable (effectiveVarianceUpper C) (Eventually.of_forall fun z => by
          change |T.val.val (encodeDesignResponse P.a (z.1, z.2.2))| ≤ _; rw [abs_of_nonneg (C.varianceLower_pos.le.trans (T.property _).1)]; exact (T.property _).2)
        have hSm : Measurable liftS := measurable_from_prod_countable_left fun z => by
          have hL (ξ' : Fin m → Fin 3) (y' : Fin n → Fin 3) : Measurable fun x => finiteResponseLikelihood m n P.a (P.v - η ^ 2 * t) (Fsample x) ξ' y' :=
            Finset.measurable_prod _ fun i _ => ternaryMass_measurable_comp _ _ _ (hFsample_coord ξ' i) (y' i)
          have hU (i : Fin n) : Measurable fun x => finiteResponseVarianceTerm m n P.a (P.v - η ^ 2 * t) (Fsample x) z.1 z.2 i :=
            (Finset.measurable_prod _ fun l _ => ternaryMass_measurable_comp _ _ _ (hFsample_coord z.1 l) (z.2 l)).const_mul _
          have hD (j : Fin m) : Measurable fun x => latentDifference m j (fun ξ' => finiteResponseLikelihood m n P.a (P.v - η ^ 2 * t) (Fsample x) ξ' z.2) z.1 :=
            (((hL (Function.update z.1 j 2) z.2).const_mul (1 / 2)).add ((hL (Function.update z.1 j 0) z.2).const_mul (1 / 2))).sub (hL (Function.update z.1 j 1) z.2)
          exact ((Finset.measurable_sum _ fun j _ => hD j).sub ((Finset.measurable_sum _ fun i _ => hU i).const_mul (η ^ 2))).div (hL z.1 z.2)
        have hSsqInt : Integrable (fun z => liftS z ^ 2) ν :=
          (Measure.integrable_compProd_iff (hSm.pow_const 2).aestronglyMeasurable).mpr ⟨Eventually.of_forall fun _ => Integrable.of_finite, by
            have heq : (fun x => ∫ z, ‖liftS (x, z) ^ 2‖ ∂ker x) = fun x => ∑ ξ, activationProductPrior m t ξ * fullE t ξ x := funext fun x => by
              have hnn : (fun z => ‖liftS (x, z) ^ 2‖) = fun z => liftS (x, z) ^ 2 :=
                funext fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              rw [hnn]; exact hker_int x (fun z => liftS (x, z) ^ 2)
            rw [heq]; exact integrable_finsetSum _ fun ξ _ => ((hfullE_int_and_bound t ht).1 ξ).const_mul _⟩
        have hSLp : MemLp liftS 2 ν := (memLp_two_iff_integrable_sq hSm.aestronglyMeasurable).mpr hSsqInt
        have hScent : (∫ z, liftS z ∂ν) = 0 := by
          rw [Measure.integral_compProd (hSLp.integrable one_le_two)]
          simp_rw [hker_int]
          exact integral_eq_zero_of_ae (Eventually.of_forall fun x => Finset.sum_eq_zero fun ξ _ => by
            rw [finite_experiment_score_centered m n P.a (P.v - η ^ 2 * t) η (Fsample x) ξ P.a_pos.ne' (hLpos t ht x ξ), mul_zero])
        have hSene : (∫ z, liftS z ^ 2 ∂ν) = priorE t := by
          rw [hν_int _ hSsqInt, integral_finsetSum _ fun ξ _ => ((hfullE_int_and_bound t ht).1 ξ).const_mul _]
          exact Finset.sum_congr rfl fun ξ _ => integral_const_mul ..
        have hrisk : (∫ z, (liftT z - (P.v - η ^ 2 * t)) ^ 2 ∂ν) ≤ r ^ 2 := by
          rw [Real.sq_sqrt ENNReal.toReal_nonneg]
          have hsrInt (ξ : Fin m → Fin 3) : Integrable (fun x => ∑ y, finiteResponseLikelihood m n P.a (P.v - η ^ 2 * t) (Fsample x) ξ y *
              (Tenc x y - (P.v - η ^ 2 * t)) ^ 2) μ := by
            let B := (effectiveVarianceUpper C + |P.v - η ^ 2 * t|) ^ 2
            refine (integrable_const B).mono' (Finset.measurable_sum _ fun y _ =>
              (Finset.measurable_prod _ fun i _ => ternaryMass_measurable_comp _ _ _ (hFsample_coord ξ i) (y i)).mul
                ((((measurable_pi_apply y).comp hTenc_m).sub_const _).pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hLpos t ht x ξ y).le (sq_nonneg _))]
            refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
              have hab : |Tenc x y| ≤ effectiveVarianceUpper C := by
                change |T.val.val _| ≤ _; rw [abs_of_nonneg (C.varianceLower_pos.le.trans (T.property _).1)]; exact (T.property _).2
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((abs_sub (Tenc x y) _).trans (add_le_add hab le_rfl)) 2) (hLpos t ht x ξ y).le).trans_eq ?_
            rw [← Finset.sum_mul, finite_response_normalized _ _ _ _ _ _ P.a_pos.ne', one_mul]
          have hTsub : Integrable (fun z => (liftT z - (P.v - η ^ 2 * t)) ^ 2) ν := (hTLp.sub (memLp_const _)).integrable_sq
          rw [hν_int _ hTsub, integral_finsetSum _ fun ξ _ => (hsrInt ξ).const_mul _]
          simp_rw [integral_const_mul]
          refine (Finset.sum_le_sum (g := fun ξ => activationProductPrior m t ξ * (worstCaseRisk C T.val).toReal) fun ξ _ =>
            mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => activation_prior_nonnegative t ht.1 ht.2 _)).trans_eq
            (by rw [← Finset.sum_mul]; change (∑ ξ, activationProductPrior m t ξ) * _ = _; rw [activation_product_prior_normalized, one_mul])
          refine (ENNReal.ofReal_le_iff_le_toReal hWtop).mp ?_
          have hB (z : Fin n → Observation d) : |T.val.val z| ≤ effectiveVarianceUpper C := by
            rw [abs_of_nonneg (C.varianceLower_pos.le.trans (T.property z).1)]; exact (T.property z).2
          have hrf := uniformTernaryParameter_risk_formula P.a (P.v - η ^ 2 * t) (gField ξ) (hgField_cont ξ).measurable P.a_pos.ne'
            (fun x y => P.c_pos.le.trans ((P.path_legality η t _ ht hvar ((hgField_abs ξ x).trans (by nlinarith))).2.2.1 y)) T.val _ hB
          rw [show (∫ x, ∑ y, finiteResponseLikelihood m n P.a (P.v - η ^ 2 * t) (Fsample x) ξ y * (Tenc x y - (P.v - η ^ 2 * t)) ^ 2 ∂μ) =
            ∫ x, ∑ y, (∏ i, ternaryMass P.a (gField ξ (x i)) (P.v - η ^ 2 * t) (y i)) * (T.val.val (encodeDesignResponse P.a (x, y)) - (P.v - η ^ 2 * t)) ^ 2 ∂μ from rfl, hrf]
          have hord : C.order = 0 := by
            have h1 : (C.order : ℝ) < 1 := C.order_lt.trans_le hs
            have h2 : C.order < 1 := by exact_mod_cast h1
            omega
          have hadm : Admissible C (P.pathParameter (gField ξ) (hgField_cont ξ) η t ht hvar fun x => (hgField_abs ξ x).trans (by nlinarith)) :=
            P.pathParameter_admissible_order_zero _ _ η t ht hvar _ hord ((2 : ℝ) ^ d * b) ((68 * (2 : ℝ) ^ d * (d + 1)) * b)
              (by positivity) (by positivity) (by nlinarith [hbhold])
              (fun x => (hgField_abs ξ x).trans (mul_le_mul_of_nonneg_left hηb (by positivity)))
              (fun x y => by rw [hgField_eq]; exact gridPriorField_holder_bound d k C.smoothness b hk1 C.smoothness_pos.le hs hb.le _ x y)
          exact le_iSup (fun θ : {θ // Admissible C θ} => meanSquaredRisk T.val θ.val) ⟨_, hadm⟩
        have hb1 := probability_score_bound ν liftT liftS (P.v - η ^ 2 * t) r hTLp hSLp hr hScent hrisk
        have hb2 := probability_mean_error_le ν liftT (P.v - η ^ 2 * t) r hTLp hr hrisk
        have hTmul : Integrable (fun z => liftT z * liftS z) ν := hTLp.integrable_mul hSLp
        rw [hν_int _ hTmul, hSene] at hb1
        rw [hν_int _ (hTLp.integrable one_le_two)] at hb2
        exact ⟨by simpa only [mDeriv, liftT, liftS, mul_assoc] using hb1, by simpa only [mFun, finiteExperimentExpectation] using hb2⟩
      have hsepP := path_separation_le zero_le_one hmd hmdInt hsnInt (fun t ht => (hpt t ht).1)
        (hpt 0 (by norm_num)).2 (hpt 1 (by norm_num)).2
      have hbudInt : (∫ t in (0 : ℝ)..1, Real.sqrt (priorE t)) ≤ 1 := by
        have h := intervalIntegral.integral_mono_on zero_le_one hsnInt intervalIntegrable_const
          fun t ht => Real.sqrt_le_sqrt (hfullE_int_and_bound t ht).2
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h
        exact h.trans ((Real.sqrt_le_sqrt hbudget).trans_eq Real.sqrt_one)
      rw [show |(P.v - η ^ 2 * 1) - (P.v - η ^ 2 * 0)| = η ^ 2 by simp [abs_of_nonneg (sq_nonneg η)]] at hsepP
      exact hsepP.trans (mul_le_mul_of_nonneg_right (by linarith) hr)
  obtain ⟨c, hc, hbound⟩ := hlower
  let A := max A₀ (max 1 c⁻¹)
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one ((le_max_left 1 c⁻¹).trans (le_max_right _ _))
  have hAc : A⁻¹ ≤ c := ((inv_le_inv₀ hA (inv_pos.mpr hc)).mpr ((le_max_right 1 c⁻¹).trans (le_max_right _ _))).trans_eq (inv_inv c)
  refine ⟨A, hA, fun n hn => ?_⟩
  have hscale : 0 ≤ lowSmoothnessScale C.smoothness d n := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans (le_max_left _ _)
  exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAc hscale)).trans (hbound n hn),
    (hupper n hn).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hscale))⟩

end NearlyMinimax
