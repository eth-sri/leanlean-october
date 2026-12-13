module

public import NearlyMinimax.HighUnionScore
public import NearlyMinimax.HighSelectedScoreEnergy
public import NearlyMinimax.SpatialPairProductIntegration
public import NearlyMinimax.SpatialSubsetEnergy
public import NearlyMinimax.HighPatchProductMeasure

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

section
variable {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

def highMarkedResponseMass (a V η : ℝ) (g w : α → ℝ) (φ : α → ι → ℝ)
    (c : ι → ℝ) (x : α) (y : Fin 3) : ℝ :=
  ternaryMass a (g x + η * w x * ∑ γ, φ x γ * c γ) V y

def highMarkedSampleNumerator (r : ℕ) (π : Measure E) (activation : E → ℝ)
    (a V η : ℝ) (p : α → ℝ) (pReset : E → α → ℝ) (cReset : E → ι → ℝ)
    (g w : α → ℝ) (φ : α → ι → ℝ) (c : ι → ℝ)
    (x : Fin r → α) (y : Fin r → Fin 3) : ℝ :=
  highMarkedResponseAction π activation a V η (fun z => pReset z ∘ x) cReset
    (g ∘ x) (w ∘ x) (φ ∘ x) y - η ^ 2 * (∏ i, p (x i)) *
      ∑ i, (w (x i)) ^ 2 * highResponseVarianceTerm a V η (g ∘ x) (w ∘ x) (φ ∘ x) c y i

def highMarkedSampleConditionalEnergy (r : ℕ) (π : Measure E) (activation : E → ℝ)
    (a V η : ℝ) (p : α → ℝ) (pReset : E → α → ℝ) (cReset : E → ι → ℝ)
    (g w : α → ℝ) (φ : α → ι → ℝ) (c : ι → ℝ) (x : Fin r → α) : ℝ :=
  selectedConditionalScoreEnergy p (highMarkedResponseMass a V η g w φ c)
    (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x

theorem high_marked_sample_score_eq_ratio (r : ℕ) (π : Measure E) (activation : E → ℝ)
    (a V η : ℝ) (p : α → ℝ) (pReset : E → α → ℝ) (cReset : E → ι → ℝ)
    (g w : α → ℝ) (φ : α → ι → ℝ) (c : ι → ℝ) (x : Fin r → α) (y : Fin r → Fin 3) :
    highMarkedLocalScore π activation a V η (p ∘ x) (fun z => pReset z ∘ x) cReset
      (g ∘ x) (w ∘ x) (φ ∘ x) c y =
    highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c x y /
      selectedRawLikelihood p (highMarkedResponseMass a V η g w φ c) x y := rfl

theorem high_marked_sample_energy_integral (r : ℕ) (π : Measure E) (activation : E → ℝ)
    (a V η : ℝ) (ha : a ≠ 0) (p : α → ℝ) (pReset : E → α → ℝ) (cReset : E → ι → ℝ)
    (g w : α → ℝ) (φ : α → ι → ℝ) (c : ι → ℝ) (x : Fin r → α)
    (hp : ∀ z y, 0 < highMarkedResponseMass a V η g w φ c z y) :
    (∫ y, highMarkedLocalScore π activation a V η (p ∘ x) (fun z => pReset z ∘ x) cReset
      (g ∘ x) (w ∘ x) (φ ∘ x) c y ^ 2
      ∂Measure.pi (fun i => ternaryIndexMeasure a
        (coefficientRegression η (g ∘ x) (w ∘ x) (φ ∘ x) c i) V ha (fun y => (hp (x i) y).le))) =
    highMarkedSampleConditionalEnergy r π activation a V η p pReset cReset g w φ c x := by
  rw [ternary_index_product_integral]
  unfold highMarkedSampleConditionalEnergy selectedConditionalScoreEnergy
  simp_rw [← high_marked_sample_score_eq_ratio r π activation a V η p pReset cReset g w φ c x]
  exact Finset.sum_congr (by ext y; simp) fun _ _ => rfl

theorem highMarkedResponseMass_measurable (a V η : ℝ) (g w : α → ℝ)
    (hg : Measurable g) (hw : Measurable w) (φ : α → ι → ℝ)
    (hφ : ∀ γ, Measurable (fun x => φ x γ)) (c : ι → ℝ) (y : Fin 3) :
    Measurable (fun x => highMarkedResponseMass a V η g w φ c x y) :=
  ternaryMass_measurable_comp _ _ _ (hg.add ((measurable_const.mul hw).mul
    (Finset.measurable_sum _ fun γ _ => (hφ γ).mul_const (c γ)))) _

theorem highMarkedSampleNumerator_measurable (r : ℕ) (π : Measure E) [SFinite π]
    (activation : E → ℝ) (hAct : Measurable activation) (a V η : ℝ)
    (p : α → ℝ) (hp : Measurable p) (pReset : E → α → ℝ)
    (hpReset : Measurable (Function.uncurry pReset)) (cReset : E → ι → ℝ)
    (hcReset : ∀ γ, Measurable (fun e => cReset e γ))
    (g w : α → ℝ) (hg : Measurable g) (hw : Measurable w)
    (φ : α → ι → ℝ) (hφ : ∀ γ, Measurable (fun x => φ x γ))
    (c : ι → ℝ) (y : Fin r → Fin 3) :
    Measurable (fun x => highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c x y) := by
  have hReset (i : Fin r) : Measurable (fun z : E × (Fin r → α) => pReset z.1 (z.2 i)) :=
    hpReset.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hreg (i : Fin r) : Measurable (fun z : E × (Fin r → α) =>
      coefficientRegression η (g ∘ z.2) (w ∘ z.2) (φ ∘ z.2) (cReset z.1) i) :=
    (hg.comp ((measurable_pi_apply i).comp measurable_snd)).add
      ((measurable_const.mul (hw.comp ((measurable_pi_apply i).comp measurable_snd))).mul
        (Finset.measurable_sum _ fun γ _ =>
          ((hφ γ).comp ((measurable_pi_apply i).comp measurable_snd)).mul ((hcReset γ).comp measurable_fst)))
  have hAction : Measurable (fun x : Fin r → α =>
      highMarkedResponseAction π activation a V η (fun z => pReset z ∘ x) cReset (g ∘ x) (w ∘ x) (φ ∘ x) y) :=
    (((hAct.comp measurable_fst).mul (Finset.measurable_prod _ fun i _ => hReset i)).mul
      (Finset.measurable_prod _ fun i _ => ternaryMass_measurable_comp a V _ (hreg i) (y i))).stronglyMeasurable.integral_prod_left'.measurable
  have hq (i : Fin r) : Measurable (fun x : Fin r → α =>
      ternaryMass a (coefficientRegression η (g ∘ x) (w ∘ x) (φ ∘ x) c i) V (y i)) :=
    (highMarkedResponseMass_measurable a V η g w hg hw φ hφ c (y i)).comp (measurable_pi_apply i)
  exact hAction.sub ((measurable_const.mul (Finset.measurable_prod _ fun i _ => hp.comp (measurable_pi_apply i))).mul
    (Finset.measurable_sum _ fun i _ => ((hw.comp (measurable_pi_apply i)).pow_const 2).mul
      (measurable_const.mul (Finset.measurable_prod _ fun l _ => hq l))))

private theorem high_marked_local_score_ratio {n : ℕ} (π : Measure E) (activation : E → ℝ)
    (a V η : ℝ) (p : Fin n → ℝ) (pReset : E → Fin n → ℝ)
    (cReset : E → ι → ℝ) (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ)
    (c : ι → ℝ) (y : Fin n → Fin 3) (hpd : ∀ i, p i ≠ 0)
    (hp : ∀ i b, 0 < ternaryMass a (coefficientRegression η g w φ c i) V b) :
    highMarkedLocalScore π activation a V η p pReset cReset g w φ c y =
      (∫ z, activation z * (∏ i, pReset z i / p i) *
        ∏ i, ternaryMass a (coefficientRegression η g w φ (cReset z) i) V (y i) /
          ternaryMass a (coefficientRegression η g w φ c i) V (y i) ∂π) -
      η ^ 2 * ∑ i, (w i) ^ 2 * (ternaryVarianceDerivative a (y i) /
        ternaryMass a (coefficientRegression η g w φ c i) V (y i)) := by
  have hpP : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hpd i
  have hqP : highResponseProduct a V η g w φ c y ≠ 0 := (Finset.prod_pos fun i _ => hp i (y i)).ne'
  unfold highMarkedLocalScore highMarkedResponseAction; rw [sub_div, ← integral_div]
  have hfirst : (fun z => activation z * (∏ i, pReset z i) * highResponseProduct a V η g w φ (cReset z) y /
      ((∏ i, p i) * highResponseProduct a V η g w φ c y)) =
      fun z => activation z * (∏ i, pReset z i / p i) *
        ∏ i, ternaryMass a (coefficientRegression η g w φ (cReset z) i) V (y i) /
          ternaryMass a (coefficientRegression η g w φ c i) V (y i) := funext fun z => by
    simp only [Finset.prod_div_distrib]; unfold highResponseProduct; field_simp [hpP, hqP]
  rw [hfirst]; congr 1
  calc _ = η ^ 2 * ((∑ i, (w i) ^ 2 * highResponseVarianceTerm a V η g w φ c y i) /
        highResponseProduct a V η g w φ c y) := by field_simp [hpP, hqP]
    _ = _ := by simp_rw [Finset.sum_div, mul_div_assoc, high_response_variance_ratio a V η g w φ c y _ (fun i => hp i (y i))]

private theorem high_marked_local_score_selected {n r : ℕ} (e : Fin r ↪ Fin n)
    (π : Measure E) (activation : E → ℝ) (a V η : ℝ)
    (p : Fin n → ℝ) (pReset : E → Fin n → ℝ) (cReset : E → ι → ℝ)
    (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ) (y : Fin n → Fin 3)
    (hpd : ∀ i, p i ≠ 0) (hp : ∀ i b, 0 < ternaryMass a (coefficientRegression η g w φ c i) V b)
    (hw : ∀ i, i ∉ Finset.univ.map e → w i = 0)
    (hReset : ∀ z i, i ∉ Finset.univ.map e → pReset z i = p i) :
    highMarkedLocalScore π activation a V η p pReset cReset g w φ c y =
      highMarkedLocalScore π activation a V η (p ∘ e) (fun z => pReset z ∘ e) cReset (g ∘ e) (w ∘ e) (φ ∘ e) c (y ∘ e) := by
  rw [high_marked_local_score_ratio π activation a V η p pReset cReset g w φ c y hpd hp,
    high_marked_local_score_ratio π activation a V η (p ∘ e) (fun z => pReset z ∘ e)
      cReset (g ∘ e) (w ∘ e) (φ ∘ e) c (y ∘ e) (fun l => hpd (e l)) (fun l b => hp (e l) b)]
  have hprod (z : E) : (∏ i, pReset z i / p i) * ∏ i, ternaryMass a (coefficientRegression η g w φ (cReset z) i) V (y i) /
        ternaryMass a (coefficientRegression η g w φ c i) V (y i) =
      (∏ l : Fin r, pReset z (e l) / p (e l)) * ∏ l : Fin r, ternaryMass a (coefficientRegression η g w φ (cReset z) (e l)) V (y (e l)) /
        ternaryMass a (coefficientRegression η g w φ c (e l)) V (y (e l)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map e)), Finset.prod_map]
    rw [Finset.prod_eq_one fun i hi => by
      have hiS := (Finset.mem_sdiff.mp hi).2
      have hv : coefficientRegression η g w φ (cReset z) i = coefficientRegression η g w φ c i := by simp [coefficientRegression, hw i hiS]
      rw [hReset z i hiS, div_self (hpd i), hv, div_self (hp i (y i)).ne', one_mul], one_mul]
  have hsum : (∑ i, (w i) ^ 2 * (ternaryVarianceDerivative a (y i) / ternaryMass a (coefficientRegression η g w φ c i) V (y i))) =
      ∑ l : Fin r, (w (e l)) ^ 2 * (ternaryVarianceDerivative a (y (e l)) / ternaryMass a (coefficientRegression η g w φ c (e l)) V (y (e l))) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
      Finset.sum_eq_zero fun i hi => by simp [hw i (Finset.mem_sdiff.mp hi).2], zero_add]
  simp_rw [mul_assoc, hprod, hsum]; rfl

theorem high_marked_original_design_spatial_series {d k : ℕ} [NeZero k]
    (hk : 4 ≤ k) (j : HighWindowLabels d k) (n : ℕ)
    (π : Measure E) [SFinite π] (activation : E → ℝ) (hAct : Measurable activation)
    (a V η : ℝ) (ha : a ≠ 0) (pMinus pPlus cMass : ℝ)
    (hpMinus : 0 < pMinus) (hcMass : 0 < cMass)
    (p : Covariate d → ℝ) (hpMeas : Measurable p)
    (hraw : ∀ x, pMinus ≤ p x ∧ p x ≤ pPlus)
    (pReset : E → Covariate d → ℝ) (hpReset : Measurable (Function.uncurry pReset))
    (cReset : E → ι → ℝ) (hcReset : ∀ γ, Measurable (fun e => cReset e γ))
    (g w : Covariate d → ℝ) (hg : Measurable g) (hw : Measurable w)
    (φ : Covariate d → ι → ℝ) (hφ : ∀ γ, Measurable (fun x => φ x γ)) (c : ι → ℝ)
    (hq : ∀ x y, cMass ≤ highMarkedResponseMass a V η g w φ c x y)
    (hwo : ∀ x, x ∉ highTorusPatch d k j → w x = 0)
    (hro : ∀ e x, x ∉ highTorusPatch d k j → pReset e x = p x)
    (H : (r : ℕ) → (Fin r → Covariate d) → ℝ)
    (hH : ∀ r, Integrable (H r) (Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d))))
    (hH0 : ∀ r u, 0 ≤ H r u)
    (hdom : ∀ r x, (∀ i, x i ∈ highTorusPatch d k j) →
      selectedRawSquareEnergy (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x ≤
        H r (highPatchProductChart d k j x)) :
    Integrable (highMarkedSampleConditionalEnergy n π activation a V η p pReset cReset g w φ c)
      (Measure.pi (fun _ : Fin n => highNormalizedDesignLaw p)) ∧
    (∫ x, highMarkedSampleConditionalEnergy n π activation a V η p pReset cReset g w φ c x
      ∂Measure.pi (fun _ : Fin n => highNormalizedDesignLaw p)) ≤
      ∑ r ∈ Finset.range (n + 1),
        ((n : ℝ) * highFixedScoreDenominator pMinus cMass * (2 / (k : ℝ)) ^ d) ^ r /
          (r.factorial : ℝ) * ∫ u, H r u
            ∂Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d)) := by
  let _ := cubeVolume_isProbability d
  let ν := cubeVolume d; let A := highTorusPatch d k j; have hA := highTorusPatch_measurableSet d k j
  let m := highRawDensityMass p
  have hprob := high_normalized_design_probability p hpMeas pMinus pPlus hpMinus (Filter.Eventually.of_forall hraw)
  have hm : pMinus ≤ m := (highRawDensityMass_mem_Icc p hpMeas pMinus pPlus hpMinus (Filter.Eventually.of_forall hraw)).1
  let μ := highNormalizedDesignLaw p; let _ : IsProbabilityMeasure μ := hprob
  have hR (r : ℕ) (y : Fin r → Fin 3) := highMarkedSampleNumerator_measurable r π activation hAct a V η p hpMeas pReset hpReset cReset hcReset g w hg hw φ hφ c y
  have hRaw (r : ℕ) : Integrable (selectedRawSquareEnergy (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c))
      (Measure.pi (fun _ : Fin r => ν.restrict A)) ∧
      (∫ x, selectedRawSquareEnergy (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x
        ∂Measure.pi (fun _ : Fin r => ν.restrict A)) ≤
      ((2 / (k : ℝ)) ^ d) ^ r * ∫ u, H r u ∂Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d)) := by
    have heval := highPatchProductChart_integrable hk j (H r) (hH r)
    have hmem : ∀ᵐ x ∂Measure.pi (fun _ : Fin r => ν.restrict A), ∀ i, x i ∈ A :=
      ae_all_iff.mpr fun i => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem hA)
    have hrawI : Integrable (selectedRawSquareEnergy (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c))
        (Measure.pi (fun _ : Fin r => ν.restrict A)) :=
      heval.mono' (Finset.measurable_sum _ fun y _ => (hR r y).pow_const 2).aestronglyMeasurable
        (hmem.mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact hdom r x hx)
    refine ⟨hrawI, (integral_mono_ae hrawI heval (hmem.mono fun x hx => hdom r x hx)).trans ?_⟩
    simpa only [Fintype.card_fin] using highPatchProductChart_integral_le hk j (H r) (hH r) (hH0 r)
  have hq0 (x : Covariate d) (y : Fin 3) : 0 < highMarkedResponseMass a V η g w φ c x y := hcMass.trans_le (hq x y)
  have hp0 (x : Covariate d) : p x ≠ 0 := (hpMinus.trans_le (hraw x).1).ne'
  let F (r : ℕ) := highMarkedSampleConditionalEnergy r π activation a V η p pReset cReset g w φ c
  let enum (S : Finset (Fin n)) : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let emb (S : Finset (Fin n)) : Fin S.card ↪ Fin n := (S.orderEmbOfFin rfl).toEmbedding
  let Hs (S : Finset (Fin n)) (z : S → Covariate d) : ℝ := F S.card (z ∘ enum S)
  let J (r : ℕ) := ∫ x, selectedRawSquareEnergy (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x
    ∂Measure.pi (fun _ : Fin r => ν.restrict A)
  have hFI (r : ℕ) := normalized_selected_score_energy_integrable_bound ν A hA m pMinus cMass hpMinus hcMass hm p hpMeas
    (highMarkedResponseMass a V η g w φ c) (highMarkedResponseMass_measurable a V η g w hg hw φ hφ c)
    (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) (hR r) hprob
    (fun x _ => (hraw x).1) (fun x _ y => hq x y) (hRaw r).1
  have hHI (S : Finset (Fin n)) : Integrable (Hs S) (Measure.pi (fun _ : S => μ.restrict A)) :=
    finite_pi_reindex_integrable (μ.restrict A) (enum S).symm (F S.card) (hFI S.card).1
  have hEq (S : Finset (Fin n)) (x : Fin n → Covariate d) (hx : x ∈ designMembershipCell n A S) :
      F n x = Hs S (fun i : S => x i.val) := by
    have hmem := (design_membership_cell_iff n A S x).mp hx
    have hmap : Finset.univ.map (emb S) = S := Finset.map_orderEmbOfFin_univ S rfl
    let νy (i : Fin n) := ternaryIndexMeasure a (coefficientRegression η (g ∘ x) (w ∘ x) (φ ∘ x) c i) V ha (fun b => (hq0 (x i) b).le)
    have hpres : MeasurePreserving (fun y : Fin n → Fin 3 => fun l => y (emb S l))
        (Measure.pi νy) (Measure.pi (fun l => νy (emb S l))) := by
      have hc := iIndepFun_pi (μ := νy) (X := fun _ => (id : Fin 3 → Fin 3)) (fun _ => aemeasurable_id)
      refine ⟨measurable_pi_iff.mpr fun l => measurable_pi_apply (emb S l), ?_⟩
      simpa only [(measurePreserving_eval νy _).map_eq] using
        (iIndepFun_iff_map_fun_eq_pi_map fun l => (measurable_pi_apply (emb S l)).aemeasurable).mp (hc.precomp (emb S).injective)
    let K : (Fin S.card → Fin 3) → ℝ := fun y =>
      highMarkedLocalScore π activation a V η (p ∘ (x ∘ emb S)) (fun z => pReset z ∘ (x ∘ emb S)) cReset
        (g ∘ (x ∘ emb S)) (w ∘ (x ∘ emb S)) (φ ∘ (x ∘ emb S)) c y ^ 2
    dsimp only [F]
    rw [← high_marked_sample_energy_integral n π activation a V η ha p pReset cReset g w φ c x hq0]
    change (∫ y, highMarkedLocalScore π activation a V η (p ∘ x) (fun z => pReset z ∘ x) cReset (g ∘ x) (w ∘ x) (φ ∘ x) c y ^ 2 ∂Measure.pi νy) = _
    calc _ = ∫ y, K (fun l => y (emb S l)) ∂Measure.pi νy := integral_congr_ae (Filter.Eventually.of_forall fun y =>
          congrArg (· ^ 2) (high_marked_local_score_selected (emb S) π activation a V η (p ∘ x) (fun z => pReset z ∘ x) cReset
            (g ∘ x) (w ∘ x) (φ ∘ x) c y (fun i => hp0 (x i)) (fun i b => hq0 (x i) b)
            (fun i hi => hwo _ fun h => hi (hmap.symm ▸ (hmem i).mp h))
            (fun z i hi => hro z _ fun h => hi (hmap.symm ▸ (hmem i).mp h))))
      _ = ∫ y, K y ∂Measure.pi (fun l => νy (emb S l)) :=
          (integral_map hpres.measurable.aemeasurable (measurable_of_countable K).aestronglyMeasurable).symm.trans
            (congrArg (fun M => ∫ y, K y ∂M) hpres.map_eq)
      _ = Hs S (fun i : S => x i.val) := high_marked_sample_energy_integral S.card π activation a V η ha p pReset cReset g w φ c (x ∘ emb S) hq0
  have hFn : Integrable (F n) (Measure.pi (fun _ : Fin n => μ)) := by
    have hcover : (⋃ S : Finset (Fin n), designMembershipCell n A S) = univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨Finset.univ.filter fun i => x i ∈ A, (design_membership_cell_iff n A _ x).mpr fun i => by simp⟩
    have hi : IntegrableOn (F n) (⋃ S : Finset (Fin n), designMembershipCell n A S) (Measure.pi (fun _ : Fin n => μ)) :=
      integrableOn_finite_iUnion.mpr fun S => by
        have hs := measurePreserving_piEquivPiSubtypeProd (fun i : Fin n => μ.restrict (if i ∈ S then A else Aᶜ)) (fun i => i ∈ S)
        have hι : (Subtype.fintype (fun i : Fin n => i ∈ S) : Fintype S) = Finset.Subtype.fintype S := Subsingleton.elim _ _
        rw [hι] at hs
        have hin : (fun i : S => μ.restrict (if i.val ∈ S then A else Aᶜ)) = fun _ : S => μ.restrict A := funext fun i => by rw [ite_eq_left i.property]
        have hout : (fun i : {i : Fin n // i ∉ S} => μ.restrict (if i.val ∈ S then A else Aᶜ)) = fun _ => μ.restrict Aᶜ := funext fun i => by rw [ite_eq_right i.property]
        rw [hin, hout] at hs
        have hsel : IntegrableOn (fun x : Fin n → Covariate d => Hs S (fun i : S => x i.val)) (designMembershipCell n A S) (Measure.pi (fun _ : Fin n => μ)) := by
          rw [IntegrableOn, designMembershipCell, Measure.restrict_pi_pi]
          exact hs.integrable_comp_of_integrable ((hHI S).comp_fst _)
        exact hsel.congr ((ae_restrict_mem (design_membership_cell_measurable n A hA S)).mono fun x hx => (hEq S x hx).symm)
    simpa only [hcover, integrableOn_univ] using hi
  refine ⟨hFn, (iid_local_energy_le_factorial_spatial_series μ n A hA (F n) hFn Hs hHI
      (fun S z => selected_conditional_score_energy_nonneg p (highMarkedResponseMass a V η g w φ c) (fun x y => (hq0 x y).le) _ _)
      (fun S x hx => (hEq S x hx).le) (highFixedScoreDenominator pMinus cMass) (high_fixed_score_denominator_pos hpMinus hcMass).le J
      (fun r => integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun S => by
        change (∫ z, F S.card (z ∘ enum S) ∂Measure.pi (fun _ : S => μ.restrict A)) ≤ _
        have he : (∫ z, F S.card (z ∘ enum S) ∂Measure.pi (fun _ : S => μ.restrict A)) =
            ∫ z, F S.card z ∂Measure.pi (fun _ : Fin S.card => μ.restrict A) :=
          finite_pi_reindex_integral (μ.restrict A) (enum S).symm (F S.card)
        rw [he]
        have hs := (hFI S.card).2; simp only [Fintype.card_fin] at hs; exact hs).trans ?_⟩
  refine Finset.sum_le_sum fun r _ => ?_
  have hco : 0 ≤ ((n : ℝ) * highFixedScoreDenominator pMinus cMass) ^ r / (r.factorial : ℝ) :=
    div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg n) (high_fixed_score_denominator_pos hpMinus hcMass).le) r) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (hRaw r).2 hco).trans_eq (by rw [mul_pow]; ring)

end
end NearlyMinimax
