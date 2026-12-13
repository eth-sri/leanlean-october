module

public import NearlyMinimax.PairUStatistic

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NearlyMinimax

section
/-! Fourth-moment and row-localization estimates for the actual same-cell
pair-difference score. Responses are allowed to be unbounded. -/

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

section Partition
variable {X B : Type*} [MeasurableSpace X] [Fintype B] [MeasurableSpace B]
  [MeasurableSingletonClass B] [MeasurableEq B]
  {μ : Measure X} [IsProbabilityMeasure μ] (label : X → B) (hlabel : Measurable label)
include hlabel

section
variable (g : X → ℝ)

def labelLocalizedKernel (z : X × X) : ℝ :=
  if label z.1 = label z.2 then g z.2 else 0

variable {g}

theorem labelLocalizedKernel_integrable (hg : Integrable g μ) :
    Integrable (labelLocalizedKernel label g) (μ.prod μ) := by
  have he : labelLocalizedKernel label g =
      {z : X × X | label z.1 = label z.2}.indicator (fun z => g z.2) := rfl
  rw [he]
  exact (hg.comp_snd μ).indicator
    (measurableSet_eq_fun (hlabel.comp measurable_fst) (hlabel.comp measurable_snd))

end

omit hlabel in
theorem labelLocalizedKernel_row {g : X → ℝ} (x : X) :
    (∫ y, labelLocalizedKernel label g (x, y) ∂μ) =
      ∫ y, (label ⁻¹' {label x}).indicator g y ∂μ := by
  congr 1
  funext y
  simp [labelLocalizedKernel, Set.indicator_apply, eq_comm]

section
variable {g : X → ℝ} (hg : Integrable g μ)
include hg

theorem labelLocalizedKernel_integral_le
    {M : ℝ} (hloc : ∀ c : B,
      (∫ x, (label ⁻¹' {c}).indicator g x ∂μ) ≤ M * μ.real (label ⁻¹' {c})) :
    (∫ z, labelLocalizedKernel label g z ∂μ.prod μ) ≤
      M * ∑ c : B, μ.real (label ⁻¹' {c}) ^ 2 := by
  rw [integral_prod _ (labelLocalizedKernel_integrable label hlabel hg)]
  simp_rw [labelLocalizedKernel_row label]
  have hi := (labelLocalizedKernel_integrable label hlabel hg).integral_prod_left
  simp_rw [labelLocalizedKernel_row label] at hi
  calc
    _ ≤ ∫ x, M * μ.real (label ⁻¹' {label x}) ∂μ := by
      have partition_mass_integrable :
          Integrable (fun x => μ.real (label ⁻¹' {label x})) μ := by
        have hm : Measurable (fun x => μ.real (label ⁻¹' {label x})) :=
          (measurable_of_countable (fun c : B => μ.real (label ⁻¹' {c}))).comp hlabel
        apply (MemLp.of_bound hm.aestronglyMeasurable 1 (p := 1) ?_).integrable (by norm_num)
        filter_upwards [] with x
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
      apply integral_mono hi (partition_mass_integrable.const_mul M)
      exact fun x => hloc (label x)
    _ = _ := by
      rw [integral_const_mul,
        finite_label_integral μ label hlabel (fun c => μ.real (label ⁻¹' {c}))]
      ring

theorem labelLocalizedKernel_integral :
    (∫ z, labelLocalizedKernel label g z ∂μ.prod μ) =
      ∑ c : B, μ.real (label ⁻¹' {c}) *
        (∫ x, (label ⁻¹' {c}).indicator g x ∂μ) := by
  rw [integral_prod _ (labelLocalizedKernel_integrable label hlabel hg)]
  simp_rw [labelLocalizedKernel_row label]
  exact finite_label_integral μ label hlabel
    (fun c => ∫ x, (label ⁻¹' {c}).indicator g x ∂μ)

end

omit hlabel in
theorem sameLabelKernel_mul_eq_sum {r : X → ℝ} (z : X × X) :
    sameLabelKernel label z * r z.1 * r z.2 =
      ∑ c : B, (label ⁻¹' {c}).indicator r z.1 * (label ⁻¹' {c}).indicator r z.2 := by
  rw [Finset.sum_eq_single (label z.1)]
  · by_cases he : label z.1 = label z.2
    · simp [sameLabelKernel, Set.indicator_apply, he]
    · simp [sameLabelKernel, Set.indicator_apply, he, Ne.symm he]
  · intro c hc hne
    have hn := Ne.symm hne
    simp [*]
  · simp

section
variable (r : X → ℝ) (hr : Integrable r μ)
include hr

def pairWindowScore (V : ℝ) (z : X × X) : ℝ :=
  if label z.1 = label z.2 then (r z.1 - r z.2) ^ 2 / 2 - V else 0

omit hr

theorem pairWindowScore_measurable (hr : Measurable r) (V : ℝ) :
    Measurable (pairWindowScore label r V) := by
  unfold pairWindowScore
  exact Measurable.ite
    (measurableSet_eq_fun (hlabel.comp measurable_fst) (hlabel.comp measurable_snd))
    ((((hr.comp measurable_fst).sub (hr.comp measurable_snd)).pow_const 2
      |>.div_const 2).sub measurable_const) measurable_const

end

omit hlabel in
theorem pairWindowScore_abs_le {r : X → ℝ} (V : ℝ) {z : X × X} :
    |pairWindowScore label r V z| ≤ r z.1 ^ 2 + r z.2 ^ 2 + |V| := by
  unfold pairWindowScore
  split_ifs with h
  · apply le_trans (abs_sub _ _)
    rw [abs_of_nonneg (by positivity : 0 ≤ (r z.1 - r z.2) ^ 2 / 2)]
    nlinarith [sq_nonneg (r z.1 + r z.2)]
  · simp only [abs_zero]
    positivity

omit hlabel in
theorem pairWindowScore_sq_le (r : X → ℝ) (V : ℝ) (z : X × X) :
    pairWindowScore label r V z ^ 2 ≤
      4 * (r z.1 ^ 4 + r z.2 ^ 4) + 2 * V ^ 2 := by
  unfold pairWindowScore
  split_ifs with h
  · have h1 := add_sq_le (a := (r z.1 - r z.2) ^ 2 / 2) (b := -V)
    have h2 := (show Even (4 : ℕ) by decide).add_pow_le
      (a := r z.1) (b := -r z.2)
    norm_num at h2
    nlinarith
  · simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity

theorem pairWindowScore_memLp {r : X → ℝ} (hr : Measurable r) (V : ℝ)
    (h4 : Integrable (fun x => r x ^ 4) μ) :
    MemLp (pairWindowScore label r V) 2 (μ.prod μ) := by
  apply (memLp_two_iff_integrable_sq
    (pairWindowScore_measurable label hlabel r hr V).aestronglyMeasurable).mpr
  apply ((((h4.comp_fst μ).add (h4.comp_snd μ)).const_mul 4).add (integrable_const _)).mono'
    ((pairWindowScore_measurable label hlabel r hr V).pow_const 2).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pairWindowScore_sq_le label r V z

theorem pairWindowScore_energy_le {r : X → ℝ} (hr : Measurable r) (V M4 : ℝ)
    (h4 : Integrable (fun x => r x ^ 4) μ)
    (hloc : ∀ c : B, (∫ x, (label ⁻¹' {c}).indicator (fun x => r x ^ 4) x ∂μ) ≤
      M4 * μ.real (label ⁻¹' {c})) :
    (∫ z, pairWindowScore label r V z ^ 2 ∂μ.prod μ) ≤
      (8 * M4 + 2 * V ^ 2) * ∑ c : B, μ.real (label ⁻¹' {c}) ^ 2 := by
  let L := labelLocalizedKernel label (fun x => r x ^ 4)
  have hiL :=
    labelLocalizedKernel_integrable label hlabel h4
  have hiD := (sameLabelKernel_memLp μ hlabel).integrable (by norm_num)
  have hd : Integrable (fun z : X × X => 4 * (L z + L z.swap) +
      2 * V ^ 2 * sameLabelKernel label z) (μ.prod μ) :=
    ((hiL.add hiL.swap).const_mul 4).add (hiD.const_mul _)
  have pairWindowScore_local_sq_le (z : X × X) :
      pairWindowScore label r V z ^ 2 ≤
        4 * (labelLocalizedKernel label (fun x => r x ^ 4) z +
          labelLocalizedKernel label (fun x => r x ^ 4) z.swap) +
        2 * V ^ 2 * sameLabelKernel label z := by
    by_cases h : label z.1 = label z.2
    · have hb := pairWindowScore_sq_le label r V z
      simp only [pairWindowScore, labelLocalizedKernel, sameLabelKernel,
        Prod.fst_swap, Prod.snd_swap, if_pos h, if_pos h.symm] at hb ⊢
      nlinarith
    · simp [pairWindowScore, labelLocalizedKernel, sameLabelKernel, h, Ne.symm h]
  have hb := integral_mono (pairWindowScore_memLp label hlabel hr V h4).integrable_sq
    hd pairWindowScore_local_sq_le
  rw [integral_add
      (f := fun z : X × X => 4 * (L z + L z.swap))
      (g := fun z => 2 * V ^ 2 * sameLabelKernel label z)
      ((hiL.add hiL.swap).const_mul 4) (hiD.const_mul _),
    integral_const_mul, integral_add (f := L) (g := fun z => L z.swap) hiL hiL.swap,
    integral_prod_swap L, integral_const_mul, sameLabelKernel_integral hlabel] at hb
  have hL := labelLocalizedKernel_integral_le label hlabel h4 hloc
  linarith

variable (r : X → ℝ) (hr : Measurable r) {V M2 M4 cap : ℝ} (hM2 : 0 ≤ M2) (hcap : 0 ≤ cap)
  (h2 : Integrable (fun x => r x ^ 2) μ) (h4 : Integrable (fun x => r x ^ 4) μ)
  (hglobal : (∫ x, r x ^ 4 ∂μ) ≤ M4)
  (hloc : ∀ c : B, (∫ x, (label ⁻¹' {c}).indicator (fun x => r x ^ 2) x ∂μ) ≤
      M2 * μ.real (label ⁻¹' {c}))
include hr h2 hloc

include hM2 hcap h4 hglobal

theorem pairWindowScore_row_energy_le
    (hmass : ∀ c : B, μ.real (label ⁻¹' {c}) ≤ cap) :
    (∫ x, (∫ y, pairWindowScore label r V (x, y) ∂μ) ^ 2 ∂μ) ≤
      2 * cap ^ 2 * (M4 + (|V| + M2) ^ 2) := by
  have hd : Integrable (fun x => 2 * cap ^ 2 * (r x ^ 4 + (|V| + M2) ^ 2)) μ :=
    (h4.add (integrable_const _)).const_mul _
  have hp : ∀ x, (∫ y, pairWindowScore label r V (x, y) ∂μ) ^ 2 ≤
      2 * cap ^ 2 * (r x ^ 4 + (|V| + M2) ^ 2) := by
    intro x
    let p := μ.real (label ⁻¹' {label x})
    have hpc := hmass (label x)
    have hb :
        |∫ y, pairWindowScore label r V (x, y) ∂μ| ≤
          μ.real (label ⁻¹' {label x}) * (r x ^ 2 + |V| + M2) := by
      let A := label ⁻¹' {label x}
      have hA : MeasurableSet A := (measurableSet_singleton _).preimage hlabel
      let e := fun y => A.indicator (fun y => r x ^ 2 + r y ^ 2 + |V|) y
      have hiE :=
        (((integrable_const (r x ^ 2)).add h2).add (integrable_const |V|)).indicator hA
      have hpoint : ∀ y, ‖pairWindowScore label r V (x, y)‖ ≤ e y := by
        intro y
        by_cases he : label x = label y
        · simpa only [Real.norm_eq_abs, e, A, Set.indicator_of_mem
            (show y ∈ A from he.symm)] using pairWindowScore_abs_le label V
        · simp [pairWindowScore, e, A, Set.indicator_apply, he, Ne.symm he]
      have hiS : Integrable (fun y => pairWindowScore label r V (x, y)) μ := by
        apply hiE.mono' ((pairWindowScore_measurable label hlabel r hr V).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        exact Eventually.of_forall hpoint
      have hb : |∫ y, pairWindowScore label r V (x, y) ∂μ| ≤ ∫ y, e y ∂μ := by
        apply Eq.trans_le (Real.norm_eq_abs _).symm
        apply le_trans (norm_integral_le_integral_norm _)
        exact integral_mono hiS.norm hiE hpoint
      have heq : (∫ y, e y ∂μ) = μ.real A * (r x ^ 2 + |V|) +
          ∫ y, A.indicator (fun y => r y ^ 2) y ∂μ := by
        dsimp [e]
        rw [integral_indicator hA]
        have he : (fun y => r x ^ 2 + r y ^ 2 + |V|) =
            (fun y => (r x ^ 2 + |V|) + r y ^ 2) := by funext y; ring
        rw [he, integral_add (integrable_const _) h2.restrict,
          integral_const, ← integral_indicator hA]
        simp only [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
      grind
    calc
      _ = _ := (sq_abs _).symm
      _ ≤ _ :=
        pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = p ^ 2 * (r x ^ 2 + (|V| + M2)) ^ 2 := by ring
      _ ≤ cap ^ 2 * (r x ^ 2 + (|V| + M2)) ^ 2 := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg cap)
      _ = _ := by ring
  have hb := integral_mono
    (PairUStatistic.rowIntegral_sq_integrable
      (pairWindowScore_memLp label hlabel hr V h4)) hd hp
  rw [integral_const_mul, integral_add h4 (integrable_const _), integral_const] at hb
  simp at hb
  refine hb.trans (mul_le_mul_of_nonneg_left (add_le_add hglobal le_rfl) ?_)
  positivity

omit hM2 hcap h2 h4 hglobal hloc

theorem pairWindowScore_integral
    (hr2 : MemLp r 2 μ) :
    (∫ z, pairWindowScore label r V z ∂μ.prod μ) =
      ∑ c : B, (μ.real (label ⁻¹' {c}) *
        (∫ x, (label ⁻¹' {c}).indicator (fun x => r x ^ 2) x ∂μ) -
        (∫ x, (label ⁻¹' {c}).indicator r x ∂μ) ^ 2 -
        V * μ.real (label ⁻¹' {c}) ^ 2) := by
  let L := labelLocalizedKernel label (fun x => r x ^ 2)
  let Q := fun z : X × X => sameLabelKernel label z * r z.1 * r z.2
  have hiL :=
    labelLocalizedKernel_integrable label hlabel hr2.integrable_sq
  have hiQ : Integrable (fun z => sameLabelKernel label z * r z.1 * r z.2) (μ.prod μ) := by
    have hr := hr2.integrable (by norm_num)
    simp_rw [sameLabelKernel_mul_eq_sum label]
    apply integrable_finsetSum
    intro c hc
    exact (hr.indicator ((measurableSet_singleton _).preimage hlabel)).mul_prod
      (hr.indicator ((measurableSet_singleton _).preimage hlabel))
  have heq : pairWindowScore label r V =
      (fun z : X × X => (L z + L z.swap) / 2 - Q z - V * sameLabelKernel label z) := by
    funext z
    dsimp [pairWindowScore, L, Q, labelLocalizedKernel, sameLabelKernel]
    grind
  rw [heq, integral_sub
      (f := fun z : X × X => (L z + L z.swap) / 2 - Q z)
      (g := fun z => V * sameLabelKernel label z)
      (((hiL.add hiL.swap).div_const 2).sub hiQ) (((sameLabelKernel_memLp μ hlabel).integrable (by norm_num)).const_mul V),
    integral_sub (f := fun z : X × X => (L z + L z.swap) / 2) (g := Q)
      ((hiL.add hiL.swap).div_const 2) hiQ,
    integral_div, integral_add (f := L) (g := fun z => L z.swap) hiL hiL.swap,
    integral_prod_swap, integral_const_mul]
  dsimp [L, Q]
  have sameLabelKernel_mul_integral :
      (∫ z, sameLabelKernel label z * r z.1 * r z.2 ∂μ.prod μ) =
        ∑ c : B, (∫ x, (label ⁻¹' {c}).indicator r x ∂μ) ^ 2 := by
    have hr := hr2.integrable (by norm_num)
    simp_rw [sameLabelKernel_mul_eq_sum label]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro c hc
      rw [integral_prod_mul]
      ring
    · intro c hc
      exact (hr.indicator ((measurableSet_singleton _).preimage hlabel)).mul_prod
        (hr.indicator ((measurableSet_singleton _).preimage hlabel))
  rw [labelLocalizedKernel_integral label hlabel hr2.integrable_sq,
    sameLabelKernel_mul_integral,
    sameLabelKernel_integral hlabel,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end Partition
end

section
/-! Same-cell score moments specialized to the original statistical model. -/

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {C : ModelConstants d} {θ : RegressionParameter d} (hθ : Admissible C θ)
  {A : Set (Covariate d)} (hA : MeasurableSet A) {k : ℕ} (hk : 0 < k) {c : Fin d → Fin k}

def regularObservationLabel :
    Observation d → (Fin d → Fin k) := fun z => regularGridCell hk z.1

variable {hk}

theorem regularObservationLabel_measurable :
    Measurable (regularObservationLabel (d := d) hk) :=
  (regular_grid_cell_measurable hk).comp measurable_fst

theorem regularObservationLabel_fiber :
    (regularObservationLabel (d := d) hk) ⁻¹' {c} =
      Prod.fst ⁻¹' ((regularGridCell hk) ⁻¹' {c}) := rfl

include hθ in
theorem regularObservationLabel_mass :
    (observationLaw θ).real ((regularObservationLabel hk) ⁻¹' {c}) =
      regularGridProbability θ hk c := by
  exact (observationLaw_fst_measurePreserving hθ).measureReal_preimage
    ((measurableSet_singleton c).preimage (regular_grid_cell_measurable hk)).nullMeasurableSet

variable (hk θ)

def regularPairScore :
    Observation d × Observation d → ℝ :=
  pairWindowScore (regularObservationLabel hk) Prod.snd θ.variance

include hθ

variable {θ}

theorem regularPairScore_memLp :
    MemLp (regularPairScore θ hk) 2 ((observationLaw θ).prod (observationLaw θ)) := by
  let := observationLaw_isProbability C θ hθ
  exact pairWindowScore_memLp _
    (regularObservationLabel_measurable) measurable_snd θ.variance
    (observationLaw_response_fourth_integrable hθ)

/-- The regression, evaluated at the observed covariate, is genuinely L². -/
theorem observationLaw_regression_memLp_two :
    MemLp (fun z : Observation d => θ.regression z.1) 2 (observationLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  apply MemLp.of_bound (hθ.2.1.comp measurable_fst).aestronglyMeasurable C.holderBound
  filter_upwards [(observationLaw_fst_measurePreserving hθ).quasiMeasurePreserving.ae
    (designLaw_cube_ae θ)] with z hz
  simpa only [Real.norm_eq_abs, Function.comp_def] using
    admissible_regression_value_bound hθ hz

theorem observationLaw_covariate_integral
    {g : Covariate d → ℝ} (hg : Measurable g) :
    (∫ z, g z.1 ∂observationLaw θ) = ∫ x, g x ∂designLaw θ := by
  have hh := integral_map (μ := observationLaw θ) measurable_fst.aemeasurable
    hg.aestronglyMeasurable
  rw [(observationLaw_fst_measurePreserving hθ).map_eq] at hh
  exact hh.symm

include hA

theorem observationLaw_localized_regression_second :
    (∫ z, (Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 2) z
      ∂observationLaw θ) =
      (∫ z, (Prod.fst ⁻¹' A).indicator (fun z : Observation d => θ.regression z.1 ^ 2) z
        ∂observationLaw θ) + θ.variance * (designLaw θ).real A := by
  have observationLaw_localized_second_integral :
      (∫ z, (Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 2) z
        ∂observationLaw θ) =
        ∫ x, A.indicator (fun x => θ.regression x ^ 2 + θ.variance) x ∂designLaw θ := by
    rw [observationLaw_integral_conditioning hθ
      ((observationLaw_response_memLp_two hθ).integrable_sq.indicator (measurable_fst hA))]
    apply integral_congr_ae
    filter_upwards [admissible_conditional_response_second hθ] with x hx
    by_cases hxa : x ∈ A
    · simpa [hxa] using hx.2.1
    simp [*]
  rw [observationLaw_localized_second_integral]
  have hh := observationLaw_covariate_integral hθ ((hθ.2.1.pow_const 2).indicator hA)
  have hc : (∫ z : Observation d, (Prod.fst ⁻¹' A).indicator
      (fun z => θ.regression z.1 ^ 2) z ∂observationLaw θ) =
      ∫ x, A.indicator (fun x => θ.regression x ^ 2) x ∂designLaw θ := by
    have heq : (fun z : Observation d => (Prod.fst ⁻¹' A).indicator
        (fun z => θ.regression z.1 ^ 2) z) =
        (fun z => A.indicator (fun x => θ.regression x ^ 2) z.1) := by
      funext z
      by_cases hz : z.1 ∈ A <;> simp [Set.indicator, hz]
    simp [*]
  rw [hc, integral_indicator hA, integral_indicator hA]
  let := designLaw_isProbability C θ hθ
  have designLaw_regression_memLp_two : MemLp θ.regression 2 (designLaw θ) := by
    let := designLaw_isProbability C θ hθ
    apply MemLp.of_bound hθ.2.1.aestronglyMeasurable C.holderBound
    filter_upwards [designLaw_cube_ae θ] with x hx
    simpa only [Real.norm_eq_abs] using admissible_regression_value_bound hθ hx
  rw [integral_add designLaw_regression_memLp_two.integrable_sq.restrict
      (integrable_const θ.variance), integral_const]
  simp only [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
  ring

omit hA

/-- Conditional centering makes the score's population mean exactly the
same-cell squared regression increment. -/
theorem regularPairScore_mean_eq_signal :
    (∫ z, regularPairScore θ hk z
      ∂(observationLaw θ).prod (observationLaw θ)) =
      ∫ z, pairWindowScore (regularObservationLabel hk)
        (fun z : Observation d => θ.regression z.1) 0 z
        ∂(observationLaw θ).prod (observationLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  rw [regularPairScore,
    pairWindowScore_integral _
      (regularObservationLabel_measurable) Prod.snd measurable_snd
      (observationLaw_response_memLp_two hθ),
    pairWindowScore_integral _
      (regularObservationLabel_measurable)
      (fun z : Observation d => θ.regression z.1) (hθ.2.1.comp measurable_fst)
      (observationLaw_regression_memLp_two hθ)]
  apply Finset.sum_congr rfl
  intro c hc
  let A := (regularGridCell hk) ⁻¹' {c}
  have hA : MeasurableSet A :=
    (measurableSet_singleton _).preimage (regular_grid_cell_measurable hk)
  have hfirst :
      (∫ z, (Prod.fst ⁻¹' A).indicator (Prod.snd : Observation d → ℝ) z
        ∂observationLaw θ) =
        ∫ z, (Prod.fst ⁻¹' A).indicator (fun z : Observation d => θ.regression z.1) z
          ∂observationLaw θ := by
    rw [observationLaw_localized_first_integral hθ hA]
    have hh := observationLaw_covariate_integral hθ
      (hθ.2.1.indicator hA)
    have heq : (fun z : Observation d => (Prod.fst ⁻¹' A).indicator
        (fun z => θ.regression z.1) z) = (fun z => A.indicator θ.regression z.1) := by
      funext z
      by_cases hz : z.1 ∈ A <;> simp [Set.indicator, hz]
    simp [*]
  rw [regularObservationLabel_mass hθ,
    regularObservationLabel_fiber, hfirst, observationLaw_localized_regression_second hθ hA]
  dsimp [A, regularGridProbability]
  ring

variable (k C)

def regularGridOscillation : ℝ :=
  (2 * ((d : ℝ) + 1) * C.holderBound) *
    (Real.sqrt d * (1 / (k : ℝ))) ^ elementarySmoothness C

theorem regularPairScore_mean_le :
    (∫ z, regularPairScore θ hk z
      ∂(observationLaw θ).prod (observationLaw θ)) ≤
      (regularGridOscillation C k ^ 2 / 2) * regularGridCollisionMass θ hk := by
  let := observationLaw_isProbability C θ hθ
  have hcube := (observationLaw_fst_measurePreserving hθ).quasiMeasurePreserving.ae
    (designLaw_cube_ae θ)
  rw [regularPairScore_mean_eq_signal hθ hk]
  have hb : (∫ z, pairWindowScore (regularObservationLabel hk)
      (fun z : Observation d => θ.regression z.1) 0 z
      ∂(observationLaw θ).prod (observationLaw θ)) ≤
      ∫ z, (regularGridOscillation C k ^ 2 / 2) *
        sameLabelKernel (regularObservationLabel hk) z
        ∂(observationLaw θ).prod (observationLaw θ) := by
    have regularPairSignal_integrable :
        Integrable (pairWindowScore (regularObservationLabel hk)
          (fun z : Observation d => θ.regression z.1) 0)
          ((observationLaw θ).prod (observationLaw θ)) := by
      let := observationLaw_isProbability C θ hθ
      let R := fun z : Observation d => θ.regression z.1
      have h2 := (observationLaw_regression_memLp_two hθ).integrable_sq
      have hd : Integrable (fun z : Observation d × Observation d =>
          R z.1 ^ 2 + R z.2 ^ 2) ((observationLaw θ).prod (observationLaw θ)) :=
        (h2.comp_fst _).add (h2.comp_snd _)
      apply hd.mono'
        (pairWindowScore_measurable _ (regularObservationLabel_measurable)
          R (hθ.2.1.comp measurable_fst) 0).aestronglyMeasurable
      filter_upwards [] with z
      simpa only [abs_zero, add_zero, Real.norm_eq_abs] using
        pairWindowScore_abs_le (regularObservationLabel hk) 0 (z := z)
    apply integral_mono_ae regularPairSignal_integrable
      (((sameLabelKernel_memLp (observationLaw θ)
        (regularObservationLabel_measurable)).integrable (by norm_num)).const_mul _)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcube,
      Measure.quasiMeasurePreserving_snd.ae hcube] with z hz1 hz2
    by_cases he : regularObservationLabel hk z.1 = regularObservationLabel hk z.2
    · have hs := pow_le_pow_left₀ (abs_nonneg _)
        (regular_grid_same_cell_regression_difference θ hθ hz1 hz2 he) 2
      simp only [sq_abs] at hs
      simp only [pairWindowScore, sameLabelKernel, ite_eq_left he, sub_zero, mul_one]
      bound
    · simp [pairWindowScore, sameLabelKernel, he]
  rw [integral_const_mul, sameLabelKernel_integral
    (regularObservationLabel_measurable)] at hb
  simpa only [regularObservationLabel_mass hθ, regularGridCollisionMass] using hb
end

/-!
# The actual all-sample low-smoothness grid allocation

The grid is `k=ceil(4 n^(2/(d+4s)))` and its field amplitude is
`eta=b/k^s`. For `d>=4s`, its design occupancy is at most one, its
numeric score energy is uniformly bounded by `b^4`, and its variance
separation has the exact lower polynomial rate. These are allocation
inequalities; the finite-prior statistical score and legality bridges are
proved separately.
-/

section
variable (d : ℕ) (s b x : ℝ)

def lowSmoothnessGridExponent : ℝ := 2 / ((d : ℝ) + 4 * s)

def lowSmoothnessGrid : ℕ := Nat.ceil (4 * x ^ lowSmoothnessGridExponent d s)

def lowSmoothnessAmplitude : ℝ := b / (lowSmoothnessGrid d s x : ℝ) ^ s

end

section
variable {d : ℕ} {s b x C R Q ρ : ℝ} (hs : 0 < s) (_hb hb : 0 ≤ b) (hd : 4 * s ≤ (d : ℝ))
  (hx : 1 ≤ x)
include hs

theorem lowSmoothnessGridExponent_pos :
    0 < lowSmoothnessGridExponent d s := by
  unfold lowSmoothnessGridExponent
  positivity

include hx

theorem lowSmoothnessGrid_rounding :
    4 * x ^ lowSmoothnessGridExponent d s ≤ (lowSmoothnessGrid d s x : ℝ) ∧
      (lowSmoothnessGrid d s x : ℝ) ≤ 5 * x ^ lowSmoothnessGridExponent d s := by
  have hbase : 1 ≤ x ^ lowSmoothnessGridExponent d s :=
    Real.one_le_rpow hx (lowSmoothnessGridExponent_pos hs).le
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 * x ^ lowSmoothnessGridExponent d s by positivity)
  refine ⟨Nat.le_ceil _, ?_⟩
  change (lowSmoothnessGrid d s x : ℝ) < 4 * x ^ lowSmoothnessGridExponent d s + 1 at hc
  linarith

theorem lowSmoothnessGrid_ge_four :
    4 ≤ lowSmoothnessGrid d s x := by
  have hbase : 1 ≤ x ^ lowSmoothnessGridExponent d s :=
    Real.one_le_rpow hx (lowSmoothnessGridExponent_pos hs).le
  have hh := (lowSmoothnessGrid_rounding (d := d) hs hx).1
  exact_mod_cast (show (4 : ℝ) ≤ (lowSmoothnessGrid d s x : ℝ) by linarith)

theorem lowSmoothnessGrid_positive :
    0 < (lowSmoothnessGrid d s x : ℝ) := by
  have hh := lowSmoothnessGrid_ge_four (d := d) hs hx
  positivity

include hd

theorem lowSmoothness_design_occupancy :
    x * (2 / (lowSmoothnessGrid d s x : ℝ)) ^ d ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hpd : 1 ≤ lowSmoothnessGridExponent d s * d := by
    unfold lowSmoothnessGridExponent
    rw [div_mul_eq_mul_div]
    refine (le_div_iff₀ ?_).2 (by linarith)
    positivity
  have hxp : x ≤ x ^ (lowSmoothnessGridExponent d s * d) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hpd
  have hgrid := pow_le_pow_left₀ (by positivity) (lowSmoothnessGrid_rounding (d := d) hs hx).1 d
  rw [mul_pow, ← Real.rpow_mul_natCast hx0.le] at hgrid
  have hpow : (2 : ℝ) ^ d ≤ (4 : ℝ) ^ d := by gcongr; norm_num
  have hbudget : x * (2 : ℝ) ^ d ≤ (lowSmoothnessGrid d s x : ℝ) ^ d := by
    refine le_trans (mul_le_mul_of_nonneg_left hpow hx0.le) <| le_trans ?_ hgrid
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hxp (by positivity : 0 ≤ (4 : ℝ) ^ d)
  rw [div_pow, ← mul_div_assoc]
  bound

omit hd
include hb

theorem lowSmoothnessAmplitude_nonneg : 0 ≤ lowSmoothnessAmplitude d s b x := by
  unfold lowSmoothnessAmplitude
  positivity

theorem lowSmoothnessAmplitude_le_budget : lowSmoothnessAmplitude d s b x ≤ b := by
  unfold lowSmoothnessAmplitude
  refine div_le_self hb (Real.one_le_rpow ?_ hs.le)
  have hh := lowSmoothnessGrid_ge_four (d := d) hs hx
  bound

omit hb

include _hb in
/-- The full source factor `n² eta⁴/k^d` is bounded uniformly for every `n>=1`. -/
theorem lowSmoothness_numeric_score_budget :
    x ^ 2 * (lowSmoothnessAmplitude d s b x) ^ 4 / (lowSmoothnessGrid d s x : ℝ) ^ d ≤ b ^ 4 := by
  have hk := lowSmoothnessGrid_positive (d := d) hs hx
  have hbudget : x ^ (2 : ℕ) ≤ (lowSmoothnessGrid d s x : ℝ) ^ ((d : ℝ) + 4 * s) := by
    have hx0 : 0 < x := by linarith
    have hden : 0 < (d : ℝ) + 4 * s := by positivity
    have hbase : x ^ lowSmoothnessGridExponent d s ≤ (lowSmoothnessGrid d s x : ℝ) := by
      have hh := (lowSmoothnessGrid_rounding (d := d) hs hx).1
      linarith
    have hh := Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0 _).le hbase hden.le
    rw [← Real.rpow_mul hx0.le] at hh
    have heq : lowSmoothnessGridExponent d s * ((d : ℝ) + 4 * s) = 2 := by
      unfold lowSmoothnessGridExponent
      exact div_mul_cancel₀ _ hden.ne'
    rw [heq, Real.rpow_two] at hh
    order
  have hid : x ^ 2 * (lowSmoothnessAmplitude d s b x) ^ 4 / (lowSmoothnessGrid d s x : ℝ) ^ d =
      b ^ 4 * (x ^ 2 / (lowSmoothnessGrid d s x : ℝ) ^ ((d : ℝ) + 4 * s)) := by
    unfold lowSmoothnessAmplitude
    have hp4 : ((lowSmoothnessGrid d s x : ℝ) ^ s) ^ (4 : ℕ) =
        (lowSmoothnessGrid d s x : ℝ) ^ (4 * s) := by
      rw [← Real.rpow_mul_natCast hk.le]
      congr 1
      norm_num
      ring
    rw [div_pow, hp4, Real.rpow_add hk, Real.rpow_natCast]
    field_simp
  rw [hid]
  bound

/-- The actual variance separation has the paper's all-sample polynomial lower rate. -/
theorem lowSmoothness_variance_separation :
    b ^ 2 / (5 : ℝ) ^ (2 * s) * x ^ (-4 * s / ((d : ℝ) + 4 * s)) ≤
      (lowSmoothnessAmplitude d s b x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hk := lowSmoothnessGrid_positive (d := d) hs hx
  have hupper := Real.rpow_le_rpow hk.le (lowSmoothnessGrid_rounding (d := d) hs hx).2 (show 0 ≤ 2 * s by positivity)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (Real.rpow_pos_of_pos hx0 _).le,
    ← Real.rpow_mul hx0.le] at hupper
  have heq : lowSmoothnessGridExponent d s * (2 * s) = 4 * s / ((d : ℝ) + 4 * s) := by
    unfold lowSmoothnessGridExponent
    ring
  rw [heq] at hupper
  have hh := div_le_div_of_nonneg_left (sq_nonneg b) (Real.rpow_pos_of_pos hk _) hupper
  have hright : (lowSmoothnessAmplitude d s b x) ^ 2 = b ^ 2 / (lowSmoothnessGrid d s x : ℝ) ^ (2 * s) := by
    unfold lowSmoothnessAmplitude
    rw [div_pow, ← Real.rpow_mul_natCast hk.le]
    congr 2
    norm_num
    ring
  rw [hright]
  have hleft : b ^ 2 / ((5 : ℝ) ^ (2 * s) * x ^ (4 * s / ((d : ℝ) + 4 * s))) =
      b ^ 2 / (5 : ℝ) ^ (2 * s) * x ^ (-4 * s / ((d : ℝ) + 4 * s)) := by
    rw [show -4 * s / ((d : ℝ) + 4 * s) = -(4 * s / ((d : ℝ) + 4 * s)) by ring,
      Real.rpow_neg hx0.le]
    ring
  order

include hb

omit hb

/-!
# Optimization of the actual elementary pair grid

This deterministic module optimizes the finite-grid mean-square envelope
`1/n + k^d/(n(n-1)) + k^(-4 rho)` for the actual natural ceiling grid.
The estimator inequality is an explicit input to the final scalar corollary.
-/

def pairGridMSEEnvelope (d : ℕ) (s x : ℝ) : ℝ :=
  1 / x + (lowSmoothnessGrid d s x : ℝ) ^ d / (x * (x - 1)) +
    (lowSmoothnessGrid d s x : ℝ) ^ (-4 * s)

omit hs hx

theorem pairGrid_denominator_bound (hx : 2 ≤ x) :
    x ^ 2 / 2 ≤ x * (x - 1) := by nlinarith

include hs in
theorem pairGridMSEEnvelope_bound (hx : 2 ≤ x) :
    pairGridMSEEnvelope d s x ≤
      (2 * (5 : ℝ) ^ d + 1) * (1 / x + x ^ (-8 * s / ((d : ℝ) + 4 * s))) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hden : 0 < x * (x - 1) := mul_pos hx0 (by linarith)
  have hp : 0 ≤ (lowSmoothnessGrid d s x : ℝ) ^ d := by positivity
  have hfirst : (lowSmoothnessGrid d s x : ℝ) ^ d / (x * (x - 1)) ≤
      2 * ((lowSmoothnessGrid d s x : ℝ) ^ d / x ^ 2) := by
    have hh := div_le_div_of_nonneg_left hp (show 0 < x ^ 2 / 2 by positivity)
      (pairGrid_denominator_bound hx)
    apply hh.trans_eq
    ring
  have lowSmoothnessGrid_pair_variance_budget :
      (lowSmoothnessGrid d s x : ℝ) ^ d / x ^ 2 ≤
        (5 : ℝ) ^ d * x ^ (-8 * s / ((d : ℝ) + 4 * s)) := by
    have hx0 : 0 < x := by linarith
    have hupper := pow_le_pow_left₀ (lowSmoothnessGrid_positive (d := d) hs hx1).le (lowSmoothnessGrid_rounding (d := d) hs hx1).2 d
    rw [mul_pow, ← Real.rpow_mul_natCast hx0.le] at hupper
    have heq : lowSmoothnessGridExponent d s * d - 2 = -8 * s / ((d : ℝ) + 4 * s) := by
      unfold lowSmoothnessGridExponent
      field_simp
      ring
    have hid : (5 : ℝ) ^ d * x ^ (lowSmoothnessGridExponent d s * d) / x ^ (2 : ℕ) =
        (5 : ℝ) ^ d * x ^ (-8 * s / ((d : ℝ) + 4 * s)) := by
      rw [← Real.rpow_two, mul_div_assoc, ← Real.rpow_sub hx0, heq]
    rw [← hid]
    gcongr
  have hvar := mul_le_mul_of_nonneg_left lowSmoothnessGrid_pair_variance_budget
    (by norm_num : (0 : ℝ) ≤ 2)
  have hbias : (lowSmoothnessGrid d s x : ℝ) ^ (-4 * s) ≤ x ^ (-8 * s / ((d : ℝ) + 4 * s)) := by
    have hx0 : 0 < x := by linarith
    have hbase : x ^ lowSmoothnessGridExponent d s ≤ (lowSmoothnessGrid d s x : ℝ) := by
      have hh := (lowSmoothnessGrid_rounding (d := d) hs hx1).1
      linarith
    have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx0 _) hbase (by linarith : -4 * s ≤ 0)
    rw [← Real.rpow_mul hx0.le] at hh
    have heq : lowSmoothnessGridExponent d s * (-4 * s) = -8 * s / ((d : ℝ) + 4 * s) := by
      unfold lowSmoothnessGridExponent
      ring
    grind
  have hcoef : 0 ≤ 2 * (5 : ℝ) ^ d * (1 / x) := by positivity
  unfold pairGridMSEEnvelope
  linarith

include hs

/-- Applying the concrete finite-grid MSE bound gives the elementary root-mean-square rate. -/
theorem pairGrid_rms_of_mse_bound
    (hx : 2 ≤ x) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hRisk : R ^ 2 ≤ C * pairGridMSEEnvelope d s x) :
    R ≤ Real.sqrt (C * (2 * (5 : ℝ) ^ d + 1)) *
      (x ^ (-(1 / 2 : ℝ)) + x ^ (-4 * s / ((d : ℝ) + 4 * s))) := by
  have hx0 : 0 < x := by linarith
  have hsq := Real.sqrt_le_sqrt (hRisk.trans
    (mul_le_mul_of_nonneg_left (pairGridMSEEnvelope_bound (d := d) hs hx) hC))
  rw [Real.sqrt_sq hR, ← mul_assoc, Real.sqrt_mul (by positivity)] at hsq
  apply hsq.trans
  have hadd : Real.sqrt (1 / x + x ^ (-8 * s / ((d : ℝ) + 4 * s))) ≤
      Real.sqrt (1 / x) + Real.sqrt (x ^ (-8 * s / ((d : ℝ) + 4 * s))) := by
    have hA : 0 ≤ 1 / x := by positivity
    have hB : 0 ≤ x ^ (-8 * s / ((d : ℝ) + 4 * s)) := (Real.rpow_pos_of_pos hx0 _).le
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB,
      mul_nonneg (Real.sqrt_nonneg (1 / x)) (Real.sqrt_nonneg (x ^ (-8 * s / ((d : ℝ) + 4 * s))))]
  rw [(show Real.sqrt (1 / x) = x ^ (-(1 / 2 : ℝ)) by
    rw [one_div, Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg hx0.le]), (show Real.sqrt (x ^ (-8 * s / ((d : ℝ) + 4 * s))) = x ^ (-4 * s / ((d : ℝ) + 4 * s)) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      ring)] at hadd
  gcongr

end

section
/-! Actual Borel pair-difference estimators for the original model.
The low-smoothness branch of Proposition elementary-upper is proved from
the actual sampling measure, rather than an assumed risk envelope. -/

set_option backward.isDefEq.respectTransparency false

section
variable {E : Type*} [MeasurableSpace E] {d : ℕ} {θ : RegressionParameter d}
  (C : ModelConstants d) (n : ℕ) {k : ℕ} (hk : 0 < k)

def elementaryDenominatorKernel :
    Observation d × Observation d → ℝ := sameLabelKernel (regularObservationLabel hk)

def elementaryNumeratorKernel :
    Observation d × Observation d → ℝ :=
  pairWindowScore (regularObservationLabel hk) Prod.snd 0

def elementaryNumerator :
    (Fin n → Observation d) → ℝ :=
  PairUStatistic.pairAverage n (elementaryNumeratorKernel hk)

def elementaryDenominator :
    (Fin n → Observation d) → ℝ :=
  PairUStatistic.pairAverage n (elementaryDenominatorKernel hk)

def elementaryFloor (d k : ℕ) : ℝ := 1 / (2 * (k : ℝ) ^ d)

def elementaryGridEstimator :
    Estimator d n :=
  ⟨stabilizedRatio C.varianceLower C.varianceUpper (elementaryFloor d k)
      (elementaryNumerator n hk) (elementaryDenominator n hk),
    stabilizedRatio_measurable _ _ _
      (PairUStatistic.pairAverage_measurable
        (pairWindowScore_measurable _ (regularObservationLabel_measurable)
          Prod.snd measurable_snd 0))
      (PairUStatistic.pairAverage_measurable
        (sameLabelKernel_measurable (regularObservationLabel_measurable)))⟩

theorem elementary_score_identity
    (z : Fin n → Observation d) :
    elementaryNumerator n hk z - θ.variance * elementaryDenominator n hk z =
      PairUStatistic.pairAverage n (regularPairScore θ hk) z := by
  have he : regularPairScore θ hk =
      (fun z => elementaryNumeratorKernel hk z - θ.variance *
        elementaryDenominatorKernel hk z) := by
    funext z
    unfold regularPairScore elementaryNumeratorKernel elementaryDenominatorKernel
      pairWindowScore sameLabelKernel
    split_ifs <;> ring
  have pairAverage_sub_mul :
      PairUStatistic.pairAverage n (fun z => (elementaryNumeratorKernel hk) z - θ.variance *
        (elementaryDenominatorKernel hk) z) z =
        PairUStatistic.pairAverage n (elementaryNumeratorKernel hk) z - θ.variance * PairUStatistic.pairAverage n
          (elementaryDenominatorKernel hk) z := by
    unfold PairUStatistic.pairAverage
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [he, pairAverage_sub_mul]
  rfl

end

section
variable {d n : ℕ} (C : ModelConstants d) {θ : RegressionParameter d}
  (hθ : Admissible C θ) (hn : 2 ≤ n) {k : ℕ} (hk : 0 < k)

def elementaryRowBound : ℝ :=
  responseFourthBound C + (C.varianceUpper + responseSecondBound C) ^ 2

def elementaryKernelBound : ℝ :=
  8 * responseFourthBound C + 2 * C.varianceUpper ^ 2

theorem elementaryRowBound_pos :
    0 < elementaryRowBound C := by
  unfold elementaryRowBound
  exact add_pos_of_pos_of_nonneg (responseFourthBound_pos C) (sq_nonneg _)

theorem elementaryKernelBound_pos :
    0 < elementaryKernelBound C := by
  unfold elementaryKernelBound
  have hh := responseFourthBound_pos C
  positivity

include hθ hn hk

theorem elementary_score_fluctuation_le :
    (∫ z, (PairUStatistic.pairAverage n (regularPairScore θ hk) z -
      ∫ p, regularPairScore θ hk p ∂(observationLaw θ).prod (observationLaw θ)) ^ 2
      ∂sampleLaw θ n) ≤
      8 / (n : ℝ) * (C.densityUpper / (k : ℝ) ^ d) ^ 2 * elementaryRowBound C +
      2 / ((n : ℝ) * (n - 1 : ℕ)) * elementaryKernelBound C *
        (C.densityUpper / (k : ℝ) ^ d) := by
  let := observationLaw_isProbability C θ hθ
  let := sampleLaw_isProbability C θ hθ n
  have he := PairUStatistic.pairAverage_centered_sq_le hn
      (iIndepFun_pi (μ := fun _ : Fin n => observationLaw θ)
        (X := fun _ => id) (fun _ => aemeasurable_id))
      (fun i => measurePreserving_eval (fun _ : Fin n => observationLaw θ) i)
    (pairWindowScore_measurable _ (regularObservationLabel_measurable)
      Prod.snd measurable_snd θ.variance) (regularPairScore_memLp hθ hk)
    (by
      unfold pairWindowScore
      grind)
  have hV0 := C.varianceLower_pos.le.trans hθ.2.2.2.2.2.1
  have hVU := hθ.2.2.2.2.2.2.1
  have hU0 := hV0.trans hVU
  have hC4 := (responseFourthBound_pos C).le
  have hC2 := (responseSecondBound_pos C).le
  have hr : (∫ x, (∫ y, regularPairScore θ hk (x, y) ∂observationLaw θ) ^ 2
      ∂observationLaw θ) ≤
      2 * (C.densityUpper / (k : ℝ) ^ d) ^ 2 * elementaryRowBound C := by
    have regularPairScore_row_energy_le :
        (∫ x, (∫ y, regularPairScore θ hk (x, y) ∂observationLaw θ) ^ 2
          ∂observationLaw θ) ≤
          2 * (C.densityUpper / (k : ℝ) ^ d) ^ 2 *
            (responseFourthBound C + (|θ.variance| + responseSecondBound C) ^ 2) := by
      let := observationLaw_isProbability C θ hθ
      let := designLaw_isProbability C θ hθ
      have hρ := (by norm_num : (0 : ℝ) < 1).trans C.one_lt_densityUpper
      apply pairWindowScore_row_energy_le _
        (regularObservationLabel_measurable) Prod.snd measurable_snd (responseSecondBound_pos C).le
        (by positivity) (observationLaw_response_memLp_two hθ).integrable_sq
        (observationLaw_response_fourth_integrable hθ) (by
            simpa using observationLaw_localized_fourth_integral_le hθ MeasurableSet.univ)
      · intro c
        rw [regularObservationLabel_mass hθ,
          regularObservationLabel_fiber]
        exact observationLaw_localized_second_integral_le hθ
          ((measurableSet_singleton _).preimage (regular_grid_cell_measurable hk))
      · intro c
        rw [regularObservationLabel_mass hθ]
        exact regularGridProbability_cap hθ hk c
    apply regularPairScore_row_energy_le.trans
    unfold elementaryRowBound
    rw [abs_of_nonneg hV0]
    gcongr
  have hq := regularGridCollisionMass_upper hθ hk
  have hq0 : 0 ≤ regularGridCollisionMass θ hk := by
    unfold regularGridCollisionMass
    positivity
  have hker : (∫ z, regularPairScore θ hk z ^ 2
      ∂(observationLaw θ).prod (observationLaw θ)) ≤
      elementaryKernelBound C * (C.densityUpper / (k : ℝ) ^ d) := by
    have regularPairScore_kernel_energy_le :
        (∫ z, regularPairScore θ hk z ^ 2
          ∂(observationLaw θ).prod (observationLaw θ)) ≤
          (8 * responseFourthBound C + 2 * θ.variance ^ 2) *
            regularGridCollisionMass θ hk := by
      let := observationLaw_isProbability C θ hθ
      have hh := pairWindowScore_energy_le _
        (regularObservationLabel_measurable) measurable_snd
        θ.variance (responseFourthBound C)
        (observationLaw_response_fourth_integrable hθ) (fun c => by
          rw [@regularObservationLabel_mass _ C θ hθ k hk c,
            regularObservationLabel_fiber]
          exact observationLaw_localized_fourth_integral_le hθ
            ((measurableSet_singleton _).preimage (regular_grid_cell_measurable hk)))
      simpa only [regularObservationLabel_mass hθ,
        regularPairScore, regularGridCollisionMass] using hh
    apply regularPairScore_kernel_energy_le.trans
    unfold elementaryKernelBound
    gcongr
  have hn0 : 0 < (n : ℝ) := by positivity
  convert he.trans (add_le_add
      (mul_le_mul_of_nonneg_left hr (by positivity))
      (mul_le_mul_of_nonneg_left hker (by positivity))) using 1 <;> first | rfl | ring

theorem elementary_score_second_moment_le :
    (∫ z, (elementaryNumerator n hk z - θ.variance * elementaryDenominator n hk z) ^ 2
      ∂sampleLaw θ n) ≤
      8 / (n : ℝ) * (C.densityUpper / (k : ℝ) ^ d) ^ 2 * elementaryRowBound C +
      2 / ((n : ℝ) * (n - 1 : ℕ)) * elementaryKernelBound C *
        (C.densityUpper / (k : ℝ) ^ d) +
      ((regularGridOscillation C k ^ 2 / 2) * (C.densityUpper / (k : ℝ) ^ d)) ^ 2 := by
  let := observationLaw_isProbability C θ hθ
  have hi := iIndepFun_pi (μ := fun _ : Fin n => observationLaw θ)
    (X := fun _ => id) (fun _ => aemeasurable_id)
  have hp := fun i => measurePreserving_eval (fun _ : Fin n => observationLaw θ) i
  have hS := PairUStatistic.pairAverage_memLp_two hi hp (regularPairScore_memLp hθ hk)
  have hmean := PairUStatistic.pairAverage_integral hn hi hp
    (pairWindowScore_measurable _ (regularObservationLabel_measurable)
      Prod.snd measurable_snd θ.variance) (regularPairScore_memLp hθ hk)
  let b := ∫ p, regularPairScore θ hk p ∂(observationLaw θ).prod (observationLaw θ)
  change (∫ z, PairUStatistic.pairAverage n (regularPairScore θ hk) z
    ∂sampleLaw θ n) = b at hmean
  have hEq : (∫ z, PairUStatistic.pairAverage n (regularPairScore θ hk) z ^ 2
      ∂sampleLaw θ n) =
      (∫ z, (PairUStatistic.pairAverage n (regularPairScore θ hk) z - b) ^ 2
        ∂sampleLaw θ n) + b ^ 2 := by
    have hv := variance_eq_sub hS
    have hc := variance_eq_integral hS.aemeasurable
    change variance (fun z => PairUStatistic.pairAverage n (regularPairScore θ hk) z)
      (sampleLaw θ n) = (∫ z, PairUStatistic.pairAverage n (regularPairScore θ hk) z ^ 2
        ∂sampleLaw θ n) - (∫ z, PairUStatistic.pairAverage n (regularPairScore θ hk) z
          ∂sampleLaw θ n) ^ 2 at hv
    change variance (fun z => PairUStatistic.pairAverage n (regularPairScore θ hk) z)
      (sampleLaw θ n) = ∫ z, (PairUStatistic.pairAverage n (regularPairScore θ hk) z -
        ∫ z, PairUStatistic.pairAverage n (regularPairScore θ hk) z ∂sampleLaw θ n) ^ 2
        ∂sampleLaw θ n at hc
    grind
  have hbsq := pow_le_pow_left₀ (by
    rw [regularPairScore_mean_eq_signal hθ hk]
    apply integral_nonneg
    intro z
    unfold pairWindowScore
    split_ifs <;> simp only [sub_zero] <;> positivity)
    ((regularPairScore_mean_le C hθ k hk).trans
      (mul_le_mul_of_nonneg_left (regularGridCollisionMass_upper hθ hk)
        (by positivity))) 2
  simp_rw [elementary_score_identity n hk]
  rw [hEq]
  exact add_le_add (elementary_score_fluctuation_le C hθ hn hk) hbsq

theorem elementary_grid_mse_explicit :
    (∫ z, ((elementaryGridEstimator C n hk).val z - θ.variance) ^ 2
      ∂sampleLaw θ n) ≤
      (64 * C.densityUpper ^ 2 * elementaryRowBound C +
        32 * C.densityUpper ^ 2 * C.varianceUpper ^ 2) / (n : ℝ) +
      (16 * C.densityUpper * (elementaryKernelBound C + C.varianceUpper ^ 2)) *
        (k : ℝ) ^ d / ((n : ℝ) * (n - 1 : ℕ)) +
      2 * C.densityUpper ^ 2 * regularGridOscillation C k ^ 4 := by
  let := observationLaw_isProbability C θ hθ
  let := sampleLaw_isProbability C θ hθ n
  have hi := iIndepFun_pi (μ := fun _ : Fin n => observationLaw θ)
    (X := fun _ => id) (fun _ => aemeasurable_id)
  have hp := fun i => measurePreserving_eval (fun _ : Fin n => observationLaw θ) i
  have hmN : Measurable (elementaryNumerator (d := d) n hk) :=
    PairUStatistic.pairAverage_measurable
      (pairWindowScore_measurable _ (regularObservationLabel_measurable)
        Prod.snd measurable_snd 0)
  have hmD : Measurable (elementaryDenominator (d := d) n hk) :=
    PairUStatistic.pairAverage_measurable
      (sameLabelKernel_measurable (regularObservationLabel_measurable))
  have hk0 : 0 < (k : ℝ) := by positivity
  have hn0 : 0 < (n : ℝ) := by positivity
  have hn1 : 0 < ((n - 1 : ℕ) : ℝ) := by bound
  have ha : 0 < elementaryFloor d k := by unfold elementaryFloor; positivity
  have hM := stabilized_ratio_mse_le hmN hmD (by
    simp_rw [elementary_score_identity n hk]
    exact PairUStatistic.pairAverage_memLp_two hi hp (regularPairScore_memLp hθ hk))
    (PairUStatistic.pairAverage_memLp_two hi hp
      (sameLabelKernel_memLp (observationLaw θ) (regularObservationLabel_measurable)))
    ha hθ.2.2.2.2.2.1 hθ.2.2.2.2.2.2.1 (C.varianceLower_pos.le.trans hθ.2.2.2.2.2.1) (by
        convert regularGridCollisionMass_lower hθ hk using 1
        unfold elementaryFloor
        field_simp)
  have hD :
      (∫ z, (elementaryDenominator n hk z - regularGridCollisionMass θ hk) ^ 2
        ∂sampleLaw θ n) ≤
        4 / (n : ℝ) * (C.densityUpper / (k : ℝ) ^ d) ^ 2 +
        2 / ((n : ℝ) * (n - 1 : ℕ)) * (C.densityUpper / (k : ℝ) ^ d) := by
    let := observationLaw_isProbability C θ hθ
    have he := PairUStatistic.pairAverage_centered_sq_le hn
        (iIndepFun_pi (μ := fun _ : Fin n => observationLaw θ)
          (X := fun _ => id) (fun _ => aemeasurable_id))
        (fun i => measurePreserving_eval (fun _ : Fin n => observationLaw θ) i)
      (sameLabelKernel_measurable (regularObservationLabel_measurable))
      (sameLabelKernel_memLp (observationLaw θ) (regularObservationLabel_measurable))
      (fun x y => (sameLabelKernel_symmetric
        (@regularObservationLabel_measurable _ k hk) (x, y)).symm)
    change (∫ z, (elementaryDenominator n hk z -
        ∫ p, sameLabelKernel (regularObservationLabel hk) p
          ∂(observationLaw θ).prod (observationLaw θ)) ^ 2 ∂sampleLaw θ n) ≤ _ at he
    rw [sameLabelKernel_integral
      (regularObservationLabel_measurable)] at he
    simp only [PairUStatistic.rowIntegral] at he
    rw [sameLabelKernel_row_square_integral
        (regularObservationLabel_measurable),
      sameLabelKernel_square_integral
        (regularObservationLabel_measurable)] at he
    simp only [regularObservationLabel_mass hθ] at he
    exact he.trans (add_le_add
      (mul_le_mul_of_nonneg_left (regularGridCollisionRowEnergy_upper hθ hk) (by positivity))
      (mul_le_mul_of_nonneg_left (regularGridCollisionMass_upper hθ hk) (by positivity)))
  have hb := hM.trans (mul_le_mul_of_nonneg_left
    (add_le_add (elementary_score_second_moment_le C hθ hn hk) (mul_le_mul_of_nonneg_left hD (sq_nonneg _)))
    (by positivity : 0 ≤ 2 / elementaryFloor d k ^ 2))
  change (∫ z, ((elementaryGridEstimator C n hk).val z - θ.variance) ^ 2
    ∂sampleLaw θ n) ≤ _ at hb
  convert hb using 1
  unfold elementaryFloor
  field_simp [hk0.ne', hn0.ne', hn1.ne', pow_ne_zero d hk0.ne']
  <;> ring

def elementaryBiasFactor : ℝ :=
  (2 * ((d : ℝ) + 1) * C.holderBound) ^ 4 * (Real.sqrt d) ^ (4 * elementarySmoothness C)

omit hθ hn

def elementaryUpperConstant : ℝ :=
  (64 * C.densityUpper ^ 2 * elementaryRowBound C +
    32 * C.densityUpper ^ 2 * C.varianceUpper ^ 2) +
    (16 * C.densityUpper * (elementaryKernelBound C + C.varianceUpper ^ 2)) +
    (2 * C.densityUpper ^ 2 * elementaryBiasFactor C)

omit hk

theorem elementaryUpperConstant_pos :
    0 < elementaryUpperConstant C := by
  have hU := (by norm_num : (0 : ℝ) < 1).trans C.one_lt_densityUpper
  have hR := elementaryRowBound_pos C
  have hK := elementaryKernelBound_pos C
  have hB : 0 ≤ elementaryBiasFactor C := by unfold elementaryBiasFactor; positivity
  unfold elementaryUpperConstant
  positivity

include hθ hn hk

theorem elementary_grid_mse_le :
    (∫ z, ((elementaryGridEstimator C n hk).val z - θ.variance) ^ 2
      ∂sampleLaw θ n) ≤ elementaryUpperConstant C *
      (1 / (n : ℝ) + (k : ℝ) ^ d / ((n : ℝ) * (n - 1 : ℕ)) +
        (k : ℝ) ^ (-4 * elementarySmoothness C)) := by
  have hb := elementary_grid_mse_explicit C hθ hn hk
  have regularGridOscillation_fourth :
      regularGridOscillation C k ^ 4 = elementaryBiasFactor C *
        (k : ℝ) ^ (-4 * elementarySmoothness C) := by
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
    have he : ((Real.sqrt d * (1 / (k : ℝ))) ^ elementarySmoothness C) ^ 4 =
        (Real.sqrt d) ^ (4 * elementarySmoothness C) *
          (k : ℝ) ^ (-4 * elementarySmoothness C) := by
      rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), mul_pow,
        ← Real.rpow_mul_natCast (Real.sqrt_nonneg _),
        ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 / (k : ℝ)),
        one_div, Real.inv_rpow hk0.le, ← Real.rpow_neg hk0.le]
      congr 2 <;> ring
    unfold regularGridOscillation elementaryBiasFactor
    grind
  rw [regularGridOscillation_fourth] at hb
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hU := (by norm_num : (0 : ℝ) < 1).trans C.one_lt_densityUpper
  have hR := (elementaryRowBound_pos C).le
  have hK := (elementaryKernelBound_pos C).le
  have hB : 0 ≤ elementaryBiasFactor C := by unfold elementaryBiasFactor; positivity
  apply hb.trans
  let A := 64 * C.densityUpper ^ 2 * elementaryRowBound C +
    32 * C.densityUpper ^ 2 * C.varianceUpper ^ 2
  let B := 16 * C.densityUpper * (elementaryKernelBound C + C.varianceUpper ^ 2)
  let E := 2 * C.densityUpper ^ 2 * elementaryBiasFactor C
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have h1 := mul_le_mul_of_nonneg_right (show A ≤ A + B + E by linarith)
    (show 0 ≤ 1 / (n : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right (show B ≤ A + B + E by linarith)
    (show 0 ≤ (k : ℝ) ^ d / ((n : ℝ) * (n - 1 : ℕ)) by positivity)
  have h3 := mul_le_mul_of_nonneg_right (show E ≤ A + B + E by linarith)
    (Real.rpow_pos_of_pos hk0 (-4 * elementarySmoothness C)).le
  dsimp [A, B, E] at h1 h2 h3
  unfold elementaryUpperConstant
  grind

omit hθ

theorem elementary_grid_worstCaseRisk_le :
    worstCaseRisk C (elementaryGridEstimator C n hk) ≤
      ENNReal.ofReal (elementaryUpperConstant C *
      (1 / (n : ℝ) + (k : ℝ) ^ d / ((n : ℝ) * (n - 1 : ℕ)) +
        (k : ℝ) ^ (-4 * elementarySmoothness C))) := by
  apply iSup_le
  intro θ
  let := sampleLaw_isProbability C θ.val θ.property n
  have hT := (stabilizedRatio_error_memLp (sampleLaw θ.val n)
    (a := elementaryFloor d k)
      (PairUStatistic.pairAverage_measurable
        (pairWindowScore_measurable _ (@regularObservationLabel_measurable _ k hk)
          Prod.snd measurable_snd 0))
      (PairUStatistic.pairAverage_measurable
        (sameLabelKernel_measurable (@regularObservationLabel_measurable _ k hk))) θ.property.2.2.2.2.2.1 θ.property.2.2.2.2.2.2.1).integrable_sq
  change Integrable (fun z => ((elementaryGridEstimator C n hk).val z - θ.val.variance) ^ 2)
    (sampleLaw θ.val n) at hT
  rw [meanSquaredRisk, ← ofReal_integral_eq_lintegral_ofReal hT
    (Eventually.of_forall (fun z => sq_nonneg _))]
  exact ENNReal.ofReal_mono (elementary_grid_mse_le C θ.property hn hk)

def elementaryChosenGrid (n : ℕ) : ℕ :=
  lowSmoothnessGrid d (elementarySmoothness C) n

end

section
variable {d n : ℕ} (C : ModelConstants d)

theorem elementaryChosenGrid_pos (hn : 0 < n) :
    0 < elementaryChosenGrid C n := by
  have hh := lowSmoothnessGrid_ge_four (d := d) (elementarySmoothness_pos C)
    (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
  positivity

def elementaryEstimator (n : ℕ) : Estimator d n :=
  if hn : 2 ≤ n then
    elementaryGridEstimator C n (k := elementaryChosenGrid C n)
      (elementaryChosenGrid_pos C (by omega))
  else constantEstimator d n C.varianceLower

def elementaryRMSConstant : ℝ :=
  2 * Real.sqrt (elementaryUpperConstant C * (2 * (5 : ℝ) ^ d + 1)) +
    (C.varianceUpper - C.varianceLower)

end

variable {d n : ℕ} (C : ModelConstants d) (hs : C.smoothness ≤ 1) (hn : 0 < n)
include hn

/-- All sample sizes, including the one-observation constant estimator.
This gives the full low-smoothness branch of the paper's elementary upper. -/
theorem elementary_rms_upper :
    (worstCaseRisk C (elementaryEstimator C n)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (elementaryRMSConstant C * max
        ((n : ℝ) ^ (-(1 / 2 : ℝ)))
        ((n : ℝ) ^ (-4 * elementarySmoothness C / ((d : ℝ) + 4 * elementarySmoothness C)))) := by
  by_cases hn2 : 2 ≤ n
  · have elementary_rms_upper_of_two_le :
        (worstCaseRisk C (elementaryEstimator C n)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Real.sqrt (elementaryUpperConstant C * (2 * (5 : ℝ) ^ d + 1)) *
            ((n : ℝ) ^ (-(1 / 2 : ℝ)) +
              (n : ℝ) ^ (-4 * elementarySmoothness C / ((d : ℝ) + 4 * elementarySmoothness C)))) := by
      have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn2
      have hC := (elementaryUpperConstant_pos C).le
      let M := elementaryUpperConstant C *
        pairGridMSEEnvelope d (elementarySmoothness C) n
      have hM0 : 0 ≤ M := by
        dsimp [M, pairGridMSEEnvelope]
        bound
      have he : worstCaseRisk C (elementaryEstimator C n) ≤ ENNReal.ofReal M := by
        unfold elementaryEstimator
        rw [dif_pos hn2]
        have hh := elementary_grid_worstCaseRisk_le C hn2
          (elementaryChosenGrid_pos C (by omega))
        convert hh using 1
        dsimp [M, pairGridMSEEnvelope, elementaryChosenGrid]
        simp [*]
      have hh := ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [ENNReal.ofReal_rpow_of_nonneg hM0 (by norm_num), ← Real.sqrt_eq_rpow] at hh
      refine hh.trans (ENNReal.ofReal_mono ?_)
      apply pairGrid_rms_of_mse_bound (elementarySmoothness_pos C) hnR hC (Real.sqrt_nonneg M)
      grind
    apply elementary_rms_upper_of_two_le.trans
    apply ENNReal.ofReal_mono
    have hA : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have hs : 0 ≤ Real.sqrt (elementaryUpperConstant C * (2 * (5 : ℝ) ^ d + 1)) :=
      Real.sqrt_nonneg _
    have hdiam := sub_nonneg.mpr C.variance_interval.le
    have hmax := le_max_left ((n : ℝ) ^ (-(1 / 2 : ℝ)))
      ((n : ℝ) ^ (-4 * elementarySmoothness C / ((d : ℝ) + 4 * elementarySmoothness C)))
    have hmax' := le_max_right ((n : ℝ) ^ (-(1 / 2 : ℝ)))
      ((n : ℝ) ^ (-4 * elementarySmoothness C / ((d : ℝ) + 4 * elementarySmoothness C)))
    have hm0 := hA.trans hmax
    unfold elementaryRMSConstant
    nlinarith
  · have hn1 : n = 1 := by omega
    subst n
    unfold elementaryEstimator
    rw [dif_neg (by decide : ¬2 ≤ (1 : ℕ))]
    have he : worstCaseRisk C (constantEstimator d 1 C.varianceLower) ≤
        ENNReal.ofReal ((C.varianceUpper - C.varianceLower) ^ 2) := by
      apply iSup_le
      intro θ
      exact constantEstimator_risk_bound C θ.val θ.property
    have hh := ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (sub_nonneg.mpr C.variance_interval.le)] at hh
    apply hh.trans
    apply ENNReal.ofReal_mono
    simp only [Nat.cast_one, Real.one_rpow, max_self, mul_one]
    unfold elementaryRMSConstant
    bound

include hs

end

end NearlyMinimax
