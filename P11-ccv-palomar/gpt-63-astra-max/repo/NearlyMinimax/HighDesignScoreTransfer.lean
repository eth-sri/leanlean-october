module

public import NearlyMinimax.HighUnionFieldScore
public import NearlyMinimax.CardinalBandL2

@[expose] public section

noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NearlyMinimax

section
/-! Actual iid membership-cell and normalized-design transfers. The
independent count law and unused-observation factors are derived from the
actual product probability experiment. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ)
  (A : Set α) (hA : MeasurableSet A)

/-- Exact selected-coordinate integral on an actual membership cell.
No independence or binomial-weight premise is supplied. -/
theorem iid_selected_membership_integral
    (S : Finset (Fin n)) (H : (S → α) → ℝ) :
    (∫ x in designMembershipCell A S, H (fun i : S => x i.val)
      ∂Measure.pi (fun _ : Fin n => μ)) =
      (μ.real Aᶜ) ^ (n - S.card) *
        ∫ z, H z ∂Measure.pi (fun _ : S => μ.restrict A) := by
  let μi := fun i => μ.restrict (if i ∈ S then A else Aᶜ)
  have hm : (Measure.pi (fun _ : Fin n => μ)).restrict (designMembershipCell A S) = Measure.pi μi :=
    Measure.restrict_pi_pi (fun _ : Fin n => μ) (fun i => if i ∈ S then A else Aᶜ)
  have hs := measurePreserving_piEquivPiSubtypeProd μi (fun i : Fin n => i ∈ S)
  have hι : (Subtype.fintype (fun i : Fin n => i ∈ S) : Fintype S) = Finset.Subtype.fintype S := Subsingleton.elim _ _
  rw [hι] at hs
  have he := hs.integral_comp' (fun z => H z.1)
  change (∫ x, H (fun i : S => x i.val) ∂Measure.pi μi) = _ at he
  rw [hm, he]
  have hin : (fun i : S => μi i.val) = (fun _ : S => μ.restrict A) := by
    grind
  have hout : (fun i : {i : Fin n // i ∉ S} => μi i.val) =
      (fun _ : {i : Fin n // i ∉ S} => μ.restrict Aᶜ) := by
    grind
  rw [hin, hout]
  have hint := integral_prod_mul (μ := Measure.pi (fun _ : S => μ.restrict A))
    (ν := Measure.pi (fun _ : {i : Fin n // i ∉ S} => μ.restrict Aᶜ)) H (fun _ => (1 : ℝ))
  simp only [mul_one] at hint
  have hcard : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
    simp
  apply Eq.trans hint
  rw [integral_const, smul_eq_mul, mul_one]
  simp only [Measure.real, Measure.pi_univ, Measure.restrict_apply_univ,
    Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow, hcard]
  ring

include hA

/-- Every measurable iid patch admits the true disjoint membership-cell
partition of an integrable data function. -/
theorem iid_integral_eq_membership_sum
    {H : (Fin n → α) → ℝ} (hH : Integrable H (Measure.pi (fun _ : Fin n => μ))) :
    (∫ x, H x ∂Measure.pi (fun _ : Fin n => μ)) =
      ∑ S : Finset (Fin n), ∫ x in designMembershipCell A S, H x
        ∂Measure.pi (fun _ : Fin n => μ) := by
  have hcover : (⋃ S : Finset (Fin n), designMembershipCell A S) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    apply Set.mem_iUnion.mpr
    refine ⟨Finset.univ.filter (fun i => x i ∈ A), ?_⟩
    rw [design_membership_cell_iff]
    simp
  rw [← setIntegral_univ, ← hcover]
  exact integral_iUnion_fintype (fun S => design_membership_cell_measurable hA)
    (design_membership_cells_disjoint A) (fun S => hH.integrableOn)

end

section
/-! Exact sum of window scores under a genuine squared partition of unity.
This algebra counts the common variance derivative once. -/

attribute [local instance] Classical.propDecidable

theorem highMarkedLocalScore_sum_of_partition {J ι E : Type*}
    [Fintype J] [Fintype ι] [DecidableEq ι] [MeasurableSpace E] {n : ℕ}
    (π : J → Measure E) (activation : J → E → ℝ) (a V η : ℝ)
    (p : Fin n → ℝ) (pReset : J → E → Fin n → ℝ)
    (cReset : J → E → ι → ℝ) (g w : J → Fin n → ℝ)
    (φ : J → Fin n → ι → ℝ) (c : J → ι → ℝ) (f : Fin n → ℝ)
    (hreg : ∀ j, coefficientRegression η (g j) (w j) (φ j) (c j) = f)
    (hpartition : ∀ i, ∑ j, (w j i)^2 = 1) (y : Fin n → Fin 3) :
    (∑ j, highMarkedLocalScore (π j) (activation j) a V η p (pReset j)
      (cReset j) (g j) (w j) (φ j) (c j) y) =
    ((∑ j, highMarkedResponseAction (π j) (activation j) a V η
      (pReset j) (cReset j) (g j) (w j) (φ j) y) -
      η^2*(∏ i, p i)*∑ i, ternaryVarianceDerivative a (y i)*
        ∏ l ∈ (Finset.univ : Finset (Fin n)).erase i, ternaryMass a (f l) V (y l)) /
      ((∏ i, p i)*∏ i, ternaryMass a (f i) V (y i)) := by
  unfold highMarkedLocalScore highResponseProduct highResponseVarianceTerm
  simp_rw [hreg]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  congr 2
  trans η^2*(∏ i, p i)*∑ j, ∑ i, (w j i)^2 *
    (ternaryVarianceDerivative a (y i)*∏ l ∈ Finset.univ.erase i,
      ternaryMass a (f l) V (y l))
  · rw [Finset.mul_sum]
  trans η^2*(∏ i, p i)*∑ i, ∑ j, (w j i)^2 *
      (ternaryVarianceDerivative a (y i)*∏ l ∈ Finset.univ.erase i,
        ternaryMass a (f l) V (y l))
  · rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, hpartition, one_mul]
end

section
/-! Actual binomial occupancy under the normalized original design law,
and the exact fixed denominator constant used in the high lower score
energy. Raw normalization and patch volume are derived. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

section
variable {d : ℕ} (p : Covariate d → ℝ)

def highNormalizedDesignLaw : Measure (Covariate d) :=
  (cubeVolume d).withDensity (fun x => ENNReal.ofReal (highNormalizedDensity p x))

variable {p}

theorem high_normalized_design_probability
    (hp : Measurable p) {a b : ℝ} (ha : 0 < a)
    (hb : ∀ᵐ x ∂cubeVolume d, a ≤ p x ∧ p x ≤ b) : IsProbabilityMeasure (highNormalizedDesignLaw p) :=
  normalizedDensityTernaryParameter_design_probability hp ha hb

end

/-- The exact source C_sharp, obtained from one raw density floor and one
normalizing mass floor in the selected likelihood. -/
def highFixedScoreDenominator (pMinus cMass : ℝ) : ℝ := (pMinus ^ 2 * cMass)⁻¹

theorem high_fixed_score_denominator_pos {pMinus cMass : ℝ} (hp : 0 < pMinus) (hc : 0 < cMass) :
    0 < highFixedScoreDenominator pMinus cMass := by
  unfold highFixedScoreDenominator
  positivity
end

section
/-! The actual iid membership partition gives the finite factorial
score-energy series. The selected-observation spatial integrals remain
explicit, so this bridge does not assume a global score budget. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {n : ℕ}
  {A : Set α} (hA : MeasurableSet A) {E : (Fin n → α) → ℝ}
  (hE : Integrable E (Measure.pi (fun _ : Fin n => μ)))
  {H : (S : Finset (Fin n)) → (S → α) → ℝ}
  (hH : ∀ S, Integrable (H S) (Measure.pi (fun _ : S => μ.restrict A)))
  (hHn : ∀ S z, 0 ≤ H S z)
  (hdom : ∀ S x, x ∈ designMembershipCell A S → E x ≤ H S (fun i : S => x i.val))
  {ψ : ℝ} (hψ : 0 ≤ ψ) {J : ℕ → ℝ} (hJ : ∀ r, 0 ≤ J r)
  (hspatial : ∀ S : Finset (Fin n), (∫ z, H S z ∂Measure.pi (fun _ : S => μ.restrict A)) ≤ ψ ^ S.card * J S.card)
include hA hE hH hHn hdom hspatial

theorem iid_local_energy_le_binomial_spatial_series :
    (∫ x, E x ∂Measure.pi (fun _ : Fin n => μ)) ≤
      ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * ψ ^ r * J r := by
  calc
    _ ≤ ∑ S : Finset (Fin n), ∫ z, H S z ∂Measure.pi (fun _ : S => μ.restrict A) :=
      by
        rw [iid_integral_eq_membership_sum μ n A hA hE]
        apply Finset.sum_le_sum
        intro S hS
        have hm : (Measure.pi (fun _ : Fin n => μ)).restrict (designMembershipCell A S) =
            Measure.pi (fun i => μ.restrict (if i ∈ S then A else Aᶜ)) :=
          Measure.restrict_pi_pi _ _
        have hs := measurePreserving_piEquivPiSubtypeProd
          (fun i : Fin n => μ.restrict (if i ∈ S then A else Aᶜ)) (fun i => i ∈ S)
        have hι : (Subtype.fintype (fun i : Fin n => i ∈ S) : Fintype S) = Finset.Subtype.fintype S :=
          Subsingleton.elim _ _
        rw [hι] at hs
        have hp : Integrable (fun z : (S → α) × ({i : Fin n // i ∉ S} → α) => H S z.1)
            ((Measure.pi (fun _ : S => μ.restrict A)).prod
              (Measure.pi (fun _ : {i : Fin n // i ∉ S} => μ.restrict Aᶜ))) := by
          have hh := (hH S).mul_prod (integrable_const (1 : ℝ)
            (μ := Measure.pi (fun _ : {i : Fin n // i ∉ S} => μ.restrict Aᶜ)))
          grind
        have hselected : Integrable (fun x : Fin n → α => H S (fun i : S => x i.val))
            ((Measure.pi (fun _ : Fin n => μ)).restrict (designMembershipCell A S)) := by
          rw [hm]
          have hin : (fun i : S => μ.restrict (if i.val ∈ S then A else Aᶜ)) =
              (fun _ : S => μ.restrict A) := by
            funext i
            rw [ite_eq_left i.property]
          have hout : (fun i : {i : Fin n // i ∉ S} => μ.restrict (if i.val ∈ S then A else Aᶜ)) =
              (fun _ : {i : Fin n // i ∉ S} => μ.restrict Aᶜ) := by
            funext i
            rw [ite_eq_right i.property]
          rw [hin, hout] at hs
          have hh := (hs.integrable_comp_emb (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => α)
            (fun i => i ∈ S)).measurableEmbedding).mpr hp
          solve_by_elim

        refine le_trans ?_ <| Eq.trans_le (iid_selected_membership_integral μ n A S (H S)) ?_
        · apply integral_mono_ae hE.integrableOn hselected
          filter_upwards [ae_restrict_mem (design_membership_cell_measurable hA)] with x hx
          bound
        · have hmass : (μ.real Aᶜ) ^ (n - S.card) ≤ 1 := pow_le_one₀ measureReal_nonneg measureReal_le_one
          exact (mul_le_mul_of_nonneg_right hmass (integral_nonneg (hHn S))).trans_eq (one_mul _)
    _ ≤ _ :=
      Finset.sum_le_sum (fun S _ => hspatial S)
    _ = _ := by
      let F := fun r => ψ ^ r * J r
      have finset_sum_cardinality :
          (∑ S : Finset (Fin n), F S.card) =
            ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * F r := by
        have h := Finset.sum_powerset (Finset.univ : Finset (Fin n)) (fun S => F S.card)
        simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
        rw [h]
        apply Finset.sum_congr rfl
        intro r hr
        simpa only [Finset.sum_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat] using
            (Finset.sum_powersetCard r (Finset.univ : Finset (Fin n)) F)
      rw [finset_sum_cardinality]
      grind

include hψ hJ

theorem iid_local_energy_le_factorial_spatial_series :
    (∫ x, E x ∂Measure.pi (fun _ : Fin n => μ)) ≤
      ∑ r ∈ Finset.range (n + 1), ((n : ℝ) * ψ) ^ r / (r.factorial : ℝ) * J r := by
  refine (iid_local_energy_le_binomial_spatial_series hA hE hH hHn hdom hspatial).trans ?_
  apply Finset.sum_le_sum
  intro r hr
  apply LE.le.trans_eq (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div r n) (pow_nonneg hψ r)) (hJ r))
  ring
end

section
/-! True selected normalized-design score energies. The squared likelihood
ratio cancels against the genuine response and design density, leaving
the source fixed denominator constant and the raw spatial numerator. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

section
variable {κ α : Type*} [Fintype κ] [MeasurableSpace α] {μ : Measure α}
  [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f)
  (hprob : IsProbabilityMeasure (μ.withDensity f))
include hf hprob

theorem fintype_probability_pi_withDensity :
    Measure.pi (fun _ : κ => μ.withDensity f) =
      (Measure.pi (fun _ : κ => μ)).withDensity (fun x => ∏ i, f (x i)) := by
  let _ := hprob
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator]
  · have he (x : κ → α) :
        (Set.pi Set.univ s).indicator (fun x => ∏ i, f (x i)) x =
          ∏ i, (s i).indicator f (x i) := by
      by_cases h : ∀ i, x i ∈ s i
      · simp [Set.indicator_of_mem, Set.mem_pi, h]
      · obtain ⟨i, hi⟩ := not_forall.mp h
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi f)]
        apply Set.indicator_of_notMem
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
        exact not_forall.mpr ⟨i, hi⟩
    simp_rw [he]
    have hG := fun i => hf.indicator (hs i)
    change (∫⁻ x, ∏ i, (fun i => (s i).indicator f) i (x i) ∂Measure.pi (fun _ : κ => μ)) = _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
      (iIndepFun_pi (fun i => (hG i).aemeasurable))
      (fun i => (hG i).comp (measurable_pi_apply i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [(measurePreserving_eval (fun _ : κ => μ) i).lintegral_comp (hG i)]
    change (∫⁻ b, (s i).indicator f b ∂μ) = _
    simp [*]
  · exact MeasurableSet.univ_pi hs

theorem fintype_probability_pi_restrict_withDensity
    {A : Set α} (hA : MeasurableSet A) :
    Measure.pi (fun _ : κ => (μ.withDensity f).restrict A) =
      (Measure.pi (fun _ : κ => μ.restrict A)).withDensity (fun x => ∏ i, f (x i)) := by
  rw [← Measure.restrict_pi_pi,
    fintype_probability_pi_withDensity hf hprob,
    restrict_withDensity (MeasurableSet.univ_pi (fun _ => hA)),
    Measure.restrict_pi_pi]

end

section
variable {κ α : Type*} [Fintype κ] (m : ℝ) (hm : 0 < m) (p : α → ℝ) (q : α → Fin 3 → ℝ)
  (hq : ∀ x y, 0 ≤ q x y) (R : (κ → α) → (κ → Fin 3) → ℝ) (x : κ → α) (y : κ → Fin 3)
  (hp : ∀ i, 0 < p (x i))

def selectedRawLikelihood : ℝ :=
  (∏ i, p (x i)) * ∏ i, q (x i) (y i)

def selectedConditionalScoreEnergy : ℝ :=
  ∑ y : κ → Fin 3, (∏ i, q (x i) (y i)) * (R x y / selectedRawLikelihood p q x y) ^ 2

def selectedRawSquareEnergy : ℝ :=
  ∑ y : κ → Fin 3, (R x y) ^ 2

include hq

omit hq
include hp

theorem selected_raw_likelihood_positive
    (hq : ∀ i, 0 < q (x i) (y i)) :
    0 < selectedRawLikelihood p q x y :=
  mul_pos (Finset.prod_pos (fun i _ => hp i)) (Finset.prod_pos (fun i _ => hq i))

include hm

omit hm hp

end

variable {κ α : Type*} [Fintype κ] [MeasurableSpace α] (μ : Measure α)
  [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A) {m : ℝ} (hm : 0 < m)
  {p : α → ℝ} (hpMeas : Measurable p) {q : α → Fin 3 → ℝ} (R : (κ → α) → (κ → Fin 3) → ℝ)
  (hprob : IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (p x / m))))
  (hp : ∀ x ∈ A, 0 < p x) (hq : ∀ x ∈ A, ∀ y, 0 < q x y)
include hA hm hp hq

theorem normalized_selected_score_density_cancel_ae :
    (fun x => (∏ i, ENNReal.ofReal (p (x i) / m)).toReal *
      selectedConditionalScoreEnergy p q R x) =ᵐ[Measure.pi (fun _ : κ => μ.restrict A)]
      (fun x => ∑ y : κ → Fin 3,
        (m ^ Fintype.card κ * selectedRawLikelihood p q x y)⁻¹ * (R x y) ^ 2) := by
  have hmem : ∀ᵐ x ∂Measure.pi (fun _ : κ => μ.restrict A), ∀ i, x i ∈ A :=
    ae_all_iff.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem hA))
  filter_upwards [hmem] with x hx
  have he : (∏ i, ENNReal.ofReal (p (x i) / m)).toReal = ∏ i, p (x i) / m := by
    rw [ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i hi
    exact ENNReal.toReal_ofReal (div_nonneg (hp _ (hx i)).le hm.le)
  rw [he]
  unfold selectedConditionalScoreEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  unfold selectedRawLikelihood
  field_simp

include hpMeas hprob

omit hm hpMeas hprob hp hq

theorem normalized_selected_score_energy_integrable_bound {pMinus cMass : ℝ}
    (hpMinus : 0 < pMinus) (hcMass : 0 < cMass) (hm : pMinus ≤ m)
    {p : α → ℝ} (hpMeas : Measurable p) {q : α → Fin 3 → ℝ}
    (hqMeas : ∀ y, Measurable (fun x => q x y))
    {R : (κ → α) → (κ → Fin 3) → ℝ} (hR : ∀ y, Measurable (fun x => R x y))
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (p x / m))))
    (hp : ∀ x ∈ A, pMinus ≤ p x) (hq : ∀ x ∈ A, ∀ y, cMass ≤ q x y)
    (hRaw : Integrable (selectedRawSquareEnergy R) (Measure.pi (fun _ : κ => μ.restrict A))) :
    Integrable (selectedConditionalScoreEnergy p q R)
      (Measure.pi (fun _ : κ => (μ.withDensity (fun z => ENNReal.ofReal (p z / m))).restrict A)) ∧
    (∫ x, selectedConditionalScoreEnergy p q R x
      ∂Measure.pi (fun _ : κ => (μ.withDensity (fun z => ENNReal.ofReal (p z / m))).restrict A)) ≤
      highFixedScoreDenominator pMinus cMass ^ Fintype.card κ *
        ∫ x, selectedRawSquareEnergy R x ∂Measure.pi (fun _ : κ => μ.restrict A) := by
  have hm0 := hpMinus.trans_le hm
  have hpp (x : α) (hx : x ∈ A) := hpMinus.trans_le (hp x hx)
  have hqp (x : α) (hx : x ∈ A) (y : Fin 3) := hcMass.trans_le (hq x hx y)
  let W := fun x => ∑ y : κ → Fin 3,
    (m ^ Fintype.card κ * selectedRawLikelihood p q x y)⁻¹ * (R x y) ^ 2
  have hWMeas : Measurable W := by
    apply Finset.measurable_sum
    intro y hy
    have hqm : Measurable (fun x : κ → α => ∏ i, q (x i) (y i)) :=
      Finset.measurable_prod _ (fun i _ => (hqMeas (y i)).comp (measurable_pi_apply i))
    have hpm : Measurable (fun x : κ → α => ∏ i, p (x i)) :=
      Finset.measurable_prod _ (fun i _ => hpMeas.comp (measurable_pi_apply i))
    unfold selectedRawLikelihood
    fun_prop
  have hmem : ∀ᵐ x ∂Measure.pi (fun _ : κ => μ.restrict A), ∀ i, x i ∈ A :=
    ae_all_iff.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem hA))
  have hWbound : ∀ᵐ x ∂Measure.pi (fun _ : κ => μ.restrict A),
      0 ≤ W x ∧ W x ≤ highFixedScoreDenominator pMinus cMass ^ Fintype.card κ * selectedRawSquareEnergy R x := by
    filter_upwards [hmem] with x hx
    constructor
    · apply Finset.sum_nonneg
      intro y hy
      have hL := selected_raw_likelihood_positive p q x y (fun i => hpp _ (hx i))
        (fun i => hqp _ (hx i) (y i))
      positivity
    · unfold W selectedRawSquareEnergy
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y hy
      have selected_raw_inverse_floor :
          (m ^ Fintype.card κ * selectedRawLikelihood p q x y)⁻¹ ≤
            highFixedScoreDenominator pMinus cMass ^ Fintype.card κ := by
        have hp := fun i => hp _ (hx i)
        have hfac (i : κ) : pMinus ^ 2 * cMass ≤ m * (p (x i) * q (x i) (y i)) := by
          have hpq := mul_le_mul (hp i) ((fun i => hq _ (hx i) (y i)) i) hcMass.le
            (hpMinus.le.trans (hp i))
          have hh := mul_le_mul hm hpq (mul_nonneg hpMinus.le hcMass.le) (hpMinus.le.trans hm)
          nlinarith
        have hprod : (pMinus ^ 2 * cMass) ^ Fintype.card κ ≤
            m ^ Fintype.card κ * selectedRawLikelihood p q x y := by
          calc
            _ = ∏ _i : κ, pMinus ^ 2 * cMass := by simp
            _ ≤ _ :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hfac i)
            _ = _ := by unfold selectedRawLikelihood; rw [Finset.prod_mul_distrib]; simp [Finset.prod_mul_distrib]
        have hleft : 0 < (pMinus ^ 2 * cMass) ^ Fintype.card κ := by positivity
        unfold highFixedScoreDenominator
        rw [inv_pow]
        gcongr
      exact mul_le_mul_of_nonneg_right
        selected_raw_inverse_floor (sq_nonneg _)
  have hJ := hRaw.const_mul (highFixedScoreDenominator pMinus cMass ^ Fintype.card κ)
  have hWI : Integrable W (Measure.pi (fun _ : κ => μ.restrict A)) := by
    apply hJ.mono' hWMeas.aestronglyMeasurable
    filter_upwards [hWbound] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  constructor
  · have hf : Measurable (fun x => ENNReal.ofReal (p x / m)) :=
      ENNReal.measurable_ofReal.comp (hpMeas.div_const m)
    rw [fintype_probability_pi_restrict_withDensity hf hprob hA]
    apply (integrable_withDensity_iff_integrable_smul'
      (Finset.measurable_prod _ (fun i _ => hf.comp (measurable_pi_apply i)))
      (Filter.Eventually.of_forall (fun _ => ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)))).mpr
    exact hWI.congr (normalized_selected_score_density_cancel_ae μ hA hm0 R hpp hqp).symm
  have normalized_selected_score_energy_integral_eq_raw :
      (∫ x, selectedConditionalScoreEnergy p q R x
        ∂Measure.pi (fun _ : κ => (μ.withDensity (fun z => ENNReal.ofReal (p z / m))).restrict A)) =
        ∫ x, ∑ y : κ → Fin 3,
          (m ^ Fintype.card κ * selectedRawLikelihood p q x y)⁻¹ * (R x y) ^ 2
            ∂Measure.pi (fun _ : κ => μ.restrict A) := by
    have hf : Measurable (fun x => ENNReal.ofReal (p x / m)) :=
      ENNReal.measurable_ofReal.comp (hpMeas.div_const m)
    rw [fintype_probability_pi_restrict_withDensity hf hprob hA]
    have hfP : Measurable (fun x : κ → α => ∏ i, ENNReal.ofReal (p (x i) / m)) :=
      Finset.measurable_prod _ (fun i _ => hf.comp (measurable_pi_apply i))
    have he := integral_withDensity_eq_integral_toReal_smul
      (μ := Measure.pi (fun _ : κ => μ.restrict A)) hfP
      (Filter.Eventually.of_forall (fun _ => ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)))
      (selectedConditionalScoreEnergy p q R)
    change (∫ x, selectedConditionalScoreEnergy p q R x
      ∂(Measure.pi (fun _ : κ => μ.restrict A)).withDensity (fun x => ∏ i, ENNReal.ofReal (p (x i) / m))) =
        ∫ x, (∏ i, ENNReal.ofReal (p (x i) / m)).toReal * selectedConditionalScoreEnergy p q R x
          ∂Measure.pi (fun _ : κ => μ.restrict A) at he
    rw [he]
    apply integral_congr_ae
    exact normalized_selected_score_density_cancel_ae μ hA hm0 R hpp hqp
  rw [normalized_selected_score_energy_integral_eq_raw]
  apply LE.le.trans_eq (integral_mono_ae hWI hJ (hWbound.mono (fun x hx => hx.2)))
  exact integral_const_mul _ _
end

section
/-! Exact reduction of the complete marked score to observations inside
its true patch. Density resets and regression windows are unchanged
outside the selected coordinates, so their likelihood factors cancel. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

section
variable {n r : ℕ} (e : Fin r ↪ Fin n) (F : Fin n → ℝ)

theorem finite_product_split_embedding :
    (∏ i : Fin n, F i) =
      (∏ i ∈ (Finset.univ : Finset (Fin n)) \ Finset.univ.map e, F i) * ∏ l : Fin r, F (e l) := by
  rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map e)), Finset.prod_map]

theorem finite_sum_split_embedding :
    (∑ i : Fin n, F i) =
      (∑ i ∈ (Finset.univ : Finset (Fin n)) \ Finset.univ.map e, F i) + ∑ l : Fin r, F (e l) := by
  simp [*]

end

section
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

variable {n r : ℕ} (e : Fin r ↪ Fin n) (π : Measure E) (activation : E → ℝ) (a V η : ℝ)
  (p : Fin n → ℝ) (pReset : E → Fin n → ℝ) (cReset : E → ι → ℝ) (g w : Fin n → ℝ)
  (φ : Fin n → ι → ℝ) (c : ι → ℝ) (y : Fin n → Fin 3) (hpd : ∀ i, p i ≠ 0)
  (hp : ∀ i b, 0 < ternaryMass a (coefficientRegression η g w φ c i) V b)
include hpd hp

theorem high_marked_local_score_ratio :
    highMarkedLocalScore π activation a V η p pReset cReset g w φ c y =
      (∫ z, activation z * (∏ i, pReset z i / p i) *
        ∏ i, ternaryMass a (coefficientRegression η g w φ (cReset z) i) V (y i) /
          ternaryMass a (coefficientRegression η g w φ c i) V (y i) ∂π) -
      η ^ 2 * ∑ i, (w i) ^ 2 * (ternaryVarianceDerivative a (y i) /
        ternaryMass a (coefficientRegression η g w φ c i) V (y i)) := by
  have hpP : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hpd i)
  unfold highMarkedLocalScore highMarkedResponseAction
  rw [sub_div, ← integral_div]
  have hfirst : (fun z => activation z * (∏ i, pReset z i) *
      highResponseProduct a V η g w φ (cReset z) y /
        ((∏ i, p i) * highResponseProduct a V η g w φ c y)) =
      (fun z => activation z * (∏ i, pReset z i / p i) *
        ∏ i, ternaryMass a (coefficientRegression η g w φ (cReset z) i) V (y i) /
          ternaryMass a (coefficientRegression η g w φ c i) V (y i)) := by
    funext z
    simp only [Finset.prod_div_distrib]
    unfold highResponseProduct
    ring
  rw [hfirst]
  congr 1
  trans η ^ 2 * ((∑ i, (w i) ^ 2 * highResponseVarianceTerm a V η g w φ c y i) /
      highResponseProduct a V η g w φ c y)
  · field_simp
  simp_rw [Finset.sum_div, mul_div_assoc,
    high_response_variance_ratio (fun i => hp i (y i))]

end
end

section
/-! Actual response-product marginalization for the selected complete
marked score. Unused responses integrate to one under the true ternary
probability law. -/

set_option backward.isDefEq.respectTransparency false

theorem high_marked_selected_response_energy {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace E] {n r : ℕ} {e : Fin r ↪ Fin n}
    (π : Measure E) (activation : E → ℝ) {a V η : ℝ} (ha : a ≠ 0)
    (p : Fin n → ℝ) (pReset : E → Fin n → ℝ) (cReset : E → ι → ℝ)
    (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ)
    (hpd : ∀ i, p i ≠ 0)
    (hp : ∀ i b, 0 < ternaryMass a (coefficientRegression η g w φ c i) V b)
    (hw : ∀ i, i ∉ Finset.univ.map e → w i = 0)
    (hReset : ∀ z i, i ∉ Finset.univ.map e → pReset z i = p i) :
    (∫ y, highMarkedLocalScore π activation a V η p pReset cReset g w φ c y ^ 2
      ∂Measure.pi (fun i => ternaryIndexMeasure (coefficientRegression η g w φ c i) V ha
        (fun b => (hp i b).le))) =
    ∫ y, highMarkedLocalScore π activation a V η (p ∘ e) (fun z => pReset z ∘ e)
      cReset (g ∘ e) (w ∘ e) (φ ∘ e) c y ^ 2
      ∂Measure.pi (fun l => ternaryIndexMeasure
        (coefficientRegression η (g ∘ e) (w ∘ e) (φ ∘ e) c l) V ha (fun b => (hp (e l) b).le)) := by
  let μ (i : Fin n) := ternaryIndexMeasure (coefficientRegression η g w φ c i) V ha
    (fun b => (hp i b).le)
  have hpres :
      MeasurePreserving (fun y : (Fin n) → (Fin 3) => fun l => y (e l))
        (Measure.pi μ) (Measure.pi (fun l => μ (e l))) := by
    have hc : iIndepFun (fun j (y : (Fin n) → (Fin 3)) => y j) (Measure.pi μ) :=
      iIndepFun_pi (X := fun _ : (Fin n) => (id : (Fin 3) → (Fin 3))) (fun _ => aemeasurable_id)
    have hs := iIndepFun.precomp e.injective hc
    refine ⟨measurable_pi_iff.mpr (fun l => measurable_pi_apply (e l)), ?_⟩
    simpa only [(measurePreserving_eval μ _).map_eq] using (iIndepFun_iff_map_fun_eq_pi_map
        (fun l => (measurable_pi_apply (e l)).aemeasurable)).mp hs
  let H := fun y =>
    highMarkedLocalScore π activation a V η (p ∘ e) (fun z => pReset z ∘ e)
      cReset (g ∘ e) (w ∘ e) (φ ∘ e) c y ^ 2
  have hHm := measurable_of_countable H
  refine Eq.trans ?_ <| Eq.trans
    ((integral_map hpres.measurable.aemeasurable hHm.aestronglyMeasurable).symm.trans
      (congrArg (fun M => ∫ y, H y ∂M) hpres.map_eq))
    rfl
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have high_marked_local_score_selected :
      highMarkedLocalScore π activation a V η p pReset cReset g w φ c y =
        highMarkedLocalScore π activation a V η (p ∘ e) (fun z => pReset z ∘ e)
          cReset (g ∘ e) (w ∘ e) (φ ∘ e) c (y ∘ e) := by
    rw [high_marked_local_score_ratio π activation a V η p pReset cReset g w φ c y hpd hp,
      high_marked_local_score_ratio π activation a V η (p ∘ e) (fun z => pReset z ∘ e)
        cReset (g ∘ e) (w ∘ e) (φ ∘ e) c (y ∘ e) (fun l => hpd (e l))
        (fun l b => hp (e l) b)]
    have hprod (z : E) :
        (∏ i, pReset z i / p i) *
            ∏ i, ternaryMass a (coefficientRegression η g w φ (cReset z) i) V (y i) /
              ternaryMass a (coefficientRegression η g w φ c i) V (y i) =
        (∏ l : Fin r, pReset z (e l) / p (e l)) *
            ∏ l : Fin r, ternaryMass a (coefficientRegression η g w φ (cReset z) (e l)) V (y (e l)) /
              ternaryMass a (coefficientRegression η g w φ c (e l)) V (y (e l)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        finite_product_split_embedding e]
      have ho : (∏ i ∈ (Finset.univ : Finset (Fin n)) \ Finset.univ.map e,
          (pReset z i / p i) *
            (ternaryMass a (coefficientRegression η g w φ (cReset z) i) V (y i) /
              ternaryMass a (coefficientRegression η g w φ c i) V (y i))) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have hiS := (Finset.mem_sdiff.mp hi).2
        rw [hReset z i hiS, div_self (hpd i)]
        have hv : coefficientRegression η g w φ (cReset z) i = coefficientRegression η g w φ c i := by
          simp [coefficientRegression, hw i hiS]
        rw [hv, div_self (hp i (y i)).ne', one_mul]
      simp [*]
    have hsum : (∑ i, (w i) ^ 2 * (ternaryVarianceDerivative a (y i) /
        ternaryMass a (coefficientRegression η g w φ c i) V (y i))) =
        ∑ l : Fin r, (w (e l)) ^ 2 * (ternaryVarianceDerivative a (y (e l)) /
          ternaryMass a (coefficientRegression η g w φ c (e l)) V (y (e l))) := by
      rw [finite_sum_split_embedding e]
      have ho : (∑ i ∈ (Finset.univ : Finset (Fin n)) \ Finset.univ.map e,
          (w i) ^ 2 * (ternaryVarianceDerivative a (y i) /
            ternaryMass a (coefficientRegression η g w φ c i) V (y i))) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [hw i (Finset.mem_sdiff.mp hi).2]
      linarith
    simp_rw [mul_assoc, hprod, hsum]
    rfl
  exact congrArg (fun z : ℝ => z ^ 2)
    high_marked_local_score_selected
end

section
/-! The complete marked generator under its actual iid normalized design.
The factorial series contains genuine raw numerator integrals over the
selected patch observations; no local or global target budget is assumed. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {n : ℕ}
  {A : Set α}

theorem iid_energy_integrable_of_selected
    (hA : MeasurableSet A)
    {E : (Fin n → α) → ℝ} {H : (S : Finset (Fin n)) → (S → α) → ℝ}
    (hH : ∀ S, Integrable (H S) (Measure.pi (fun _ : S => μ.restrict A)))
    (he : ∀ S x, x ∈ designMembershipCell A S → E x = H S (fun i : S => x i.val)) :
    Integrable E (Measure.pi (fun _ : Fin n => μ)) := by
  have hcover : (⋃ S : Finset (Fin n), designMembershipCell A S) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    apply Set.mem_iUnion.mpr
    refine ⟨Finset.univ.filter (fun i => x i ∈ A), ?_⟩
    rw [design_membership_cell_iff]
    simp
  have hi : IntegrableOn E (⋃ S : Finset (Fin n), designMembershipCell A S)
      (Measure.pi (fun _ : Fin n => μ)) := by
    apply integrableOn_finite_iUnion.mpr
    intro S
    let H' := H S
    have hsel :
        IntegrableOn (fun x : Fin n → α => H' (fun i : S => x i.val))
          (designMembershipCell A S) (Measure.pi (fun _ : Fin n => μ)) := by
      rw [IntegrableOn, designMembershipCell, Measure.restrict_pi_pi]
      have hs := measurePreserving_piEquivPiSubtypeProd
        (fun i : Fin n => μ.restrict (if i ∈ S then A else Aᶜ)) (fun i => i ∈ S)
      have hι : (Subtype.fintype (fun i : Fin n => i ∈ S) : Fintype S) = Finset.Subtype.fintype S :=
        Subsingleton.elim _ _
      rw [hι] at hs
      have hin : (fun i : S => μ.restrict (if i.val ∈ S then A else Aᶜ)) =
          (fun _ : S => μ.restrict A) := by
        simp
      have hout : (fun i : {i : Fin n // i ∉ S} => μ.restrict (if i.val ∈ S then A else Aᶜ)) =
          (fun _ : {i : Fin n // i ∉ S} => μ.restrict Aᶜ) := by
        grind
      rw [hin, hout] at hs
      have hh := hs.integrable_comp_of_integrable ((hH S).comp_fst _)
      exact hh
    apply hsel.congr
    filter_upwards [ae_restrict_mem (design_membership_cell_measurable hA)] with x hx
    grind
  simpa only [hcover, integrableOn_univ] using hi

end

section
variable {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

def highMarkedResponseMass (a V η : ℝ) (g w : α → ℝ) (φ : α → ι → ℝ)
    (c : ι → ℝ) (x : α) (y : Fin 3) : ℝ :=
  ternaryMass a (g x + η * w x * ∑ γ, φ x γ * c γ) V y

variable {n : ℕ} (A : Set α) (S : Finset (Fin n)) (r : ℕ) (π : Measure E)
  (activation : E → ℝ) (a V η : ℝ) (ha : a ≠ 0) (p : α → ℝ) (pReset : E → α → ℝ)
  (cReset : E → ι → ℝ) (g w : α → ℝ) (φ : α → ι → ℝ) (c : ι → ℝ) (x : Fin r → α)
  (y : Fin r → Fin 3)

def highMarkedSampleNumerator : ℝ :=
  highMarkedResponseAction π activation a V η (fun z => pReset z ∘ x) cReset
    (g ∘ x) (w ∘ x) (φ ∘ x) y - η ^ 2 * (∏ i, p (x i)) *
      ∑ i, (w (x i)) ^ 2 * highResponseVarianceTerm a V η (g ∘ x) (w ∘ x) (φ ∘ x) c y i

def highMarkedSampleConditionalEnergy : ℝ :=
  selectedConditionalScoreEnergy p (highMarkedResponseMass a V η g w φ c)
    (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x

variable {g φ}

theorem high_marked_sample_score_eq_ratio :
    highMarkedLocalScore π activation a V η (p ∘ x) (fun z => pReset z ∘ x) cReset
      (g ∘ x) (w ∘ x) (φ ∘ x) c y =
    highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c x y /
      selectedRawLikelihood p (highMarkedResponseMass a V η g w φ c) x y := rfl

theorem high_marked_sample_energy_integral
    (hp : ∀ z y, 0 < highMarkedResponseMass a V η g w φ c z y) :
    (∫ y, highMarkedLocalScore π activation a V η (p ∘ x) (fun z => pReset z ∘ x) cReset
      (g ∘ x) (w ∘ x) (φ ∘ x) c y ^ 2
      ∂Measure.pi (fun i => ternaryIndexMeasure
        (coefficientRegression η (g ∘ x) (w ∘ x) (φ ∘ x) c i) V ha (fun y => (hp (x i) y).le))) =
    highMarkedSampleConditionalEnergy r π activation a V η p pReset cReset g w φ c x := by
  rw [ternary_index_product_integral]
  unfold highMarkedSampleConditionalEnergy selectedConditionalScoreEnergy
  simp_rw [← high_marked_sample_score_eq_ratio r π activation a V η p pReset cReset w c x]
  apply Finset.sum_congr (by ext y; simp)
  intro y hy
  rfl

def selectedDesignEnumeration : Fin S.card ≃ S :=
  (S.orderIsoOfFin rfl).toEquiv

def selectedDesignEmbedding : Fin S.card ↪ Fin n :=
  (S.orderEmbOfFin rfl).toEmbedding

theorem selected_design_embedding_map :
    Finset.univ.map (selectedDesignEmbedding S) = S := Finset.map_orderEmbOfFin_univ S rfl

theorem high_marked_design_raw_factorial_series {ν : Measure α} [IsProbabilityMeasure ν]
    (n : ℕ) {A : Set α} (hA : MeasurableSet A) {m pMinus cMass : ℝ}
    (hpMinus : 0 < pMinus) (hcMass : 0 < cMass) (hm : pMinus ≤ m)
    {π : Measure E} {activation : E → ℝ} {a V η : ℝ} (ha : a ≠ 0)
    {p : α → ℝ} (hpMeas : Measurable p) {pReset : E → α → ℝ} {cReset : E → ι → ℝ}
    {g w : α → ℝ} {φ : α → ι → ℝ} {c : ι → ℝ}
    (hqMeas : ∀ y, Measurable (fun x => highMarkedResponseMass a V η g w φ c x y))
    (hprob : IsProbabilityMeasure (ν.withDensity (fun x => ENNReal.ofReal (p x / m))))
    (hpd : ∀ x, pMinus ≤ p x)
    (hp : ∀ x y, cMass ≤ highMarkedResponseMass a V η g w φ c x y)
    (hw : ∀ x, x ∉ A → w x = 0) (hReset : ∀ e x, x ∉ A → pReset e x = p x)
    (hRMeas : ∀ r y, Measurable (fun x => highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c x y))
    (hRaw : ∀ r, Integrable (selectedRawSquareEnergy
      (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c))
        (Measure.pi (fun _ : Fin r => ν.restrict A))) :
    Integrable (highMarkedSampleConditionalEnergy n π activation a V η p pReset cReset g w φ c)
      (Measure.pi (fun _ : Fin n => ν.withDensity (fun x => ENNReal.ofReal (p x / m)))) ∧
    (∫ x, highMarkedSampleConditionalEnergy n π activation a V η p pReset cReset g w φ c x
      ∂Measure.pi (fun _ : Fin n => ν.withDensity (fun x => ENNReal.ofReal (p x / m)))) ≤
      ∑ r ∈ Finset.range (n + 1),
        ((n : ℝ) * highFixedScoreDenominator pMinus cMass) ^ r / (r.factorial : ℝ) *
          ∫ x, selectedRawSquareEnergy
            (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x
              ∂Measure.pi (fun _ : Fin r => ν.restrict A) := by
  let μ := ν.withDensity (fun x => ENNReal.ofReal (p x / m))
  let _ := hprob
  let F (r : ℕ) := highMarkedSampleConditionalEnergy r π activation a V η p pReset cReset g w φ c
  let H (S : Finset (Fin n)) (z : S → α) := F S.card (z ∘ selectedDesignEnumeration S)
  let J (r : ℕ) := ∫ x, selectedRawSquareEnergy
    (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x
      ∂Measure.pi (fun _ : Fin r => ν.restrict A)
  have hp0 (x : α) := (hpMinus.trans_le (hpd x)).ne'
  have hq0 (x : α) (y : Fin 3) := hcMass.trans_le (hp x y)
  have hFI (r : ℕ) := normalized_selected_score_energy_integrable_bound ν hA
    hpMinus hcMass hm hpMeas hqMeas (hRMeas r) hprob
    (fun x _ => hpd x) (fun x _ y => hp x y) (hRaw r)
  have hHI (S : Finset (Fin n)) :=
    finite_pi_reindex_integrable (selectedDesignEnumeration S).symm (hFI S.card).1
  have hEq (S : Finset (Fin n)) (x : Fin n → α) (hx : x ∈ designMembershipCell A S) :
      highMarkedSampleConditionalEnergy n π activation a V η p pReset cReset g w φ c x =
        highMarkedSampleConditionalEnergy S.card π activation a V η p pReset cReset g w φ c
          (x ∘ selectedDesignEmbedding S) := by
    have hmem := design_membership_cell_iff A S x |>.mp hx
    have hwo (i : Fin n) (hi : i ∉ Finset.univ.map (selectedDesignEmbedding S)) : w (x i) = 0 := by
      rw [selected_design_embedding_map] at hi
      simp [*]
    have hro (e : E) (i : Fin n) (hi : i ∉ Finset.univ.map (selectedDesignEmbedding S)) :
        pReset e (x i) = p (x i) := by
      rw [selected_design_embedding_map] at hi
      simp [*]
    have he := high_marked_selected_response_energy π activation ha
      (p ∘ x) (fun z => pReset z ∘ x) cReset (g ∘ x) (w ∘ x) (φ ∘ x) c
      (fun i => hp0 (x i)) (fun i y => hq0 (x i) y) hwo hro
    rw [high_marked_sample_energy_integral n π activation a V η ha p pReset cReset w c x hq0] at he
    change _ = (∫ y, highMarkedLocalScore π activation a V η (p ∘ (x ∘ selectedDesignEmbedding S))
      (fun z => pReset z ∘ (x ∘ selectedDesignEmbedding S)) cReset
      (g ∘ (x ∘ selectedDesignEmbedding S)) (w ∘ (x ∘ selectedDesignEmbedding S))
      (φ ∘ (x ∘ selectedDesignEmbedding S)) c y ^ 2 ∂_) at he
    exact he.trans
      (high_marked_sample_energy_integral S.card π activation a V η ha p pReset cReset w c (x ∘ selectedDesignEmbedding S) hq0)
  have hFn :=
    iid_energy_integrable_of_selected hA hHI hEq
  refine ⟨hFn, ?_⟩
  apply iid_local_energy_le_factorial_spatial_series hA hFn hHI
    (fun S z => Finset.sum_nonneg (fun y _ => mul_nonneg (Finset.prod_nonneg (fun i _ => (fun x y => (hq0 x y).le) _ _))
  (sq_nonneg _))) (fun S x hx => (hEq S x hx).le) (high_fixed_score_denominator_pos hpMinus hcMass).le
    (fun r => integral_nonneg (fun x => Finset.sum_nonneg (fun y _ => sq_nonneg _)))
  intro S
  change (∫ z, F S.card (z ∘ selectedDesignEnumeration S) ∂Measure.pi (fun _ : S => μ.restrict A)) ≤ _
  have he : (∫ z, F S.card (z ∘ selectedDesignEnumeration S) ∂Measure.pi (fun _ : S => μ.restrict A)) =
      ∫ z, F S.card z ∂Measure.pi (fun _ : Fin S.card => μ.restrict A) :=
    finite_pi_reindex_integral (selectedDesignEnumeration S).symm
  rw [he]
  have hs := (hFI S.card).2
  simp only [Fintype.card_fin] at hs
  bound

end
end

section
/-! Borel complete-generator numerator arrays from the primitive genuine
mark law and legal Borel density/coefficient resets. This applies to the
entire source row union, with its one common heat correction. -/

set_option backward.isDefEq.respectTransparency false

section
variable {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

theorem highMarkedResponseMass_measurable (a V η : ℝ) {g w : α → ℝ}
    (hg : Measurable g) (hw : Measurable w) {φ : α → ι → ℝ}
    (hφ : ∀ γ, Measurable (fun x => φ x γ)) (c : ι → ℝ) (y : Fin 3) :
    Measurable (fun x => highMarkedResponseMass a V η g w φ c x y) := by
  apply ternaryMass_measurable_comp
  fun_prop

theorem highMarkedSampleNumerator_measurable {r : ℕ} (π : Measure E) [SFinite π]
    {activation : E → ℝ} (hAct : Measurable activation) (a V η : ℝ)
    {p : α → ℝ} (hp : Measurable p) {pReset : E → α → ℝ}
    (hpReset : Measurable (Function.uncurry pReset)) {cReset : E → ι → ℝ}
    (hcReset : ∀ γ, Measurable (fun e => cReset e γ))
    {g w : α → ℝ} (hg : Measurable g) (hw : Measurable w)
    {φ : α → ι → ℝ} (hφ : ∀ γ, Measurable (fun x => φ x γ))
    (c : ι → ℝ) (y : Fin r → Fin 3) :
    Measurable (fun x => highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c x y) := by
  have hReset (i : Fin r) : Measurable (fun z : E × (Fin r → α) => pReset z.1 (z.2 i)) :=
    hpReset.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hproduct : Measurable (fun z : E × (Fin r → α) =>
      highResponseProduct a V η (g ∘ z.2) (w ∘ z.2) (φ ∘ z.2) (cReset z.1) y) :=
    Finset.measurable_prod _ (fun i _ => ternaryMass_measurable_comp (by
      unfold coefficientRegression
      fun_prop))
  have hAction : Measurable (fun x : Fin r → α =>
      highMarkedResponseAction π activation a V η (fun z => pReset z ∘ x) cReset
        (g ∘ x) (w ∘ x) (φ ∘ x) y) :=

      (((hAct.comp measurable_fst).mul (Finset.measurable_prod _
        (fun i _ => hReset i))).mul hproduct).stronglyMeasurable.integral_prod_left'.measurable
  have hq (i : Fin r) : Measurable (fun x : Fin r → α =>
      ternaryMass a (coefficientRegression η (g ∘ x) (w ∘ x) (φ ∘ x) c i) V (y i)) :=
    (highMarkedResponseMass_measurable a V η hg hw hφ c (y i)).comp (measurable_pi_apply i)
  refine hAction.sub ((measurable_const.mul
    (Finset.measurable_prod _ (fun i _ => hp.comp (measurable_pi_apply i)))).mul
      (Finset.measurable_sum _ (fun i _ =>
        ((hw.comp (measurable_pi_apply i)).pow_const 2).mul ?_)))
  unfold highResponseVarianceTerm
  fun_prop

end
end

section
/-! Actual local spatial envelopes transfer through the periodic chart
and the true normalized design likelihood, with source fixed C_sharp.
Both integrability statements are derived from the genuine Q^r envelope. -/

set_option backward.isDefEq.respectTransparency false

theorem high_raw_square_patch_integrable_bound {d k r : ℕ} [NeZero k]
    (hk : 4 ≤ k) {j : HighWindowLabels d k}
    {R : (Fin r → Covariate d) → (Fin r → Fin 3) → ℝ}
    (hR : ∀ y, Measurable (fun x => R x y))
    {H : (Fin r → Covariate d) → ℝ}
    (hH : Integrable H (Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d))))
    (hH0 : ∀ u, 0 ≤ H u)
    (hdom : ∀ x, (∀ i, x i ∈ highTorusPatch d k j) →
      selectedRawSquareEnergy R x ≤ H (highPatchProductChart j x)) :
    Integrable (selectedRawSquareEnergy R)
      (Measure.pi (fun _ : Fin r => (cubeVolume d).restrict (highTorusPatch d k j))) ∧
    (∫ x, selectedRawSquareEnergy R x
      ∂Measure.pi (fun _ : Fin r => (cubeVolume d).restrict (highTorusPatch d k j))) ≤
      ((2 / (k : ℝ)) ^ d) ^ r *
        ∫ u, H u ∂Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d)) := by
  let _ := cubeVolume_isProbability d
  have heval :
      Integrable (fun x => H (highPatchProductChart j x))
        (Measure.pi (fun _ : (Fin r) => (cubeVolume d).restrict (highTorusPatch d k j))) := by
    exact ((hH.smul_measure ENNReal.ofReal_ne_top).mono_measure (highPatchProductChart_map_le hk)).comp_measurable (highPatchProductChart_measurable j)
  have hmem : ∀ᵐ x ∂Measure.pi (fun _ : Fin r => (cubeVolume d).restrict (highTorusPatch d k j)),
      ∀ i, x i ∈ highTorusPatch d k j :=
    ae_all_iff.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually
      (ae_restrict_mem (highTorusPatch_measurableSet j)))
  have hrawI : Integrable (selectedRawSquareEnergy R)
      (Measure.pi (fun _ : Fin r => (cubeVolume d).restrict (highTorusPatch d k j))) := by
    apply heval.mono' (Finset.measurable_sum _ (fun y _ => (hR y).pow_const 2)).aestronglyMeasurable
    filter_upwards [hmem] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun y _ => sq_nonneg _))]
    exact hdom x hx
  refine ⟨hrawI, ?_⟩
  calc
    _ ≤ _ :=
      integral_mono_ae hrawI heval (hmem.mono (fun x hx => hdom x hx))
    _ ≤ _ := by
      have highPatchProductChart_integral_le :
          (∫ x, H (highPatchProductChart j x)
            ∂Measure.pi (fun _ : (Fin r) => (cubeVolume d).restrict (highTorusPatch d k j))) ≤
          (((2/(k : ℝ))^d)^(Fintype.card (Fin r))) *
            ∫ u, H u ∂Measure.pi (fun _ : (Fin r) => volume.restrict (spatialPatchBox d)) := by
        let I := Fin r
        have hs := hH.smul_measure (c := ENNReal.ofReal (((2/(k : ℝ))^d)^(Fintype.card I)))
          ENNReal.ofReal_ne_top
        rw [← integral_map (highPatchProductChart_measurable j).aemeasurable
          (hs.mono_measure (highPatchProductChart_map_le hk)).aestronglyMeasurable]
        apply LE.le.trans_eq (integral_mono_measure (highPatchProductChart_map_le hk)
          (Filter.Eventually.of_forall hH0) hs)
        rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      simpa only [Fintype.card_fin] using highPatchProductChart_integral_le
end

section
/-! Genuine original normalized-design factorial transfer for the complete
source generator. All probability, Borel, and integrability conclusions
are derived from primitive raw-state guards and Q^r spatial envelopes. -/

set_option backward.isDefEq.respectTransparency false

end

section
/-! Exact raw-likelihood Fisher transfer. Integrability under the genuine
normalized experiment yields integrability of D²/L under the fixed raw
reference, and a uniform conditional budget survives mass-power tilting. -/

set_option backward.isDefEq.respectTransparency false

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {ν : Measure Ω}
  [IsFiniteMeasure ν] (μ : Measure Z)

theorem normalized_likelihood_score_square_transfer
    {c : ℝ} (hc : 0 < c) {L : Z → ℝ} (D : Z → ℝ)
    (hL : Measurable L) (hpos : ∀ z, 0 < L z) :
    (Integrable (fun z => (D z / L z) ^ 2)
      (μ.withDensity (fun z => ENNReal.ofReal (L z / c))) ↔
        Integrable (fun z => D z ^ 2 / L z) μ) ∧
    (∫ z, (D z / L z) ^ 2 ∂μ.withDensity (fun z => ENNReal.ofReal (L z / c))) =
      c⁻¹ * ∫ z, D z ^ 2 / L z ∂μ := by
  have hf : Measurable (fun z => ENNReal.ofReal (L z / c)) :=
    ENNReal.measurable_ofReal.comp (hL.div_const c)
  have he (z : Z) : (ENNReal.ofReal (L z / c)).toReal * (D z / L z) ^ 2 =
      c⁻¹ * (D z ^ 2 / L z) := by
    rw [ENNReal.toReal_ofReal (div_nonneg (hpos z).le hc.le)]
    field_simp
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hf
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [smul_eq_mul, he]
    exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hc.ne')) _
  · have hi := integral_withDensity_eq_integral_toReal_smul (μ := μ) hf
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) (fun z => (D z / L z) ^ 2)
    change (∫ z, (D z / L z) ^ 2 ∂μ.withDensity (fun z => ENNReal.ofReal (L z / c))) =
      ∫ z, (ENNReal.ofReal (L z / c)).toReal * (D z / L z) ^ 2 ∂μ at hi
    rw [hi]
    simp_rw [he]
    exact integral_const_mul _ _

theorem raw_joint_fisher_integrable_bound
    [SFinite μ]
    {c : Ω → ℝ} (hc : ∀ ω, 0 < c ω) (hci : Integrable c ν)
    (L D : Ω → Z → ℝ) (hL : Measurable (Function.uncurry L))
    (hD : Measurable (Function.uncurry D)) (hpos : ∀ ω z, 0 < L ω z)
    {B : ℝ} (hB : 0 ≤ B)
    (hscore : ∀ ω, Integrable (fun z => (D ω z / L ω z) ^ 2)
      (μ.withDensity (fun z => ENNReal.ofReal (L ω z / c ω))))
    (hbound : ∀ ω, (∫ z, (D ω z / L ω z) ^ 2
      ∂μ.withDensity (fun z => ENNReal.ofReal (L ω z / c ω))) ≤ B) :
    Integrable (fun z : Ω × Z => D z.1 z.2 ^ 2 / L z.1 z.2) (ν.prod μ) ∧
    (∫ z : Ω × Z, D z.1 z.2 ^ 2 / L z.1 z.2 ∂ν.prod μ) ≤ (∫ ω, c ω ∂ν) * B := by
  let W : Ω × Z → ℝ := fun z => D z.1 z.2 ^ 2 / L z.1 z.2
  have hW : Measurable W := (hD.pow_const 2).div hL
  have hWi (ω : Ω) :=
    (normalized_likelihood_score_square_transfer μ (hc ω) (D ω)
      hL.of_uncurry_left (hpos ω)).1.mp (hscore ω)
  have hWn (ω : Ω) (z : Z) : 0 ≤ W (ω, z) := div_nonneg (sq_nonneg _) (hpos ω z).le
  have he (ω : Ω) : (∫ z, W (ω, z) ∂μ) = c ω *
      (∫ z, (D ω z / L ω z) ^ 2 ∂μ.withDensity (fun z => ENNReal.ofReal (L ω z / c ω))) := by
    have hs := (normalized_likelihood_score_square_transfer μ (hc ω) (D ω)
      hL.of_uncurry_left (hpos ω)).2
    grind
  have hnormI : Integrable (fun ω => ∫ z, ‖W (ω, z)‖ ∂μ) ν := by
    apply (hci.mul_const B).mono' hW.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have heNorm : (fun z => ‖W (ω, z)‖) = (fun z => W (ω, z)) := by
      funext z
      rw [Real.norm_eq_abs, abs_of_nonneg (hWn ω z)]
    rw [heNorm, he]
    simp [*]
  have hWI :=
    (integrable_prod_iff hW.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hWi, hnormI⟩
  refine ⟨hWI, ?_⟩
  rw [integral_prod _ hWI]
  refine LE.le.trans_eq ?_ (integral_mul_const _ _)
  apply integral_mono_ae hWI.integral_prod_left (hci.mul_const B)
  apply Filter.Eventually.of_forall
  simp [*]

theorem high_raw_joint_fisher_integrable_bound
    {d : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν] {n : ℕ} (a V : ℝ)
    {p F : Ω → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
    {aRaw bRaw : ℝ} (haRaw : 0 < aRaw)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ ω x y, 0 < ternaryMass a (F ω x) V y)
    {D : Ω → ((Fin n → Covariate d) × (Fin n → Fin 3)) → ℝ}
    (hD : Measurable (Function.uncurry D)) {B : ℝ} (hB : 0 ≤ B)
    (hscore : ∀ ω, Integrable (fun z => (D ω z / highRawSampleLikelihood n a V (p ω) (F ω) z) ^ 2)
      (highSampleIndexKernel n a V hp hF ω))
    (hbound : ∀ ω, (∫ z, (D ω z / highRawSampleLikelihood n a V (p ω) (F ω) z) ^ 2
      ∂highSampleIndexKernel n a V hp hF ω) ≤ B) :
    Integrable (fun z => D z.1 z.2 ^ 2 / highRawSampleLikelihood n a V (p z.1) (F z.1) z.2)
      (ν.prod (highSampleReference d n)) ∧
    (∫ z, D z.1 z.2 ^ 2 / highRawSampleLikelihood n a V (p z.1) (F z.1) z.2
      ∂ν.prod (highSampleReference d n)) ≤
      massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n * B := by
  let c := fun ω => highRawDensityMass (p ω) ^ n
  have hmBound (ω : Ω) :=
    highRawDensityMass_mem_Icc hp.of_uncurry_left haRaw
      (Filter.Eventually.of_forall (hraw ω))
  have hm (ω : Ω) := haRaw.trans_le (hmBound ω).1
  have hc := fun ω => pow_pos (hm ω) n
  have hcm := (highRawDensityMass_joint_measurable hp).pow_const n
  have he (ω : Ω) : highSampleIndexKernel n a V hp hF ω =
      (highSampleReference d n).withDensity (fun z =>
        ENNReal.ofReal (highRawSampleLikelihood n a V (p ω) (F ω) z / c ω)) := by
    rw [highSampleIndexKernel_apply]
    congr 1
    funext z
    congr 1
    apply (eq_div_iff (hc ω).ne').mpr
    simpa only [c, mul_comm] using
      highSampleLikelihood_mass_cancellation n a V (F ω) (hm ω).ne' z
  refine raw_joint_fisher_integrable_bound (highSampleReference d n) hc ?_
    (fun ω => highRawSampleLikelihood n a V (p ω) (F ω)) D
    (highRawSampleLikelihood_joint_measurable n a V hp hF) hD
    (fun ω z => Finset.prod_pos (fun i _ => mul_pos
      (haRaw.trans_le (hraw ω (z.1 i)).1) (hq ω _ _))) hB
    (fun ω => by rw [← he]; exact hscore ω)
    (fun ω => by rw [← he]; exact hbound ω)
  apply (integrable_const (bRaw ^ n)).mono' hcm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (hc ω).le]
  exact pow_le_pow_left₀ (hm ω).le (hmBound ω).2 n
end

section
/-! Genuine conditional finite-response energies determine square
integrability and Fisher energy in the actual normalized sample kernel.
No joint-score integrability assumption is supplied. -/

set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [MeasurableSpace α] {n : ℕ} {μ : Measure (Fin n → α)} [SFinite μ]
  (a V : ℝ) (ha : a ≠ 0) (F : α → ℝ) (hF : Measurable F)
  (hq : ∀ x y, 0 ≤ ternaryMass a (F x) V y) (S : ((Fin n → α) × (Fin n → Fin 3)) → ℝ)

def finiteResponseSquareEnergy
    (x : Fin n → α) : ℝ :=
  ∑ y : Fin n → Fin 3, (∏ i, ternaryMass a (F (x i)) V (y i)) * (S (x, y)) ^ 2

include ha hq

theorem response_sample_square_integrable_integral
    (hS : Measurable S)
    (hE : Integrable (finiteResponseSquareEnergy a V F S) μ) :
    Integrable (fun z => S z ^ 2) (μ.compProd (responseSampleIndexKernel n a V hF)) ∧
    (∫ z, S z ^ 2 ∂μ.compProd (responseSampleIndexKernel n a V hF)) =
      ∫ x, finiteResponseSquareEnergy a V F S x ∂μ := by
  let _ := responseSampleIndexKernel_markov n hF ha hq
  have he (x : Fin n → α) : (∫ y, ‖S (x, y) ^ 2‖ ∂responseSampleIndexKernel n a V hF x) =
      finiteResponseSquareEnergy a V F S x := by
    simp_rw [Real.norm_eq_abs, abs_sq]
    exact responseSampleIndexKernel_integral (fun i y => hq (x i) y)
  have hi : Integrable (fun z => S z ^ 2) (μ.compProd (responseSampleIndexKernel n a V hF)) := by
    apply (Measure.integrable_compProd_iff (hS.pow_const 2).aestronglyMeasurable).mpr
    constructor
    · simp
    · simpa only [he] using hE
  refine ⟨hi, ?_⟩
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x =>
    responseSampleIndexKernel_integral (fun i y => hq (x i) y))
end

section
/-! The actual complete marked periodic-frame generator in the genuine
normalized iid design/response experiment. The source overlap factor
3^d multiplies a derived factorial series of true Q^r numerator envelopes. -/

set_option backward.isDefEq.respectTransparency false

section
variable {E : Type*} [MeasurableSpace E]

variable {d k D : ℕ} (n : ℕ) [NeZero k] (hk : 4 ≤ k) (π : HighWindowLabels d k → Measure E)

def highFrameFullMarkedScore
    (activation : HighWindowLabels d k → E → ℝ)
    (a V η : ℝ) (p : Covariate d → ℝ)
    (pReset : HighWindowLabels d k → E → Covariate d → ℝ)
    (cReset : HighWindowLabels d k → E → HighFrameIndex d D → ℝ)
    (c : HighWindowLabels d k → HighFrameIndex d D → ℝ)
    (z : (Fin n → Covariate d) × (Fin n → Fin 3)) : ℝ :=
  ∑ j, highFrameMarkedScore π activation a V η (p ∘ z.1)
    (fun j e => pReset j e ∘ z.1) cReset c z.1 j z.2

theorem highFrameFullMarkedScore_measurable
    [∀ j, SFinite (π j)]
    {activation : HighWindowLabels d k → E → ℝ} (hAct : ∀ j, Measurable (activation j))
    (a V η : ℝ) {p : Covariate d → ℝ} (hp : Measurable p)
    {pReset : HighWindowLabels d k → E → Covariate d → ℝ}
    (hReset : ∀ j, Measurable (Function.uncurry (pReset j)))
    {cReset : HighWindowLabels d k → E → HighFrameIndex d D → ℝ}
    (hcReset : ∀ j γ, Measurable (fun e => cReset j e γ))
    (c : HighWindowLabels d k → HighFrameIndex d D → ℝ) :
    Measurable (highFrameFullMarkedScore n π activation a V η p pReset cReset c) := by
  apply measurable_from_prod_countable_left
  intro y
  apply Finset.measurable_sum
  intro j hj
  let g := highLocalFieldWithout η c j
  let w := highPeriodicTensor j
  let φ : Covariate d → HighFrameIndex d D → ℝ := fun x => highLocalFrameFeature j x
  have hg := (highLocalFieldWithout_continuous η c j).measurable
  have hw := (highPeriodicTensor_contDiff j).continuous.measurable
  have hφ : ∀ γ, Measurable (fun x => φ x γ) := highLocalFrameFeature_measurable j
  have hR := highMarkedSampleNumerator_measurable (π j) (hAct j)
    a V η hp (hReset j) (hcReset j) hg hw hφ (c j) y
  have hL : Measurable (fun x : Fin n → Covariate d => selectedRawLikelihood p
      (highMarkedResponseMass a V η g w φ (c j)) x y) :=
    (Finset.measurable_prod _ (fun i _ => hp.comp (measurable_pi_apply i))).mul
      (Finset.measurable_prod _ (fun i _ =>
        (highMarkedResponseMass_measurable a V η hg hw hφ (c j) (y i)).comp (measurable_pi_apply i)))
  change Measurable (fun x : Fin n → Covariate d =>
    highMarkedLocalScore (π j) (activation j) a V η (p ∘ x) (fun e => pReset j e ∘ x)
      (cReset j) (g ∘ x) (w ∘ x) (φ ∘ x) (c j) y)
  simp_rw [high_marked_sample_score_eq_ratio]
  fun_prop

include hk

theorem high_frame_complete_design_spatial_series
    [∀ j, SFinite (π j)]
    (activation : HighWindowLabels d k → E → ℝ)
    (hAct : ∀ j, Measurable (activation j)) (hActI : ∀ j, Integrable (activation j) (π j))
    (a V η pMinus pPlus cMass : ℝ) (ha : a ≠ 0) (hpMinus : 0 < pMinus)
    (hpPlus : 0 ≤ pPlus) (hcMass : 0 < cMass)
    (p : Covariate d → ℝ) (hp : Measurable p)
    (hraw : ∀ x, pMinus ≤ p x ∧ p x ≤ pPlus)
    (pReset : HighWindowLabels d k → E → Covariate d → ℝ)
    (hReset : ∀ j, Measurable (Function.uncurry (pReset j)))
    (hBound : ∀ j e x, |pReset j e x| ≤ pPlus)
    (hOutside : ∀ j e x, x ∉ highTorusPatch d k j → pReset j e x = p x)
    (cReset : HighWindowLabels d k → E → HighFrameIndex d D → ℝ)
    (hcReset : ∀ j γ, Measurable (fun e => cReset j e γ))
    (c : HighWindowLabels d k → HighFrameIndex d D → ℝ)
    (hq : ∀ x y, cMass ≤ ternaryMass a (highFrameField d k η (fun l => highFramePolynomial (c l)) x) V y)
    (hqReset : ∀ j e x y, 0 ≤ highMarkedResponseMass a V η
      (highLocalFieldWithout η c j) (highPeriodicTensor j)
      (fun x => highLocalFrameFeature j x) (cReset j e) x y)
    (hDensity : ∀ j (x : Fin n → Covariate d),
      (∫ e, activation j e * ∏ i, pReset j e (x i) ∂π j) = 0)
    (H : HighWindowLabels d k → (r : ℕ) → (Fin r → Covariate d) → ℝ)
    (hH : ∀ j r, Integrable (H j r) (Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d))))
    (hH0 : ∀ j r u, 0 ≤ H j r u)
    (hdom : ∀ j r x, (∀ i, x i ∈ highTorusPatch d k j) →
      selectedRawSquareEnergy (highMarkedSampleNumerator r (π j) (activation j) a V η p (pReset j)
        (cReset j) (highLocalFieldWithout η c j) (highPeriodicTensor j)
          (fun x => highLocalFrameFeature j x) (c j)) x ≤ H j r (highPatchProductChart j x)) :
    let F := highFrameField d k η (fun l => highFramePolynomial (c l))
    let hF : Measurable F := (highFrameField_contDiff d k η _).continuous.measurable
    let S := highFrameFullMarkedScore n π activation a V η p pReset cReset c
    Integrable (fun z => S z ^ 2) ((Measure.pi (fun _ : Fin n => highNormalizedDesignLaw p)).compProd
      (responseSampleIndexKernel n a V hF)) ∧
    (∫ z, S z ^ 2 ∂(Measure.pi (fun _ : Fin n => highNormalizedDesignLaw p)).compProd
      (responseSampleIndexKernel n a V hF)) ≤
      (3 ^ d : ℕ) * ∑ j : HighWindowLabels d k, ∑ r ∈ Finset.range (n + 1),
        ((n : ℝ) * highFixedScoreDenominator pMinus cMass * (2 / (k : ℝ)) ^ d) ^ r /
          (r.factorial : ℝ) * ∫ u, H j r u
            ∂Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d)) := by
  let F := highFrameField d k η (fun l => highFramePolynomial (c l))
  have hF : Measurable F := (highFrameField_contDiff d k η _).continuous.measurable
  let S := highFrameFullMarkedScore n π activation a V η p pReset cReset c
  let μ := Measure.pi (fun _ : Fin n => highNormalizedDesignLaw p)
  let _ := high_normalized_design_probability hp hpMinus (Filter.Eventually.of_forall hraw)
  let Eglobal := finiteResponseSquareEnergy a V F S
  let Elocal (j : HighWindowLabels d k) := highMarkedSampleConditionalEnergy n (π j) (activation j)
    a V η p (pReset j) (cReset j) (highLocalFieldWithout η c j)
      (highPeriodicTensor j) (fun x => highLocalFrameFeature j x) (c j)
  have hqLocal (j : HighWindowLabels d k) (x : Covariate d) (y : Fin 3) :
      cMass ≤ highMarkedResponseMass a V η (highLocalFieldWithout η c j)
        (highPeriodicTensor j) (fun x => highLocalFrameFeature j x) (c j) x y := by
    unfold highMarkedResponseMass
    rw [← highFrameField_local_decomposition hk η c j x]
    exact hq x y
  have hlocal (j : HighWindowLabels d k) :
      Integrable (highMarkedSampleConditionalEnergy n (π j) (activation j) a V η p (pReset j) (cReset j)
        (highLocalFieldWithout η c j) (highPeriodicTensor j) (fun x => highLocalFrameFeature j x) (c j))
        (Measure.pi (fun _ : Fin n => highNormalizedDesignLaw p)) ∧
      (∫ x, highMarkedSampleConditionalEnergy n (π j) (activation j) a V η p (pReset j) (cReset j)
        (highLocalFieldWithout η c j) (highPeriodicTensor j) (fun x => highLocalFrameFeature j x) (c j) x
        ∂Measure.pi (fun _ : Fin n => highNormalizedDesignLaw p)) ≤
        ∑ r ∈ Finset.range (n + 1),
          ((n : ℝ) * highFixedScoreDenominator pMinus cMass * (2 / (k : ℝ)) ^ d) ^ r /
            (r.factorial : ℝ) * ∫ u, (H j) r u
              ∂Measure.pi (fun _ : Fin r => volume.restrict (spatialPatchBox d)) := by
    let π := π j
    let activation := activation j
    let pReset := pReset j
    let cReset := cReset j
    let g := highLocalFieldWithout η c j
    let w := highPeriodicTensor j
    have hg : Measurable g := (highLocalFieldWithout_continuous η c j).measurable
    have hw : Measurable w := (highPeriodicTensor_contDiff j).continuous.measurable
    let φ : Covariate d → (HighFrameIndex d D) → ℝ := fun x => highLocalFrameFeature j x
    have hφ : ∀ γ, Measurable (fun x => φ x γ) := highLocalFrameFeature_measurable j
    let c' := c j
    let H := H j
    let _ := cubeVolume_isProbability d
    have hR (r : ℕ) (y : Fin r → Fin 3) :=
      highMarkedSampleNumerator_measurable π (hAct j) a V η hp (hReset j) (hcReset j) hg hw hφ c' y
    have hRaw (r : ℕ) := high_raw_square_patch_integrable_bound hk
      (hR r) (hH j r) (hH0 j r) (hdom j r)
    have hs := high_marked_design_raw_factorial_series n (highTorusPatch_measurableSet j) hpMinus hcMass
        (highRawDensityMass_mem_Icc hp hpMinus (Filter.Eventually.of_forall hraw)).1 ha hp
      (highMarkedResponseMass_measurable a V η hg hw hφ c')

        (high_normalized_design_probability hp hpMinus
          (Filter.Eventually.of_forall hraw)) (fun x => (hraw x).1) (hqLocal j)
        (fun x hx => by
          by_contra h
          exact hx (highPeriodicTensor_supported_patch h)) (hOutside j) hR (fun r => (hRaw r).1)
    refine ⟨hs.1, hs.2.trans ?_⟩
    apply Finset.sum_le_sum
    intro r hr
    have hco : 0 ≤ ((n : ℝ) * highFixedScoreDenominator pMinus cMass) ^ r / (r.factorial : ℝ) := by
      apply div_nonneg
      · exact pow_nonneg (mul_nonneg (Nat.cast_nonneg n)
          (high_fixed_score_denominator_pos hpMinus hcMass).le) r
      positivity
    apply LE.le.trans_eq (mul_le_mul_of_nonneg_left (hRaw r).2 hco)
    ring
  have hSm := highFrameFullMarkedScore_measurable n π hAct
    a V η hp hReset hcReset c
  have hEm : Measurable Eglobal := by
    apply Finset.measurable_sum
    intro y hy
    exact (Finset.measurable_prod _ (fun i _ =>
      ternaryMass_measurable_comp (hF.comp (measurable_pi_apply i)))).mul
        ((hSm.comp (measurable_id.prodMk measurable_const)).pow_const 2)
  have hEn (x : Fin n → Covariate d) : 0 ≤ Eglobal x :=
    Finset.sum_nonneg (fun y _ => mul_nonneg
      (Finset.prod_nonneg (fun i _ => hcMass.le.trans (hq (x i) (y i)))) (sq_nonneg _))
  have hpoint (x : Fin n → Covariate d) : Eglobal x ≤ (3 ^ d : ℕ) * ∑ j, Elocal j x := by
    have he := highFrameMarkedScore_energy_bound hk π activation hActI a V η pPlus ha hpPlus
      (p ∘ x) (fun j e => pReset j e ∘ x)
      (fun j i => (hReset j).comp (measurable_id.prodMk measurable_const))
      (fun j e i => hBound j e (x i)) cReset hcReset c x
      (fun i => (hpMinus.trans_le (hraw (x i)).1).ne')
      (fun i y => hcMass.trans_le (hq (x i) y))
      (fun j e i y => hqReset j e (x i) y) (fun j => hDensity j x)
    rw [ternary_index_product_integral] at he
    have hloc (j : HighWindowLabels d k) :
        (∫ y, highFrameMarkedScore π activation a V η (p ∘ x)
          (fun j e => pReset j e ∘ x) cReset c x j y ^ 2
          ∂Measure.pi (fun i => ternaryIndexMeasure (F (x i)) V ha
            (fun y => (hcMass.trans_le (hq (x i) y)).le))) = Elocal j x := by
      have hreg := highFrameField_coefficientRegression hk η c j x
      change coefficientRegression η (highLocalFieldWithout η c j ∘ x)
        (highPeriodicTensor j ∘ x) ((fun x => highLocalFrameFeature j x) ∘ x) (c j) =
          (fun i => F (x i)) at hreg
      have hs := high_marked_sample_energy_integral n (π j) (activation j) a V η ha p (pReset j)
        (cReset j) (highPeriodicTensor j) (c j) x
            (fun x y => hcMass.trans_le (hqLocal j x y))
      rw [ternary_index_product_integral, hreg] at hs
      rw [ternary_index_product_integral]
      exact hs
    dsimp only [F] at hloc
    simp_rw [hloc] at he
    exact he
  have hu : Integrable (fun x => (3 ^ d : ℕ) * ∑ j, Elocal j x) μ :=
    (integrable_finsetSum _ (fun j _ => (hlocal j).1)).const_mul _
  have hEI : Integrable Eglobal μ := by
    apply hu.mono' hEm.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hEn x)]
      exact hpoint x)
  have hs := response_sample_square_integrable_integral a V ha F hF
    (fun x y => hcMass.le.trans (hq x y)) S hSm hEI
  refine ⟨hs.1, ?_⟩
  rw [hs.2]
  apply le_trans (integral_mono hEI hu hpoint)
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hlocal j).1)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => (hlocal j).2)) (Nat.cast_nonneg _)

end
end

end NearlyMinimax
