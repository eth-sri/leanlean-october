module

public import NearlyMinimax.HighUnionFieldScore
public import NearlyMinimax.CardinalBandL2

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! The genuine fine-pair three-point modulation rule and exterior density
packet from (new-pair-packet). The field mark is retained explicitly. -/

open Polynomial

section
variable (i : Fin 3)

def fineModulationNode : ℝ := if i = 0 then -1 else if i = 1 then 0 else 1
def fineModulationWeight : ℝ := if i = 1 then -1 else 1 / 2

theorem fineModulation_eval (f : ℝ → ℝ) :
    (∑ i : Fin 3, fineModulationWeight i * f (fineModulationNode i)) =
      f (-1) / 2 - f 0 + f 1 / 2 := by
  simp [Fin.sum_univ_succ, fineModulationWeight, fineModulationNode]
  ring

variable {i}

theorem fineModulationNode_bound : |fineModulationNode i| ≤ 1 := by
  fin_cases i <;> norm_num [fineModulationNode]

end

theorem fineModulationWeight_variation : (∑ i : Fin 3, |fineModulationWeight i|) = 2 := by
  norm_num [Fin.sum_univ_succ, fineModulationWeight]

theorem fineModulation_moment_zero :
    (∑ i : Fin 3, fineModulationWeight i * fineModulationNode i ^ 0) = 0 := by
  rw [fineModulation_eval (fun z => z ^ 0)]
  norm_num

section
variable (a b : ℝ) (ha : 0 < a) (hab : a < b) (M n : ℕ)

theorem fineModulation_moment :
    (∑ i : Fin 3, fineModulationWeight i * fineModulationNode i ^ n) =
      if n = 0 then 0 else if Even n then 1 else 0 := by
  by_cases hn0 : n = 0
  · subst n; simp only [ite_true]; exact fineModulation_moment_zero
  · rw [ite_eq_right hn0]
    rcases Nat.even_or_odd n with hn | hn
    · rw [ite_eq_left hn, fineModulation_eval (fun z => z ^ n)]
      simp [hn.neg_one_pow, zero_pow hn0]
      norm_num
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hn), fineModulation_eval (fun z => z ^ n)]
      have hn0 : n ≠ 0 := by grind
      simp [hn.neg_one_pow, zero_pow hn0]
      norm_num

abbrev FinePairDensityIndex := Fin (M + 3) × Fin 3

def finePairDensityPrefactor : ℝ := b ^ 2 / densityMargin a b 0 ^ 2

def finePairDensityAtom (i : FinePairDensityIndex M) : ℝ × ℝ :=
  (exteriorNode a b (M + 2) i.1, fineModulationNode i.2)

def finePairDensityWeight (i : FinePairDensityIndex M) : ℝ :=
  finePairDensityPrefactor a b * exteriorWeight a b i.1 * fineModulationWeight i.2

def finePairDensitySignedRule : SignedMeasure (ℝ × ℝ) :=
  atomicSignedRule (finePairDensityAtom a b M) (finePairDensityWeight a b M)

include ha hab

theorem finePairDensityWeight_variation :
    (∑ i : FinePairDensityIndex M, |finePairDensityWeight a b M i|) =
      2 * |finePairDensityPrefactor a b| *
        Real.cosh ((M + 2 : ℕ) * exteriorTau ((a + b) / (b - a))) := by
  simp only [finePairDensityWeight, abs_mul, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, fineModulationWeight_variation]
  rw [← Finset.sum_mul, ← Finset.mul_sum, exterior_rule_variation ha hab (by omega)]
  ring

end

section
variable {ι : Type*} [DecidableEq ι] (S : Finset ι) {U : Type*} (a b : ℝ) (M : ℕ)
  (ha : 0 < a) (hab : a < b) (z c eps : ℝ) (hz : z ∈ Icc a b) (heps : |eps| ≤ 1)
  (p ψ : U → ℝ) (u : U) (hp : p u ∈ Icc a b) (hψ : |ψ u| ≤ 1)

def finePairDensityReset : ℝ :=
  z + densityMargin a b z / b * p u * eps * ψ u

include ha hab hz heps hp hψ

variable {ψ}

theorem finePairDensityReset_mem_interval :
    finePairDensityReset a b z eps p ψ u ∈ Icc a b := by
  simpa [localDensityReset, finePairDensityReset, mul_comm, mul_left_comm, mul_assoc] using localDensityReset_mem_interval a b ha hab 1 (by omega) hz
      (fun _ => heps) p (fun u _ => ψ u) u hp (fun _ => hψ)

omit hp

theorem finePairDensityReset_slope_bound :
    |densityMargin a b z / b * eps * ψ u| ≤ (b - a) / (4 * b) := by
  simpa [mul_assoc] using localDensityReset_slope_bound a b ha hab 1 (by omega) hz
      (fun _ => heps) (fun u _ => ψ u) u (fun _ => hψ)

omit ha hab hz heps hψ

theorem fineModulation_affine_zero :
    (∑ i : Fin 3, fineModulationWeight i * (z + c * fineModulationNode i)) = 0 := by
  rw [fineModulation_eval (fun eps => z + c * eps)]
  ring

theorem fineModulation_quadratic (c' : ℝ) :
    (∑ i : Fin 3, fineModulationWeight i *
      ((z + c * fineModulationNode i) * (z + c' * fineModulationNode i))) = c * c' := by
  rw [fineModulation_eval (fun eps => (z + c * eps) * (z + c' * eps))]
  ring

theorem fineModulation_product (c : ι → ℝ) :
    (∑ h : Fin 3, fineModulationWeight h * ∏ i ∈ S, (z + c i * fineModulationNode h)) =
      ∑ U ∈ S.powerset, z ^ (S.card - U.card) * (∏ i ∈ U, c i) *
        (if U.card = 0 then 0 else if Even U.card then 1 else 0) := by
  simp_rw [add_comm z, Finset.prod_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  simp only [Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU)]
  have he (h : Fin 3) : fineModulationWeight h *
      ((∏ i ∈ U, c i) * fineModulationNode h ^ U.card * z ^ (S.card - U.card)) =
      z ^ (S.card - U.card) * (∏ i ∈ U, c i) *
        (fineModulationWeight h * fineModulationNode h ^ U.card) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum, fineModulation_moment]

def finePairCountCoefficient (k j : ℕ) : ℝ :=
  finePairDensityPrefactor a b * ∑ h : Fin (M + 3), exteriorWeight a b h *
    (exteriorNode a b (M + 2) h ^ (k - j) * (densityMargin a b (exteriorNode a b (M + 2) h) / b) ^ j)

include ha hab

theorem finePairCountCoefficient_two {M k : ℕ} :
    finePairCountCoefficient a b M k 2 = densityCountCoefficient a b M 2 k := by
  unfold finePairCountCoefficient finePairDensityPrefactor densityCountCoefficient
  rw [Finset.mul_sum, Finset.sum_div]
  grind

theorem finePairDensityWeight_exponential_cost (M : ℕ) :
    (∑ h : FinePairDensityIndex M, |finePairDensityWeight a b M h|) ≤
      (2 * |finePairDensityPrefactor a b| * Real.exp (2 * exteriorTau ((a + b) / (b - a)))) *
        Real.exp ((M : ℝ) * exteriorTau ((a + b) / (b - a))) := by
  rw [finePairDensityWeight_variation a b ha hab M]
  have he : Real.cosh ((M + 2 : ℕ) * exteriorTau ((a + b) / (b - a))) ≤
      Real.exp ((M + 2 : ℕ) * exteriorTau ((a + b) / (b - a))) := by
    rw [← exterior_rule_variation ha hab (by omega)]
    exact exterior_rule_variation_le_exp ha hab (by omega)
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq
  rw [Nat.cast_add, Nat.cast_ofNat, add_mul, Real.exp_add]
  ring

omit ha hab

theorem finePairDensitySignedRule_integral (f : ℝ → ℝ → ℝ) :
    (∫ᵛ e, f e.1 e.2 ∂<•finePairDensitySignedRule a b M) =
      finePairDensityPrefactor a b * ∑ j : Fin (M + 3), exteriorWeight a b j *
        ∑ i : Fin 3, fineModulationWeight i * f (exteriorNode a b (M + 2) j) (fineModulationNode i) := by
  rw [finePairDensitySignedRule, atomicSignedRule_integral]
  simp only [finePairDensityAtom, finePairDensityWeight, Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum]

theorem finePairDensitySignedRule_product_expansion [DecidableEq U]
    {a b : ℝ} {M : ℕ} (S : Finset U) (p ψ : U → ℝ) :
    (∫ᵛ e, ∏ u ∈ S, finePairDensityReset a b e.1 e.2 p ψ u
      ∂<•finePairDensitySignedRule a b M) =
      ∑ W ∈ S.powerset, finePairCountCoefficient a b M S.card W.card * (∏ u ∈ W, p u * ψ u) *
        (if W.card = 0 then 0 else if Even W.card then 1 else 0) := by
  rw [finePairDensitySignedRule_integral a b M (fun z eps => ∏ u ∈ S, finePairDensityReset a b z eps p ψ u)]
  have he (z eps : ℝ) (u : U) : finePairDensityReset a b z eps p ψ u =
      z + (densityMargin a b z / b * (p u * ψ u)) * eps := by
    unfold finePairDensityReset
    ring
  have hprod (z : ℝ) (W : Finset U) :
      (∏ u ∈ W, densityMargin a b z / b * (p u * ψ u)) =
      (densityMargin a b z / b) ^ W.card * (∏ u ∈ W, p u * ψ u) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [he, fineModulation_product, hprod]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W hW
  unfold finePairCountCoefficient
  have hterm (h : Fin (M + 3)) : finePairDensityPrefactor a b *
      (exteriorWeight a b h *
       (exteriorNode a b (M + 2) h ^ (S.card - W.card) *
        ((densityMargin a b (exteriorNode a b (M + 2) h) / b) ^ W.card * ∏ u ∈ W, p u * ψ u) *
        (if W.card = 0 then 0 else if Even W.card then 1 else 0))) =
      finePairDensityPrefactor a b *
        (exteriorWeight a b h * (exteriorNode a b (M + 2) h ^ (S.card - W.card) *
          (densityMargin a b (exteriorNode a b (M + 2) h) / b) ^ W.card)) *
        ((∏ u ∈ W, p u * ψ u) * (if W.card = 0 then 0 else if Even W.card then 1 else 0)) := by ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem finePairDensitySignedRule_mass_zero :
    (∫ᵛ _e, (1 : ℝ) ∂<•finePairDensitySignedRule a b M) = 0 := by
  rw [finePairDensitySignedRule_integral a b M (fun _ _ => 1)]
  have hw : (∑ i : Fin 3, fineModulationWeight i) = 0 := by
    simpa only [pow_zero, mul_one] using fineModulation_moment_zero
  simp [hw]

theorem finePairDensitySignedRule_linear_zero :
    (∫ᵛ e, finePairDensityReset a b e.1 e.2 p ψ u
      ∂<•finePairDensitySignedRule a b M) = 0 := by
  rw [finePairDensitySignedRule_integral a b M (fun z eps => finePairDensityReset a b z eps p ψ u)]
  have he (z eps : ℝ) : finePairDensityReset a b z eps p ψ u =
      z + (densityMargin a b z / b * p u * ψ u) * eps := by
    unfold finePairDensityReset
    ring
  simp_rw [he, fineModulation_affine_zero]
  simp

include ha hab

end

section Field
variable {Z : Type*} [MeasurableSpace Z]

variable {U : Type*} (a b : ℝ) (ha : 0 < a) (hab : a < b) (M : ℕ) (p : U → ℝ)
  (hp : ∀ u, p u ∈ Icc a b) (ψ : Z → U → ℝ) (hψ : ∀ ζ u, |ψ ζ u| ≤ 1)
  (e : Z × FinePairDensityIndex M) (u : U)

def finePairFieldReset : ℝ :=
  finePairDensityReset a b (finePairDensityAtom a b M e.2).1
    (finePairDensityAtom a b M e.2).2 p (ψ e.1) u

include ha hab hp hψ

theorem finePairFieldReset_mem_interval :
    finePairFieldReset a b M p ψ e u ∈ Icc a b :=
  finePairDensityReset_mem_interval a b ha hab _ _
    (exteriorNode_mem a b hab.le) (fineModulationNode_bound)
    p u (hp u) (hψ e.1 u)

theorem finePairFieldReset_abs_le :
    |finePairFieldReset a b M p ψ e u| ≤ b := by
  have hh := finePairFieldReset_mem_interval a b ha hab M p hp ψ hψ e u
  grind

end Field
end

section
/-! The actual fine-pair density packet tensored with the original finite
response reset measure, retaining the genuine field and scale marks. -/

abbrev FinePairPacketIndex (ι : Type*) (M q : ℕ) := FinePairDensityIndex M × HighResponseMarkIndex ι q

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

section
variable {σ : Measure Z} (a b : ℝ) (M q : ℕ) (C : ℝ) (A : Z → ι → ι → ℝ)
  (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ) (h : FinePairPacketIndex ι M q)

def finePairPacketWeight
    (e : Z × FinePairPacketIndex ι M q) : ℝ :=
  finePairDensityWeight a b M e.2.1 * highResponseMarkWeight C q (A e.1) e.2.2

include hA

variable {a b M q C A}

theorem finePairPacketWeight_slice_measurable : Measurable (fun ζ => finePairPacketWeight a b M q C A (ζ, h)) := by
  dsimp [finePairPacketWeight, highResponseMarkWeight, covarianceWeight]
  fun_prop

theorem finePairPacketWeight_measurable :
    Measurable (finePairPacketWeight a b M q C A) :=
  measurable_from_prod_countable_left (finePairPacketWeight_slice_measurable hA)

include hcost

theorem finePairPacketWeight_slice_integrable :
    Integrable (fun ζ => finePairPacketWeight a b M q C A (ζ, h)) σ := by
  dsimp [finePairPacketWeight, highResponseMarkWeight, covarianceWeight]
  exact (((((separatedMatrix_entry_integrable σ A hA hcost h.2.1.1 h.2.1.2).const_mul
    (C ^ 2 / 2)).mul_const (fairSign h.2.2.1.1)).mul_const (fairSign h.2.2.1.2)).const_mul
      (responseWeight h.2.2.2)).const_mul (finePairDensityWeight a b M h.1)

end

variable {U : Type*} {σ : Measure Z} [IsFiniteMeasure σ] (a b : ℝ) (ha : 0 < a)
  (hab : a < b) (M q : ℕ) (hM : 2 ≤ M) (C : ℝ) {A : Z → ι → ι → ℝ}
  (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ)
include hA hcost in
theorem finePairPacketWeight_integrable :
    Integrable (finePairPacketWeight a b M q C A) (σ.prod Measure.count) :=
  joint_finite_integrable (finePairPacketWeight_slice_measurable hA)
    (finePairPacketWeight_slice_integrable hA hcost)

def finePairPacketSignedMeasure (σ : Measure Z) (a b : ℝ) (M q : ℕ) (C : ℝ)
    (A : Z → ι → ι → ℝ) : SignedMeasure (Z × FinePairPacketIndex ι M q) :=
  (σ.prod Measure.count).withDensityᵥ (finePairPacketWeight a b M q C A)

include hA hcost in
theorem finePairPacketSignedMeasure_integral
    {f : Z × FinePairPacketIndex ι M q → ℝ} (hf : ∀ h, Measurable (fun ζ => f (ζ, h)))
    (L : ℝ) (hb : ∀ ζ h, ‖f (ζ, h)‖ ≤ L) :
    (∫ᵛ e, f e ∂<•finePairPacketSignedMeasure σ a b M q C A) =
      ∫ ζ, ∑ h : FinePairPacketIndex ι M q, finePairPacketWeight a b M q C A (ζ, h) * f (ζ, h) ∂σ := by
  have hm := measurable_from_prod_countable_left hf
  have hw := finePairPacketWeight_integrable a b M q C hA hcost
  rw [finePairPacketSignedMeasure, signedDensity_integral hw
    (finePairPacketWeight_measurable hA) hm (fun e => hb e.1 e.2),
    integral_prod _ (hw.mul_bdd hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun e => hb e.1 e.2)))]
  simp only [integral_count]

theorem finePairPacketWeight_variation (ζ : Z) :
    (∑ h : FinePairPacketIndex ι M q, |finePairPacketWeight a b M q C A (ζ, h)|) =
      (∑ h : FinePairDensityIndex M, |finePairDensityWeight a b M h|) *
        (∑ h : Fin (2 * q + 2), |responseWeight h|) * (2 * C ^ 2) * separatedMatrixCost A ζ := by
  rw [Fintype.sum_prod_type]
  simp only [finePairPacketWeight, abs_mul]
  simp_rw [← Finset.mul_sum, highResponseMark_variation]
  rw [← Finset.sum_mul]
  unfold separatedMatrixCost
  ring

include hA hcost in
theorem finePairPacketSignedMeasure_totalVariation :
    ((finePairPacketSignedMeasure σ a b M q C A).variation univ).toReal =
      (∑ h : FinePairDensityIndex M, |finePairDensityWeight a b M h|) *
        (∑ h : Fin (2 * q + 2), |responseWeight h|) * (2 * C ^ 2) *
          (∫ ζ, separatedMatrixCost A ζ ∂σ) := by
  have hw := finePairPacketWeight_integrable a b M q C hA hcost
  rw [finePairPacketSignedMeasure, Measure.variation_withDensityᵥ hw,
    withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← integral_norm_eq_lintegral_enorm hw.aestronglyMeasurable, integral_prod _ hw.norm]
  simp only [integral_count, Real.norm_eq_abs, finePairPacketWeight_variation]
  rw [integral_const_mul]

def finePairPacketObservable (c : ι → ℝ)
    (G : Z → ℝ → ℝ → ℝ) (Φ : (ι → ℝ) → ℝ)
    (e : Z × FinePairPacketIndex ι M q) : ℝ :=
  G e.1 (finePairDensityAtom a b M e.2.1).1 (finePairDensityAtom a b M e.2.1).2 *
    Φ (coefficientReset c (highResponseMarkAtom C e.2.2).2 (highResponseMarkAtom C e.2.2).1)

theorem finePairPacketObservable_finite_action
    (c : ι → ℝ) (G : Z → ℝ → ℝ → ℝ) (Φ : (ι → ℝ) → ℝ) {ζ : Z} :
    (∑ h : FinePairPacketIndex ι M q, finePairPacketWeight a b M q C A (ζ, h) *
      finePairPacketObservable a b M q C c G Φ (ζ, h)) =
      (∫ᵛ e, G ζ e.1 e.2 ∂<•finePairDensitySignedRule a b M) * responseMatrixAction q C (A ζ) c Φ := by
  rw [Fintype.sum_prod_type, finePairDensitySignedRule, atomicSignedRule_integral]
  simp only [finePairPacketWeight, finePairPacketObservable]
  have he (h : FinePairDensityIndex M) (v : HighResponseMarkIndex ι q) :
      finePairDensityWeight a b M h * highResponseMarkWeight C q (A ζ) v *
      (G ζ (finePairDensityAtom a b M h).1 (finePairDensityAtom a b M h).2 *
        Φ (coefficientReset c (highResponseMarkAtom C v).2 (highResponseMarkAtom C v).1)) =
      (finePairDensityWeight a b M h * G ζ (finePairDensityAtom a b M h).1 (finePairDensityAtom a b M h).2) *
        (highResponseMarkWeight C q (A ζ) v *
          Φ (coefficientReset c (highResponseMarkAtom C v).2 (highResponseMarkAtom C v).1)) := by ring
  simp_rw [he, ← Finset.mul_sum, highResponseMark_action]
  rw [← Finset.sum_mul]

include hA hcost

variable (σ A)

theorem finePairPacketSignedMeasure_factor_integral
    (c : ι → ℝ) (G : Z → ℝ → ℝ → ℝ) (hG : ∀ z eps, Measurable (fun ζ => G ζ z eps))
    {L : ℝ} (hL : 0 ≤ L) (hGbound : ∀ ζ h,
      |G ζ (finePairDensityAtom a b M h).1 (finePairDensityAtom a b M h).2| ≤ L)
    (Φ : (ι → ℝ) → ℝ) {R : ℝ} (hΦ : ∀ h : HighResponseMarkIndex ι q,
      |Φ (coefficientReset c (highResponseMarkAtom C h).2 (highResponseMarkAtom C h).1)| ≤ R) :
    (∫ᵛ e, finePairPacketObservable a b M q C c G Φ e ∂<•finePairPacketSignedMeasure σ a b M q C A) =
      ∫ ζ, (∫ᵛ e, G ζ e.1 e.2 ∂<•finePairDensitySignedRule a b M) * responseMatrixAction q C (A ζ) c Φ ∂σ := by
  rw [finePairPacketSignedMeasure_integral a b M q C hA hcost
    (fun h => by
      change Measurable (fun ζ => G ζ (finePairDensityAtom a b M h.1).1
        (finePairDensityAtom a b M h.1).2 *
        Φ (coefficientReset c (highResponseMarkAtom C h.2).2 (highResponseMarkAtom C h.2).1))
      fun_prop) (L * R) (fun ζ h => by
      rw [finePairPacketObservable, Real.norm_eq_abs, abs_mul]
      bound)]
  simp_rw [finePairPacketObservable_finite_action]

include ha hab hM

theorem finePairPacketSignedMeasure_pair_action
    (c : ι → ℝ)
    (p : U → ℝ) (hp : ∀ u, p u ∈ Icc a b) (ψ : Z → U → ℝ)
    (hmψ : ∀ u, Measurable (fun ζ => ψ ζ u)) (hψ : ∀ ζ u, |ψ ζ u| ≤ 1)
    (u v : U) (Φ : (ι → ℝ) → ℝ) (R : ℝ) (hΦ : ∀ h : HighResponseMarkIndex ι q,
      |Φ (coefficientReset c (highResponseMarkAtom C h).2 (highResponseMarkAtom C h).1)| ≤ R) :
    (∫ᵛ e, finePairPacketObservable a b M q C c
      (fun ζ z eps => finePairDensityReset a b z eps p (ψ ζ) u *
        finePairDensityReset a b z eps p (ψ ζ) v) Φ e
      ∂<•finePairPacketSignedMeasure σ a b M q C A) =
      p u * p v * (∫ ζ, ψ ζ u * ψ ζ v * responseMatrixAction q C (A ζ) c Φ ∂σ) := by
  have hm (z eps : ℝ) (u : U) :
      Measurable (fun ζ => finePairDensityReset a b z eps p (ψ ζ) u) := by
    unfold finePairDensityReset
    fun_prop
  rw [finePairPacketSignedMeasure_factor_integral σ a b M q C A hA hcost c
    (fun ζ z eps => finePairDensityReset a b z eps p (ψ ζ) u * finePairDensityReset a b z eps p (ψ ζ) v)
    (fun z eps => (hm z eps u).mul (hm z eps v)) (L := b ^ 2) (by positivity) (fun ζ h => by
      rw [abs_mul, pow_two]
      exact mul_le_mul (finePairFieldReset_abs_le a b ha hab M p hp ψ hψ (ζ, h) u)
        (finePairFieldReset_abs_le a b ha hab M p hp ψ hψ (ζ, h) v) (abs_nonneg _) (ha.trans hab).le) Φ (R := R) hΦ]
  have finePairDensitySignedRule_pair_exact (ψ : U → ℝ) (u v : U) :
      (∫ᵛ e, finePairDensityReset a b e.1 e.2 p ψ u * finePairDensityReset a b e.1 e.2 p ψ v
        ∂<•finePairDensitySignedRule a b M) = p u * p v * ψ u * ψ v := by
    rw [finePairDensitySignedRule_integral a b M
      (fun z eps => finePairDensityReset a b z eps p ψ u * finePairDensityReset a b z eps p ψ v)]
    have he (z eps : ℝ) (u : U) : finePairDensityReset a b z eps p ψ u =
        z + (densityMargin a b z / b * p u * ψ u) * eps := by
      unfold finePairDensityReset
      ring
    simp_rw [he, fineModulation_quadratic]
    have hc := @densityCountCoefficient_exact a b ha hab M 2 2 (by omega) (by omega) hM
    simp only [densityCountCoefficient, Nat.sub_self, pow_zero, one_mul, ite_true] at hc
    have hs : (∑ j : Fin (M + 3), exteriorWeight a b j *
        densityMargin a b (exteriorNode a b (M + 2) j) ^ 2) = densityMargin a b 0 ^ 2 := by
      grind
    have hterm (j : Fin (M + 3)) : exteriorWeight a b j *
        ((densityMargin a b (exteriorNode a b (M + 2) j) / b * p u * ψ u) *
         (densityMargin a b (exteriorNode a b (M + 2) j) / b * p v * ψ v)) =
        exteriorWeight a b j * densityMargin a b (exteriorNode a b (M + 2) j) ^ 2 *
        ((p u * p v * ψ u * ψ v) / b ^ 2) := by ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, hs]
    unfold finePairDensityPrefactor
    field_simp [pow_ne_zero _ (densityMargin_zero_ne ha hab), densityMargin_zero_ne ha hab, (ha.trans hab).ne']
  simp_rw [finePairDensitySignedRule_pair_exact]
  have he (ζ : Z) : p u * p v * ψ ζ u * ψ ζ v * responseMatrixAction q C (A ζ) c Φ =
      (p u * p v) * (ψ ζ u * ψ ζ v * responseMatrixAction q C (A ζ) c Φ) := by ring
  simp_rw [he]
  exact integral_const_mul _ _

end Packet
end

section
/-! The genuine uncentered absolute fine-pair reference law. Reflection of
the actual three-point modulation atoms centers its affine density slope. -/

section
variable (i : Fin 3)

theorem fineModulationNode_reflection : fineModulationNode i.rev = -fineModulationNode i := by
  fin_cases i <;> norm_num [fineModulationNode, Fin.rev]

theorem fineModulationWeight_abs_reflection :
    |fineModulationWeight i.rev| = |fineModulationWeight i| := by
  fin_cases i <;> norm_num [fineModulationWeight, Fin.rev]

end

def finePairPacketReflection (ι : Type*) (M q : ℕ) : Equiv.Perm (FinePairPacketIndex ι M q) :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) Fin.revPerm) (Equiv.refl _)

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

section
variable {U : Type*} [MeasurableSpace U] (σ : Measure Z) (a b : ℝ) (hab : a ≤ b) (M q : ℕ)
  (ψ : Z → ℝ) (e : Z × FinePairPacketIndex ι M q) (C : ℝ) (A : Z → ι → ι → ℝ)

def finePairPacketMarkMass : ℝ :=
  signedMarkMass (σ.prod Measure.count) (finePairPacketWeight a b M q C A)

def finePairPacketAbsoluteLaw : Measure (Z × FinePairPacketIndex ι M q) :=
  absoluteMarkLaw (σ.prod Measure.count) (finePairPacketWeight a b M q C A)

def finePairPacketActivation : Z × FinePairPacketIndex ι M q → ℝ :=
  absoluteActivation (σ.prod Measure.count) (finePairPacketWeight a b M q C A)

def finePairPacketIntercept : ℝ :=
  (finePairDensityAtom a b M e.2.1).1

def finePairPacketSlope : ℝ :=
  densityMargin a b (finePairPacketIntercept a b M q e) / b *
    (finePairDensityAtom a b M e.2.1).2 * ψ e.1

def finePairPacketResponseVector (e : Z × FinePairPacketIndex ι M q) : ι → ℝ :=
  (highResponseMarkAtom C e.2.2).2

def finePairPacketResponseTime : ℝ :=
  (highResponseMarkAtom 0 e.2.2).1

include hab in
theorem finePairPacketIntercept_mem : finePairPacketIntercept a b M q e ∈ Icc a b :=
  exteriorNode_mem a b hab

theorem finePairPacketSlope_bound (ha : 0 < a) (hab : a < b) {M q : ℕ}
    {ψ : Z → ℝ} (hψ : ∀ ζ, |ψ ζ| ≤ 1) {e : Z × FinePairPacketIndex ι M q} :
    |finePairPacketSlope a b M q ψ e| ≤ (b - a) / (4 * b) :=
  finePairDensityReset_slope_bound a b ha hab _ _
    (@exteriorNode_mem a b hab.le (M + 2) e.2.1.1) (@fineModulationNode_bound e.2.1.2)
    (ψ := fun _ : Unit => ψ e.1) () (hψ e.1)

theorem finePairPacketWeight_abs_reflection
    {ζ : Z} (h : FinePairPacketIndex ι M q) :
    |finePairPacketWeight a b M q C A (ζ, finePairPacketReflection ι M q h)| =
      |finePairPacketWeight a b M q C A (ζ, h)| := by
  simp only [finePairPacketWeight, finePairDensityWeight, finePairPacketReflection,
    Equiv.prodCongr_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd,
    Equiv.refl_apply, Fin.revPerm_apply, abs_mul,
    fineModulationWeight_abs_reflection]

theorem finePairPacketSlope_reflection {ζ : Z}
    (h : FinePairPacketIndex ι M q) :
    finePairPacketSlope a b M q ψ (ζ, finePairPacketReflection ι M q h) =
      -finePairPacketSlope a b M q ψ (ζ, h) := by
  simp only [finePairPacketSlope, finePairPacketIntercept, finePairDensityAtom,
    finePairPacketReflection, Equiv.prodCongr_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd,
    Equiv.refl_apply, Fin.revPerm_apply,
    fineModulationNode_reflection]
  ring

theorem finePairPacketSlope_absolute_sum_zero
    (ψ : Z → ℝ) (ζ : Z) :
    (∑ h : FinePairPacketIndex ι M q, |finePairPacketWeight a b M q C A (ζ, h)| *
      finePairPacketSlope a b M q ψ (ζ, h)) = 0 :=
  finite_even_odd_sum_zero
    (finePairPacketWeight_abs_reflection a b M q C A)
    (finePairPacketSlope_reflection a b M q ψ)

end

variable {σ : Measure Z} [IsFiniteMeasure σ] {a b : ℝ} {M q : ℕ} {C : ℝ}
  {A : Z → ι → ι → ℝ} (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ)
  (hpos : 0 < finePairPacketMarkMass σ a b M q C A)
include hA hcost hpos

theorem finePairPacketActivation_centered :
    (∫ e, finePairPacketActivation σ a b M q C A e ∂finePairPacketAbsoluteLaw σ a b M q C A) = 0 := by
  apply absoluteActivation_centered (finePairPacketWeight_measurable hA) hpos
  rw [integral_prod _ (finePairPacketWeight_integrable a b M q C hA hcost)]
  simp only [integral_count]
  have hz (ζ : Z) : (∑ h : FinePairPacketIndex ι M q, finePairPacketWeight a b M q C A (ζ, h)) = 0 := by
    simpa only [finePairPacketObservable, mul_one, responseMatrixAction_zero_mass, mul_zero] using finePairPacketObservable_finite_action a b M q C (fun _ => 0)
        (fun _ _ _ => 1) (fun _ => 1)
  simp only [hz, integral_zero]

theorem finePairPacketAbsoluteLaw_slope_integral_zero (ha : 0 < a) (hab : a < b)
    {ψ : Z → ℝ} (hmψ : Measurable ψ) (hψ : ∀ ζ, |ψ ζ| ≤ 1) :
    (∫ e, finePairPacketSlope a b M q ψ e ∂finePairPacketAbsoluteLaw σ a b M q C A) = 0 := by
  have finePairPacketSlope_measurable :
      Measurable (finePairPacketSlope (ι := ι) a b M q ψ) := by
    apply measurable_from_prod_countable_left
    intro h
    unfold finePairPacketSlope finePairPacketIntercept
    dsimp only
    fun_prop
  rw [finePairPacketAbsoluteLaw, absoluteMarkLaw_integral
    (finePairPacketWeight_measurable hA) hpos, integral_prod _
      ((finePairPacketWeight_integrable a b M q C hA hcost).abs.mul_bdd
        finePairPacketSlope_measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun e => by
          simpa only [Real.norm_eq_abs] using finePairPacketSlope_bound a b ha hab hψ)))]
  simp only [integral_count, finePairPacketSlope_absolute_sum_zero, integral_zero, zero_div]

end Packet
end

section
/-! The fine density packet with the actual bounded hyperplane field,
and the genuine Lebesgue-time/field carrier of the coarse and fine rows. -/

section
variable (d : ℕ)

abbrev FinePairFieldMark := partitionFieldMark (Covariate d × ℝ)

variable {d}

theorem boundedHyperplaneFieldValue_section_measurable (u : Covariate d) :
    Measurable (fun z : FinePairFieldMark d => boundedHyperplaneFieldValue z u) :=
  (boundedHyperplaneFieldValue_measurable d).comp (measurable_id.prodMk measurable_const)

end

def finePairFieldKernel (d : ℕ) : Kernel ℝ (FinePairFieldMark d) where
  toFun := boundedHyperplaneFieldLaw d
  measurable' := boundedHyperplaneFieldLaw_measurable d

instance finePairFieldKernel_markov (d : ℕ) [NeZero d] : IsMarkovKernel (finePairFieldKernel d) :=
  ⟨fun T => boundedHyperplaneFieldLaw_probability d T⟩

def finePairTimeFieldMeasure (d : ℕ) (lo hi : ℝ) : Measure (ℝ × FinePairFieldMark d) :=
  (volume.restrict (Icc lo hi)).compProd (finePairFieldKernel d)

instance finePairTimeFieldMeasure_finite (d : ℕ) [NeZero d] (lo hi : ℝ) :
    IsFiniteMeasure (finePairTimeFieldMeasure d lo hi) := by
  unfold finePairTimeFieldMeasure
  infer_instance

theorem finePairTimeFieldMeasure_integral {d : ℕ} [NeZero d] {lo hi : ℝ}
    {f : ℝ × FinePairFieldMark d → ℝ} (hf : Integrable f (finePairTimeFieldMeasure d lo hi)) :
    (∫ e, f e ∂finePairTimeFieldMeasure d lo hi) =
      ∫ T in Icc lo hi, ∫ z, f (T,z) ∂boundedHyperplaneFieldLaw d T :=
  Measure.integral_compProd hf

section
variable {d : ℕ} (e : ℝ × FinePairFieldMark d) (u : Covariate d)

def finePairTimeFieldValue : ℝ :=
  boundedHyperplaneFieldValue e.2 u

theorem finePairTimeFieldValue_abs :
    |finePairTimeFieldValue e u| = 1 := boundedHyperplaneFieldValue_abs

end

section
variable (d : ℕ) [NeZero d] (lo hi : ℝ)

theorem finePairTimeFieldMeasure_ae_time :
    ∀ᵐ e ∂finePairTimeFieldMeasure d lo hi, e.1 ∈ Icc lo hi :=
  Measure.ae_compProd_of_ae_fst (finePairFieldKernel d) measurableSet_Icc
    (ae_restrict_mem measurableSet_Icc)

theorem finePairTimeFieldMeasure_fst_integrable :
    Integrable (fun e : ℝ × FinePairFieldMark d => e.1) (finePairTimeFieldMeasure d lo hi) := by
  apply (integrable_const (max |lo| |hi|)).mono' measurable_fst.aestronglyMeasurable
  filter_upwards [finePairTimeFieldMeasure_ae_time d lo hi] with e he
  rw [Real.norm_eq_abs]
  grind

theorem finePairTimeFieldMeasure_fst_integral :
    (∫ e : ℝ × FinePairFieldMark d, e.1 ∂finePairTimeFieldMeasure d lo hi) =
      ∫ T in Icc lo hi, T := by
  rw [finePairTimeFieldMeasure_integral (finePairTimeFieldMeasure_fst_integrable d lo hi)]
  simp

end

section Matrix
variable {ι : Type*} [Fintype ι]

variable (d : ℕ) (A : ι → ι → ℝ) (e : ℝ × FinePairFieldMark d)

def finePairTimeMatrix : ι → ι → ℝ :=
  fun i j => e.1 * A i j

theorem finePairTimeMatrix_measurable (i j : ι) :
    Measurable (fun e => finePairTimeMatrix d A e i j) := measurable_fst.mul_const _

theorem finePairTimeMatrix_cost :
    separatedMatrixCost (finePairTimeMatrix d A) e =
      |e.1| * (∑ i, ∑ j, |A i j|) := by
  simp only [separatedMatrixCost, finePairTimeMatrix, abs_mul, Finset.mul_sum]

theorem finePairTimeMatrix_cost_integrable [NeZero d] (lo hi : ℝ) (A : ι → ι → ℝ) :
    Integrable (separatedMatrixCost (finePairTimeMatrix d A)) (finePairTimeFieldMeasure d lo hi) := by
  change Integrable (fun e => separatedMatrixCost (finePairTimeMatrix d A) e) _
  simp only [finePairTimeMatrix_cost]
  exact (finePairTimeFieldMeasure_fst_integrable d lo hi).abs.mul_const _

end Matrix

variable {d : ℕ} [NeZero d] {lo hi : ℝ} (hlo : 0 ≤ lo) {u v : Covariate d}

include hlo

theorem finePairTimeFieldValue_weighted_covariance
    (hu : u ∈ hyperplaneCube d) (hv : v ∈ hyperplaneCube d) :
    (∫ e, e.1 * (finePairTimeFieldValue e u * finePairTimeFieldValue e v)
      ∂finePairTimeFieldMeasure d lo hi) =
      ∫ T in Icc lo hi, T * Real.exp (-T * euclideanNorm (fun r => u r - v r)) := by
  rw [finePairTimeFieldMeasure_integral
    (by
      have hm (u : Covariate d) : Measurable (fun e : ℝ × FinePairFieldMark d =>
          finePairTimeFieldValue e u) :=
        (boundedHyperplaneFieldValue_section_measurable u).comp measurable_snd
      exact (finePairTimeFieldMeasure_fst_integrable d lo hi).mul_bdd (c := 1)
        ((hm u).mul (hm v)).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun e => by
          change ‖finePairTimeFieldValue e u * finePairTimeFieldValue e v‖ ≤ 1
          simp only [Real.norm_eq_abs, abs_mul, finePairTimeFieldValue_abs, one_mul, le_refl])))]
  simp only [finePairTimeFieldValue, integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
  have boundedHyperplaneField_covariance :
      (∫ z, boundedHyperplaneFieldValue z u * boundedHyperplaneFieldValue z v
        ∂boundedHyperplaneFieldLaw d T) =
        Real.exp (-T * euclideanNorm (fun r => u r - v r)) := by
    have hT := hlo.trans hT.1
    simp only [boundedHyperplaneFieldLaw, boundedHyperplaneFieldValue]
    rw [poissonCellField_covariance _ hyperplaneHalfspace_measurable,
      gaussianHyperplaneLaw_same_complement, gaussianHyperplaneLaw_separation_real hu hv,
        Real.coe_toNNReal (2 * (d : ℝ) * T) (by positivity)]
    congr 1
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    field_simp
  rw [boundedHyperplaneField_covariance]
end

section
/-! Actual two-coordinate Hessian extraction of the finite response rule. -/

open MvPolynomial

theorem high_response_matrix_two_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 2 ≤ q) {C a V η : ℝ} {A : ι → ι → ℝ}
    (hC : C ≠ 0) (hA : ∀ i j, A i j = A j i)
    (g w : Fin 2 → ℝ) (φ : Fin 2 → ι → ℝ) (c : ι → ℝ) (y : Fin 2 → Fin 3) :
    responseMatrixAction q C A c (fun v => highResponseProduct a V η g w φ v y) =
      η ^ 2 * (w 0) ^ 2 * spatialFrameCovariance A φ 0 0 * highResponseVarianceTerm a V η g w φ c y 0 +
      η ^ 2 * (w 1) ^ 2 * spatialFrameCovariance A φ 1 1 * highResponseVarianceTerm a V η g w φ c y 1 +
      η ^ 2 * w 0 * w 1 * spatialFrameCovariance A φ 0 1 *
        ternaryMeanDerivative a (coefficientRegression η g w φ c 0) (y 0) *
        ternaryMeanDerivative a (coefficientRegression η g w φ c 1) (y 1) := by
  let δ := coefficientDirection η w φ c
  let f := coefficientRegression η g w φ c
  let m := fun i => ternaryMeanDerivative a (f i) (y i)
  let e := fun i => highResponseVarianceTerm a V η g w φ c y i
  have he0 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  have hs (v : ι → ℝ) : finiteProductSecond Finset.univ
      (fun i z => ternaryMass a (f i + z * δ v i) V (y i))
      (fun i z => δ v i * ternaryMeanDerivative a (f i + z * δ v i) (y i))
      (fun i _ => (δ v i) ^ 2 * ternaryMeanSecondDerivative a (y i)) 0 =
      (2 * e 0) * (δ v 0 * δ v 0) + (2 * e 1) * (δ v 1 * δ v 1) +
        (2 * m 0 * m 1) * (δ v 0 * δ v 1) := by
    simp [finiteProductSecond, Finset.univ_fin2, he0, he1, e, highResponseVarianceTerm,
      ternary_heat_identity, m, f]
    ring
  rw [high_response_matrix_second q hq C a V η A g w φ c y]
  change (1 / 2 : ℝ) * covarianceAction C A
    (fun v => finiteProductSecond Finset.univ
      (fun i z => ternaryMass a (f i + z * δ v i) V (y i))
      (fun i z => δ v i * ternaryMeanDerivative a (f i + z * δ v i) (y i))
      (fun i _ => (δ v i) ^ 2 * ternaryMeanSecondDerivative a (y i)) 0) = _
  simp_rw [hs]
  rw [covarianceAction_add, covarianceAction_add]
  simp_rw [covarianceAction_mul]
  rw [covariance_direction_product hC hA,
    covariance_direction_product hC hA,
    covariance_direction_product hC hA]
  ring

section
variable {d : ℕ} (l : Fin d)

def finePairCoordinatePolynomial : MvPolynomial (Fin d) ℝ := C 8 * X l

def finePairSquarePolynomial (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ l, (finePairCoordinatePolynomial l) ^ 2

theorem finePairCoordinatePolynomial_degree :
    (finePairCoordinatePolynomial l).totalDegree ≤ 1 := (totalDegree_mul _ _).trans (by simp)

theorem finePairCoordinatePolynomial_eval {x : Covariate d} :
    eval (fun r => x r / 8) (finePairCoordinatePolynomial l) = x l := by
  simp only [finePairCoordinatePolynomial, map_mul, eval_C, eval_X]
  ring

end

section
variable (d F : ℕ) (β β' : HighFrameIndex d F)

def finePairUnitMatrix : ℝ :=
  highFrameCoefficients (1 : MvPolynomial (Fin d) ℝ) β * highFrameCoefficients 1 β'

def finePairDistanceMatrix : ℝ :=
  (∑ l : Fin d, 2 * highFrameCoefficients (finePairCoordinatePolynomial l) β *
    highFrameCoefficients (finePairCoordinatePolynomial l) β') -
    highFrameCoefficients (finePairSquarePolynomial d) β * highFrameCoefficients 1 β' -
    highFrameCoefficients (1 : MvPolynomial (Fin d) ℝ) β *
      highFrameCoefficients (finePairSquarePolynomial d) β'

theorem finePairUnitMatrix_symmetric :
    finePairUnitMatrix d F β β' = finePairUnitMatrix d F β' β := mul_comm _ _

end

section
variable {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {n F : ℕ} (hF : 3 ≤ F)
  (U : Fin n → Covariate d) (A B : κ → κ → ℝ) (u v : κ → ℝ) (φ : Fin n → κ → ℝ)
  (i j : Fin n)

theorem spatial_frame_covariance_outer :
    spatialFrameCovariance (fun β β' => u β * v β') φ i j =
      (∑ β, φ i β * u β) * (∑ β, φ j β * v β) := by
  simp only [spatialFrameCovariance, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  grind

theorem spatial_frame_covariance_sub :
    spatialFrameCovariance (fun β β' => A β β' - B β β') φ i j =
      spatialFrameCovariance A φ i j - spatialFrameCovariance B φ i j := by
  simp only [spatialFrameCovariance, mul_sub, Finset.sum_sub_distrib]

theorem finePairUnitMatrix_kernel :
    spatialFrameCovariance (finePairUnitMatrix d F) (fun l => highFrameFeature (U l)) i j = 1 := by
  unfold finePairUnitMatrix
  rw [spatial_frame_covariance_outer]
  have he (x : Covariate d) : (∑ β : HighFrameIndex d F,
      highFrameFeature x β * highFrameCoefficients (1 : MvPolynomial (Fin d) ℝ) β) = 1 := by
    simpa only [map_one] using (high_frame_polynomial_evaluation (1 : MvPolynomial (Fin d) ℝ)
      (by simp) x).symm
  simp [*]

include hF

theorem finePairDistanceMatrix_kernel :
    spatialFrameCovariance (finePairDistanceMatrix d F) (fun l => highFrameFeature (U l)) i j =
      -spatialSquaredDistance (U i) (U j) := by
  have hc (x : Covariate d) : (∑ β : HighFrameIndex d F,
      highFrameFeature x β * highFrameCoefficients (1 : MvPolynomial (Fin d) ℝ) β) = 1 := by
    simpa only [map_one] using (high_frame_polynomial_evaluation (1 : MvPolynomial (Fin d) ℝ)
      (by simp) x).symm
  have hl (x : Covariate d) (l : Fin d) : (∑ β : HighFrameIndex d F,
      highFrameFeature x β * highFrameCoefficients (finePairCoordinatePolynomial l) β) = x l := (high_frame_polynomial_evaluation (finePairCoordinatePolynomial l)
      ((finePairCoordinatePolynomial_degree l).trans (by omega)) x).symm.trans
        (finePairCoordinatePolynomial_eval l)
  have finePairSquarePolynomial_degree : (finePairSquarePolynomial d).totalDegree ≤ 2 := by
    unfold finePairSquarePolynomial
    apply (totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro l _
    exact (totalDegree_pow _ _).trans (by nlinarith only [finePairCoordinatePolynomial_degree l])
  have hs (x : Covariate d) : (∑ β : HighFrameIndex d F,
      highFrameFeature x β * highFrameCoefficients (finePairSquarePolynomial d) β) = ∑ l, (x l) ^ 2 := (high_frame_polynomial_evaluation (finePairSquarePolynomial d)
      (finePairSquarePolynomial_degree.trans (by omega)) x).symm.trans
        (by
          simp only [finePairSquarePolynomial, map_sum, map_pow, finePairCoordinatePolynomial_eval])
  unfold finePairDistanceMatrix
  rw [spatial_frame_covariance_sub, spatial_frame_covariance_sub,
    spatial_frame_covariance_sum]
  simp_rw [spatial_frame_covariance_rank_one, spatial_frame_covariance_outer, hc, hl, hs]
  simp only [mul_one, one_mul, spatialSquaredDistance, Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  rw [← Finset.sum_neg_distrib]
  grind

end

section
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} (A : κ → κ → ℝ) (d F : ℕ) (W : ℝ)
  (β β' : HighFrameIndex d F)

def finePairCombinedMatrix : ℝ :=
  finePairUnitMatrix d F β β' + W * finePairDistanceMatrix d F β β'

theorem finePairCombinedMatrix_symmetric :
    finePairCombinedMatrix d F W β β' = finePairCombinedMatrix d F W β' β := by
  simp only [finePairCombinedMatrix, finePairUnitMatrix_symmetric d F β β',
    (show finePairDistanceMatrix d F β β' = finePairDistanceMatrix d F β' β by
      unfold finePairDistanceMatrix
      grind)]

theorem spatial_frame_covariance_scalar
    (φ : Fin n → κ → ℝ) (i j : Fin n) :
    spatialFrameCovariance (fun β β' => W * A β β') φ i j = W * spatialFrameCovariance A φ i j := by
  simp only [spatialFrameCovariance, Finset.mul_sum]
  grind

end

variable {d n F : ℕ} (hF : 3 ≤ F) (q : ℕ) (hq : 2 ≤ q) (C a V η W : ℝ)
include hF

theorem finePairCombinedMatrix_kernel
    (U : Fin n → Covariate d) (i j : Fin n) :
    spatialFrameCovariance (finePairCombinedMatrix d F W) (fun l => highFrameFeature (U l)) i j =
      1 - W * spatialSquaredDistance (U i) (U j) := by
  unfold finePairCombinedMatrix
  rw [spatial_frame_covariance_add, spatial_frame_covariance_scalar,
    finePairUnitMatrix_kernel, finePairDistanceMatrix_kernel hF]
  ring

include hq

end

section
/-! Fixed coefficient costs for the two actual fine-pair response matrices.
The caps depend only on d and are uniform in the frame truncation F. -/

open MvPolynomial

section
variable {d F : ℕ} {l : Fin d}

theorem finePairCoordinatePolynomial_monomial :
    finePairCoordinatePolynomial l = monomial (Finsupp.single l 1) 8 := C_mul_X_eq_monomial

theorem finePairCoordinateCoefficients_l1_le :
    (∑ β : HighFrameIndex d F, |highFrameCoefficients (finePairCoordinatePolynomial l) β|) ≤ 8 := by
  apply (highFrameCoefficients_sum_abs_le).trans
  rw [finePairCoordinatePolynomial_monomial]
  simp [frameCoefficientL1, MvPolynomial.support_monomial]

end

section
variable {κ : Type*} [Fintype κ] (A : κ → κ → ℝ) (d F : ℕ)

theorem finePairSquareCoefficients_l1_le :
    (∑ β : HighFrameIndex d F, |highFrameCoefficients (finePairSquarePolynomial d) β|) ≤ 64 * d := by
  apply (highFrameCoefficients_sum_abs_le).trans
  have finePairSquarePolynomial_monomial_sum :
      finePairSquarePolynomial d = ∑ l : Fin d,
        monomial (Finsupp.single l 1 + Finsupp.single l 1) (64 : ℝ) := by
    unfold finePairSquarePolynomial
    simp only [finePairCoordinatePolynomial_monomial, pow_two, monomial_mul]
    norm_num
  rw [finePairSquarePolynomial_monomial_sum]
  apply (frameCoefficientL1_sum_monomial_le).trans_eq
  simp only [show |(64 : ℝ)| = 64 by norm_num, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem finePairUnitCoefficients_l1_le :
    (∑ β : HighFrameIndex d F, |highFrameCoefficients (1 : MvPolynomial (Fin d) ℝ) β|) ≤ 1 :=
  (highFrameCoefficients_sum_abs_le).trans_eq frameCoefficientL1_one

theorem finePairUnitMatrix_l1_le :
    spatialMatrixL1 (finePairUnitMatrix d F) ≤ 1 := by
  unfold finePairUnitMatrix
  have spatial_matrix_l1_outer (u v : HighFrameIndex d F → ℝ) :
      spatialMatrixL1 (fun β β' => u β * v β') = (∑ β, |u β|) * (∑ β, |v β|) := by
    simp only [spatialMatrixL1, abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [spatial_matrix_l1_outer]
  simpa only [one_mul] using mul_le_mul (finePairUnitCoefficients_l1_le d F)
    (finePairUnitCoefficients_l1_le d F) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 1)

private def finePairMatrixEntryCost : ℝ :=
  ∑ i, ∑ j, |A i j|

private theorem fine_pair_entry_cost_outer (u v : κ → ℝ) :
    finePairMatrixEntryCost (fun i j => u i * v j) = (∑ i, |u i|) * (∑ j, |v j|) := by
  simp only [finePairMatrixEntryCost, abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem fine_pair_entry_cost_sub_le (B : κ → κ → ℝ) :
    finePairMatrixEntryCost (fun i j => A i j - B i j) ≤ finePairMatrixEntryCost A + finePairMatrixEntryCost B := by
  simp only [finePairMatrixEntryCost, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => abs_sub _ _))

end

private theorem fine_pair_entry_cost_sum_le {κ I : Type*} [Fintype κ] [Fintype I]
    (A : I → κ → κ → ℝ) :
    finePairMatrixEntryCost (fun i j => ∑ l, A l i j) ≤ ∑ l, finePairMatrixEntryCost (A l) := by
  unfold finePairMatrixEntryCost
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun j _ => Finset.abs_sum_le_sum_abs _ _))).trans_eq
  simp_rw [Finset.sum_comm (f := fun j l => |A l _ j|)]
  rw [Finset.sum_comm]

variable {κ : Type*} [Fintype κ] (d F : ℕ)

private theorem fine_pair_entry_cost_scalar (t : ℝ) (A : κ → κ → ℝ) :
    finePairMatrixEntryCost (fun i j => t * A i j) = |t| * finePairMatrixEntryCost A := by
  simp only [finePairMatrixEntryCost, abs_mul, ← Finset.mul_sum]

theorem spatial_matrix_l1_quadratic_three_le
    {c0 cs : HighFrameIndex d F → ℝ} {cl : Fin d → HighFrameIndex d F → ℝ}
    (h0 : (∑ β, |c0 β|) ≤ 1) (hs : (∑ β, |cs β|) ≤ 64 * d)
    (hl : ∀ l, (∑ β, |cl l β|) ≤ 8) :
    spatialMatrixL1 (fun β β' => (∑ l, 2 * cl l β * cl l β') -
      cs β * c0 β' - c0 β * cs β') ≤ 256 * d :=
  by
    let κ := HighFrameIndex d F
    let B (β β' : κ) := ∑ l, 2 * cl l β * cl l β'
    have houterS : finePairMatrixEntryCost (fun β β' => cs β * c0 β') ≤ 64 * d := by
      rw [fine_pair_entry_cost_outer]
      exact (mul_le_mul hs h0
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)).trans_eq (mul_one _)
    have houterS' : finePairMatrixEntryCost (fun β β' => c0 β * cs β') ≤ 64 * d := by
      rw [fine_pair_entry_cost_outer, mul_comm]
      exact (mul_le_mul hs h0
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)).trans_eq (mul_one _)
    have hB : finePairMatrixEntryCost B ≤ 128 * d := by
      apply (fine_pair_entry_cost_sum_le (fun l β β' => 2 * cl l β * cl l β')).trans
      calc
        _ ≤ ∑ _l : Fin d, (128 : ℝ) := by
          apply Finset.sum_le_sum
          intro l _
          have he : (fun β β' : κ => 2 * cl l β * cl l β') =
              (fun β β' => 2 * (cl l β * cl l β')) := by funext β β'; ring
          rw [he, fine_pair_entry_cost_scalar, fine_pair_entry_cost_outer]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul (hl l) (hl l)
              (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num : (0 : ℝ) ≤ 8)) (abs_nonneg (2 : ℝ))).trans_eq (by norm_num)
        _ = _ := by simp; ring
    change finePairMatrixEntryCost (fun β β' => B β β' - cs β * c0 β' - c0 β * cs β') ≤ _
    have hsub :=
      fine_pair_entry_cost_sub_le B (fun β β' => cs β * c0 β')
    have hsub' :=
      fine_pair_entry_cost_sub_le (fun β β' => B β β' - cs β * c0 β')
        (fun β β' => c0 β * cs β')
    linarith

theorem finePairDistanceMatrix_l1_le :
    spatialMatrixL1 (finePairDistanceMatrix d F) ≤ 256 * d :=
  spatial_matrix_l1_quadratic_three_le d F
    (finePairUnitCoefficients_l1_le d F) (finePairSquareCoefficients_l1_le d F)
    (fun l => finePairCoordinateCoefficients_l1_le)
end

/-! Exact Lebesgue-time cost of the genuine time/field carrier. -/

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d] {lo hi : ℝ} (hlo : 0 ≤ lo)
  (horder : lo ≤ hi)
include hlo horder

theorem finePairTimeMatrix_cost_integral
    (A : ι → ι → ℝ) :
    (∫ e, separatedMatrixCost (finePairTimeMatrix d A) e ∂finePairTimeFieldMeasure d lo hi) =
      (∑ i, ∑ j, |A i j|) * ((hi ^ 2 - lo ^ 2) / 2) := by
  simp_rw [finePairTimeMatrix_cost]
  have finePairTimeFieldMeasure_abs_time_integral :
      (∫ e : ℝ × FinePairFieldMark d, |e.1| ∂finePairTimeFieldMeasure d lo hi) =
        (hi ^ 2 - lo ^ 2) / 2 := by
    have he : (fun e : ℝ × FinePairFieldMark d => |e.1|) =ᵐ[finePairTimeFieldMeasure d lo hi]
        (fun e => e.1) := by
      filter_upwards [finePairTimeFieldMeasure_ae_time d lo hi] with e he
      grind
    rw [integral_congr_ae he, finePairTimeFieldMeasure_fst_integral,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le horder, integral_id]
  rw [integral_mul_const, finePairTimeFieldMeasure_abs_time_integral, mul_comm]

end NearlyMinimax
