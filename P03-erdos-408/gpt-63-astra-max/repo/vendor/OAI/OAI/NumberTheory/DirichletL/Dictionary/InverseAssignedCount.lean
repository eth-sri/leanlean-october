module

public import OAI.NumberTheory.DirichletL.Moments.SourceProfileMassUniform

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseAssignedCount
open scoped Classical

section
variable {ι : Type*} [Fintype ι] (L : ι → EisIdeals)

def assignedTuples : Finset (ι → EisIdeal) := Fintype.piFinset L

@[simp] theorem mem_assignedTuples (q : ι → EisIdeal) :
    q ∈ assignedTuples L ↔ ∀ i, q i ∈ L i := by
  simp [assignedTuples]

end

def assignedConstant (K : ℕ) (b : ℝ) : ℝ := (128*b)^K

theorem assignedConstant_pos (K : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    0 < assignedConstant K b := by
  unfold assignedConstant
  positivity

theorem list_card_le (L : EisIdeals) {H : ℝ} (hH : 0 ≤ H)
    (hL : ∀ I ∈ L, I ≠ 0 ∧ 𝒩 I ≤ H) :
    (L.card : ℝ) ≤ 128*H := by
  apply le_trans (Nat.cast_le.mpr <| Finset.card_le_card (t :=
    CenteredMomentSourceMass.idealBall H) ?_)
    <| CenteredMomentSourceMass.idealBall_card H hH
  intro I hI
  exact CenteredMomentSourceMass.mem_idealBall H I |>.mpr <| hL I hI

theorem assigned_card_le (K : ℕ) {b U : ℝ} (hb : 1 ≤ b) (hU : 1 ≤ U)
    {ι : Type*} [Fintype ι] (hK : Fintype.card ι ≤ K)
    (ell : ι → ℝ) (L : ι → EisIdeals)
    (hL : ∀ i I, I ∈ L i → I ≠ 0 ∧ 𝒩 I ≤ b*U^ell i) :
    (assignedTuples L |>.card : ℝ) ≤ assignedConstant K b * U^(∑ i, ell i) := by
  have hUp := lt_of_lt_of_le zero_lt_one hU
  simp only [assignedTuples, Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ ≤ (128*b)^Fintype.card ι * U^(∑ i, ell i) :=
      le_of_le_of_eq (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        fun i _ => list_card_le (L i) (by positivity) <| hL i) <| by
      simp_rw [← mul_assoc]
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hUp]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hK)
        <| Real.rpow_nonneg hUp.le _

section
variable {ι : Type*} [Fintype ι] (L : ι → EisIdeals) (a : ι → EisIdeal → ℂ)
  (ha : ∀ i I, I ∈ L i → ‖a i I‖ ≤ 1) (q : ι → EisIdeal)

def assignedCoefficient : ℂ := ∏ i, a i (q i)

include ha in
theorem assignedCoefficient_norm_le_one (hq : q ∈ assignedTuples L) :
    ‖assignedCoefficient a q‖ ≤ 1 := by
  rw [assignedCoefficient, norm_prod]
  simpa using Finset.prod_le_prod₀ (fun i _ => norm_nonneg <| a i <| q i)
    fun i _ => ha i (q i) <| mem_assignedTuples L q |>.mp hq i

end

variable (K : ℕ) {b U : ℝ} (hb : 1 ≤ b) (hU : 1 ≤ U) {ι : Type*} [Fintype ι]
  (hK : Fintype.card ι ≤ K) (ell : ι → ℝ) (L : ι → EisIdeals)
  (hL : ∀ i I, I ∈ L i → I ≠ 0 ∧ 𝒩 I ≤ b*U^ell i) (a : ι → EisIdeal → ℂ)
  (ha : ∀ i I, I ∈ L i → ‖a i I‖ ≤ 1)
include hb hU hK hL ha

section
variable (T : Finset (ι → EisIdeal)) (hT : T ⊆ assignedTuples L)
include hT

theorem restricted_mass_le :
    (∑ q ∈ T, ‖assignedCoefficient a q‖) ≤
      assignedConstant K b * U^(∑ i, ell i) := le_trans
    (le_of_le_of_eq (Finset.sum_le_sum fun q hq => assignedCoefficient_norm_le_one L a ha q <| hT hq) <| by simp)
    <| le_trans (Nat.cast_le.mpr <| Finset.card_le_card hT) <| assigned_card_le K hb hU hK ell L hL

theorem restricted_normalized_mass_le :
    (∑ q ∈ T, ‖assignedCoefficient a q‖) * U^(-(∑ i, ell i)) ≤
      assignedConstant K b := by
  have hUp := lt_of_lt_of_le zero_lt_one hU
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right (restricted_mass_le K hb hU hK ell L hL a ha T hT)
        <| Real.rpow_nonneg hUp.le _) <| by rw [mul_assoc, ← Real.rpow_add hUp]; simp

theorem restricted_sum_normalized_le :
    (∑ q ∈ T, ‖assignedCoefficient a q‖ * U^(-(∑ i, ell i))) ≤
      assignedConstant K b := by
  rw [← Finset.sum_mul]
  apply restricted_normalized_mass_le <;> assumption

end

theorem assigned_sum_normalized_le :
    (∑ q ∈ assignedTuples L, ‖assignedCoefficient a q‖ * U^(-(∑ i, ell i))) ≤
      assignedConstant K b :=
  restricted_sum_normalized_le K hb hU hK ell L hL a ha _ <| Finset.Subset.refl _

end OAI.SevenEighths.DetectorDictionaryInverseAssignedCount
