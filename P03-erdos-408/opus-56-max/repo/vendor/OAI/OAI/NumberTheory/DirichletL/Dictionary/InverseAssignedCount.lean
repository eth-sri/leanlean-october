module

public import OAI.NumberTheory.DirichletL.Moments.SourceMass

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.DetectorDictionaryInverseAssignedCount

local notation "O" => ActualEisensteinCubic.O

section
variable {ι : Type*} [Fintype ι] (L : ι → Finset (Ideal O))

def assignedTuples  := Fintype.piFinset L

@[simp] theorem mem_assignedTuples (q : ι → Ideal O) :
    q ∈ assignedTuples L ↔ ∀ i, q i ∈ L i := by
  simp [assignedTuples]

end

section
variable (K : ℕ)

def assignedConstant (b : ℝ)  := (128*b)^K

theorem assignedConstant_pos {b } (hb : 1 ≤ b) :
    0 < assignedConstant K b := by
  unfold assignedConstant
  positivity

end

def assignedCoefficient {ι } [Fintype ι]
    (a : ι → Ideal O → ℂ) (q : ι → Ideal O)  := ∏ i, a i (q i)

theorem restricted_sum_normalized_le (K) {b U } (hb : 1 ≤ b) (hU : 1 ≤ U)
    {ι } [Fintype ι] (hK : Fintype.card ι ≤ K)
    (ell : ι → ℝ) (L)
    (hL : ∀ i I, I ∈ L i → I ≠ 0 ∧ (Ideal.absNorm I : ℝ) ≤ b*U^ ell i)
    (a) (ha : ∀ i I, I ∈ L i → ‖a i I‖ ≤ 1)
    (T) (hT : T ⊆ assignedTuples L) :
    ∑ q ∈ T, ‖assignedCoefficient a q‖ * U^(- ∑ i, ell i) ≤
      assignedConstant K b := by
  rw [← Finset.sum_mul]
  have hUp := lt_of_lt_of_le zero_lt_one hU
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (show ∑ q ∈ T, ‖assignedCoefficient a q‖ ≤ assignedConstant K b * U^ ∑ i, ell i by
          calc
            _ ≤ _ :=
              Finset.sum_le_sum (fun q hq => show ‖assignedCoefficient a q‖ ≤ 1 by
                  rw [assignedCoefficient, norm_prod]
                  simpa using Finset.prod_le_prod₀ (fun i _ => norm_nonneg (a i _))
                    (fun i _ => ha i _ ((mem_assignedTuples L q).mp (hT hq) i)))
            _ = _ := by simp
            _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hT)
            _ ≤ _ := by
                have hUp : 0 < U := lt_of_lt_of_le zero_lt_one hU
                have hb0 : 0 ≤ b := le_trans zero_le_one hb
                simp only [assignedTuples, Fintype.card_piFinset, Nat.cast_prod]
                calc
                  _ ≤ _ :=
                    Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
                      (fun i _ => by
                          apply le_trans (Nat.cast_le.mpr (Finset.card_le_card (t :=
                            CenteredMomentSourceMass.idealBall (b * U ^ ell i)) ?_))
                            (CenteredMomentSourceMass.idealBall_card (b * U ^ ell i) (by positivity))
                          intro I hI
                          exact (CenteredMomentSourceMass.mem_idealBall (b * U ^ ell i) I).mpr ((hL i) I hI))
                  _ = (128*b)^ Fintype.card ι * U^ ∑ i, ell i := by
                    simp_rw [← mul_assoc]
                    rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hUp]
                    simp
                  _ ≤ _ := by
                    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hK)
                      (Real.rpow_nonneg hUp.le _))
        (Real.rpow_nonneg hUp.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hUp]; simp
