module

public import OAI.NumberTheory.DirichletL.Reflection.SlotMass
public import OAI.NumberTheory.DirichletL.Reflection.PowerfulBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve

section
variable (rows : EisIdeals) (R Q : EisIdeal)

def originalResidualRows : EisIdeals :=
  representativeRowFiber rows R Q |>.image fun I => rowResidualPart I Q

lemma originalResidualRows_reconstruct
    (hrows : ∀ I∈rows, I≠0) (K : EisIdeal) (hK : K∈originalResidualRows rows R Q) :
    reconstructFiberRow R Q K∈representativeRowFiber rows R Q ∧
      rowResidualPart (reconstructFiberRow R Q K) Q=K := by
  obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
  rw [reconstructFiberRow_of_original rows R Q I hI <| hrows I (Finset.mem_filter.mp hI).1]
  exact ⟨hI,rfl⟩

lemma originalResidualRows_range (hbad : ∀ P∈fixedBadPrimes, P∣Q) (X : ℝ)
    (hrows : ∀ I∈rows, I≠0 ∧ 𝒩 I≤X)
    (K : EisIdeal) (hK : K∈originalResidualRows rows R Q) :
    Admissible K ∧ 𝒩 K≤
      X/(𝒩 (rowPowerfulPart R)*𝒩 (rowMaskPart R Q)) := by
  obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
  exact mem_idealRange.mp <| completedRowFiber_residual_range rows Q (rowPowerfulPart R)
    (rowMaskPart R Q) hbad X hrows I hI

end

theorem original_fiber_sum_reindex {M : Type*} [AddCommMonoid M]
    (rows : EisIdeals) (R Q : EisIdeal)
    (hrows : ∀ I∈rows, I≠0) (f : EisIdeal→M) :
    (∑ I∈representativeRowFiber rows R Q,f I)=
      ∑ K∈originalResidualRows rows R Q,f (reconstructFiberRow R Q K) := by
  rw [originalResidualRows,Finset.sum_image <| representativeRowFiber_injective rows R Q hrows]
  apply Finset.sum_congr rfl
  intro I hI
  rw [reconstructFiberRow_of_original rows R Q I hI <| hrows I (Finset.mem_filter.mp hI).1]

theorem original_fiber_energy_reindex (rows : EisIdeals) (R Q : EisIdeal)
    (hrows : ∀ I∈rows, I≠0) (f : EisIdeal→ℂ) :
    (∑ I∈representativeRowFiber rows R Q,‖f I‖^2)=
      ∑ K∈originalResidualRows rows R Q,‖f <| reconstructFiberRow R Q K‖^2 :=
  original_fiber_sum_reindex rows R Q hrows (‖f ·‖^2)

theorem completed_representative_aggregation (L ε : ℝ) (hL : 0≤L) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (Z : ℝ),2≤Z → ∀ (parents : EisIdeals) (Q : EisIdeal),
      (∀ I∈parents,I≠0 ∧ 𝒩 I≤Z^L) → Q≠0 → 𝒩 Q≤Z^L →
      ∀ (E : ℝ) (f : EisIdeal→ℝ),0≤E →
      (∀ J∈parents,(∑ I∈representativeRowFiber parents J Q,f I)≤
        E*𝒩 (rowPowerfulPart J)^(-(1/2:ℝ))) →
      (∑ I∈parents,f I)≤C*Z^ε*E := by
  obtain ⟨C,hC,hbudget⟩ := InverseReflectedPhasePowerfulBudget.row_mask_powerful_budget L ε hL hε
  refine ⟨C,hC,?_⟩
  intro Z hZ parents Q hparents hQ hQN E f hE hf
  have hb := hbudget Z hZ parents Q hparents hQ hQN
  simp only [neg_div] at hb
  have hblocks (A T : EisIdeal) : (∑ I∈completedRowFiber parents Q A T,f I)≤
      E*𝒩 A^(-(1/2:ℝ)) := by
    by_cases he : (completedRowFiber parents Q A T).Nonempty
    · obtain ⟨J,hJ⟩ := he
      obtain ⟨hJS,hJA,hJT⟩ := Finset.mem_filter.mp hJ
      simpa only [representativeRowFiber,hJA,hJT] using (hf J hJS)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
      positivity
  rw [←sum_completedRowFibers parents Q f]
  calc
    _ ≤ _ :=
      Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun T _ => hblocks A T
    _ ≤ _ :=
      le_of_eq_of_le (by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A hA
      ring) <| mul_le_mul_of_nonneg_right hb hE

end OAI.SevenEighths.InverseReflectedPhase
