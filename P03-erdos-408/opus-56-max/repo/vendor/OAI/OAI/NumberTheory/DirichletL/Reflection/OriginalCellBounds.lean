module

public import OAI.NumberTheory.DirichletL.Reflection.RowReindex
public import OAI.NumberTheory.DirichletL.Reflection.TupleDyads

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve

noncomputable section

lemma original_residual_norm_bounds (rows) (J Q : Ideal Eis)
    (hbad : ∀ P∈fixedBadPrimes,P∣Q) (U : ℝ)
    (hrows : ∀ I∈rows,I≠0 ∧ (Ideal.absNorm I:ℝ)≤U) :
    ∀ K∈originalResidualRows rows J Q,
      1≤(Ideal.absNorm K:ℝ) ∧ Ideal.absNorm K ≤
        U/(Ideal.absNorm (rowPowerfulPart J) * Ideal.absNorm (rowMaskPart J Q)) := by
  intro K hK
  have hr := show Admissible K ∧ (Ideal.absNorm K:ℝ)≤ U/((Ideal.absNorm (rowPowerfulPart J):ℝ)*(Ideal.absNorm (rowMaskPart J Q):ℝ)) by
      obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
      exact mem_idealRange.mp (by
          obtain ⟨hIS,hIA,hIT⟩ := Finset.mem_filter.mp hI
          apply mem_idealRange.mpr
          refine ⟨rowResidualPart_admissible I Q hbad,?_⟩
          rw [rowResidualPart_norm I Q (hrows I hIS).1,hIA,hIT]
          exact div_le_div_of_nonneg_right (hrows I hIS).2 (by positivity))
  exact ⟨QuadraticMainBoundary.norm_one_le hr.1.1,hr.2⟩
