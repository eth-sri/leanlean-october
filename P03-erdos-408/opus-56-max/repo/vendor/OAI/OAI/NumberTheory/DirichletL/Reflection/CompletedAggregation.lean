module

public import OAI.NumberTheory.DirichletL.Reflection.PowerfulBudget
public import OAI.NumberTheory.DirichletL.Reflection.RowReindex

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss

noncomputable section

theorem completed_representative_aggregation (L ε : ℝ) (hL : 0≤L) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (Z : ℝ),2≤Z → ∀ (parents : Finset (Ideal Eis)) (Q : Ideal Eis),
      (∀ I∈parents,I≠0 ∧ Ideal.absNorm I ≤Z^L) → Q≠0 → Ideal.absNorm Q ≤Z^L →
      ∀ (E : ℝ) (f : Ideal Eis→ℝ),0≤E →
      (∀ J∈parents, ∑ I∈representativeRowFiber parents J Q,f I ≤
        E* Ideal.absNorm (rowPowerfulPart J) ^(-(1/2:ℝ))) →
      ∑ I∈parents,f I ≤C*Z^ε*E := by
  obtain ⟨C,hC,hbudget⟩ := show ∃ C : ℝ,0<C ∧ ∀ (Z : ℝ),2≤Z → ∀ (S : Finset (Ideal O)) (Q : Ideal O), (∀ I∈S,I≠0 ∧ (Ideal.absNorm I:ℝ)≤Z^L) → Q≠0 → (Ideal.absNorm Q:ℝ)≤Z^L → ((S.image (fun I=>rowMaskPart I Q)).card:ℝ)* ∑ A∈S.image rowPowerfulPart,(Ideal.absNorm A:ℝ)^(-1/2:ℝ) ≤ C*Z^ε by
      let δ := ε/(2*(L+1))
      have hδ : 0<δ := by positivity
      obtain ⟨Cp,hCp,hpower⟩ := OAI.SevenEighths.InverseReflectedPhasePowerfulBudget.powerful_half_norm_sum δ hδ
      obtain ⟨Cd,hCd,hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power δ hδ
      refine ⟨Cd*Cp,mul_pos hCd hCp,?_⟩
      intro Z hZ S Q hS hQ hQN
      have hz : 0<Z := by linarith
      calc
        _ ≤ _ :=
          mul_le_mul (((Nat.cast_le.mpr (rowMaskPart_image_card S Q hQ)).trans (hdiv Q hQ)).trans
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hQN hδ.le) hCd.le)) (by
              apply hpower _ _ (show 1≤Z^L from Real.one_le_rpow (by linarith) hL)
              intro A hA
              obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hA
              exact ⟨rowPowerfulPart_powerful I,(QuadraticMainBoundary.norm_le_of_dvd ((hS I hI).1) ⟨rowSimplePart I,(row_powerful_simple_product I ((hS I hI).1)).symm⟩).trans (hS I hI).2⟩) (Finset.sum_nonneg (fun A _=>Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity)
        _ = Cd*Cp *((Z^L)^δ*(Z^L)^δ) := by ring
        _ = Cd*Cp *Z^(L*(δ+δ)) := by
          rw [←Real.rpow_add (Real.rpow_pos_of_pos hz L),←Real.rpow_mul hz.le]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (show L*(δ+δ) ≤ ε by
              have heq : δ*(2*(L+1))=ε := by grind
              nlinarith)) (mul_pos hCd hCp).le
  refine ⟨C,hC,?_⟩
  intro Z hZ parents Q hparents hQ hQN E f hE hf
  have hb := hbudget Z hZ parents Q hparents hQ hQN
  have hblocks (A T : Ideal Eis) : ∑ I∈completedRowFiber parents Q A T,f I ≤
      E*(Ideal.absNorm A:ℝ)^(-(1/2:ℝ)) := by
    by_cases he : (completedRowFiber parents Q A T).Nonempty
    · obtain ⟨J,hJ⟩ := he
      obtain ⟨hJS,hJA,hJT⟩ := Finset.mem_filter.mp hJ
      have hh := hf J hJS
      simpa only [representativeRowFiber,hJA,hJT] using hh
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
      positivity
  rw [← show ∑A∈parents.image rowPowerfulPart,∑T∈parents.image (fun I => rowMaskPart I Q), ∑I∈completedRowFiber parents Q A T,f I =∑I∈parents,f I by
      let mapPair : Ideal O→Ideal O×Ideal O := fun I => (rowPowerfulPart I,rowMaskPart I Q)
      have hm : ∀I∈parents,mapPair I∈ parents.image rowPowerfulPart ×ˢ parents.image (fun J => rowMaskPart J Q) := by
        grind
      have hh := Finset.sum_fiberwise_of_maps_to hm f
      rw [Finset.sum_product] at hh
      simpa only [mapPair,Prod.mk.injEq,completedRowFiber] using hh]
  calc
    _ ≤ _ :=
      Finset.sum_le_sum (fun A _ => Finset.sum_le_sum (fun T _ => hblocks A T))
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      grind
    _ ≤ _ := mul_le_mul_of_nonneg_right hb hE
