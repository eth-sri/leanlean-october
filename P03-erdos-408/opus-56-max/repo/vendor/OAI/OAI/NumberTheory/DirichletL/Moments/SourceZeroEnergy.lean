module

public import OAI.NumberTheory.DirichletL.Moments.SourceProfileMass
public import OAI.NumberTheory.DirichletL.Moments.SupportedZeroEnergy

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSourceZeroEnergy

open CenteredMomentRectangle CenteredMomentAddedZeroUniform CenteredMomentSourceMass CenteredMomentSourceProfileMass

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι] (R : Ideal O) (ν : ι → Ideal O → ℂ)

theorem profileCoefficient_norm_le (hν : ∀ j I,‖ν j I‖≤1)
    (Wslot) (P D : ι → ℝ) (W₁ W₂) (D₁ D₂)
    (hD : ∀ j,0≤D j) (hD₁ : 0≤D₁) (hD₂ : 0≤D₂)
    (hslot : ∀ j x,‖Wslot j x‖≤D j)
    (h₁ : ∀ x,‖W₁ x‖≤D₁) (h₂ : ∀ x,‖W₂ x‖≤D₂)
    (X₁ X₂ Y₁ Y₂) (B₁ B₂ s) (v) :
    ‖profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v‖≤
      2*D₁*D₂* ∏ j,D j := by
  have hr (I J : Ideal O) : ‖idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J‖≤2*D₁*D₂ := by
    unfold idealRectangle
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    linarith [mul_le_mul (h₁ (Ideal.absNorm I /X₁)) (h₂ ((Ideal.absNorm J:ℝ)/X₂)) (norm_nonneg _) hD₁, mul_le_mul (h₁ (Ideal.absNorm I /Y₁)) (h₂ (Ideal.absNorm J /Y₂)) (norm_nonneg _) hD₁]
  have hm (p : Prop) [Decidable p] : ‖(if p then 1 else 0 : ℂ)‖≤1 := by
    split_ifs <;> norm_num
  have hDp : 0≤∏ j,D j := Finset.prod_nonneg (fun j _ => hD j)
  unfold profileCoefficient
  rw [norm_mul,norm_mul,norm_mul]
  have h := mul_le_mul
    (mul_le_mul (mul_le_mul (show ‖∏ j,ν j (v (Sum.inl j))*Wslot j (Ideal.absNorm (v (Sum.inl j)) /P j)‖≤∏ j,D j by
        rw [norm_prod]
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j _
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (hν j _) (hslot j _)
          (norm_nonneg _) zero_le_one) (hm (IsCoprime (finiteTupleProduct v) R)) (norm_nonneg _) (Finset.prod_nonneg (fun j _ => hD j)))
      (hr (B₁*v (Sum.inr 0)) (B₂*v (Sum.inr 1))) (norm_nonneg _) (by positivity))
    (hm (s∣finiteTupleProduct v)) (norm_nonneg _) (by positivity)
  linarith

theorem profileCoefficient_product_bound (Wslot)
    (P b : ι → ℝ) (W₁ W₂) (b₁ b₂ X₁ X₂ Y₁ Y₂ T)
    (B₁ B₂ s)
    (hP : ∀ j,0<P j) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (hB₁ : B₁≠0) (hB₂ : B₂≠0) (hX : X₁*X₂=T) (hY : Y₁*Y₂=T)
    (hz : ∀ j,Wslot j 0=0) (hz₁ : W₁ 0=0) (hz₂ : W₂ 0=0)
    (hs : ∀ j x,Wslot j x≠0 → x≤b j)
    (hs₁ : ∀ x,W₁ x≠0 → x≤b₁) (hs₂ : ∀ x,W₂ x≠0 → x≤b₂)
    (v)
    (hv : profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v≠0) :
    finiteTupleProduct v≠0 ∧ Ideal.absNorm (finiteTupleProduct v) ≤
      (∏ j,b j)*b₁*b₂*(T/(Ideal.absNorm B₁ *Ideal.absNorm B₂))* ∏ j,P j := by
  let e := Fintype.equivFin ι
  simpa only [tupleProduct_reindex,sourceRadius,e.symm.prod_comp] using show OAI.SevenEighths.CenteredMomentAddedZero.tupleProduct (tupleEquiv e v)≠0 ∧ (Ideal.absNorm (OAI.SevenEighths.CenteredMomentAddedZero.tupleProduct (tupleEquiv e v)):ℝ)≤sourceRadius (fun j => b (e.symm j)) (fun j => P (e.symm j)) b₁ b₂ T B₁ B₂ by
      have hm := originalCoefficient_mem_sourcePool (Fintype.card ι) 1 (1 : MulChar (O ⧸ Ideal.span {(1:O)}) ℂ) R 0 (fun j => ν (e.symm j)) (fun j => Wslot (e.symm j)) (fun j => P (e.symm j)) (fun j => b (e.symm j)) W₁ W₂ b₁ b₂
        X₁ X₂ Y₁ Y₂ B₁ B₂ s (fun j => hP (e.symm j)) hX₁ hX₂ hY₁ hY₂ hB₁ hB₂ (by
              simpa only [Fin.forall_fin_add,sourceProfiles,Fin.append_left,Fin.append_right,
                Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
                using And.intro (fun j => hz (e.symm j)) (And.intro hz₁ hz₂)) (by
          simpa only [Fin.forall_fin_add,sourceProfiles,sourceBounds,Fin.append_left,Fin.append_right,
          Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
          using And.intro (fun j => hs (e.symm j)) (And.intro hs₁ hs₂)) (tupleEquiv e v) (by rwa [originalCoefficient_reindex,←profileCoefficient_eq_original])
      exact ⟨sourcePool_nonzero _ _ _ _ _ _ _ _ _ _ _ (tupleEquiv e v) hm,
        by
            rcases Finset.mem_union.mp (Finset.mem_filter.mp hm).1 with hx|hy
            · grind [tupleBox_product_bound, source_coordinate_product]
            grind [tupleBox_product_bound, source_coordinate_product]⟩
