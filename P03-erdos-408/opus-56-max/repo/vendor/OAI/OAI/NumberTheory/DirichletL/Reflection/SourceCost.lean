module

public import OAI.NumberTheory.DirichletL.Reflection.InactiveBudget
public import OAI.NumberTheory.DirichletL.Reflection.OriginalAggregation

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss CanonicalQuadraticSieve

noncomputable section

theorem original_source_cost {χ : Type*} [Fintype χ] (rmax) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {σ : Type*} [Fintype σ] (H : σ→ℝ),
      Fintype.card σ≤rmax → (∀ i,1≤H i) →
    ∀ (J Q Q₀ : Ideal Eis),J≠0 → Q≠0 →
      Fintype.card (χ× Finset (FreeReflection.pool J Q Q₀)×Finset σ) ^2*
        (∏ i,256*(columnDyadicLength (H i)+1:ℝ))^2≤
      C* Ideal.absNorm (J*Q) ^ε*(∏ i,H i)^ε := by
  obtain ⟨Cp,hCp,hp⟩ := show ∃ C : ℝ,0<C ∧ ∀ (J Q Q₀ : Ideal Eis),J≠0 → Q≠0 → (Fintype.card (Finset (FreeReflection.pool J Q Q₀)):ℝ)^2≤C*(Ideal.absNorm (J*Q):ℝ)^ε by
      obtain ⟨C,hC,hb⟩ := show ∃ C : ℝ, 0<C ∧ ∀ (R Q Q₀ : Ideal Eis), R≠0 → Q≠0 → (Fintype.card (FreeReflection.pool R Q Q₀→Fin 6):ℝ)^2≤C*(Ideal.absNorm (R*Q):ℝ)^ε by
          obtain ⟨C,hC,hbound⟩ := completed_branch_count_small_power ε hε
          refine ⟨C,hC,?_⟩
          intro R Q Q₀ hR hQ
          let (P : FreeReflection.pool R Q Q₀) : P.val.IsMaximal := FreeReflection.pool_maximal R Q Q₀ P
          simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,
            Nat.mul_comm (Fintype.card (FreeReflection.pool R Q Q₀)) 2] using hbound (R*Q) (mul_ne_zero hR hQ) (fun P : FreeReflection.pool R Q Q₀ => P.val)
                  Subtype.val_injective (FreeReflection.pool_divides R Q Q₀ hR hQ)
      refine ⟨C,hC,?_⟩
      intro J Q Q₀ hJ hQ
      apply le_trans _ (hb J Q Q₀ hJ hQ)
      simp only [Fintype.card_finset,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) _) _
  obtain ⟨Ch,hCh,hh⟩ := harmonic_product_small_power rmax ε hε
  let C := (Fintype.card χ ^2+1)*2^(2*rmax)*Cp*Ch
  refine ⟨C,by positivity,?_⟩
  intro σ _ H hcard hH J Q Q₀ hJ hQ
  have hs : Fintype.card (Finset σ) ^2≤(2:ℝ)^(2*rmax) := by
    simp only [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have hcf : (Fintype.card χ:ℝ)^2≤(Fintype.card χ:ℝ)^2+1 := by linarith
  have hprod : 0≤(∏ i,H i)^ε := Real.rpow_nonneg (Finset.prod_nonneg (fun i _ => zero_le_one.trans (hH i))) _
  have hnp : 0≤(Ideal.absNorm (J*Q):ℝ)^ε := by positivity
  calc
    _ = (Fintype.card χ:ℝ)^2* Fintype.card (Finset (FreeReflection.pool J Q Q₀)) ^2*
        Fintype.card (Finset σ) ^2*(∏ i,256*(columnDyadicLength (H i)+1:ℝ))^2 := by
      simp only [Fintype.card_prod,Nat.cast_mul,mul_pow];ring
    _ ≤ ((Fintype.card χ:ℝ)^2+1)*(Cp*(Ideal.absNorm (J*Q):ℝ)^ε)*
        (2:ℝ)^(2*rmax)*(Ch*(∏ i,H i)^ε) := by
      gcongr
      · exact hp J Q Q₀ hJ hQ
      · exact hh H hcard hH
    _ = _ := by ring
