module

public import OAI.NumberTheory.DirichletL.Detector.GramJointFixed

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

open CanonicalQuadraticSieve CanonicalRowCompletion RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {ι : Type*} [Fintype ι]

variable (S : Finset Id) (hS : ∀P∈S,P.IsMaximal)

section
variable (σ : RayRing) (C k : O) (u : Oˣ) (a b : ℕ) (r : O) (hr : Supported (Ideal.span {r})) (P : ι→Id) [∀i,(P i).IsMaximal] (hg : ∀i,λ₀∉P i) (c : ι→ℕ)

def jointExtension (n₁ n₂)  :=
  jointFixed S hS σ C u a b r hr n₁ n₂*
    (idealRowHom n₁ (Ideal.span {r})*star (idealRowHom n₂ (Ideal.span {r})))*
      globalExtension P hg c n₁ n₂ k

lemma jointExtension_norm (hc : ∀i,1≤c i)
    (n₁ n₂) : ‖jointExtension S hS σ C k u a b r hr P hg c n₁ n₂‖≤Ideal.absNorm (∏i,P i^c i) := by
  rw [jointExtension,norm_mul]
  exact (mul_le_mul_of_nonneg_right (show ‖jointFixed S hS σ C u a b r hr n₁ n₂* (idealRowHom n₁ (Ideal.span {r})*star (idealRowHom n₂ (Ideal.span {r})))‖≤1 by
      rw [norm_mul,norm_mul,norm_star]
      exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (by
            unfold jointFixed
            simp only [norm_mul,norm_star]
            refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (sexticReciprocityPhase_norm _ _)
            refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (numeratorBadTwist_norm _ _ _ _ _ _)
            refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (numeratorBadTwist_norm _ _ _ _ _ _)
            exact (mul_le_of_le_one_left (norm_nonneg _) (primaryCoefficient_norm _ _ _ _)).trans (primaryCoefficient_norm _ _ _ _))).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (idealRowHom_norm _ _)).trans (idealRowHom_norm _ _))) (norm_nonneg _)).trans (by simpa using (by
            rw [globalExtension,norm_prod]
            calc
              _ ≤ _ :=
                Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>show ‖localExtension (P i) (hg i) (c i) n₁ n₂ k‖≤(Ideal.absNorm (P i):ℝ)^ c i by
                    let : Fintype (O⧸ P i) := Fintype.ofFinite _
                    let : Field (O⧸ P i) := Ideal.Quotient.field (P i)
                    unfold localExtension
                    split_ifs with hn
                    · simp
                    rw [norm_mul,norm_pow,Complex.norm_natCast]
                    calc
                      _ ≤ Ideal.absNorm (P i) ^(c i -1)*(Ideal.absNorm (P i):ℝ) := by
                        apply mul_le_mul_of_nonneg_left _ (by positivity)
                        simpa only [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card] using finiteField_local_norm (OAI.CompletedGauss.actualSextic (P i) (hg i)^ c i) (Ideal.Quotient.mk (P i) n₁)
                              (Ideal.Quotient.mk (P i) n₂) (Ideal.Quotient.mk (P i) k) (by
                                  by_contra hh
                                  push Not at hh
                                  exact hn ⟨Ideal.Quotient.eq_zero_iff_mem.mp hh.1,Ideal.Quotient.eq_zero_iff_mem.mp hh.2⟩)
                      _ = _ := by rw [←pow_succ,Nat.sub_add_cancel (hc i)])
              _ = _ := by simp))

end

def jointPeriod (P : ι→Id) (r)  :=
  jointFixedModulus S hS*(∏i,P i)*Ideal.span {r}

variable (σ : RayRing) (C k : O) (u : Oˣ) (a b : ℕ) (r : O) (hr : Supported (Ideal.span {r})) (P : ι→Id) [∀i,(P i).IsMaximal] (hg : ∀i,λ₀∉P i) (c : ι→ℕ)

lemma jointExtension_periodic
    (n₁ n₂ m₁ m₂) (h₁ : n₁-m₁∈jointPeriod S hS P r) (h₂ : n₂-m₂∈jointPeriod S hS P r) :
    jointExtension S hS σ C k u a b r hr P hg c n₁ n₂=
      jointExtension S hS σ C k u a b r hr P hg c m₁ m₂ := by
  simp only [jointExtension,jointFixed_periodic S hS σ C u a b r hr n₁ n₂ m₁ m₂
        (Ideal.mul_le_left (Ideal.mul_le_left h₁)) (Ideal.mul_le_left (Ideal.mul_le_left h₂)),idealRowHom_congr_mod (Ideal.span {r}) n₁ m₁ (Ideal.mul_le_right h₁),idealRowHom_congr_mod (Ideal.span {r}) n₂ m₂ (Ideal.mul_le_right h₂),globalExtension_periodic P hg c n₁ n₂ m₁ m₂ k k
        (Ideal.mul_le_right (Ideal.mul_le_left h₁)) (Ideal.mul_le_right (Ideal.mul_le_left h₂)) (by simp)]

lemma jointExtension_dilation_periodic
    (d n₁ n₂ m₁ m₂) (h₁ : n₁-m₁∈jointPeriod S hS P r) (h₂ : n₂-m₂∈jointPeriod S hS P r) :
    jointExtension S hS σ C k u a b r hr P hg c (d*n₁) (d*n₂)=
      jointExtension S hS σ C k u a b r hr P hg c (d*m₁) (d*m₂) := by
  apply jointExtension_periodic
  · rw [←mul_sub];exact (jointPeriod S hS P r).mul_mem_left d h₁
  · rw [←mul_sub];exact (jointPeriod S hS P r).mul_mem_left d h₂
