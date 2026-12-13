module

public import OAI.NumberTheory.DirichletL.Moments.CompleteCommon

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRankinSubset
open scoped Classical
open IdealMobiusDivisorSum CenteredMomentRankinCount

variable (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε)
include ha hε

theorem supported_power_count :
    ∃ C : ℝ,0 < C ∧ ∀ (Q : EisIdeal),Q ≠ 0 → ∀ S : EisIdeals,
      (∀ I ∈ S,I ≠ 0) → (∀ I ∈ S,primeSupport I ⊆ primeSupport Q) →
      ∀ X : ℝ,0 < X → (∀ I ∈ S,𝒩 I ≤ X) →
      (S.card:ℝ) ≤ C*X^a*𝒩 Q^ε := by
  obtain ⟨C,hC,hcount⟩ := fixed_support_count a ha
  obtain ⟨D,hD,hsub⟩ := SquarefreeDivisorBound.prime_support_subsets_bound ε hε
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro Q hQ S hS hs X hX hN
  have he := Finset.card_eq_sum_card_fiberwise fun I hI => Finset.mem_powerset.mpr <| hs I hI
  have hfiber (R : EisIdeals) (hR : R ∈ (primeSupport Q).powerset) :
      ((S.filter (primeSupport ·=R)).card:ℝ) ≤ C*X^a := by
    apply hcount R _ (fun P hP => support_prime <| Finset.mem_powerset.mp hR hP)
      (fun I hI => hS I (Finset.mem_filter.mp hI).1)
      (fun I hI => Finset.mem_filter.mp hI |>.2) X hX
      fun I hI => hN I (Finset.mem_filter.mp hI).1
  calc
    _ ≤ ∑ _R ∈ primeSupport Q |>.powerset,C*X^a := le_of_eq_of_le (by
      exact_mod_cast he) <| Finset.sum_le_sum hfiber
    _ = (2:ℝ)^(primeSupport Q).card*(C*X^a) := by simp
    _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_right (hsub Q hQ) <| mul_nonneg hC.le <| Real.rpow_nonneg hX.le _) <| by ring

theorem supported_power_pair_count :
    ∃ C : ℝ,0 < C ∧ ∀ (Q : EisIdeal),Q ≠ 0 → ∀ S : Finset (EisIdeal × EisIdeal),
      (∀ v ∈ S,v.1 ≠ 0 ∧ v.2 ≠ 0) →
      (∀ v ∈ S,primeSupport v.1 ⊆ primeSupport Q ∧ primeSupport v.2 ⊆ primeSupport Q) →
      ∀ X Y : ℝ,0 < X → 0 < Y →
      (∀ v ∈ S,𝒩 v.1 ≤ X ∧ 𝒩 v.2 ≤ Y) →
      (S.card:ℝ) ≤ C*X^a*Y^a*𝒩 Q^ε := by
  obtain ⟨C,hC,hcount⟩ := supported_power_count a (ε/2) ha <| by positivity
  refine ⟨C^2,pow_pos hC _,?_⟩
  intro Q hQ S hS hs X Y hX hY hN
  have hfst : (S.image Prod.fst |>.card:ℝ) ≤ C*X^a*𝒩 Q^(ε/2) := by
    refine hcount Q hQ _ ?_ ?_ X hX ?_
    · intro I hI
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI
      exact hS v hv |>.1
    · intro I hI
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI
      exact hs v hv |>.1
    · intro I hI
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI
      exact hN v hv |>.1
  have hsnd : (S.image Prod.snd |>.card:ℝ) ≤ C*Y^a*𝒩 Q^(ε/2) := by
    refine hcount Q hQ _ ?_ ?_ Y hY ?_
    · intro I hI
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI
      exact hS v hv |>.2
    · intro I hI
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI
      exact hs v hv |>.2
    · intro I hI
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI
      exact hN v hv |>.2
  have hin : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := fun v hv => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv,Finset.mem_image_of_mem _ hv⟩
  calc
    _ ≤ _ := by
      exact_mod_cast Finset.card_le_card hin |>.trans_eq <| Finset.card_product _ _
    _ ≤ C^2*X^a*Y^a*(𝒩 Q^(ε/2)*𝒩 Q^(ε/2)) :=
      le_of_le_of_eq (mul_le_mul hfst hsnd (Nat.cast_nonneg _) <| by positivity) <| by ring
  rw [← Real.rpow_add <| by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hQ]; simp

end OAI.SevenEighths.CenteredMomentRankinSubset

namespace OAI.SevenEighths.CenteredMomentRankinLabels
open scoped Classical
open IdealMobiusDivisorSum CenteredMomentRankinRadical CenteredMomentRankinSubset

variable (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε)
include ha hε

theorem common_pair_count :
    ∃ C : ℝ,0 < C ∧ ∀ (s : EisIdeal),Squarefree s → s ≠ 0 →
      ∀ S : Finset (EisIdeal × EisIdeal),
      (∀ v ∈ S,v.1 ≠ 0 ∧ v.2 ≠ 0) →
      (∀ v ∈ S,primeSupport v.1=primeSupport v.2) →
      (∀ v ∈ S,s ∣ v.1 ∧ s ∣ v.2) →
      ∀ X₁ X₂ Y : ℝ,0 < X₁ → 0 < X₂ → 0 < Y →
      (∀ v ∈ S,𝒩 v.1 ≤ X₁ ∧ 𝒩 v.2 ≤ X₂) →
      (∀ v ∈ S,𝒩 (commonRadical v.1 v.2) ≤ Y) →
      (S.card:ℝ) ≤ C*X₁^a*X₂^a*Y^(1+ε)/𝒩 s := by
  obtain ⟨C,hC,hcount⟩ := supported_power_pair_count a ε ha hε
  refine ⟨128*C,by positivity,?_⟩
  intro s hs hs0 S hS heq hdiv X₁ X₂ Y hX₁ hX₂ hY hN hR
  let rad : EisIdeal × EisIdeal → EisIdeal := fun v => commonRadical v.1 v.2
  have hfiber (R : EisIdeal) (hRmem : R ∈ S.image rad) :
      ((S.filter (rad ·=R)).card:ℝ) ≤ C*X₁^a*X₂^a*Y^ε := by
    obtain ⟨v,hv,hvR⟩ := Finset.mem_image.mp hRmem
    have hR0 : R ≠ 0 := hvR ▸ commonRadical_ne_zero v.1 v.2
    have hb := hcount R hR0 (S.filter (rad ·=R))
      (fun v hv => hS v (Finset.mem_filter.mp hv).1)
      (by
        intro w hw
        obtain ⟨hw,hwr⟩ := Finset.mem_filter.mp hw
        have he : primeSupport R=primeSupport w.1 := by
          rw [← hwr,commonRadical_support,← heq w hw,Finset.inter_self]
        simp [*])
      X₁ X₂ hX₁ hX₂ fun w hw => hN w (Finset.mem_filter.mp hw).1
    exact hb.trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (hvR ▸ hR v hv) hε.le) <| by positivity
  have hrad := old_mask_radical_count S Prod.fst Prod.snd s hs hs0
    (fun v hv => hS v hv |>.1) (fun v hv => hS v hv |>.2)
    (fun v hv => hdiv v hv |>.1) (fun v hv => hdiv v hv |>.2) Y hY.le hR
  calc
    _ ≤ ∑ _R ∈ S.image rad,C*X₁^a*X₂^a*Y^ε :=
      le_of_eq_of_le (by exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      fun v (hv : v ∈ S) => Finset.mem_image_of_mem rad hv)) <| Finset.sum_le_sum hfiber
    _ = (S.image rad |>.card:ℝ)*(C*X₁^a*X₂^a*Y^ε) := by simp
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right hrad <| by positivity
    _ = _ := by rw [Real.rpow_add hY,Real.rpow_one]; ring

theorem partitioned_common_pair_count :
    ∃ C : ℝ,0 < C ∧ ∀ (s : EisIdeal),Squarefree s → s ≠ 0 →
      ∀ S : Finset ((EisIdeal × EisIdeal) × EisIdeals),
      (∀ v ∈ S,v.1.1 ≠ 0 ∧ v.1.2 ≠ 0) →
      (∀ v ∈ S,primeSupport v.1.1=primeSupport v.1.2) →
      (∀ v ∈ S,s ∣ v.1.1 ∧ s ∣ v.1.2) →
      (∀ v ∈ S,v.2 ⊆ primeSupport (commonRadical v.1.1 v.1.2)) →
      ∀ X₁ X₂ Y : ℝ,0 < X₁ → 0 < X₂ → 0 < Y →
      (∀ v ∈ S,𝒩 v.1.1 ≤ X₁ ∧ 𝒩 v.1.2 ≤ X₂) →
      (∀ v ∈ S,𝒩 (commonRadical v.1.1 v.1.2) ≤ Y) →
      (S.card:ℝ) ≤ C*X₁^a*X₂^a*Y^(1+ε)/𝒩 s := by
  obtain ⟨C,hC,hcount⟩ := common_pair_count a (ε/2) ha <| by positivity
  obtain ⟨D,hD,hpow⟩ := SquarefreeDivisorBound.prime_support_subsets_bound (ε/2) <| by positivity
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro s hs hs0 S hS heq hdiv hpart X₁ X₂ Y hX₁ hX₂ hY hN hR
  have hpairs := hcount s hs hs0 (S.image Prod.fst)
    (by intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact hS w hw)
    (by intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact heq w hw)
    (by intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact hdiv w hw)
    X₁ X₂ Y hX₁ hX₂ hY
    (by intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact hN w hw)
    <| by intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact hR w hw
  have hfiber (v : EisIdeal × EisIdeal) (hv : v ∈ S.image Prod.fst) :
      ((S.filter (·.1=v)).card:ℝ) ≤ D*Y^(ε/2) := by
    have hin : (S.filter (·.1=v)).image Prod.snd ⊆
        (primeSupport <| commonRadical v.1 v.2).powerset := by
      intro A hA
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hw,hwe⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_powerset.mpr <| hwe ▸ hpart w hw
    have hc : ((S.filter (·.1=v)).card:ℝ) ≤
        (2:ℝ)^(primeSupport <| commonRadical v.1 v.2).card := by
      have hb := Finset.card_le_card hin
      rw [Finset.card_image_of_injOn <| by
        intro w hw z hz he
        exact Prod.ext (Finset.mem_filter.mp hw |>.2.trans (Finset.mem_filter.mp hz).2.symm) he,Finset.card_powerset] at hb
      exact_mod_cast hb
    obtain ⟨w,hw,hwe⟩ := Finset.mem_image.mp hv
    have hb := hpow (commonRadical v.1 v.2) <| commonRadical_ne_zero _ _
    exact hc.trans <| hb.trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (hwe ▸ hR w hw) <| by positivity) hD.le
  calc
    _ ≤ ∑ _v ∈ S.image Prod.fst,D*Y^(ε/2) := le_of_eq_of_le (by exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      fun v (hv : v ∈ S) => Finset.mem_image_of_mem Prod.fst hv)) <| Finset.sum_le_sum hfiber
    _ = (S.image Prod.fst |>.card:ℝ)*(D*Y^(ε/2)) := by simp
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right hpairs <| by positivity
    _ = C*D*X₁^a*X₂^a*(Y^(1+ε/2)*Y^(ε/2))/𝒩 s := by ring
    _ = _ := by rw [← Real.rpow_add hY]; congr 3; ring

end OAI.SevenEighths.CenteredMomentRankinLabels
