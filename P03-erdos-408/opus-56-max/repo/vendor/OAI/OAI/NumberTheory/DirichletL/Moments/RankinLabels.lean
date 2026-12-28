module

public import OAI.NumberTheory.DirichletL.Moments.RankinRadical
public import OAI.NumberTheory.DirichletL.Moments.RankinSubset

public section

namespace OAI.SevenEighths.CenteredMomentRankinLabels

open IdealMobiusDivisorSum CenteredMomentRankinRadical

local notation "O" => ActualEisensteinCubic.O

variable (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε)
include ha hε

theorem common_pair_count :
    ∃ C : ℝ,0 < C ∧ ∀ (s : Ideal O),Squarefree s → s ≠ 0 →
      ∀ S : Finset (Ideal O × Ideal O),
      (∀ v ∈ S,v.1 ≠ 0 ∧ v.2 ≠ 0) →
      (∀ v ∈ S,primeSupport v.1=primeSupport v.2) →
      (∀ v ∈ S,s ∣ v.1 ∧ s ∣ v.2) →
      ∀ X₁ X₂ Y : ℝ,0 < X₁ → 0 < X₂ → 0 < Y →
      (∀ v ∈ S, Ideal.absNorm v.1 ≤ X₁ ∧ Ideal.absNorm v.2 ≤ X₂) →
      (∀ v ∈ S, Ideal.absNorm (commonRadical v.1 v.2) ≤ Y) →
      S.card ≤ C*X₁^a*X₂^a*Y^(1+ε)/ Ideal.absNorm s := by
  obtain ⟨C,hC,hcount⟩ := show ∃ C : ℝ,0 < C ∧ ∀ (Q : Ideal O),Q ≠ 0 → ∀ S : Finset (Ideal O × Ideal O), (∀ v ∈ S,v.1 ≠ 0 ∧ v.2 ≠ 0) → (∀ v ∈ S,primeSupport v.1 ⊆ primeSupport Q ∧ primeSupport v.2 ⊆ primeSupport Q) → ∀ X Y : ℝ,0 < X → 0 < Y → (∀ v ∈ S,(Ideal.absNorm v.1:ℝ) ≤ X ∧ (Ideal.absNorm v.2:ℝ) ≤ Y) → (S.card:ℝ) ≤ C*X^a*Y^a*(Ideal.absNorm Q:ℝ)^ε by
      obtain ⟨C,hC,hcount⟩ := show ∃ C : ℝ,0 < C ∧ ∀ (Q : Ideal O),Q ≠ 0 → ∀ S : Finset (Ideal O), (∀ I ∈ S,I ≠ 0) → (∀ I ∈ S,primeSupport I ⊆ primeSupport Q) → ∀ X : ℝ,0 < X → (∀ I ∈ S,(Ideal.absNorm I:ℝ) ≤ X) → (S.card:ℝ) ≤ C*X^a*(Ideal.absNorm Q:ℝ)^(ε/2) by
          obtain ⟨C,hC,hcount⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ (R S : Finset (Ideal O)), (∀ P ∈ R,Prime P) → (∀ I ∈ S,I ≠ 0) → (∀ I ∈ S,primeSupport I=R) → ∀ X : ℝ,0 < X → (∀ I ∈ S,(Ideal.absNorm I:ℝ) ≤ X) → (S.card:ℝ) ≤ C*X^a by
              obtain ⟨C,hC,hmass⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ (R S : Finset (Ideal O)), (∀ P ∈ R,Prime P) → (∀ I ∈ S,I ≠ 0) → (∀ I ∈ S,primeSupport I=R) → ∑ I ∈ S,(Ideal.absNorm I:ℝ)^(-a) ≤ C by
                  obtain ⟨C,hC,hprod⟩ := OAI.SevenEighths.CenteredMomentRankin.uniform_primeMass_product a ha
                  refine ⟨C,hC,?_⟩
                  intro R S hR hS hsupport
                  let K : ℕ := S.sup (fun I => Finset.univ.sup (OAI.SevenEighths.CenteredMomentRankinCount.powerCode R I))+1
                  let mass : (R → ℕ) → ℝ := fun v => ∏ P : R,((Ideal.absNorm (P:Ideal O):ℝ)^(v P+1))^(-a)
                  have hm (v : R → ℕ) : 0 ≤ mass v := by positivity
                  have hsub : S.image (OAI.SevenEighths.CenteredMomentRankinCount.powerCode R) ⊆ Fintype.piFinset (fun _P : R => Finset.range K) := by
                    intro v hv
                    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hv
                    apply Fintype.mem_piFinset.mpr
                    intro P
                    apply Finset.mem_range.mpr
                    exact Nat.lt_succ_of_le ((Finset.le_sup (f := OAI.SevenEighths.CenteredMomentRankinCount.powerCode R I) (Finset.mem_univ P)).trans
                      (Finset.le_sup (f := fun I => Finset.univ.sup (OAI.SevenEighths.CenteredMomentRankinCount.powerCode R I)) hI))
                  calc
                    _ = ∑ v ∈ S.image (OAI.SevenEighths.CenteredMomentRankinCount.powerCode R),mass v := by
                      rw [Finset.sum_image (OAI.SevenEighths.CenteredMomentRankinCount.powerCode_injOn R S hS hsupport)]
                      apply Finset.sum_congr rfl
                      intro I hI
                      exact OAI.SevenEighths.CenteredMomentRankinCount.ideal_mass_eq R I (hS I hI) (hsupport I hI) a
                    _ ≤ ∑ v ∈ Fintype.piFinset (fun _P : R => Finset.range K),mass v :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hm v)
                    _ = ∏ P : R,∑ n ∈ Finset.range K,((Ideal.absNorm (P:Ideal O):ℝ)^(n+1))^(-a) := by
                      exact (Finset.prod_univ_sum (fun _P : R => Finset.range K)
                        (fun P n => ((Ideal.absNorm (P:Ideal O):ℝ)^(n+1))^(-a))).symm
                    _ ≤ ∏ P : R,OAI.SevenEighths.CenteredMomentRankin.primeMass P a := Finset.prod_le_prod₀
                      (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _))
                      (fun P _ => OAI.SevenEighths.CenteredMomentRankin.local_power_sum P (hR P P.property) a ha K)
                    _ ≤ C := by
                      have he := Finset.prod_coe_sort R (fun P => OAI.SevenEighths.CenteredMomentRankin.primeMass P a)
                      grind
              refine ⟨C,hC,?_⟩
              intro R S hR hS hs X hX hN
              have hterm (I : Ideal O) (hI : I ∈ S) : (1:ℝ) ≤ X^a*(Ideal.absNorm I:ℝ)^(-a) := by
                have hn : (0:ℝ)<Ideal.absNorm I := by
                  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hS I hI))
                have hr := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn.le (hN I hI) ha.le)
                  (Real.rpow_nonneg hn.le (-a))
                simpa only [← Real.rpow_add hn,add_neg_cancel,Real.rpow_zero] using hr
              calc
                _ = _ := by simp
                _ ≤ _ := Finset.sum_le_sum (fun I hI => hterm I hI)
                _ = _ := (Finset.mul_sum _ _ _).symm
                _ ≤ _ := mul_le_mul_of_nonneg_left (hmass R S hR hS hs) (Real.rpow_nonneg hX.le _)
                _ = _ := mul_comm _ _
          obtain ⟨D,hD,hsub⟩ := SquarefreeDivisorBound.prime_support_subsets_bound (ε/2) (by positivity)
          refine ⟨C*D,mul_pos hC hD,?_⟩
          intro Q hQ S hS hs X hX hN
          have hf : ∀ I ∈ S,primeSupport I ∈ (primeSupport Q).powerset :=
            by grind
          have hfiber (R : Finset (Ideal O)) (hR : R ∈ (primeSupport Q).powerset) :
              ((S.filter (fun I => primeSupport I=R)).card:ℝ) ≤ C*X^a := by
            apply hcount R _ (fun P hP => support_prime ((Finset.mem_powerset.mp hR) hP))
              (fun I hI => hS I (Finset.mem_filter.mp hI).1)
              (fun I hI => (Finset.mem_filter.mp hI).2) X hX
              (fun I hI => hN I (Finset.mem_filter.mp hI).1)
          calc
            _ = _ := by
              exact_mod_cast Finset.card_eq_sum_card_fiberwise hf
            _ ≤ _ := Finset.sum_le_sum hfiber
            _ = 2^(primeSupport Q).card*(C*X^a) := by simp
            _ ≤ _ :=
              mul_le_mul_of_nonneg_right (hsub Q hQ) (mul_nonneg hC.le (Real.rpow_nonneg hX.le _))
            _ = _ := by ring
      refine ⟨C^2,pow_pos hC _,?_⟩
      intro Q hQ S hS hs X Y hX hY hN
      have hin : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd := by
        intro v hv
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv,Finset.mem_image_of_mem _ hv⟩
      calc
        _ ≤ (S.image Prod.fst).card *((S.image Prod.snd).card:ℝ) := by
          exact_mod_cast (Finset.card_le_card hin).trans_eq (Finset.card_product _ _)
        _ ≤ _ :=
          mul_le_mul (by
              refine hcount Q hQ _ ?_ ?_ X hX ?_
              · grind
              · grind
              grind) (by
              refine hcount Q hQ _ ?_ ?_ Y hY ?_
              · grind
              · grind
              grind) (Nat.cast_nonneg _) (by positivity)
        _ = C^2*X^a*Y^a*(Ideal.absNorm Q ^(ε/2)* Ideal.absNorm Q ^(ε/2)) := by ring
        _ = _ := by rw [← Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hQ))]; simp
  refine ⟨128*C,by positivity,?_⟩
  intro s hs hs0 S hS heq hdiv X₁ X₂ Y hX₁ hX₂ hY hN hR
  let rad : Ideal O × Ideal O → Ideal O := fun v => commonRadical v.1 v.2
  have hfiber (R : Ideal O) (hRmem : R ∈ S.image rad) :
      ((S.filter (fun v => rad v=R)).card:ℝ) ≤ C*X₁^a*X₂^a*Y^ε := by
    obtain ⟨v,hv,hvR⟩ := Finset.mem_image.mp hRmem
    exact (hcount R (show R ≠ 0 from hvR ▸ commonRadical_ne_zero v.1 v.2) (S.filter (fun v => rad v=R))
          (fun v hv => hS v (Finset.mem_filter.mp hv).1)
          (by
            intro w hw
            obtain ⟨hw,hwr⟩ := Finset.mem_filter.mp hw
            have he : primeSupport R=primeSupport w.1 := by
              rw [← hwr,commonRadical_support,← heq w hw,Finset.inter_self]
            grind)
          X₁ X₂ hX₁ hX₂ (fun w hw => hN w (Finset.mem_filter.mp hw).1)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by grind) hε.le) (by positivity))
  have hrad := show ((S.image (fun a => commonRadical (Prod.fst a) (Prod.snd a))).card:ℝ) ≤ 128*Y/(Ideal.absNorm s:ℝ) by
      refine CenteredMomentSecondDiagonal.divisible_ideal_card _ s hs0 ?_ ?_ Y hY.le ?_
      · grind [commonRadical_ne_zero]
      · grind [old_mask_dvd_commonRadical]
      grind
  calc
    _ = _ := by exact_mod_cast (Finset.card_eq_sum_card_fiberwise
          (fun v (hv : v ∈ S) => Finset.mem_image_of_mem rad hv))
    _ ≤ _ := Finset.sum_le_sum hfiber
    _ = (S.image rad).card *(C*X₁^a*X₂^a*Y^ε) := by simp
    _ ≤ 128*Y/ Ideal.absNorm s *(C*X₁^a*X₂^a*Y^ε) :=
      mul_le_mul_of_nonneg_right hrad (by positivity)
    _ = _ := by rw [Real.rpow_add hY,Real.rpow_one]; ring

theorem partitioned_common_pair_count :
    ∃ C : ℝ,0 < C ∧ ∀ (s : Ideal O),Squarefree s → s ≠ 0 →
      ∀ S : Finset ((Ideal O × Ideal O) × Finset (Ideal O)),
      (∀ v ∈ S,v.1.1 ≠ 0 ∧ v.1.2 ≠ 0) →
      (∀ v ∈ S,primeSupport v.1.1=primeSupport v.1.2) →
      (∀ v ∈ S,s ∣ v.1.1 ∧ s ∣ v.1.2) →
      (∀ v ∈ S,v.2 ⊆ primeSupport (commonRadical v.1.1 v.1.2)) →
      ∀ X₁ X₂ Y : ℝ,0 < X₁ → 0 < X₂ → 0 < Y →
      (∀ v ∈ S, Ideal.absNorm v.1.1 ≤ X₁ ∧ Ideal.absNorm v.1.2 ≤ X₂) →
      (∀ v ∈ S, Ideal.absNorm (commonRadical v.1.1 v.1.2) ≤ Y) →
      S.card ≤ C*X₁^a*X₂^a*Y^(1+ε)/ Ideal.absNorm s := by
  obtain ⟨C,hC,hcount⟩ := common_pair_count a (ε/2) ha (by positivity)
  obtain ⟨D,hD,hpow⟩ := SquarefreeDivisorBound.prime_support_subsets_bound (ε/2) (by positivity)
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro s hs hs0 S hS heq hdiv hpart X₁ X₂ Y hX₁ hX₂ hY hN hR
  have hfiber (v : Ideal O × Ideal O) (hv : v ∈ S.image Prod.fst) :
      ((S.filter (fun w => w.1=v)).card:ℝ) ≤ D*Y^(ε/2) := by
    obtain ⟨w,hw,hwe⟩ := Finset.mem_image.mp hv
    exact (show ((S.filter (fun w => w.1=v)).card:ℝ) ≤ 2^(primeSupport (commonRadical v.1 v.2)).card by
        have hb := Finset.card_le_card (show (S.filter (fun w => w.1=v)).image Prod.snd ⊆ (primeSupport (commonRadical v.1 v.2)).powerset by
            intro A hA
            obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨hw,hwe⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_powerset.mpr (hwe ▸ hpart w hw))
        rw [Finset.card_image_of_injOn (by
            intro w hw z hz he
            exact Prod.ext ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hz).2.symm) he),Finset.card_powerset] at hb
        exact_mod_cast hb).trans ((hpow (commonRadical v.1 v.2) (commonRadical_ne_zero _ _)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (hwe ▸ hR w hw) (by positivity)) hD.le))
  calc
    _ = _ := by exact_mod_cast (Finset.card_eq_sum_card_fiberwise
          (fun v (hv : v ∈ S) => Finset.mem_image_of_mem Prod.fst hv))
    _ ≤ _ := Finset.sum_le_sum hfiber
    _ = (S.image Prod.fst).card *(D*Y^(ε/2)) := by simp
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (hcount s hs hs0 (S.image Prod.fst)
            (by intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact hS w hw)
            (by intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact heq w hw)
            (by intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact hdiv w hw)
            X₁ X₂ Y hX₁ hX₂ hY
            (by intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact hN w hw)
            (by intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact hR w hw)) (by positivity)
    _ = C*D *X₁^a*X₂^a*(Y^(1+ε/2)*Y^(ε/2))/ Ideal.absNorm s := by ring
    _ = _ := by rw [← Real.rpow_add hY]; ring
