module

public import OAI.NumberTheory.DirichletL.Moments.DivisorEnergy
public import OAI.NumberTheory.DirichletL.Moments.SecondDiagonal

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRankin
open scoped Classical
open Filter

section
variable (P : EisIdeal)

def primeMass (δ : ℝ) : ℝ := (𝒩 P^δ-1)⁻¹

variable (hp : Prime P)
include hp

theorem prime_norm_ge_two : 2 ≤ Ideal.absNorm P := by
  have h0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have h1 : Ideal.absNorm P ≠ 1 := fun hn => hp.not_isUnit <| Ideal.isUnit_iff.mpr <| Ideal.absNorm_eq_one_iff.mp hn
  omega

variable (δ : ℝ) (hδ : 0 < δ)
include hδ

theorem primeMass_nonneg :
    0 ≤ primeMass P δ := by
  apply inv_nonneg.mpr
  exact sub_pos.mpr (Real.one_lt_rpow (by exact_mod_cast (prime_norm_ge_two P hp)) hδ) |>.le

theorem primeMass_le_fixed :
    primeMass P δ ≤ ((2:ℝ)^δ-1)⁻¹ := by
  apply inv_anti₀ <| sub_pos.mpr <| Real.one_lt_rpow (by norm_num) hδ
  exact sub_le_sub_right (Real.rpow_le_rpow (by norm_num)
    (by exact_mod_cast prime_norm_ge_two P hp) hδ.le) 1

end

theorem uniform_primeMass_product (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : EisIdeals, (∀ P ∈ S,Prime P) →
      (∏ P ∈ S,primeMass P δ) ≤ C := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    tendsto_rpow_atTop hδ |>.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp <| ht.eventually <| eventually_ge_atTop (2:ℝ)
  let small : EisIdeals := Ideal.finite_setOfPred_absNorm_le (S := Eis) N |>.toFinset
  let B : ℝ := max 1 <| ((2:ℝ)^δ-1)⁻¹
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B^small.card,pow_pos (zero_lt_one.trans_le hB) _,?_⟩
  intro S hp
  have hs (P : EisIdeal) (hP : P ∈ S∩small) : primeMass P δ ≤ B :=
    primeMass_le_fixed P (hp P (Finset.mem_inter.mp hP).1) δ hδ |>.trans <| le_max_right _ _
  have hl (P : EisIdeal) (hP : P ∈ S\small) : primeMass P δ ≤ 1 := by
    have hn : N < Ideal.absNorm P := by
      by_contra hn
      apply Finset.mem_sdiff.mp hP |>.2
      simpa only [small,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using le_of_not_gt hn
    have hpow := hN (Ideal.absNorm P) hn.le
    apply inv_le_one_of_one_le₀
    linarith
  have he : S=S∩small∪(S\small) := by
    ext P
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have hdis : Disjoint (S∩small) (S\small) := Finset.disjoint_left.mpr
    fun P hP hQ => Finset.mem_sdiff.mp hQ |>.2 (Finset.mem_inter.mp hP).2
  rw [he,Finset.prod_union hdis]
  have hleft : (∏ P ∈ S∩small,primeMass P δ) ≤ B^small.card := by
    calc
      _ ≤ ∏ _P ∈ S∩small,B := Finset.prod_le_prod₀
        (fun P hP => primeMass_nonneg P (hp P (Finset.mem_inter.mp hP).1) δ hδ) hs
      _ = B^(S∩small).card := by simp
      _ ≤ _ := pow_le_pow_right₀ hB <| Finset.card_le_card Finset.inter_subset_right
  have hright : (∏ P ∈ S\small,primeMass P δ) ≤ 1 :=
    Finset.prod_le_one₀ (fun P hP => primeMass_nonneg P (hp P (Finset.mem_sdiff.mp hP).1) δ hδ) hl
  exact mul_le_mul hleft hright (Finset.prod_nonneg
    fun P hP => primeMass_nonneg P (hp P (Finset.mem_sdiff.mp hP).1) δ hδ) (by positivity) |>.trans_eq <| mul_one _

theorem local_power_sum (P : EisIdeal) (hp : Prime P) (δ : ℝ) (hδ : 0 < δ) (K : ℕ) :
    (∑ n ∈ Finset.range K,(𝒩 P^(n+1))^(-δ)) ≤ primeMass P δ := by
  let q : ℝ := 𝒩 P^δ
  have hNP : (1:ℝ)<Ideal.absNorm P := by exact_mod_cast prime_norm_ge_two P hp
  have hq : 1 < q := Real.one_lt_rpow hNP hδ
  have hq0 := zero_lt_one.trans hq
  have hr0 := inv_nonneg.mpr hq0.le
  have hr1 := inv_lt_one_of_one_lt₀ hq
  have hsum := hasSum_geometric_of_lt_one hr0 hr1 |>.mul_left q⁻¹ |>.summable.sum_le_tsum
    (Finset.range K) fun n _ => mul_nonneg hr0 <| pow_nonneg hr0 n
  rw [hasSum_geometric_of_lt_one hr0 hr1 |>.mul_left q⁻¹ |>.tsum_eq] at hsum
  have he (n : ℕ) : (𝒩 P^(n+1))^(-δ)=q⁻¹*(q⁻¹)^n := by
    rw [← Real.rpow_natCast_mul (by linarith : (0:ℝ)≤Ideal.absNorm P),mul_comm,
      Real.rpow_mul_natCast (by linarith : (0:ℝ)≤Ideal.absNorm P),Real.rpow_neg <| by linarith,pow_succ]
    dsimp only [q]
    ring
  simp_rw [he]
  apply hsum.trans_eq
  change q⁻¹*(1-q⁻¹)⁻¹=(q-1)⁻¹
  field_simp

end OAI.SevenEighths.CenteredMomentRankin

namespace OAI.SevenEighths.CenteredMomentRankinCount
open scoped Classical
open IdealMobiusDivisorSum UniqueFactorizationMonoid CenteredMomentRankin

section
variable (R : EisIdeals) (I : EisIdeal)

def powerCode (P : R) : ℕ :=
  (normalizedFactors I).count (P:EisIdeal)-1

theorem powerCode_reconstruct (hI : I ≠ 0)
    (hR : primeSupport I=R) :
    I=∏ P : R,(P:EisIdeal)^(powerCode R I P+1) := by
  have he (P : R) : powerCode R I P+1=(normalizedFactors I).count (P:EisIdeal) := by
    have hp : (P:EisIdeal) ∈ primeSupport I := hR ▸ P.property
    have hc := Multiset.count_pos.mpr <| Multiset.mem_toFinset.mp hp
    dsimp only [powerCode]
    omega
  simp_rw [he]
  calc
    I=_ := Ideal.prod_normalizedFactors_eq_self hI |>.symm
    _=_ := Finset.prod_multiset_count _
    _=_ := by
      rw [Finset.prod_coe_sort R fun P => P^(normalizedFactors I).count P]
      rw [← hR]
      rfl

end

theorem powerCode_injOn (R S : EisIdeals)
    (hS : ∀ I ∈ S,I ≠ 0) (hR : ∀ I ∈ S,primeSupport I=R) :
    Set.InjOn (powerCode R) S := by
  intro I hI J hJ he
  rw [powerCode_reconstruct R I (hS I hI) <| hR I hI,powerCode_reconstruct R J (hS J hJ) <| hR J hJ,he]

theorem ideal_mass_eq (R : EisIdeals) (I : EisIdeal) (hI : I ≠ 0)
    (hR : primeSupport I=R) (δ : ℝ) :
    𝒩 I^(-δ)=
      ∏ P : R,(𝒩 (P:EisIdeal)^(powerCode R I P+1))^(-δ) := by
  have he := congrArg (fun J => 𝒩 J^(-δ))
    <| powerCode_reconstruct R I hI hR
  simp only [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow] at he
  rw [he]
  exact Real.finsetProd_rpow _ _ (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _) _ |>.symm

variable (δ : ℝ) (hδ : 0 < δ)
include hδ

theorem fixed_support_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ (R S : EisIdeals),
      (∀ P ∈ R,Prime P) → (∀ I ∈ S,I ≠ 0) → (∀ I ∈ S,primeSupport I=R) →
      (∑ I ∈ S,𝒩 I^(-δ)) ≤ C := by
  obtain ⟨C,hC,hprod⟩ := uniform_primeMass_product δ hδ
  refine ⟨C,hC,?_⟩
  intro R S hR hS hsupport
  let K := S.sup (fun I => Finset.univ.sup <| powerCode R I)+1
  let mass : (R → ℕ) → ℝ := fun v => ∏ P : R,(𝒩 (P:EisIdeal)^(v P+1))^(-δ)
  have hm (v : R → ℕ) : 0 ≤ mass v := Finset.prod_nonneg
    fun _ _ => Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _
  have hsub : S.image (powerCode R) ⊆ Fintype.piFinset (fun _P : R => Finset.range K) := by
    intro v hv
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro P
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le <| Finset.le_sup (f := powerCode R I) (Finset.mem_univ P) |>.trans
      <| Finset.le_sup (f := fun I => Finset.univ.sup <| powerCode R I) hI
  calc
    _ = ∑ v ∈ S.image <| powerCode R,mass v := by
      rw [Finset.sum_image <| powerCode_injOn R S hS hsupport]
      apply Finset.sum_congr rfl
      intro I hI
      exact ideal_mass_eq R I (hS I hI) (hsupport I hI) δ
    _ ≤ ∑ v ∈ Fintype.piFinset fun _P : R => Finset.range K,mass v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hm v
    _ = ∏ P : R,∑ n ∈ Finset.range K,(𝒩 (P:EisIdeal)^(n+1))^(-δ) := by
      exact Finset.prod_univ_sum (fun _P : R => Finset.range K)
        (fun P n => (𝒩 (P:EisIdeal)^(n+1))^(-δ)) |>.symm
    _ ≤ ∏ P : R,primeMass P δ := Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _)
      fun P _ => local_power_sum P (hR P P.property) δ hδ K
    _ ≤ C := by
      have he := Finset.prod_coe_sort R fun P => primeMass P δ
      rw [he]
      exact hprod R hR

theorem fixed_support_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (R S : EisIdeals),
      (∀ P ∈ R,Prime P) → (∀ I ∈ S,I ≠ 0) → (∀ I ∈ S,primeSupport I=R) →
      ∀ X : ℝ,0 < X → (∀ I ∈ S,𝒩 I ≤ X) →
      (S.card:ℝ) ≤ C*X^δ := by
  obtain ⟨C,hC,hmass⟩ := fixed_support_mass δ hδ
  refine ⟨C,hC,?_⟩
  intro R S hR hS hs X hX hN
  have hterm (I : EisIdeal) (hI : I ∈ S) : (1:ℝ) ≤ X^δ*𝒩 I^(-δ) := by
    have hn : (0:ℝ)<Ideal.absNorm I := by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| hS I hI
    simpa only [← Real.rpow_add hn,add_neg_cancel,Real.rpow_zero] using (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn.le (hN I hI) hδ.le)
      <| Real.rpow_nonneg hn.le <| -δ)
  exact le_trans
    (le_of_eq_of_le (by simp) <| Finset.sum_le_sum hterm)
    <| le_of_eq_of_le
      (Finset.mul_sum _ _ _).symm
      <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (hmass R S hR hS hs) <| Real.rpow_nonneg hX.le _) <| mul_comm _ _

end OAI.SevenEighths.CenteredMomentRankinCount

namespace OAI.SevenEighths.CenteredMomentRankinRadical
open scoped Classical
open IdealMobiusDivisorSum UniqueFactorizationMonoid CenteredMomentDivisorAllocation

section
variable (I J : EisIdeal)

def commonRadical : EisIdeal :=
  ∏ P ∈ primeSupport I ∩ primeSupport J,P

theorem commonRadical_ne_zero : commonRadical I J ≠ 0 :=
  support_product_ne_zero Finset.inter_subset_left

theorem commonRadical_squarefree : Squarefree <| commonRadical I J :=
  squarefree_support_product Finset.inter_subset_left

theorem commonRadical_support :
    primeSupport (commonRadical I J)=primeSupport I∩primeSupport J := by
  unfold primeSupport commonRadical
  rw [factors_support_product Finset.inter_subset_left]
  simp [primeSupport]

end

theorem old_mask_dvd_commonRadical (s I J : EisIdeal) (hs : Squarefree s)
    (hI : I ≠ 0) (hJ : J ≠ 0) (hsI : s ∣ I) (hsJ : s ∣ J) :
    s ∣ commonRadical I J := by
  apply squarefree_dvd_iff s _ hs |>.mpr
  intro P hP
  have hp := support_prime hP
  have hd := dvd_of_mem_normalizedFactors <| Multiset.mem_toFinset.mp hP
  have hi : P ∈ primeSupport I := by
    simpa only [primeSupport,Multiset.mem_toFinset,mem_normalizedFactors_iff hI,hp,true_and]
      using hd.trans hsI
  exact Finset.dvd_prod_of_mem id <| Finset.mem_inter.mpr ⟨hi,by
    simpa only [primeSupport,Multiset.mem_toFinset,mem_normalizedFactors_iff hJ,hp,true_and]
      using hd.trans hsJ⟩

theorem old_mask_radical_count {α : Type*} (S : Finset α) (I J : α → EisIdeal)
    (s : EisIdeal) (hs : Squarefree s) (hs0 : s ≠ 0)
    (hI : ∀ a ∈ S,I a ≠ 0) (hJ : ∀ a ∈ S,J a ≠ 0)
    (hsi : ∀ a ∈ S,s ∣ I a) (hsj : ∀ a ∈ S,s ∣ J a)
    (Y : ℝ) (hY : 0 ≤ Y)
    (hN : ∀ a ∈ S,𝒩 (commonRadical (I a) <| J a) ≤ Y) :
    (S.image (fun a => commonRadical (I a) <| J a) |>.card:ℝ) ≤
      128*Y/𝒩 s := by
  refine CenteredMomentSecondDiagonal.divisible_ideal_card _ s hs0 ?_ ?_ Y hY ?_
  · intro R hR
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hR
    exact commonRadical_ne_zero _ _
  · intro R hR
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hR
    exact old_mask_dvd_commonRadical s _ _ hs (hI a ha) (hJ a ha) (hsi a ha) <| hsj a ha
  grind

end OAI.SevenEighths.CenteredMomentRankinRadical

namespace OAI.SevenEighths.CenteredMomentCompleteCommon
open scoped Classical
open IdealMobiusDivisorSum CenteredMomentSupport CenteredExceptionalCount
open CenteredMomentRankinRadical CanonicalQuadraticSieve

section
variable (I J : EisIdeal)

def commonSupport : EisIdeals := primeSupport I ∩ primeSupport J

def commonPart : EisIdeal :=
  ∏ P ∈ commonSupport I J, P ^ valuation I P

def residualPart : EisIdeal :=
  ∏ P ∈ primeSupport I \ primeSupport J, P ^ valuation I P

theorem commonSupport_comm : commonSupport I J = commonSupport J I :=
  Finset.inter_comm _ _

end

section
variable (I : EisIdeal) (S : EisIdeals)

theorem supportExtract_eq_power_product :
    supportExtract I S = ∏ P ∈ primeSupport I ∩ S, P ^ valuation I P := by
  unfold supportExtract
  rw [Finset.prod_multiset_count_of_subset _ (primeSupport I ∩ S) fun P hP => Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp
      <| Multiset.mem_toFinset.mp hP).1, Multiset.mem_filter.mp
      (Multiset.mem_toFinset.mp hP) |>.2⟩]
  apply Finset.prod_congr rfl
  intro P hP
  simp only [Multiset.count_filter, Finset.mem_inter.mp hP |>.2, ↓reduceIte]
  rfl

theorem supportResidual_eq_power_product :
    supportResidual I S = ∏ P ∈ primeSupport I \ S, P ^ valuation I P := by
  unfold supportResidual
  rw [Finset.prod_multiset_count_of_subset _ (primeSupport I \ S) fun P hP => Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp
      <| Multiset.mem_toFinset.mp hP).1, Multiset.mem_filter.mp
      (Multiset.mem_toFinset.mp hP) |>.2⟩]
  apply Finset.prod_congr rfl
  intro P hP
  simp only [Multiset.count_filter, Finset.mem_sdiff.mp hP |>.2]
  rfl

end

section
variable (I J : EisIdeal)

theorem commonPart_eq_supportExtract :
    commonPart I J = supportExtract I (commonSupport I J) := by
  rw [supportExtract_eq_power_product]
  simp only [commonPart, commonSupport, ← Finset.inter_assoc, Finset.inter_self]

theorem residualPart_eq_supportResidual :
    residualPart I J = supportResidual I (commonSupport I J) := by
  rw [supportResidual_eq_power_product]
  rw [show primeSupport I \ commonSupport I J = primeSupport I \ primeSupport J by
    ext P
    simp only [Finset.mem_sdiff, commonSupport, Finset.mem_inter]
    tauto]
  rfl

theorem commonPart_ne_zero : commonPart I J ≠ 0 := by
  rw [commonPart_eq_supportExtract]
  exact supportExtract_ne_zero _ _

theorem residualPart_ne_zero : residualPart I J ≠ 0 := by
  rw [residualPart_eq_supportResidual]
  exact supportResidual_ne_zero _ _

theorem reconstruct (hI : I ≠ 0) :
    I = commonPart I J * residualPart I J := by
  rw [commonPart_eq_supportExtract, residualPart_eq_supportResidual]
  exact support_reconstruct I hI _ |>.symm

theorem commonPart_support :
    primeSupport (commonPart I J) = commonSupport I J := by
  rw [commonPart_eq_supportExtract, supportExtract_support]
  simp only [commonSupport, ← Finset.inter_assoc, Finset.inter_self]

theorem commonParts_equal_support :
    primeSupport (commonPart I J) = primeSupport (commonPart J I) := by
  rw [commonPart_support, commonPart_support, commonSupport_comm I J]

end

theorem commonPart_valuation (I J P : EisIdeal) :
    valuation (commonPart I J) P = if P ∈ commonSupport I J then valuation I P else 0 := by
  rw [commonPart_eq_supportExtract]
  exact supportExtract_count I P _

section
variable (I J : EisIdeal)

theorem commonPart_residualPart_coprime :
    IsCoprime (commonPart I J) <| residualPart J I := by
  rw [commonPart_eq_supportExtract, residualPart_eq_supportResidual, ← commonSupport_comm I J]
  exact extracted_residual_coprime I J _

theorem commonPart_own_residual_coprime :
    IsCoprime (commonPart I J) <| residualPart I J := by
  rw [commonPart_eq_supportExtract, residualPart_eq_supportResidual]
  exact extracted_residual_coprime I I _

theorem residualParts_coprime :
    IsCoprime (residualPart I J) <| residualPart J I := by
  rw [residualPart_eq_supportResidual, residualPart_eq_supportResidual, ← commonSupport_comm I J]
  exact common_support_residual_coprime I J

theorem commonPart_dvd (hI : I ≠ 0) : commonPart I J ∣ I :=
  ⟨residualPart I J, reconstruct I J hI⟩

theorem commonRadical_dvd_commonPart : commonRadical I J ∣ commonPart I J := by
  apply support_product_dvd <| commonPart_ne_zero I J
  rw [commonPart_support]
  exact Finset.Subset.refl _

theorem commonPart_supported (hI : Supported I) : Supported <| commonPart I J := by
  rw [commonPart_eq_supportExtract]
  exact supportExtract_supported I hI _

theorem residualPart_supported (hI : Supported I) : Supported <| residualPart I J := by
  rw [residualPart_eq_supportResidual]
  exact supportResidual_supported I hI _

end

theorem common_valuations_pos (I J P : EisIdeal) (hP : P ∈ commonSupport I J) :
    0 < valuation I P ∧ 0 < valuation J P := by
  obtain ⟨hI, hJ⟩ := Finset.mem_inter.mp hP
  exact ⟨Multiset.count_pos.mpr <| Multiset.mem_toFinset.mp hI,
    Multiset.count_pos.mpr <| Multiset.mem_toFinset.mp hJ⟩

theorem residualPart_self (I : EisIdeal) : residualPart I I = 1 := by
  simp only [residualPart, Finset.sdiff_self, Finset.prod_empty]

theorem commonPart_self (I : EisIdeal) (hI : I ≠ 0) : commonPart I I = I := by
  have h := reconstruct I I hI
  rw [residualPart_self, mul_one] at h
  exact h.symm

variable (I J : EisIdeal) (hI : I ≠ 0)
include hI

theorem absNorm_reconstruct :
    Ideal.absNorm I = Ideal.absNorm (commonPart I J) * Ideal.absNorm (residualPart I J) := by
  have h := congrArg Ideal.absNorm <| reconstruct I J hI
  simpa using h

theorem absNorm_commonPart_le :
    Ideal.absNorm (commonPart I J) ≤ Ideal.absNorm I :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI)
    <| map_dvd Ideal.absNorm <| commonPart_dvd I J hI

end OAI.SevenEighths.CenteredMomentCompleteCommon
