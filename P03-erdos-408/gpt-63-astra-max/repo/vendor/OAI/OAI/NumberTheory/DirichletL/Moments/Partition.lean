module

public import OAI.NumberTheory.DirichletL.Moments.Unequal

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentLocal
open scoped Classical
open CenteredMomentCorrelation CenteredMomentCommonSupport CenteredMomentUnequal

section Domain
variable {A : Type*} [CommRing A] [IsDomain A]

theorem fullCorrelation_equal_divided (q k : A) (hq : q ≠ 0)
    [Fintype <| Residue q] (χ : MulChar (Residue q) ℂ) :
    fullModulusCorrelation q q χ χ (q * k) =
      fullCorrelation (fun x : Residue q => x) (fun y : Residue q => y) χ χ
        (Ideal.Quotient.mk _ k) := by
  have hs (x y : Residue q) :
      scaledResidue q q (q * q) rfl x - scaledResidue q q (q * q) (mul_comm _ _) y =
        Ideal.Quotient.mk _ (q * k) ↔ x - y = Ideal.Quotient.mk _ k := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [scaledResidue_congruence, ← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      show q * x - q * y - q * k = q * (x - y - k) by ring]
    exact mul_dvd_mul_iff_left hq
  unfold fullModulusCorrelation fullCorrelation
  simp_rw [hs]

end Domain
open ActualEisensteinCubic ConcreteTraceCRT CanonicalQuadraticSieve
open CenteredMomentSupportedCorrelation CenteredMomentCanonical CompletedGauss
open CenteredMomentFourier
open ConcretePrimeRowBridge hiding O

variable (p : Eis)

theorem powerReduction_multiplicity (_hp : p ≠ 0) {i : ℕ} (hi : 1 ≤ i)
    [Fintype <| Residue p] [Fintype <| Residue <| p ^ i] :
    reductionMultiplicity (frequencyReduction p (p ^ i) <| dvd_pow_self p <| by omega) =
      Ideal.absNorm ⟮p⟯ ^ (i - 1) := by
  have hcard (a : Eis) [Fintype <| Residue a] :
      Fintype.card (Residue a) = Ideal.absNorm ⟮a⟯ := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  apply reductionMultiplicity_eq_pow _ (Ideal.Quotient.factor_surjective _) (c := i)
  · rw [← hcard p]
    exact Fintype.card_pos
  · exact hi
  · rw [hcard, ← Ideal.span_singleton_pow, map_pow]
  · exact hcard p

variable [⟮p⟯.IsMaximal] (hp : Supported ⟮p⟯)
  (hg : goodLambda ∉ ⟮p⟯) (hchar : ringChar (Eis ⧸ ⟮p⟯) ≠ 2) {i : ℕ}
  (hi : 1 ≤ i)
include hg hchar hi

theorem equal_prime_power_formula (k : Eis) :
    actualCorrelation (p ^ i) (p ^ i) (supported_power p hp i) (supported_power p hp i)
      (p ^ i * k) =
      (Ideal.absNorm ⟮p⟯ : ℂ) ^ (i - 1) *
        (if p ∣ k then (Ideal.absNorm ⟮p⟯ : ℂ) - 1
         else if 6 ∣ i then (Ideal.absNorm ⟮p⟯ : ℂ) - 2 else -1) := by
  have hp0 := supported_element_ne_zero p hp
  let := finite_quotient_span hp0
  let : Fintype <| Residue p := Fintype.ofFinite _
  let := finite_quotient_span <| pow_ne_zero i hp0
  let : Fintype <| Residue <| p ^ i := Fintype.ofFinite _
  let := Ideal.Quotient.field ⟮p⟯
  let π := frequencyReduction p (p ^ i) <| dvd_pow_self p <| by omega
  let χ := actualSextic ⟮p⟯ hg ^ i
  have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective _
  have hχ (x : Residue <| p ^ i) :
      supportedModulusCharacter (p ^ i) (supported_power p hp i) x = χ (π x) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact supported_power_character_mk p hp hg hi x
  have hred := fullCorrelation_reduction_unit_right π hπ
    (1 : (Residue <| p ^ i)ˣ) 1 (Ideal.Quotient.mk _ k) χ χ
  simp only [Units.val_one, map_one, one_mul] at hred
  have hpow : χ = 1 ↔ 6 ∣ i := by
    dsimp only [χ]
    rw [← orderOf_dvd_iff_pow_eq_one, actualSextic_order_six ⟮p⟯ hg hchar]
  have hk : Ideal.Quotient.mk ⟮p⟯ k = 0 ↔ p ∣ k := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hcard : Fintype.card (Residue p) = Ideal.absNorm ⟮p⟯ := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  change fullModulusCorrelation _ _ _ _ _ = _
  rw [fullCorrelation_equal_divided _ _ <| pow_ne_zero i hp0]
  rw [funext hχ, hred]
  rw [show fullCorrelation (fun x : Residue p => x) (fun x => x) χ χ
      (π <| Ideal.Quotient.mk _ k) = localCorrelation χ 1 1 (Ideal.Quotient.mk _ k) by
    simp only [localCorrelation, one_mul, π, frequencyReduction_mk],
    localCorrelation_units χ one_ne_zero one_ne_zero, div_self one_ne_zero, map_one, one_mul,
    hk, hpow, hcard]
  rw [show (reductionMultiplicity π : ℂ) = (Ideal.absNorm ⟮p⟯ : ℂ) ^ (i - 1) by
    rw [powerReduction_multiplicity p hp0 hi, Nat.cast_pow]]
  split_ifs <;> rfl

theorem equal_prime_power_unit_norm (hi6 : ¬ 6 ∣ i) (k : Eis) (hk : ¬ p ∣ k) :
    ‖actualCorrelation (p ^ i) (p ^ i) (supported_power p hp i) (supported_power p hp i)
      <| p ^ i * k‖ = 𝒩 ⟮p⟯ ^ (i - 1) := by
  rw [equal_prime_power_formula p hp hg hchar hi k, ite_eq_right hk, ite_eq_right hi6]
  simp

theorem equal_prime_power_norm_le (k : Eis) :
    ‖actualCorrelation (p ^ i) (p ^ i) (supported_power p hp i) (supported_power p hp i)
      <| p ^ i * k‖ ≤ 𝒩 ⟮p⟯ ^ i := by
  let := finite_quotient_span <| supported_element_ne_zero p hp
  let : Fintype <| Residue p := Fintype.ofFinite _
  have hN : (2 : ℝ) ≤ Ideal.absNorm ⟮p⟯ := by
    exact_mod_cast (show 2 ≤ Ideal.absNorm ⟮p⟯ from by
      rw [← show Fintype.card (Residue p) = Ideal.absNorm ⟮p⟯ by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]]
      exact Fintype.one_lt_card)
  have hsub (a : ℝ) (ha : 0 ≤ a) (haN : a ≤ Ideal.absNorm ⟮p⟯) :
      ‖(Ideal.absNorm ⟮p⟯ : ℂ) - (a : ℂ)‖ ≤ 𝒩 ⟮p⟯ := by
    rw [show (Ideal.absNorm ⟮p⟯ : ℂ) - (a : ℂ) =
        (𝒩 ⟮p⟯ - a : ℝ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg <| sub_nonneg.mpr haN]
    linarith
  rw [equal_prime_power_formula p hp hg hchar hi k, norm_mul, norm_pow]
  rw [show ‖(Ideal.absNorm ⟮p⟯ : ℂ)‖ = 𝒩 ⟮p⟯ by simp]
  calc
    _ ≤ 𝒩 ⟮p⟯ ^ (i - 1) * Ideal.absNorm ⟮p⟯ :=
      mul_le_mul_of_nonneg_left (by
        split_ifs
        · simpa using hsub 1 (by norm_num) <| by linarith
        · simpa using hsub 2 (by norm_num) hN
        · simpa using (show (1 : ℝ) ≤ Ideal.absNorm ⟮p⟯ by linarith)) <| by positivity
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hi]

end OAI.SevenEighths.CenteredMomentLocal

namespace OAI.SevenEighths.CenteredMomentHeterogeneousCRT
open scoped Classical
open CenteredMomentCorrelation

theorem fullCorrelation_heterogeneous_pi {ι : Type*} [Fintype ι]
    {X Y R : ι → Type*} [∀ i, Fintype <| X i] [∀ i, Fintype <| Y i]
    [∀ i, CommRing <| R i]
    (left : ∀ i, X i → R i) (right : ∀ i, Y i → R i)
    (f : ∀ i, X i → ℂ) (g : ∀ i, Y i → ℂ) (k : ∀ i, R i) :
    fullCorrelation (fun (x : ∀ i, X i) i => left i <| x i) (fun (y : ∀ i, Y i) i => right i <| y i)
        (fun x => ∏ i, f i (x i)) (fun y => ∏ i, g i (y i)) k =
      ∏ i, fullCorrelation (left i) (right i) (f i) (g i) (k i) := by
  have hterm (x : ∀ i, X i) (y : ∀ i, Y i) :
      (if (fun i => left i <| x i) - (fun i => right i <| y i) = k
       then (∏ i, f i (x i)) * star (∏ i, g i (y i)) else 0) =
      ∏ i, if left i (x i) - right i (y i) = k i then f i (x i) * star (g i <| y i) else 0 := by
    by_cases h : ∀ i, left i (x i) - right i (y i) = k i
    · have he : (fun i => left i <| x i) - (fun i => right i <| y i) = k := funext h
      simp only [he, ite_true, h, star_prod, Finset.prod_mul_distrib]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [ite_eq_right fun h => hi <| congrFun h i]
      symm
      apply Finset.prod_eq_zero <| Finset.mem_univ i
      simp only [hi, ite_false]
  simp only [fullCorrelation]
  simp_rw [hterm]
  exact Eq.trans (by
      apply Finset.sum_congr rfl
      intro x _
      exact Fintype.prod_sum (fun i (y : Y i) =>
        if left i (x i) - right i y = k i then f i (x i) * star (g i y) else (0 : ℂ)) |>.symm)
    (Fintype.prod_sum fun i (x : X i) => ∑ y : Y i,
      if left i x - right i y = k i then f i x * star (g i y) else (0 : ℂ)).symm

theorem fullCorrelation_three_equiv {ι X Y R : Type*} [Fintype ι]
    [Fintype X] [Fintype Y] [CommRing R]
    {Xi Yi Ri : ι → Type*} [∀ i, Fintype <| Xi i] [∀ i, Fintype <| Yi i]
    [∀ i, CommRing <| Ri i]
    (eX : X ≃ ∀ i, Xi i) (eY : Y ≃ ∀ i, Yi i) (eR : R ≃+* ∀ i, Ri i)
    (left : X → R) (right : Y → R)
    (li : ∀ i, Xi i → Ri i) (ri : ∀ i, Yi i → Ri i)
    (hl : ∀ x i, eR (left x) i = li i (eX x i))
    (hr : ∀ y i, eR (right y) i = ri i (eY y i))
    (f : ∀ i, Xi i → ℂ) (g : ∀ i, Yi i → ℂ) (k : R) :
    fullCorrelation left right (fun x => ∏ i, f i (eX x i))
      (fun y => ∏ i, g i (eY y i)) k =
      ∏ i, fullCorrelation (li i) (ri i) (f i) (g i) (eR k i) := by
  rw [← fullCorrelation_heterogeneous_pi li ri f g <| eR k]
  unfold fullCorrelation
  apply Fintype.sum_equiv eX
  intro x
  apply Fintype.sum_equiv eY
  intro y
  have he : left x - right y = k ↔
      (fun i => li i <| eX x i) - (fun i => ri i <| eY y i) = eR k := by
    rw [← eR.injective.eq_iff, map_sub]
    rw [funext <| hl x, funext <| hr y]
  simp only [he]

end OAI.SevenEighths.CenteredMomentHeterogeneousCRT

namespace OAI.SevenEighths.CenteredMomentProductCRT
open scoped Classical
open CenteredMomentCorrelation CenteredMomentCommonSupport CenteredMomentHeterogeneousCRT
variable {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]

section
variable (a : ι → A)

def productCRT
    (hcop : CoprimeSpans a) :
    Residue (∏ i, a i) ≃+* ∀ i, Residue <| a i :=
  Ideal.quotEquivOfEq (Ideal.prod_span_singleton Finset.univ a).symm |>.trans
    <| IdealGaussCRT.quotientProdEquivPi (spans a) hcop

omit [DecidableEq ι] in
@[simp] theorem productCRT_mk
    (hcop : CoprimeSpans a)
    (x : A) (i : ι) :
    productCRT a hcop (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk _ x := rfl

end

section
variable (a b : ι → A)
  (hcop : Pairwise <| Function.onFun IsCoprime fun i => ⟮a i * b i⟯)

def jointCRT :
    Residue ((∏ i, a i) * ∏ i, b i) ≃+* ∀ i, Residue <| a i * b i :=
  Ideal.quotEquivOfEq (congrArg (fun x : A => ⟮x⟯)
    (Finset.prod_mul_distrib (s := Finset.univ) (f := a) (g := b)).symm) |>.trans
      <| productCRT (fun i => a i * b i) hcop

omit [DecidableEq ι] in
@[simp] theorem jointCRT_mk (x : A) (i : ι) :
    jointCRT a b hcop (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk _ x := rfl

end

section
variable (a : ι → A) (i : ι)

def cofactor : A := ∏ j ∈ Finset.univ.erase i, a j

theorem factor_mul_cofactor : a i * cofactor a i = ∏ j, a j :=
  Finset.mul_prod_erase Finset.univ a <| Finset.mem_univ i

end

section
variable (a b : ι → A)

section
variable (ha : CoprimeSpans a)
  (hb : CoprimeSpans b)
  (hab : Pairwise <| Function.onFun IsCoprime fun i => ⟮a i * b i⟯)

theorem left_crt_component (x : Residue <| ∏ i, a i) (i : ι) :
    jointCRT a b hab
      (scaledResidue (∏ i, a i) (∏ i, b i) ((∏ i, a i) * ∏ i, b i) rfl x) i =
      scaledResidue (a i) (b i) (a i * b i) rfl
        (Ideal.Quotient.mk _ (cofactor b i) * productCRT a ha x i) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [scaledResidue_mk, jointCRT_mk, productCRT_mk, ← map_mul, scaledResidue_mk]
  congr 1
  rw [← factor_mul_cofactor b i]
  ring

theorem right_crt_component (y : Residue <| ∏ i, b i) (i : ι) :
    jointCRT a b hab
      (scaledResidue (∏ i, b i) (∏ i, a i) ((∏ i, a i) * ∏ i, b i) (mul_comm _ _) y) i =
      scaledResidue (b i) (a i) (a i * b i) (mul_comm _ _)
        (Ideal.Quotient.mk _ (cofactor a i) * productCRT b hb y i) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [scaledResidue_mk, jointCRT_mk, productCRT_mk, ← map_mul, scaledResidue_mk]
  congr 1
  rw [← factor_mul_cofactor a i]
  ring

end

theorem fullModulusCorrelation_product
    (ha : CoprimeSpans a)
    (hb : CoprimeSpans b)
    (hab : Pairwise <| Function.onFun IsCoprime fun i => ⟮a i * b i⟯)
    [Fintype <| Residue <| ∏ i, a i] [Fintype <| Residue <| ∏ i, b i]
    [∀ i, Fintype <| Residue <| a i] [∀ i, Fintype <| Residue <| b i]
    (χ : ∀ i, MulChar (Residue <| a i) ℂ) (ψ : ∀ i, MulChar (Residue <| b i) ℂ) (h : A) :
    fullModulusCorrelation (∏ i, a i) (∏ i, b i)
      (crtCharacter (productCRT a ha) χ) (crtCharacter (productCRT b hb) ψ) h =
      ∏ i, fullCorrelation
        (fun x => scaledResidue (a i) (b i) (a i * b i) rfl
          <| Ideal.Quotient.mk _ (cofactor b i) * x)
        (fun y => scaledResidue (b i) (a i) (a i * b i) (mul_comm _ _)
          <| Ideal.Quotient.mk _ (cofactor a i) * y)
        (χ i) (ψ i) (Ideal.Quotient.mk _ h) := by
  have hcrt := fullCorrelation_three_equiv (productCRT a ha).toEquiv (productCRT b hb).toEquiv
    (jointCRT a b hab)
    (scaledResidue (∏ i, a i) (∏ i, b i) ((∏ i, a i) * ∏ i, b i) rfl)
    (scaledResidue (∏ i, b i) (∏ i, a i) ((∏ i, a i) * ∏ i, b i) <| mul_comm _ _)
    (fun i x => scaledResidue (a i) (b i) (a i * b i) rfl
      <| Ideal.Quotient.mk _ (cofactor b i) * x)
    (fun i y => scaledResidue (b i) (a i) (a i * b i) (mul_comm _ _)
      <| Ideal.Quotient.mk _ (cofactor a i) * y)
    (left_crt_component a b ha hab) (right_crt_component a b hb hab)
    (fun i => χ i) (fun i => ψ i) <| Ideal.Quotient.mk _ h
  exact hcrt

section
variable (hab : Pairwise <| Function.onFun IsCoprime fun i => ⟮a i * b i⟯)
include hab

theorem cross_cofactor_coprime (i : ι) : IsCoprime (a i) <| cofactor b i := by
  unfold cofactor
  apply IsCoprime.prod_right
  intro j hj
  have hij := Ideal.isCoprime_span_singleton_iff _ _ |>.mp <| hab (Finset.mem_erase.mp hj).1.symm
  exact IsCoprime.mul_right_iff.mp (IsCoprime.mul_left_iff.mp hij).1 |>.2

theorem local_cofactor_norm
    [∀ i, Fintype <| Residue <| a i] [∀ i, Fintype <| Residue <| b i]
    (χ : ∀ i, MulChar (Residue <| a i) ℂ) (ψ : ∀ i, MulChar (Residue <| b i) ℂ)
    (h : A) (i : ι) :
    ‖fullCorrelation
        (fun x => scaledResidue (a i) (b i) (a i * b i) rfl
          <| Ideal.Quotient.mk _ (cofactor b i) * x)
        (fun y => scaledResidue (b i) (a i) (a i * b i) (mul_comm _ _)
          <| Ideal.Quotient.mk _ (cofactor a i) * y)
        (χ i) (ψ i) <| Ideal.Quotient.mk _ h‖ =
      ‖fullModulusCorrelation (a i) (b i) (χ i) (ψ i) h‖ := by
  obtain ⟨u, hu⟩ := isUnit_residue_of_coprime (a i) (cofactor b i)
    <| cross_cofactor_coprime a b hab i
  obtain ⟨v, hv⟩ := isUnit_residue_of_coprime (b i) (cofactor a i)
    <| cross_cofactor_coprime b a (by
      simpa only [mul_comm] using hab) i
  rw [← hu, ← hv, fullCorrelation_unit_change, norm_mul, norm_mul, norm_star,
    FiniteRayExpansion.norm_char_unit, FiniteRayExpansion.norm_char_unit, one_mul, one_mul]
  rfl

end

theorem fullModulusCorrelation_product_norm
    (ha : CoprimeSpans a)
    (hb : CoprimeSpans b)
    (hab : Pairwise <| Function.onFun IsCoprime fun i => ⟮a i * b i⟯)
    [Fintype <| Residue <| ∏ i, a i] [Fintype <| Residue <| ∏ i, b i]
    [∀ i, Fintype <| Residue <| a i] [∀ i, Fintype <| Residue <| b i]
    (χ : ∀ i, MulChar (Residue <| a i) ℂ) (ψ : ∀ i, MulChar (Residue <| b i) ℂ) (h : A) :
    ‖fullModulusCorrelation (∏ i, a i) (∏ i, b i)
      (crtCharacter (productCRT a ha) χ) (crtCharacter (productCRT b hb) ψ) h‖ =
      ∏ i, ‖fullModulusCorrelation (a i) (b i) (χ i) (ψ i) h‖ := by
  rw [fullModulusCorrelation_product a b ha hb hab χ ψ h, norm_prod]
  apply Finset.prod_congr rfl
  intro i hi
  apply local_cofactor_norm <;> assumption

end

section Eisenstein
open ActualEisensteinCubic ConcreteTraceCRT CanonicalQuadraticSieve
open CenteredMomentSupportedCorrelation

omit [DecidableEq ι] in
theorem supported_character_product (a : ι → Eis)
    (ha : ∀ i, Supported ⟮a i⟯)
    (hprod : Supported ⟮∏ i, a i⟯)
    (hcop : CoprimeSpans a) :
    supportedModulusCharacter (∏ i, a i) hprod =
      crtCharacter (productCRT a hcop) (fun i => supportedModulusCharacter (a i) <| ha i) := by
  apply DFunLike.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [crtCharacter_apply, productCRT_mk, supportedModulusCharacter_mk]
  rw [← Ideal.prod_span_singleton Finset.univ a, map_prod]

theorem actualCorrelation_product_norm (a b : ι → Eis)
    (ha : ∀ i, Supported ⟮a i⟯)
    (hb : ∀ i, Supported ⟮b i⟯)
    (hA : Supported ⟮∏ i, a i⟯)
    (hB : Supported ⟮∏ i, b i⟯)
    (hca : CoprimeSpans a)
    (hcb : CoprimeSpans b)
    (hcab : Pairwise <| Function.onFun IsCoprime fun i => ⟮a i * b i⟯) (h : Eis) :
    ‖actualCorrelation (∏ i, a i) (∏ i, b i) hA hB h‖ =
      ∏ i, ‖actualCorrelation (a i) (b i) (ha i) (hb i) h‖ := by
  let := fun i => finite_quotient_span <| supported_element_ne_zero (a i) <| ha i
  let := fun i => finite_quotient_span <| supported_element_ne_zero (b i) <| hb i
  let : ∀ i, Fintype <| Residue <| a i := fun i => Fintype.ofFinite _
  let : ∀ i, Fintype <| Residue <| b i := fun i => Fintype.ofFinite _
  let := finite_quotient_span <| supported_element_ne_zero _ hA
  let := finite_quotient_span <| supported_element_ne_zero _ hB
  let : Fintype <| Residue <| ∏ i, a i := Fintype.ofFinite _
  let : Fintype <| Residue <| ∏ i, b i := Fintype.ofFinite _
  change ‖fullModulusCorrelation _ _ (supportedModulusCharacter _ hA)
    (supportedModulusCharacter _ hB) h‖ =
    ∏ i, ‖fullModulusCorrelation _ _ (supportedModulusCharacter _ <| ha i)
      (supportedModulusCharacter _ <| hb i) h‖
  rw [supported_character_product a ha hA hca, supported_character_product b hb hB hcb]
  apply fullModulusCorrelation_product_norm <;> assumption

end Eisenstein

end OAI.SevenEighths.CenteredMomentProductCRT

namespace OAI.SevenEighths.CenteredMomentPartition
open scoped Classical
open CenteredMomentCorrelation CenteredMomentCommonSupport

section Domain
variable {A : Type*} [CommRing A]

theorem fullModulusCorrelation_swap (u v h : A)
    [Fintype <| Residue u] [Fintype <| Residue v]
    (χ : MulChar (Residue u) ℂ) (ψ : MulChar (Residue v) ℂ) :
    fullModulusCorrelation u v χ ψ h = star (fullModulusCorrelation v u ψ χ <| -h) := by
  simp only [fullModulusCorrelation, fullCorrelation, star_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have he : u * v ∣ v * x - u * y - h ↔ v * u ∣ u * y - v * x - (-h) := by
    rw [mul_comm v u, show u * y - v * x - (-h) = -(v * x - u * y - h) by ring,
      dvd_neg]
  simp only [scaledResidue_congruence]
  by_cases hc : u * v ∣ v * x - u * y - h
  · simp only [hc, he.mp hc, ite_true, star_mul, star_star]
  grind

end Domain
open ActualEisensteinCubic ConcreteTraceCRT CanonicalQuadraticSieve
open CenteredMomentSupportedCorrelation CenteredMomentUnequal CenteredMomentLocal
open CenteredMomentProductCRT
open ConcretePrimeRowBridge hiding O

theorem actualCorrelation_norm_swap (u v : Eis)
    (hu : Supported ⟮u⟯) (hv : Supported ⟮v⟯) (h : Eis) :
    ‖actualCorrelation u v hu hv h‖ = ‖actualCorrelation v u hv hu <| -h‖ := by
  let := finite_quotient_span <| supported_element_ne_zero u hu
  let := finite_quotient_span <| supported_element_ne_zero v hv
  let : Fintype <| Residue u := Fintype.ofFinite _
  let : Fintype <| Residue v := Fintype.ofFinite _
  change ‖fullModulusCorrelation u v _ _ h‖ = ‖fullModulusCorrelation v u _ _ <| -h‖
  rw [fullModulusCorrelation_swap, norm_star]

section
variable (p : Eis) [⟮p⟯.IsMaximal] (hp : Supported ⟮p⟯)
  (hg : goodLambda ∉ ⟮p⟯) (hchar : ringChar (Eis ⧸ ⟮p⟯) ≠ 2) {c d : ℕ}
  (hc : 1 ≤ c) (hd : 1 ≤ d) (k : Eis)
include hg hchar hc hd

theorem prime_power_norm_le_min :
    ‖actualCorrelation (p ^ c) (p ^ d) (supported_power p hp c) (supported_power p hp d)
      <| p ^ min c d * k‖ ≤ 𝒩 ⟮p⟯ ^ min c d := by
  rcases lt_trichotomy c d with hcd | heq | hdc
  · have he := Nat.add_sub_of_le hcd.le
    have h := unequal_prime_power_norm_le p hp hg hc (show 1 ≤ d - c by omega) <| -k
    rw [actualCorrelation_norm_swap]
    grind
  · subst d
    simpa using equal_prime_power_norm_le p hp hg hchar hc k
  · simpa only [← pow_add, Nat.add_sub_of_le hdc.le, min_eq_right hdc.le] using (unequal_prime_power_norm_le p hp hg hd (show 1 ≤ c - d by omega) k)

theorem prime_power_partition_norm_le (save : Prop) [Decidable save]
    (hsave : save → c = d ∧ ¬ 6 ∣ c ∧ ¬ p ∣ k) :
    ‖actualCorrelation (p ^ c) (p ^ d) (supported_power p hp c) (supported_power p hp d)
      <| p ^ min c d * k‖ ≤
      𝒩 ⟮p⟯ ^ (min c d - if save then 1 else 0) := by
  by_cases hs : save
  · obtain ⟨rfl, hc6, hk⟩ := hsave hs
    simp only [min_self, ite_eq_left hs]
    exact equal_prime_power_unit_norm p hp hg hchar hc hc6 k hk |>.le
  · simpa only [ite_eq_right hs, Nat.sub_zero] using prime_power_norm_le_min p hp hg hchar hc hd k

end

section Product
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem supported_product (a : ι → Eis) (ha : ∀ i, Supported ⟮a i⟯) :
    Supported ⟮∏ i, a i⟯ := by
  have hs (S : Finset ι) : Supported ⟮∏ i ∈ S, a i⟯ := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Ideal.span_singleton_one]
      rw [← Ideal.one_eq_top]
      refine ⟨one_ne_zero, ?_⟩
      intro P hP
      simp only [UniqueFactorizationMonoid.normalizedFactors_one,
        Multiset.notMem_zero] at hP
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi]
      exact supported_mul_elements _ _ (ha i) ih
  exact hs Finset.univ

variable (p : ι → Eis)

section
variable (c d : ι → ℕ)

def partitionNormalizer (U : Finset ι) : ℝ :=
  ∏ i, 𝒩 ⟮p i⟯ ^ (min (c i) (d i) - if i ∈ U then 1 else 0)

variable (w : Eis) (i : ι)

def dividedFrequency : Eis :=
  cofactor (fun j => p j ^ min (c j) (d j)) i * w

theorem commonFrequency_factor :
    (∏ j, p j ^ min (c j) (d j)) * w = p i ^ min (c i) (d i) * dividedFrequency p c d w i := by
  rw [dividedFrequency, ← mul_assoc, factor_mul_cofactor (fun j => p j ^ min (c j) (d j)) i]

end

variable [MaximalSpans p] (hp : ∀ i, Supported ⟮p i⟯)
  (hg : ∀ i, goodLambda ∉ ⟮p i⟯) (hchar : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2)
  (hcop : Pairwise <| Function.onFun IsCoprime p) (c d : ι → ℕ) (hc : ∀ i, 1 ≤ c i)
  (hd : ∀ i, 1 ≤ d i) (U : Finset ι)
include hg hchar hcop hc hd

theorem actual_partition_norm_le (w : Eis)
    (hU : ∀ i ∈ U, c i = d i ∧ ¬ 6 ∣ c i ∧ ¬ p i ∣ dividedFrequency p c d w i) :
    ‖actualCorrelation (∏ i, p i ^ c i) (∏ i, p i ^ d i)
      (supported_product _ fun i => supported_power (p i) (hp i) <| c i)
      (supported_product _ fun i => supported_power (p i) (hp i) <| d i)
      <| (∏ i, p i ^ min (c i) (d i)) * w‖ ≤ partitionNormalizer p c d U := by
  have hca : Pairwise <| Function.onFun IsCoprime fun i => ⟮p i ^ c i⟯ := by
    intro i j hij
    apply Ideal.isCoprime_span_singleton_iff _ _ |>.mpr
    exact hcop hij |>.pow
  have hcb : Pairwise <| Function.onFun IsCoprime fun i => ⟮p i ^ d i⟯ := by
    intro i j hij
    apply Ideal.isCoprime_span_singleton_iff _ _ |>.mpr
    exact hcop hij |>.pow
  rw [actualCorrelation_product_norm (fun i => p i ^ c i) (fun i => p i ^ d i)
    (fun i => supported_power (p i) (hp i) <| c i)
    (fun i => supported_power (p i) (hp i) <| d i)
    (supported_product _ fun i => supported_power (p i) (hp i) <| c i)
    (supported_product _ fun i => supported_power (p i) (hp i) <| d i) hca hcb <| by
      intro i j hij
      dsimp only [Function.onFun]
      rw [← pow_add, ← pow_add]
      apply Ideal.isCoprime_span_singleton_iff _ _ |>.mpr
      exact hcop hij |>.pow]
  unfold partitionNormalizer
  apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [commonFrequency_factor p c d w i]
  exact prime_power_partition_norm_le (p i) (hp i) (hg i) (hchar i) (hc i) (hd i)
    (dividedFrequency p c d w i) (i ∈ U) <| hU i

theorem normalized_partition_norm_le_one (part : Eis → Prop) (w : Eis)
    (hpart : part w → ∀ i ∈ U, c i = d i ∧ ¬ 6 ∣ c i ∧ ¬ p i ∣ dividedFrequency p c d w i) :
    ‖if part w then
      actualCorrelation (∏ i, p i ^ c i) (∏ i, p i ^ d i)
        (supported_product _ fun i => supported_power (p i) (hp i) <| c i)
        (supported_product _ fun i => supported_power (p i) (hp i) <| d i)
        ((∏ i, p i ^ min (c i) (d i)) * w) / (partitionNormalizer p c d U : ℂ)
      else 0‖ ≤ 1 := by
  by_cases hw : part w
  · rw [ite_eq_left hw, norm_div, Complex.norm_real]
    have hN : 0 < partitionNormalizer p c d U := by
      unfold partitionNormalizer
      apply Finset.prod_pos
      intro i hi
      apply pow_pos
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1
    rw [Real.norm_of_nonneg hN.le]
    exact div_le_one hN |>.mpr <| actual_partition_norm_le p hp hg hchar hcop c d hc hd U w <| hpart hw
  · simp [*]

end Product

end OAI.SevenEighths.CenteredMomentPartition
