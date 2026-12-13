module

public import OAI.NumberTheory.DirichletL.Moments.ReflectedTruncation

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentReflectionMass
open scoped Classical
open CenteredMomentReflectionDeletion HeckeFamily UniqueFactorizationMonoid

def weight (I : HeckeIdeal) : ℝ := (Real.sqrt 𝒩 I)⁻¹
lemma weight_nonneg (I : HeckeIdeal) : 0 ≤ weight I := by unfold weight; positivity

lemma weight_mul (I J : HeckeIdeal) : weight (I*J) = weight I * weight J := by
  simp only [weight, map_mul, Nat.cast_mul, Real.sqrt_mul <| Nat.cast_nonneg _, mul_inv_rev]
  ring

lemma weight_one : weight (1 : HeckeIdeal) = 1 := by simp [weight]

lemma weight_pow (I : HeckeIdeal) (n : ℕ) : weight (I^n) = weight I ^ n := by
  induction n with
  | zero => exact weight_one
  | succ n ih => rw [pow_succ,weight_mul,ih,pow_succ]

lemma weight_prod (S : HeckeIdeals) (f : HeckeIdeal → HeckeIdeal) :
    weight (∏ P ∈ S,f P) = ∏ P ∈ S,weight (f P) := by
  induction S using Finset.induction_on with
  | empty => exact weight_one
  | @insert P S h ih => simp only [Finset.prod_insert h,weight_mul,ih]

lemma prime_weight_lt_one (P : HeckeIdeal) (hP : Prime P) : weight P < 1 := by
  have h : (1:ℝ) < P.absNorm := by
    have hh : 2 ≤ P.absNorm := SmoothMobiusCorrection.prime_norm_two_le ⟨P,hP⟩
    exact_mod_cast (by omega : 1 < P.absNorm)
  exact inv_lt_one_of_one_lt₀ <| by
    rw [Real.lt_sqrt <| by norm_num]
    simpa using h

section
variable (S : HeckeIdeals)

def exponents (I : SmoothIdeal S) (P : S) : ℕ :=
  normalizedFactors I.val.val |>.count P.val

lemma reconstruct_exponents (I : SmoothIdeal S) :
    (∏ P : S,P.val ^ exponents S I P) = I.val.val := by
  simp only [exponents]
  rw [Finset.prod_coe_sort S fun P => P ^ (normalizedFactors I.val.val).count P]
  exact Finset.prod_multiset_count_of_subset (normalizedFactors I.val.val) S I.property |>.symm.trans
    <| Ideal.prod_normalizedFactors_eq_self I.val.property

lemma exponents_injective : Function.Injective <| exponents S := by
  intro I J h
  apply Subtype.ext
  apply Subtype.ext
  rw [← reconstruct_exponents S I,← reconstruct_exponents S J,h]

lemma weight_exponents (I : SmoothIdeal S) :
    weight I.val.val = ∏ P : S,weight P.val ^ exponents S I P := by
  conv_lhs => rw [← reconstruct_exponents S I]
  simp only [exponents]
  rw [Finset.prod_coe_sort S fun P => P ^ (normalizedFactors I.val.val).count P,
    Finset.prod_coe_sort S fun P => weight P ^ (normalizedFactors I.val.val).count P, weight_prod]
  simp only [weight_pow]

end

lemma hasSum_geometric_pi {α : Type*} [Fintype α] (r : α → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a < 1) :
    HasSum (fun n : α → ℕ => ∏ a,r a ^ n a) <| ∏ a,(1-r a)⁻¹ := by
  classical
  apply Fintype.induction_empty_option (P := fun β _ => ∀ (r : β → ℝ),
    (∀ a, 0 ≤ r a) → (∀ a, r a < 1) →
    HasSum (fun n : β → ℕ => ∏ a,r a ^ n a) (∏ a,(1-r a)⁻¹)) ?_ ?_ ?_ α r hr hr1
  · intro α β _ e ih r hr hr1
    let := Fintype.ofEquiv β e.symm
    have h := ih (r ∘ e) (fun a => hr <| e a) fun a => hr1 <| e a
    let E := Equiv.arrowCongr e.symm <| Equiv.refl ℕ
    have he := E.hasSum_iff.mpr h
    convert he using 1
    · funext n
      exact e.prod_comp (fun b => r b ^ n b) |>.symm
    · exact e.prod_comp (fun b => (1-r b)⁻¹) |>.symm
  · simp
  · intro α _ ih r hr hr1
    have h0 := hasSum_geometric_of_lt_one (hr none) <| hr1 none
    have ht := ih (fun a => r <| some a) (fun a => hr <| some a) fun a => hr1 <| some a
    have hs := h0.summable.mul_of_nonneg ht.summable (pow_nonneg <| hr none)
      fun n => Finset.prod_nonneg fun a _ => pow_nonneg (hr <| some a) <| n a
    have he := Equiv.piOptionEquivProd (β := fun _ : Option α => ℕ) |>.hasSum_iff.mpr <| h0.mul ht hs
    simpa only [Function.comp_def, Fintype.prod_option, Equiv.piOptionEquivProd_apply] using he

section
variable (S : HeckeIdeals)

section
variable (hS : ∀ P ∈ S,Prime P)
include hS

lemma smooth_summable :
    Summable fun I : SmoothIdeal S => weight I.val.val := by
  exact hasSum_geometric_pi (fun P : S => weight P.val)
    (fun P => weight_nonneg P.val) (fun P => prime_weight_lt_one P.val <| hS P.val P.property) |>.summable.comp_injective (exponents_injective S) |>.congr fun I => weight_exponents S I |>.symm

lemma smooth_mass_le_euler :
    (∑' I : SmoothIdeal S,weight I.val.val) ≤ ∏ P ∈ S,(1-weight P)⁻¹ := by
  have hh := hasSum_geometric_pi (fun P : S => weight P.val)
    (fun P => weight_nonneg P.val) fun P => prime_weight_lt_one P.val <| hS P.val P.property
  have h := Summable.tsum_le_tsum_of_inj (exponents S) (exponents_injective S)
    (fun n _ => Finset.prod_nonneg fun P _ => pow_nonneg (weight_nonneg P.val) <| n P)
    (fun I => weight_exponents S I |>.le) (smooth_summable S hS) hh.summable
  rw [hh.tsum_eq,Finset.prod_coe_sort S fun P => (1-weight P)⁻¹] at h
  exact h

end

lemma deletion_mass :
    (∑ D ∈ S.powerset, weight (∏ P ∈ D,P)) = ∏ P ∈ S,(1+weight P) := by
  simp_rw [weight_prod]
  exact Finset.prod_one_add S |>.symm

end

section
variable (P : HeckeIdeal)

def localMass : ℝ := (1+weight P)/(1-weight P)

variable (hP : Prime P)
include hP

lemma localMass_nonneg : 0 ≤ localMass P := div_nonneg (by linarith [weight_nonneg P]) (sub_pos.mpr <| prime_weight_lt_one P hP).le

lemma prime_weight_le : weight P ≤ 3/4 := by
  have hn : (2:ℝ) ≤ P.absNorm := by
    exact_mod_cast (SmoothMobiusCorrection.prime_norm_two_le ⟨P,hP⟩ : 2 ≤ P.absNorm)
  have hs : 4/3 ≤ Real.sqrt 𝒩 P := by
    rw [Real.le_sqrt (by norm_num) <| by positivity]
    nlinarith
  rw [weight,inv_eq_one_div,div_le_iff₀ (by linarith : 0 < Real.sqrt 𝒩 P)]
  nlinarith

lemma localMass_le_seven : localMass P ≤ 7 := by
  apply div_le_iff₀ (sub_pos.mpr <| prime_weight_lt_one P hP) |>.mpr
  linarith [prime_weight_le P hP]

lemma localMass_le_three (hn : (4:ℝ) ≤ P.absNorm) :
    localMass P ≤ 3 := by
  have hs : 2 ≤ Real.sqrt 𝒩 P := by
    rw [Real.le_sqrt (by norm_num) <| by positivity]
    linarith
  have hw : weight P ≤ 1/2 := by
    rw [weight,inv_eq_one_div,div_le_iff₀ (by linarith : 0 < Real.sqrt 𝒩 P)]
    linarith
  apply div_le_iff₀ (sub_pos.mpr <| prime_weight_lt_one P hP) |>.mpr
  linarith

end

theorem euler_mass_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : HeckeIdeals) (_hS : ∀ P ∈ S,Prime P),
      (∏ P ∈ S,localMass P) ≤ C * 𝒩 (∏ P ∈ S,P)^ε := by
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp
    <| tendsto_rpow_atTop hε |>.eventually <| Filter.eventually_ge_atTop (3:ℝ)
  let K := ⌈max 4 B⌉₊
  let smallIdeals := ConcretePrimeRowBridge.idealsUpTo K
  have hK : max 4 B ≤ (K:ℝ) := Nat.le_ceil _
  refine ⟨(7:ℝ)^smallIdeals.card,by positivity,?_⟩
  intro S hS
  have hpoint (P : HeckeIdeal) (hP : P ∈ S) :
      localMass P ≤ (if P ∈ smallIdeals then 7 else 1)*𝒩 P^ε := by
    have hn : (1:ℝ) ≤ P.absNorm := by
      have hh : 2 ≤ P.absNorm := SmoothMobiusCorrection.prime_norm_two_le ⟨P,hS P hP⟩
      exact_mod_cast (by omega : 1 ≤ P.absNorm)
    have he : 1 ≤ 𝒩 P^ε := Real.one_le_rpow hn hε.le
    by_cases hp : P ∈ smallIdeals
    · simp only [ite_eq_left hp]
      exact localMass_le_seven P (hS P hP) |>.trans <| by nlinarith
    · have hpk : (K:ℝ) < P.absNorm := by
        exact_mod_cast Nat.lt_of_not_ge <| by
          intro h
          apply hp
          exact ConcretePrimeRowBridge.mem_idealsUpTo.mpr ⟨by exact_mod_cast hn,h⟩
      simp only [ite_eq_right hp,one_mul]
      exact localMass_le_three P (hS P hP) (le_max_left _ _ |>.trans <| hK.trans hpk.le) |>.trans <| hB _ <| le_max_right _ _ |>.trans <| hK.trans hpk.le
  calc
    _ ≤ (7:ℝ)^(S.filter (· ∈ smallIdeals)).card * 𝒩 (∏ P ∈ S,P)^ε :=
      le_of_le_of_eq (Finset.prod_le_prod₀ (fun P hP => localMass_nonneg P <| hS P hP) hpoint) <| by
      rw [Finset.prod_mul_distrib,← Finset.prod_filter]
      simp only [Finset.prod_const,Real.finsetProd_rpow S _ (fun _ _ => Nat.cast_nonneg _) ε,
        map_prod,Nat.cast_prod]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) <| Finset.card_le_card fun P hP => Finset.mem_filter.mp hP |>.2) <| Real.rpow_nonneg (by positivity) _

section
variable (η ηi : Character)

def coefficient (S : HeckeIdeals)
    (D : HeckeIdeals) (H : SmoothIdeal S) : ℂ :=
  (moebius <| ∏ P ∈ D,P : ℂ) * idealCoeff η (∏ P ∈ D,P) * idealCoeff ηi H.val.val /
    (Real.sqrt <| 𝒩 (∏ P ∈ D,P) * norm H.val : ℂ)

lemma coefficient_norm_le (S D : HeckeIdeals) (hD : ∀ P ∈ D,Prime P) (H : SmoothIdeal S) :
    ‖coefficient η ηi S D H‖ ≤ weight (∏ P ∈ D,P) * weight H.val.val := by
  rw [coefficient,subset_product_moebius D hD]
  simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| Real.sqrt_nonneg _]
  apply div_le_div_of_nonneg_right (mul_le_mul (idealCoeff_norm_le_one η _) (idealCoeff_norm_le_one ηi _)
      (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul 1) (Real.sqrt_nonneg _) |>.trans_eq
  simp only [CenteredMomentReflectionDeletion.norm,weight,Real.sqrt_mul <| Nat.cast_nonneg _,one_div,mul_inv_rev]
  ring

variable (S : HeckeIdeals) (hS : ∀ P ∈ S,Prime P)
include hS

lemma coefficient_summable_norm (D : HeckeIdeals) (hD : D ⊆ S) :
    Summable (‖coefficient η ηi S D ·‖) := by
  apply smooth_summable S hS |>.mul_left (weight <| ∏ P ∈ D,P) |>.of_nonneg_of_le
    fun _ => norm_nonneg _
  exact coefficient_norm_le η ηi S D fun P hP => hS P <| hD hP

lemma coefficient_mass_le_euler :
    (∑ D ∈ S.powerset, ∑' H : SmoothIdeal S, ‖coefficient η ηi S D H‖) ≤
      ∏ P ∈ S,localMass P := by
  have hD (D : HeckeIdeals) (hD : D ∈ S.powerset) :
      (∑' H : SmoothIdeal S, ‖coefficient η ηi S D H‖) ≤
        weight (∏ P ∈ D,P) * (∏ P ∈ S,(1-weight P)⁻¹) := by
    have hsub := Finset.mem_powerset.mp hD
    apply coefficient_summable_norm η ηi S hS D hsub |>.tsum_le_tsum
      (coefficient_norm_le η ηi S D fun P hP => hS P <| hsub hP)
      (smooth_summable S hS |>.mul_left <| weight <| ∏ P ∈ D,P) |>.trans
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (smooth_mass_le_euler S hS) <| weight_nonneg _
  apply Finset.sum_le_sum hD |>.trans_eq
  rw [← Finset.sum_mul,deletion_mass,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro P _
  rfl

lemma coefficient_mass_summable :
    Summable (∑ D ∈ S.powerset,‖coefficient η ηi S D ·‖) := summable_sum fun D hD => coefficient_summable_norm η ηi S hS D <| Finset.mem_powerset.mp hD

end

theorem reflection_mass_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : HeckeIdeals) (_hS : ∀ P ∈ S,Prime P)
      (η ηi : Character),
      Summable (∑ D ∈ S.powerset,‖coefficient η ηi S D ·‖) ∧
      (∑ D ∈ S.powerset, ∑' H : SmoothIdeal S, ‖coefficient η ηi S D H‖) ≤
        C * 𝒩 (∏ P ∈ S,P)^ε := by
  obtain ⟨C,hC,hbound⟩ := euler_mass_subpower ε hε
  exact ⟨C,hC,fun S hS η ηi => ⟨coefficient_mass_summable η ηi S hS,
    coefficient_mass_le_euler η ηi S hS |>.trans <| hbound S hS⟩⟩

def unitSmooth (S : HeckeIdeals) : SmoothIdeal S :=
  ⟨⟨1,one_ne_zero⟩,by
    change (normalizedFactors (1 : HeckeIdeal)).toFinset ⊆ S
    rw [normalizedFactors_one]
    exact Finset.empty_subset _⟩

end OAI.SevenEighths.CenteredMomentReflectionMass

namespace OAI.SevenEighths.CenteredMomentReflectionWeightedEnergy
open scoped Classical
open HeckeFamily CenteredMomentReflectionDeletion CenteredMomentReflectionMass
open CenteredMomentReflectedAnnuli

section
variable (S : HeckeIdeals)

abbrev Index := (S.powerset × SmoothIdeal S) × ℤ

def baseIndex : Index S :=
  ((⟨∅,Finset.mem_powerset.mpr <| Finset.empty_subset _⟩,unitSmooth S),0)

end

section
variable (η ηi : Character) (S : HeckeIdeals) (B : ℕ) (a : Index S)

def signedWeight : ℂ :=
  coefficient η ηi S a.1.1.val a.1.2 * (annularMass B a.2 : ℂ)

lemma signedWeight_norm :
    ‖signedWeight η ηi S B a‖ =
      ‖coefficient η ηi S a.1.1.val a.1.2‖ * annularMass B a.2 := by
  rw [signedWeight,norm_mul,Complex.norm_real,Real.norm_of_nonneg <| annularMass_nonneg _ _]

end

lemma annularMass_le_two (B : ℕ) (hB : 2≤B) (n : ℤ) :
    annularMass B n ≤ annularMass 2 n := by
  have hp := CenteredMomentSectorLocalization.dyadicScale_pos n
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    <| pow_le_pow_right₀ (by linarith [CenteredMomentSectorLocalization.dyadicScale_pos n]) hB

section
variable (η ηi : Character) (S : HeckeIdeals)

section
variable (hS : ∀P∈S,Prime P)
include hS

lemma coefficient_joint_summable :
    Summable fun a : S.powerset × SmoothIdeal S =>
      ‖coefficient η ηi S a.1.val a.2‖ := by
  apply summable_prod_of_nonneg (fun _ => norm_nonneg _) |>.mpr
  exact ⟨fun D => coefficient_summable_norm η ηi S hS D.val
    <| Finset.mem_powerset.mp D.property,hasSum_fintype _ |>.summable⟩

lemma coefficient_joint_mass :
    (∑' a : S.powerset × SmoothIdeal S,‖coefficient η ηi S a.1.val a.2‖) =
      ∑D∈S.powerset,∑'H : SmoothIdeal S,‖coefficient η ηi S D H‖ := by
  rw [coefficient_joint_summable η ηi S hS |>.tsum_prod,tsum_fintype]
  exact Finset.sum_coe_sort S.powerset (∑'H : SmoothIdeal S,‖coefficient η ηi S · H‖)

variable (B : ℕ) (hB : 2≤B)
include hB

lemma signedWeight_summable_norm :
    Summable (‖signedWeight η ηi S B ·‖) := by
  simp_rw [signedWeight_norm]
  exact coefficient_joint_summable η ηi S hS |>.mul_of_nonneg
    (annularMass_summable B hB) (fun _ => norm_nonneg _) <| annularMass_nonneg B

lemma signedWeight_mass :
    (∑'a : Index S,‖signedWeight η ηi S B a‖) =
      (∑D∈S.powerset,∑'H : SmoothIdeal S,‖coefficient η ηi S D H‖) *
        ∑'n : ℤ,annularMass B n := by
  rw [signedWeight_summable_norm η ηi S hS B hB |>.tsum_prod]
  simp_rw [signedWeight_norm,tsum_mul_left]
  rw [tsum_mul_right,coefficient_joint_mass η ηi S hS]

end

lemma signed_series_reindex (B : ℕ)
    (f : Index S→ℂ) (hs : Summable fun a=>‖signedWeight η ηi S B a*f a‖) :
    (∑'a : Index S,signedWeight η ηi S B a*f a) =
      ∑D : S.powerset,∑'H : SmoothIdeal S,∑'n : ℤ,
        coefficient η ηi S D.val H*(annularMass B n:ℂ)*f ((D,H),n) := by
  rw [hs.of_norm.tsum_prod,hs.of_norm.prod.tsum_prod,tsum_fintype]
  rfl

end

theorem signed_mass_subpower (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(S : HeckeIdeals),(∀P∈S,Prime P) →
      ∀(η ηi : Character)(B : ℕ),2≤B →
      Summable (‖signedWeight η ηi S B ·‖) ∧
      (∑'a : Index S,‖signedWeight η ηi S B a‖) ≤
        C*𝒩 (∏P∈S,P)^ε*(∑'n : ℤ,annularMass B n) := by
  obtain ⟨C,hC,hb⟩ := reflection_mass_subpower ε hε
  refine ⟨C,hC,?_⟩
  intro S hS η ηi B hB
  refine ⟨signedWeight_summable_norm η ηi S hS B hB,?_⟩
  rw [signedWeight_mass η ηi S hS B hB]
  exact mul_le_mul_of_nonneg_right (hb S hS η ηi).2 <| tsum_nonneg <| annularMass_nonneg B

def annularConstant : ℝ := 1 + ∑'n : ℤ,annularMass 2 n

lemma annularConstant_pos : 0<annularConstant := by
  have h : 0≤∑'n : ℤ,annularMass 2 n := tsum_nonneg <| annularMass_nonneg 2
  dsimp [annularConstant]
  linarith

lemma annularMass_total_le (B : ℕ) (hB : 2≤B) :
    (∑'n : ℤ,annularMass B n) ≤ annularConstant := by
  apply annularMass_summable B hB |>.tsum_le_tsum (annularMass_le_two B hB)
    (annularMass_summable 2 le_rfl) |>.trans
  dsimp [annularConstant]
  linarith

theorem uniform_signed_mass (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(S : HeckeIdeals),(∀P∈S,Prime P) →
      ∀(η ηi : Character)(B : ℕ),2≤B →
      Summable (‖signedWeight η ηi S B ·‖) ∧
      (∑'a : Index S,‖signedWeight η ηi S B a‖) ≤
        C*𝒩 (∏P∈S,P)^ε := by
  obtain ⟨C,hC,hb⟩ := signed_mass_subpower ε hε
  refine ⟨C*annularConstant,mul_pos hC annularConstant_pos,?_⟩
  intro S hS η ηi B hB
  refine ⟨hb S hS η ηi B hB |>.1,hb S hS η ηi B hB |>.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (annularMass_total_le B hB) (by positivity) |>.trans_eq <| by ring

section
variable {ι : Type*} [Fintype ι] {α : ι→Type*} (base : ∀i,α i)
include base

lemma sum_iSup_le_of_selection (g : ∀i,α i→ℝ) (E : ℝ)
    (hselection : ∀a : ∀i,α i,(∑i,g i (a i))≤E) :
    (∑i,⨆a,g i a)≤E := by
  let (i : ι) : Nonempty <| α i := ⟨base i⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε/((Fintype.card ι:ℝ)+1)
  have hδ : 0<δ := by dsimp [δ];positivity
  choose a ha using fun i => exists_lt_of_lt_ciSup
    <| show (⨆a,g i a)-δ < (⨆a,g i a) by linarith
  have hh : (∑i,⨆a,g i a) ≤ ∑i,(g i (a i)+δ) := by
    apply Finset.sum_le_sum
    intro i _
    linarith [ha i]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hh
  have he : ((Fintype.card ι:ℝ)+1)*δ=ε := by
    dsimp [δ]
    field_simp
  have hb := hselection a
  simp only [Finset.card_univ] at hh
  nlinarith

lemma selection_point_bound (f : ∀i,α i→ℂ) (E : ℝ)
    (hselection : ∀a : ∀i,α i,(∑i,‖f i <| a i‖^2)≤E) (i : ι) (a : α i) :
    ‖f i a‖^2≤E := by
  exact (by simpa using (Finset.single_le_sum (s:=Finset.univ)
    (f:=fun j=>‖f j <| Function.update base i a j‖^2)
    (fun j _=>sq_nonneg _) <| Finset.mem_univ i) : ‖f i a‖^2≤∑j,‖f j <| Function.update base i a j‖^2).trans
    <| hselection <| Function.update base i a

theorem weighted_selection_energy (w f : ∀i,α i→ℂ) (M E : ℝ) (_hM : 0≤M)
    (hs : ∀i,Summable (‖w i ·‖))
    (hm : ∀i,(∑'a,‖w i a‖)≤M)
    (hselection : ∀a : ∀i,α i,(∑i,‖f i <| a i‖^2)≤E) :
    (∀i,Summable fun a=>‖w i a*f i a‖) ∧
      (∑i,‖∑'a,w i a*f i a‖^2)≤M^2*E := by
  let v (i : ι) : ℝ := ⨆a,‖f i a‖^2
  have hbd (i : ι) : BddAbove (Set.range (‖f i ·‖^2)) :=
    ⟨E,by rintro _ ⟨a,rfl⟩;apply selection_point_bound <;> assumption⟩
  have hv (i : ι) (a : α i) : ‖f i a‖^2≤v i := le_ciSup (hbd i) a
  have hv0 (i : ι) : 0≤v i := sq_nonneg _ |>.trans <| hv i <| base i
  have hnorm (i : ι) (a : α i) : ‖f i a‖≤Real.sqrt (v i) :=
    Real.le_sqrt (norm_nonneg _) (hv0 i) |>.mpr <| hv i a
  have hw (i : ι) : Summable fun a=>‖w i a*f i a‖ := by
    apply hs i |>.mul_right (Real.sqrt <| v i) |>.of_nonneg_of_le fun _=>norm_nonneg _
    intro a
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hnorm i a) <| norm_nonneg _
  have hsum (i : ι) : ‖∑'a,w i a*f i a‖≤M*Real.sqrt (v i) := by
    apply norm_tsum_le_tsum_norm (hw i) |>.trans
    apply hw i |>.tsum_le_tsum (fun a=>by
      rw [norm_mul];bound)
      (hs i |>.mul_right <| Real.sqrt <| v i) |>.trans
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hm i) <| Real.sqrt_nonneg _
  refine ⟨hw,?_⟩
  calc
    _ ≤ M^2*∑i,v i :=
      le_of_le_of_eq (Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hsum i) 2) <| by simp only [mul_pow,Real.sq_sqrt <| hv0 _,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_iSup_le_of_selection base (fun i a=>‖f i a‖^2) E hselection) <| sq_nonneg M

end

section
variable (η ηi : Character) (S : HeckeIdeals) (hS : ∀P∈S,Prime P) (B : ℕ) (hB : 2≤B)
  (mask : Index S→ℂ) (hm : ∀a,‖mask a‖≤1)
include hS hB hm

lemma masked_signedWeight_summable_norm :
    Summable fun a=>‖mask a*signedWeight η ηi S B a‖ := by
  apply signedWeight_summable_norm η ηi S hS B hB |>.of_nonneg_of_le fun _=>norm_nonneg _
  intro a
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <| hm a

lemma masked_signedWeight_mass_le :
    (∑'a,‖mask a*signedWeight η ηi S B a‖)≤∑'a,‖signedWeight η ηi S B a‖ := by
  apply masked_signedWeight_summable_norm η ηi S hS B hB mask hm |>.tsum_le_tsum
    _ <| signedWeight_summable_norm η ηi S hS B hB
  intro a
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <| hm a

end

variable (ε : ℝ) (hε : 0<ε)
include hε

theorem actual_masked_reflection_energy :
    ∃C : ℝ,0<C ∧ ∀{ι : Type*} [Fintype ι],
      ∀(S : ι→HeckeIdeals),(∀i P,P∈S i → Prime P) →
      ∀(η ηi : ι→Character)(B : ι→ℕ),(∀i,2≤B i) →
      ∀(R E : ℝ),1≤R → (∀i,𝒩 (∏P∈S i,P)≤R) →
      ∀(mask f : ∀i,Index (S i)→ℂ),(∀i a,‖mask i a‖≤1) →
      (∀a : ∀i,Index <| S i,(∑i,‖f i <| a i‖^2)≤E) →
      (∀i,Summable fun a=>‖mask i a*signedWeight (η i) (ηi i) (S i) (B i) a*f i a‖) ∧
      (∑i,‖∑'a,mask i a*signedWeight (η i) (ηi i) (S i) (B i) a*f i a‖^2) ≤
        C*R^ε*E := by
  obtain ⟨C,hC,hb⟩ := uniform_signed_mass (ε/2) <| by positivity
  refine ⟨C^2,sq_pos_of_pos hC,?_⟩
  intro ι _ S hS η ηi B hB R E hR hcap mask f hmask hselection
  have hR0 : 0≤R := by linarith
  let M := C*R^(ε/2)
  have hM : 0≤M := by dsimp [M];positivity
  have hs (i : ι) := masked_signedWeight_summable_norm (η i) (ηi i) (S i)
    (hS i) (B i) (hB i) (mask i) <| hmask i
  have hm (i : ι) :
      (∑'a,‖mask i a*signedWeight (η i) (ηi i) (S i) (B i) a‖)≤M := by
    apply masked_signedWeight_mass_le (η i) (ηi i) (S i) (hS i) (B i) (hB i)
      (mask i) (hmask i) |>.trans
    apply hb (S i) (hS i) (η i) (ηi i) (B i) (hB i) |>.2.trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (hcap i) (by positivity : 0≤ε/2)) hC.le
  have hh := weighted_selection_energy (fun i=>baseIndex <| S i)
    (fun i a=>mask i a*signedWeight (η i) (ηi i) (S i) (B i) a) f M E hM hs hm hselection
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  have hr : (R^(ε/2))^2=R^ε := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hR0]
    congr 1
    ring
  rw [mul_pow,hr]

theorem actual_reflection_energy :
    ∃C : ℝ,0<C ∧ ∀{ι : Type*} [Fintype ι],
      ∀(S : ι→HeckeIdeals),(∀i P,P∈S i → Prime P) →
      ∀(η ηi : ι→Character)(B : ι→ℕ),(∀i,2≤B i) →
      ∀(R E : ℝ),1≤R → (∀i,𝒩 (∏P∈S i,P)≤R) →
      ∀f : ∀i,Index (S i)→ℂ,
      (∀a : ∀i,Index <| S i,(∑i,‖f i <| a i‖^2)≤E) →
      (∀i,Summable fun a=>‖signedWeight (η i) (ηi i) (S i) (B i) a*f i a‖) ∧
      (∑i,‖∑'a,signedWeight (η i) (ηi i) (S i) (B i) a*f i a‖^2)≤C*R^ε*E := by
  obtain ⟨C,hC,h⟩ := actual_masked_reflection_energy ε hε
  refine ⟨C,hC,?_⟩
  intro ι _ S hS η ηi B hB R E hR hcap f hselection
  simpa only [norm_one,one_mul] using
    h S hS η ηi B hB R E hR hcap (fun _ _=>1) f (by simp) hselection

end OAI.SevenEighths.CenteredMomentReflectionWeightedEnergy

namespace OAI.SevenEighths.CenteredMomentReflectionTailMass
open scoped Classical ContDiff
open HeckeFamily CenteredMomentReflectionDeletion CenteredMomentReflectionMass

lemma subset_norm_le (S D : HeckeIdeals) (hS : ∀P∈S,Prime P) (hD : D⊆S) :
    𝒩 (∏P∈D,P)≤𝒩 (∏P∈S,P) := by
  exact_mod_cast Nat.le_of_dvd
    (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| subset_product_nonzero S hS)
    <| map_dvd Ideal.absNorm <| Finset.prod_dvd_prod_of_subset D S (fun P=>P) hD

lemma restoration_norm_one (S : HeckeIdeals) (H : SmoothIdeal S) : 1≤norm H.val := by
  unfold CenteredMomentReflectionDeletion.norm
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr H.val.property)

lemma dual_scale_bounds (S D : HeckeIdeals) (hS : ∀P∈S,Prime P) (hD : D⊆S)
    (H : SmoothIdeal S) (Q X U : ℝ) (hQ : 0<Q) (hX : 0<X)
    (hcap : Q*𝒩 (∏P∈S,P)≤U*X) :
    0<Q*𝒩 (∏P∈D,P)/(X*norm H.val) ∧
    Q*𝒩 (∏P∈D,P)/(X*norm H.val)≤U := by
  have hd := subset_product_norm_pos D fun P hP=>hS P <| hD hP
  have hh := norm_pos H.val
  refine ⟨by positivity,?_⟩
  exact le_trans
    (div_le_div_of_nonneg_left (by positivity) hX
        <| by nlinarith [restoration_norm_one S H])
    <| le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (subset_norm_le S D hS hD) hQ.le) hX.le) <| div_le_iff₀ hX |>.mpr hcap

theorem coefficient_column_bound (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(S : HeckeIdeals)(_hS : ∀P∈S,Prime P)
      (η ηi : Character)(f : HeckeIdeals→SmoothIdeal S→ℂ)(B : ℝ),0≤B →
      (∀D∈S.powerset,∀H,‖f D H‖≤B) →
      (∀D∈S.powerset,Summable (fun H=>coefficient η ηi S D H*f D H)) ∧
      ‖∑D∈S.powerset,∑'H : SmoothIdeal S,coefficient η ηi S D H*f D H‖≤
        C*𝒩 (∏P∈S,P)^ε*B := by
  obtain ⟨C,hC,hbound⟩ := reflection_mass_subpower ε hε
  refine ⟨C,hC,?_⟩
  intro S hS η ηi f B hB hf
  have hs (D : HeckeIdeals) (hD : D∈S.powerset) :
      Summable fun H : SmoothIdeal S=>‖coefficient η ηi S D H*f D H‖ := by
    apply coefficient_summable_norm η ηi S hS D (Finset.mem_powerset.mp hD) |>.mul_right B |>.of_nonneg_of_le
      fun _=>norm_nonneg _
    intro H
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf D hD H) <| norm_nonneg _
  refine ⟨fun D hD=>hs D hD |>.of_norm,?_⟩
  calc
    _ ≤ ∑D∈S.powerset,(∑'H : SmoothIdeal S,‖coefficient η ηi S D H‖)*B :=
      le_trans (norm_sum_le _ _ |>.trans <| Finset.sum_le_sum fun D hD=>norm_tsum_le_tsum_norm <| hs D hD) <| by
      apply Finset.sum_le_sum
      intro D hD
      rw [←tsum_mul_right]
      apply hs D hD |>.tsum_le_tsum _
        <| coefficient_summable_norm η ηi S hS D (Finset.mem_powerset.mp hD) |>.mul_right B
      intro H
      rw [norm_mul]
      bound
    _≤_ := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hbound S hS η ηi).2 hB

end OAI.SevenEighths.CenteredMomentReflectionTailMass
