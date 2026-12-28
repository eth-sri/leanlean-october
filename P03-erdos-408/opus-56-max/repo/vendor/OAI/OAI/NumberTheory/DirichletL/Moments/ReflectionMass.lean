module

public import OAI.NumberTheory.DirichletL.Moments.ReflectionDeletion

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentReflectionMass

open CenteredMomentReflectionDeletion HeckeFamily UniqueFactorizationMonoid

section
variable (I : Ideal O)

def weight  := (Real.sqrt I.absNorm)⁻¹

lemma weight_nonneg : 0 ≤ weight I := by unfold weight; positivity

lemma weight_mul (J) : weight (I*J) = weight I * weight J := by
  simp only [weight, map_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv_rev]
  ring

end

lemma weight_one : weight 1 = 1 := by simp [weight]

lemma weight_pow (I : Ideal O) (n : ℕ) : weight (I^n) = weight I ^ n := by
  induction n with
  | zero => simpa  using weight_one
  | succ n ih => rw [pow_succ,weight_mul,ih,pow_succ]

lemma weight_prod (S) (f : Ideal O → Ideal O) :
    weight (∏ P ∈ S,f P) = ∏ P ∈ S,weight (f P) := by
  induction S using Finset.induction_on with
  | empty => simpa  using weight_one
  | @insert P S h ih => simp only [Finset.prod_insert h,weight_mul,ih]

lemma prime_weight_lt_one (P) (hP : Prime P) : weight P < 1 := inv_lt_one_of_one_lt₀ (by
      rw [Real.lt_sqrt (by norm_num)]
      simpa using by
          have hh : 2 ≤ P.absNorm := SmoothMobiusCorrection.prime_norm_two_le ⟨P,hP⟩
          exact_mod_cast by omega)

section
variable (S : Finset (Ideal O))

section
variable (I : SmoothIdeal S)

def exponents (P : S)  :=
  (normalizedFactors I.val.val).count P.val

lemma reconstruct_exponents :
    ∏ P : S,P.val ^ exponents S I P = I.val.val := by
  simp only [exponents]
  rw [Finset.prod_coe_sort S (fun P => P ^ (normalizedFactors I.val.val).count P)]
  exact (Finset.prod_multiset_count_of_subset (normalizedFactors I.val.val) S I.property).symm.trans
    (Ideal.prod_normalizedFactors_eq_self I.val.property)

end

lemma exponents_injective : Function.Injective (exponents S) := by
  intro I J h
  apply Subtype.ext
  apply Subtype.ext
  rw [← reconstruct_exponents S I,← reconstruct_exponents S J,h]

lemma weight_exponents (I) :
    weight I.val.val = ∏ P : S,weight P.val ^ exponents S I P := by
  conv_lhs => rw [← reconstruct_exponents S I]
  simp only [exponents]
  rw [Finset.prod_coe_sort S (fun P => P ^ (normalizedFactors I.val.val).count P),
    Finset.prod_coe_sort S (fun P => weight P ^ (normalizedFactors I.val.val).count P), weight_prod]
  simp only [weight_pow]

end

lemma hasSum_geometric_pi {α } [Fintype α] (r : α → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hr1 : ∀ a, r a < 1) :
    HasSum (fun n : α → ℕ => ∏ a,r a ^ n a) (∏ a,(1-r a)⁻¹) := by
  classical
  apply Fintype.induction_empty_option (P := fun β _ => ∀ (r : β → ℝ),
    (∀ a, 0 ≤ r a) → (∀ a, r a < 1) →
    HasSum (fun n : β → ℕ => ∏ a,r a ^ n a) (∏ a,(1-r a)⁻¹)) ?_ ?_ ?_ α r hr hr1
  · intro α β _ e ih r hr hr1
    let : Fintype α := Fintype.ofEquiv β e.symm
    let E : (β → ℕ) ≃ (α → ℕ) := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
    convert E.hasSum_iff.mpr (ih (r ∘ e) (fun a => hr (e a)) (fun a => hr1 (e a))) using 1
    · funext n
      exact (e.prod_comp (fun b => r b ^ n b)).symm
    · exact (e.prod_comp (fun b => (1-r b)⁻¹)).symm
  · simp
  · intro α _ ih r hr hr1
    have h0 := hasSum_geometric_of_lt_one (hr none) (hr1 none)
    have ht := ih (fun a => r (some a)) (fun a => hr (some a)) (fun a => hr1 (some a))
    simpa only [Function.comp_def, Fintype.prod_option, Equiv.piOptionEquivProd_apply] using (Equiv.piOptionEquivProd (β := fun _ : Option α => ℕ)).hasSum_iff.mpr (h0.mul ht (h0.summable.mul_of_nonneg ht.summable (fun n => pow_nonneg (hr none) n)
              (fun n => Finset.prod_nonneg (fun a _ => pow_nonneg (hr (some a)) (n a)))))

section
variable (S : Finset (Ideal O))

lemma smooth_summable (hS : ∀ P ∈ S,Prime P) :
    Summable (fun I : SmoothIdeal S => weight I.val.val) := (((hasSum_geometric_pi (fun P : S => weight P.val)
        (fun P => weight_nonneg P.val) (fun P => prime_weight_lt_one P.val (hS P.val P.property))).summable).comp_injective (exponents_injective S)).congr (fun I => (weight_exponents S I).symm)

lemma deletion_mass :
    ∑ D ∈ S.powerset, weight (∏ P ∈ D,P) = ∏ P ∈ S,(1+weight P) := by
  simp_rw [weight_prod]
  exact (Finset.prod_one_add S).symm

end

section
variable (P : Ideal O)

def localMass  := (1+weight P)/(1-weight P)

section
variable (hP : Prime P)
include hP

lemma localMass_nonneg : 0 ≤ localMass P := div_nonneg (by linarith [weight_nonneg P]) (sub_pos.mpr (prime_weight_lt_one P hP)).le

lemma localMass_le_seven : localMass P ≤ 7 := by
  apply (div_le_iff₀ (sub_pos.mpr (prime_weight_lt_one P hP))).mpr
  linarith [show weight P ≤ 3/4 by
      have hn : (2:ℝ) ≤ P.absNorm := by
        exact_mod_cast (SmoothMobiusCorrection.prime_norm_two_le ⟨P,hP⟩ : 2 ≤ P.absNorm)
      have hs : 4/3 ≤ Real.sqrt (P.absNorm : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        nlinarith
      rw [weight,inv_eq_one_div,div_le_iff₀ (by linarith)]
      nlinarith]

lemma localMass_le_three (hn : (4:ℝ) ≤ P.absNorm) :
    localMass P ≤ 3 := by
  have hs : 2 ≤ Real.sqrt P.absNorm := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hw : weight P ≤ 1/2 := by
    rw [weight,inv_eq_one_div,div_le_iff₀ (by linarith)]
    linarith
  apply (div_le_iff₀ (sub_pos.mpr (prime_weight_lt_one P hP))).mpr
  linarith

end

end

theorem euler_mass_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Ideal O)) (_hS : ∀ P ∈ S,Prime P),
      ∏ P ∈ S,localMass P ≤ C * (Ideal.absNorm (∏ P ∈ S,P) : ℝ)^ε := by
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hε).eventually (Filter.eventually_ge_atTop (3:ℝ)))
  let K : ℕ := ⌈max 4 B⌉₊
  let smallIdeals := ConcretePrimeRowBridge.idealsUpTo K
  have hK : max 4 B ≤ (K:ℝ) := Nat.le_ceil _
  refine ⟨7^smallIdeals.card,by positivity,?_⟩
  intro S hS
  have hpoint (P : Ideal O) (hP : P ∈ S) :
      localMass P ≤ (if P ∈ smallIdeals then 7 else 1)*(P.absNorm:ℝ)^ε := by
    have hn : (1:ℝ) ≤ P.absNorm := by
      have hh : 2 ≤ P.absNorm := SmoothMobiusCorrection.prime_norm_two_le ⟨P,hS P hP⟩
      exact_mod_cast (by omega : 1 ≤ P.absNorm)
    have he : 1 ≤ (P.absNorm:ℝ)^ε := Real.one_le_rpow hn hε.le
    by_cases hp : P ∈ smallIdeals
    · simp only [ite_eq_left hp]
      grind [localMass_le_seven]
    · have hpk : (K:ℝ) < P.absNorm := by
        exact_mod_cast Nat.lt_of_not_ge (by
            intro h
            apply hp
            exact ConcretePrimeRowBridge.mem_idealsUpTo.mpr ⟨by exact_mod_cast hn,h⟩)
      have h4 : (4:ℝ) ≤ P.absNorm := by grind
      have hb : B ≤ (P.absNorm:ℝ) := by grind
      simp only [ite_eq_right hp,one_mul]
      grind [localMass_le_three]
  calc
    _ ≤ _ :=
      Finset.prod_le_prod₀ (fun P hP => localMass_nonneg P (hS P hP)) hpoint
    _ = 7^(S.filter (· ∈ smallIdeals)).card * Ideal.absNorm (∏ P ∈ S,P) ^ε := by
      rw [Finset.prod_mul_distrib,← Finset.prod_filter]
      simp only [Finset.prod_const,Real.finsetProd_rpow S _ (fun _ _ => Nat.cast_nonneg _) ε,
        map_prod,Nat.cast_prod]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.card_le_card (fun P hP => (Finset.mem_filter.mp hP).2))) (Real.rpow_nonneg (by positivity) _)

section
variable (η ηi : Character) (S : Finset (Ideal O))

section
variable (D : Finset (Ideal O))

def coefficient (H : SmoothIdeal S)  :=
  moebius (∏ P ∈ D,P) * idealCoeff η (∏ P ∈ D,P) * idealCoeff ηi H.val.val /
    Real.sqrt (Ideal.absNorm (∏ P ∈ D,P) * norm H.val)

lemma coefficient_norm_le (hD : ∀ P ∈ D,Prime P) (H) :
    ‖coefficient η ηi S D H‖ ≤ weight (∏ P ∈ D,P) * weight H.val.val := by
  rw [coefficient,subset_product_moebius D hD]
  simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_div_of_nonneg_right ((mul_le_mul (idealCoeff_norm_le_one η _) (idealCoeff_norm_le_one ηi _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) (Real.sqrt_nonneg _)).trans_eq
  simp only [CenteredMomentReflectionDeletion.norm,weight,Real.sqrt_mul (Nat.cast_nonneg _),one_div,mul_inv_rev]
  ring

end

lemma coefficient_summable_norm
    (hS : ∀ P ∈ S,Prime P) (D) (hD : D ⊆ S) :
    Summable (fun H => ‖coefficient η ηi S D H‖) := by
  apply ((smooth_summable S hS).mul_left (weight (∏ P ∈ D,P))).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  grind [coefficient_norm_le]

end

theorem reflection_mass_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Ideal O)) (_hS : ∀ P ∈ S,Prime P)
      (η ηi : Character),
      Summable (fun H : SmoothIdeal S => ∑ D ∈ S.powerset,‖coefficient η ηi S D H‖) ∧
      ∑ D ∈ S.powerset, ∑' H : SmoothIdeal S, ‖coefficient η ηi S D H‖ ≤
        C * (Ideal.absNorm (∏ P ∈ S,P):ℝ)^ε := by
  obtain ⟨C,hC,hbound⟩ := euler_mass_subpower ε hε
  exact ⟨C,hC,fun S hS η ηi => ⟨summable_sum (fun D hD => coefficient_summable_norm η ηi S hS D (Finset.mem_powerset.mp hD)),
    (show ∑ D ∈ S.powerset, ∑' H : SmoothIdeal S, ‖coefficient η ηi S D H‖ ≤ ∏ P ∈ S,localMass P by
        have hD (D : Finset (Ideal O)) (hD : D ∈ S.powerset) :
            ∑' H : SmoothIdeal S, ‖coefficient η ηi S D H‖ ≤
              weight (∏ P ∈ D,P) * ∏ P ∈ S,(1-weight P)⁻¹ := by
          have hsub := Finset.mem_powerset.mp hD
          apply ((coefficient_summable_norm η ηi S hS D hsub).tsum_le_tsum
            (coefficient_norm_le η ηi S D (fun P hP => hS P (hsub hP)))
            ((smooth_summable S hS).mul_left (weight (∏ P ∈ D,P)))).trans
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (by
              have hh := hasSum_geometric_pi (fun P : S => weight P.val)
                (fun P => weight_nonneg P.val) (fun P => prime_weight_lt_one P.val (hS P.val P.property))
              have h := Summable.tsum_le_tsum_of_inj (exponents S) (exponents_injective S)
                (fun n _ => Finset.prod_nonneg (fun P _ => pow_nonneg (weight_nonneg P.val) (n P)))
                (fun I => (weight_exponents S I).le) (smooth_summable S hS) hh.summable
              rwa [hh.tsum_eq,Finset.prod_coe_sort S (fun P => (1-weight P)⁻¹)] at h) (weight_nonneg _)
        apply (Finset.sum_le_sum hD).trans_eq
        rw [← Finset.sum_mul,deletion_mass,← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro P _
        exact (div_eq_mul_inv _ _).symm).trans (hbound S hS)⟩⟩

def unitSmooth (S : Finset (Ideal O)) : SmoothIdeal S :=
  ⟨⟨1,one_ne_zero⟩,by
    change (normalizedFactors (1 : Ideal O)).toFinset ⊆ S
    rw [normalizedFactors_one]
    exact Finset.empty_subset _⟩
