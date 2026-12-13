module

public import OAI.NumberTheory.DirichletL.Moments.Partition
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalPair

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentPartitionNorm
open scoped Classical
open CenteredMomentPartition CanonicalQuadraticSieve
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (p : ι → Eis)

def commonIdeal (c d : ι → ℕ) : EisIdeal :=
  ∏ i, ⟮p i⟯ ^ min (c i) (d i)

def unitIdeal (U : Finset ι) : EisIdeal := ∏ i ∈ U, ⟮p i⟯

section
variable (hp : ∀ i, Supported ⟮p i⟯)
include hp

omit [DecidableEq ι] in
theorem commonIdeal_norm_pos
    (c d : ι → ℕ) : 0 < 𝒩 (commonIdeal p c d) := by
  simp only [commonIdeal, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  apply Finset.prod_pos
  intro i hi
  apply pow_pos
  exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1

omit [Fintype ι] [DecidableEq ι] in
theorem unitIdeal_norm_pos
    (U : Finset ι) : 0 < 𝒩 (unitIdeal p U) := by
  simp only [unitIdeal, map_prod, Nat.cast_prod]
  apply Finset.prod_pos
  intro i hi
  exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1

end

variable (hp : ∀ i, Supported ⟮p i⟯) (c d : ι → ℕ) (hc : ∀ i, 1 ≤ c i)
  (hd : ∀ i, 1 ≤ d i) (U : Finset ι)
include hc hd

theorem partitionNormalizer_mul_unit_norm :
    partitionNormalizer p c d U * 𝒩 (unitIdeal p U) =
      𝒩 (commonIdeal p c d) := by
  simp only [unitIdeal, commonIdeal, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  rw [show (∏ i ∈ U, 𝒩 ⟮p i⟯) =
      ∏ i, if i ∈ U then 𝒩 ⟮p i⟯ else 1 by simp, partitionNormalizer, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hmem : i ∈ U
  · simp only [ite_eq_left hmem]
    rw [← pow_succ, Nat.sub_add_cancel <| le_min (hc i) <| hd i]
  · simp [*]

include hp in
theorem partitionNormalizer_eq_norm_ratio :
    partitionNormalizer p c d U =
      𝒩 (commonIdeal p c d) / Ideal.absNorm (unitIdeal p U) := by
  apply eq_div_iff (unitIdeal_norm_pos p hp U).ne' |>.mpr
  exact partitionNormalizer_mul_unit_norm p c d hc hd U

end OAI.SevenEighths.CenteredMomentPartitionNorm

namespace OAI.SevenEighths.CenteredMomentForcing
open scoped Classical
open UniqueFactorizationMonoid CenteredExceptionalCount
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (P : ι → EisIdeal) (c d : ι → ℕ) (V : Finset ι)

def movingIdeal : EisIdeal :=
  (∏ i, P i ^ min (c i) (d i)) * ∏ i ∈ V, P i

def forcingSet : Finset ι :=
  V.filter fun i => c i = 1 ∧ d i = 1

end

def forcingIdeal (P : ι → EisIdeal) (c d : ι → ℕ) (V : Finset ι) : EisIdeal :=
  ∏ i ∈ forcingSet c d V, P i

omit [Fintype ι] in
theorem valuation_product (S : Finset ι) (I : ι → EisIdeal)
    (hI : ∀ i ∈ S, I i ≠ 0) (Q : EisIdeal) :
    valuation (∏ i ∈ S, I i) Q = ∑ i ∈ S, valuation (I i) Q := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty,valuation,normalizedFactors_one,Multiset.count_zero]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      valuation_mul _ _ _ (hI i <| Finset.mem_insert_self _ _)
        <| Finset.prod_ne_zero_iff.mpr fun j hj => hI j <| Finset.mem_insert_of_mem hj,
      ih fun j hj => hI j <| Finset.mem_insert_of_mem hj]

theorem valuation_prime (P Q : EisIdeal) (hP : Prime P) :
    valuation P Q = if P = Q then 1 else 0 := by
  have hf : normalizedFactors P = {P} := by
    simpa using (normalizedFactors_prod_of_prime (m := ({P} : Multiset EisIdeal))
      <| by simp [*])
  simp only [valuation,hf,Multiset.count_singleton]
  simp only [eq_comm]

section
variable (P : ι → EisIdeal) (hp : ∀ i, Prime <| P i)
include hp

omit [Fintype ι] in
theorem valuation_prime_product
    (hinj : Function.Injective P) (S : Finset ι) (i : ι) :
    valuation (∏ j ∈ S, P j) (P i) = if i ∈ S then 1 else 0 := by
  rw [valuation_product S P fun j _ => hp j |>.ne_zero]
  simp only [valuation_prime _ _ <| hp _, hinj.eq_iff]
  simp

theorem valuation_prime_power_product
    (hinj : Function.Injective P) (n : ι → ℕ) (i : ι) :
    valuation (∏ j, P j ^ n j) (P i) = n i := by
  rw [valuation_product Finset.univ _ fun j _ => pow_ne_zero _ (hp j).ne_zero]
  simp only [valuation_pow,valuation_prime _ _ <| hp _,hinj.eq_iff,mul_ite,mul_one,mul_zero]
  simp

omit [DecidableEq ι] in
theorem movingIdeal_ne_zero
    (c d : ι → ℕ) (V : Finset ι) : movingIdeal P c d V ≠ 0 := by
  unfold movingIdeal
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hp i).ne_zero)
    <| Finset.prod_ne_zero_iff.mpr fun i _ => hp i |>.ne_zero

section
variable (hinj : Function.Injective P) (c d : ι → ℕ) (V : Finset ι)
include hinj

theorem movingIdeal_valuation (i : ι) :
    valuation (movingIdeal P c d V) (P i) = min (c i) (d i) + if i ∈ V then 1 else 0 := by
  rw [movingIdeal,valuation_mul _ _ _
    (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hp i).ne_zero)
    <| Finset.prod_ne_zero_iff.mpr fun i _ => hp i |>.ne_zero,
    valuation_prime_power_product P hp hinj, valuation_prime_product P hp hinj]

theorem forcing_valuation_two
    (i : ι) (hi : i ∈ forcingSet c d V) : valuation (movingIdeal P c d V) (P i) = 2 := by
  obtain ⟨hiV,hc,hd⟩ := Finset.mem_filter.mp hi
  rw [movingIdeal_valuation P hp hinj c d V i,hc,hd,ite_eq_left hiV]
  norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem forcingIdeal_squarefree :
    Squarefree <| forcingIdeal P c d V := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i hi j hj hij
    let := Ideal.isPrime_of_prime (hp i) |>.isMaximal (hp i).ne_zero
    let := Ideal.isPrime_of_prime (hp j) |>.isMaximal (hp j).ne_zero
    exact Ideal.isCoprime_of_isMaximal (hinj.ne hij) |>.isRelPrime
  · intro i hi
    exact hp i |>.squarefree

end

omit [Fintype ι] [DecidableEq ι] in
theorem forcing_prime_mem (c d : ι → ℕ) (V : Finset ι) (Q : EisIdeal)
    (hQ : Q ∈ normalizedFactors (forcingIdeal P c d V)) :
    ∃ i ∈ forcingSet c d V, Q = P i := by
  rw [show normalizedFactors (forcingIdeal P c d V) =
      (forcingSet c d V).val.map P by
    apply normalizedFactors_prod_of_prime
    intro R hR
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hR
    exact hp i] at hQ
  obtain ⟨i,hi,hPi⟩ := Multiset.mem_map.mp hQ
  exact ⟨i,hi,hPi.symm⟩

end

variable (p : ι → Eis) (c d : ι → ℕ) (V : Finset ι)

def movingElement : Eis :=
  (∏ i, p i ^ min (c i) (d i)) * ∏ i ∈ V, p i

omit [DecidableEq ι] in
theorem movingElement_span :
    ⟮movingElement p c d V⟯ = movingIdeal (spans p) c d V := by
  simp only [movingElement,movingIdeal,Ideal.span_singleton_pow,
    Ideal.prod_span_singleton,Ideal.span_singleton_mul_span_singleton]

end OAI.SevenEighths.CenteredMomentForcing

namespace OAI.SevenEighths.CenteredMomentSecondLedger
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentSupportedCorrelation CenteredMomentUnequal
open CenteredMomentPartition CenteredMomentProductCRT ConcretePrimeRowBridge

theorem nonzero_unequal_min_six (p : Eis) [⟮p⟯.IsMaximal]
    (hp : Supported ⟮p⟯) (hg : goodLambda ∉ ⟮p⟯)
    (hchar : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
    (c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) (hcd : c ≠ d) (k : Eis)
    (hne : actualCorrelation (p^c) (p^d) (supported_power p hp c) (supported_power p hp d)
      (p^min c d*k) ≠ 0) : 6 ∣ min c d := by
  by_contra h6
  rcases lt_or_gt_of_ne hcd with hlt | hgt
  · have hz := unequal_prime_power_zero_of_not_six p hp hg hchar hc
      (show 1 ≤ d-c by omega) (by omega) <| -k
    have hn := norm_ne_zero_iff.mpr hne
    rw [actualCorrelation_norm_swap] at hn
    have hz' : actualCorrelation (p^d) (p^c) (supported_power p hp d) (supported_power p hp c)
        (-(p^min c d*k)) = 0 := by
      simpa only [← pow_add,Nat.add_sub_of_le hlt.le,min_eq_left hlt.le,mul_neg] using hz
    exact hn <| by rw [hz',norm_zero]
  · have hz := unequal_prime_power_zero_of_not_six p hp hg hchar hd
      (show 1 ≤ c-d by omega) (by omega) k
    exact hne <| by simpa only [← pow_add,Nat.add_sub_of_le hgt.le,min_eq_right hgt.le] using hz

def localSaving (c d : ℕ) (nonunit : Prop) : ℝ :=
  (c+d : ℝ) - 5*(min c d : ℝ)/6 - 1 +
    (if c=d ∧ ¬6∣c ∧ ¬nonunit then 1 else 0) +
    (if c=d ∧ ¬6∣c ∧ nonunit then 1/6 else 0) +
    (if c=d ∧ c=1 ∧ nonunit then 1/3 else 0)

theorem localSaving_lower (c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (huneq : c ≠ d → 6 ∣ min c d) (nonunit : Prop) :
    ((c:ℝ)+d)/3 ≤ localSaving c d nonunit := by
  by_cases hcd : c=d
  · subst d
    by_cases h6 : 6∣c
    · have hc6 := Nat.le_of_dvd (by omega) h6
      simp only [localSaving,min_self,h6,not_true_eq_false,false_and,and_false,
        ite_false,show c ≠ 1 by omega,add_zero]
      have hcr : (6:ℝ) ≤ c := by exact_mod_cast hc6
      linarith
    · by_cases hu : nonunit
      · by_cases hc1 : c=1
        · subst c
          norm_num [localSaving,hu]
        · have hc2 : 2 ≤ c := by omega
          simp only [localSaving,min_self,h6,not_false_eq_true,hu,not_true_eq_false,
            and_self,and_false,false_and,ite_false,ite_true,hc1,add_zero]
          have hcr : (2:ℝ) ≤ c := by exact_mod_cast hc2
          linarith
      · simp only [localSaving,min_self,h6,not_false_eq_true,hu,and_false,
          and_true,ite_false,ite_true,add_zero]
        linarith
  · have hmr : (6:ℝ) ≤ min c d := by exact_mod_cast (Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one <| le_min hc hd) <| huneq hcd)
    have hmc : ((min c d : ℕ) : ℝ) ≤ c := by exact_mod_cast min_le_left c d
    have hmd : ((min c d : ℕ) : ℝ) ≤ d := by exact_mod_cast min_le_right c d
    simp only [Nat.cast_min] at hmr hmc hmd
    simp only [localSaving,hcd,false_and,ite_false,add_zero]
    linarith

theorem actual_localSaving_lower (p : Eis) [⟮p⟯.IsMaximal]
    (hp : Supported ⟮p⟯) (hg : goodLambda ∉ ⟮p⟯)
    (hchar : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
    (c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) (k : Eis)
    (hne : actualCorrelation (p^c) (p^d) (supported_power p hp c) (supported_power p hp d)
      (p^min c d*k) ≠ 0) :
    ((c:ℝ)+d)/3 ≤ localSaving c d (p ∣ k) :=
  localSaving_lower c d hc hd (nonzero_unequal_min_six p hp hg hchar c d hc hd · k hne) _

section Global
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (p : ι → Eis)

theorem local_nonzero_of_global [MaximalSpans p]
    (hp : ∀ i, Supported ⟮p i⟯)
    (hcop : Pairwise <| Function.onFun IsCoprime p) (c d : ι → ℕ) (w : Eis)
    (hne : actualCorrelation (∏ i, p i^c i) (∏ i, p i^d i)
      (supported_product _ fun i => supported_power (p i) (hp i) <| c i)
      (supported_product _ fun i => supported_power (p i) (hp i) <| d i)
      ((∏ i, p i^min (c i) (d i))*w) ≠ 0) (i : ι) :
    actualCorrelation (p i^c i) (p i^d i) (supported_power (p i) (hp i) <| c i)
      (supported_power (p i) (hp i) <| d i)
      (p i^min (c i) (d i)*dividedFrequency p c d w i) ≠ 0 := by
  have hca : Pairwise <| Function.onFun IsCoprime fun i => ⟮p i^c i⟯ := fun i j hij => Ideal.isCoprime_span_singleton_iff _ _ |>.mpr (hcop hij).pow
  have hcb : Pairwise <| Function.onFun IsCoprime fun i => ⟮p i^d i⟯ := fun i j hij => Ideal.isCoprime_span_singleton_iff _ _ |>.mpr (hcop hij).pow
  have hcab : Pairwise <| Function.onFun IsCoprime fun i => ⟮p i^c i*p i^d i⟯ := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [← pow_add,← pow_add]
    exact Ideal.isCoprime_span_singleton_iff _ _ |>.mpr (hcop hij).pow
  have hn := norm_ne_zero_iff.mpr hne
  rw [actualCorrelation_product_norm (fun i => p i^c i) (fun i => p i^d i)
    (fun i => supported_power (p i) (hp i) <| c i)
    (fun i => supported_power (p i) (hp i) <| d i)
    (supported_product _ fun i => supported_power (p i) (hp i) <| c i)
    (supported_product _ fun i => supported_power (p i) (hp i) <| d i) hca hcb hcab] at hn
  have hi := Finset.prod_ne_zero_iff.mp hn i <| Finset.mem_univ i
  rw [commonFrequency_factor p c d w i] at hi
  exact norm_ne_zero_iff.mp hi

omit [DecidableEq ι] in
theorem log_norm_power_product (hp : ∀ i, Supported ⟮p i⟯)
    (c : ι → ℕ) (Z : ℝ) :
    Real.logb Z 𝒩 (∏ i, ⟮p i⟯^c i) =
      ∑ i, (c i : ℝ)*Real.logb Z 𝒩 ⟮p i⟯ := by
  simp only [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow]
  rw [Real.logb_prod _ _ fun i _ => pow_ne_zero _ <| Nat.cast_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1]
  simp only [Real.logb_pow]

section
variable (c d : ι → ℕ) (w : Eis)

def secondSaving (Z : ℝ) : ℝ :=
  ∑ i, Real.logb Z 𝒩 ⟮p i⟯ *
    localSaving (c i) (d i) (p i ∣ dividedFrequency p c d w i)

def actualUnitSet : Finset ι :=
  Finset.univ.filter fun i => c i=d i ∧ ¬6∣c i ∧ ¬p i∣dividedFrequency p c d w i

def actualNonunitSet : Finset ι :=
  Finset.univ.filter fun i => c i=d i ∧ ¬6∣c i ∧ p i∣dividedFrequency p c d w i

end

section
variable (hp : ∀ i, Supported ⟮p i⟯)
include hp

omit [Fintype ι] [DecidableEq ι] in
theorem log_norm_radical (S : Finset ι) (Z : ℝ) :
    Real.logb Z 𝒩 (∏ i ∈ S, ⟮p i⟯) =
      ∑ i ∈ S, Real.logb Z 𝒩 ⟮p i⟯ := by
  simp only [map_prod,Nat.cast_prod]
  exact Real.logb_prod _ _ fun i _ => Nat.cast_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1

theorem secondSaving_eq_norm_ledger (c d : ι → ℕ) (w : Eis) (Z : ℝ) :
    secondSaving p c d w Z =
      Real.logb Z 𝒩 (∏ i, ⟮p i⟯^c i) +
      Real.logb Z 𝒩 (∏ i, ⟮p i⟯^d i) -
      5*Real.logb Z 𝒩 (CenteredMomentPartitionNorm.commonIdeal p c d)/6 -
      Real.logb Z 𝒩 (∏ i, ⟮p i⟯) +
      Real.logb Z 𝒩 (CenteredMomentPartitionNorm.unitIdeal p <| actualUnitSet p c d w) +
      Real.logb Z 𝒩 (CenteredMomentPartitionNorm.unitIdeal p <| actualNonunitSet p c d w)/6 +
      Real.logb Z 𝒩 (CenteredMomentForcing.forcingIdeal
        (spans p) c d <| actualNonunitSet p c d w)/3 := by
  rw [log_norm_power_product p hp c,log_norm_power_product p hp d]
  simp only [CenteredMomentPartitionNorm.commonIdeal,CenteredMomentPartitionNorm.unitIdeal,
    CenteredMomentForcing.forcingIdeal]
  rw [log_norm_power_product p hp,log_norm_radical p hp,log_norm_radical p hp,
    log_norm_radical p hp,log_norm_radical p hp]
  simp only [actualUnitSet,actualNonunitSet,CenteredMomentForcing.forcingSet,
    Finset.filter_filter,Finset.sum_filter,]
  unfold secondSaving
  have hf (i : ι) :
      (if (c i=d i ∧ ¬6∣c i ∧ p i∣dividedFrequency p c d w i) ∧ c i=1 ∧ d i=1
       then Real.logb Z 𝒩 ⟮p i⟯ else 0) =
      (if c i=d i ∧ c i=1 ∧ p i∣dividedFrequency p c d w i
       then Real.logb Z 𝒩 ⟮p i⟯ else 0) := by
    have he : (c i=d i ∧ ¬6∣c i ∧ p i∣dividedFrequency p c d w i) ∧ c i=1 ∧ d i=1 ↔
        c i=d i ∧ c i=1 ∧ p i∣dividedFrequency p c d w i := by
      constructor
      · simp_all
      · simp_all
    simp only [he]
  simp_rw [hf]
  rw [show (∑ i, (c i:ℝ)*Real.logb Z 𝒩 ⟮p i⟯) +
      (∑ i, (d i:ℝ)*Real.logb Z 𝒩 ⟮p i⟯) =
      ∑ i, ((c i:ℝ)+(d i:ℝ))*Real.logb Z 𝒩 ⟮p i⟯ by
      simp only [add_mul,Finset.sum_add_distrib]]
  simp only [Finset.mul_sum,Finset.sum_div]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [localSaving,Nat.cast_min]
  split_ifs <;> ring

end

theorem actual_secondSaving_lower [MaximalSpans p]
    (hp : ∀ i, Supported ⟮p i⟯) (hg : ∀ i, goodLambda ∉ ⟮p i⟯)
    (hchar : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2)
    (hcop : Pairwise <| Function.onFun IsCoprime p) (c d : ι → ℕ)
    (hc : ∀ i, 1 ≤ c i) (hd : ∀ i, 1 ≤ d i) (w : Eis) (Z : ℝ) (hZ : 1 < Z)
    (hne : actualCorrelation (∏ i, p i^c i) (∏ i, p i^d i)
      (supported_product _ fun i => supported_power (p i) (hp i) <| c i)
      (supported_product _ fun i => supported_power (p i) (hp i) <| d i)
      ((∏ i, p i^min (c i) (d i))*w) ≠ 0) :
    (Real.logb Z 𝒩 (∏ i, ⟮p i⟯^c i) +
      Real.logb Z 𝒩 (∏ i, ⟮p i⟯^d i))/3 ≤ secondSaving p c d w Z := by
  calc
    _ = ∑ i, Real.logb Z 𝒩 ⟮p i⟯*(((c i:ℝ)+d i)/3) := by
      rw [log_norm_power_product p hp c,log_norm_power_product p hp d,
        ← Finset.sum_add_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left
        <| actual_localSaving_lower (p i) (hp i) (hg i) (hchar i) (c i) (d i) (hc i) (hd i)
          (dividedFrequency p c d w i) <| local_nonzero_of_global p hp hcop c d w hne i
      apply Real.logb_nonneg hZ
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1

end Global

end OAI.SevenEighths.CenteredMomentSecondLedger
