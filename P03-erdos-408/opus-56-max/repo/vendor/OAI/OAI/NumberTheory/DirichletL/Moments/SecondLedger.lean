module

public import OAI.NumberTheory.DirichletL.Moments.PartitionNorm
public import OAI.NumberTheory.DirichletL.Moments.Forcing

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSecondLedger

open CanonicalQuadraticSieve CenteredMomentSupportedCorrelation CenteredMomentUnequal CenteredMomentPartition CenteredMomentProductCRT ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

theorem nonzero_unequal_min_six (p : O) [(Ideal.span {p}).IsMaximal]
    (hp : Supported (Ideal.span {p})) (hg : goodLambda ∉ Ideal.span {p})
    (hchar : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    (c d) (hc : 1 ≤ c) (hd : 1 ≤ d) (hcd : c ≠ d) (k)
    (hne : actualCorrelation (p^c) (p^d) (supported_power p hp c) (supported_power p hp d)
      (p^min c d*k) ≠ 0) : 6 ∣ min c d := by
  by_contra h6
  rcases lt_or_gt_of_ne hcd with hlt | hgt
  · have hn := norm_ne_zero_iff.mpr hne
    rw [actualCorrelation_norm_swap] at hn
    exact hn (by rw [show actualCorrelation (p^d) (p^c) (supported_power p hp d) (supported_power p hp c) (-(p^min c d*k)) = 0 by
        simpa only [← pow_add,Nat.add_sub_of_le hlt.le,min_eq_left hlt.le,mul_neg] using unequal_prime_power_zero_of_not_six p hp hg hchar hc
                (show 1 ≤ d-c by omega) (by omega) (-k),norm_zero])
  · exact hne (by simpa only [← pow_add,Nat.add_sub_of_le hgt.le,min_eq_right hgt.le] using (unequal_prime_power_zero_of_not_six p hp hg hchar hd
            (show 1 ≤ c-d by omega) (by omega) k))

def localSaving (c d : ℕ) (nonunit)  :=
  c+d - 5*(min c d : ℝ)/6 - 1 +
    (if c=d ∧ ¬6∣c ∧ ¬nonunit then 1 else 0) +
    (if c=d ∧ ¬6∣c ∧ nonunit then 1/6 else 0) +
    if c=d ∧ c=1 ∧ nonunit then 1/3 else 0

theorem actual_localSaving_lower (p : O) [(Ideal.span {p}).IsMaximal]
    (hp : Supported (Ideal.span {p})) (hg : goodLambda ∉ Ideal.span {p})
    (hchar : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    (c d) (hc : 1 ≤ c) (hd : 1 ≤ d) (k)
    (hne : actualCorrelation (p^c) (p^d) (supported_power p hp c) (supported_power p hp d)
      (p^min c d*k) ≠ 0) :
    ((c:ℝ)+d)/3 ≤ localSaving c d (p ∣ k) :=
  by
      have huneq := (fun hcd => nonzero_unequal_min_six p hp hg hchar c d hc hd hcd k hne)
      by_cases hcd : c=d
      · subst d
        by_cases h6 : 6∣c
        · have hc6 : 6 ≤ c := by omega
          simp only [localSaving,min_self,h6,not_true_eq_false,false_and,and_false,
            ite_false,show c ≠ 1 by omega,add_zero]
          have hcr : (6:ℝ) ≤ c := by exact_mod_cast hc6
          linarith
        · by_cases hu : p ∣ k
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
      · have hmr : (6:ℝ) ≤ min c d := by exact_mod_cast by omega
        have hmc : (min c d : ℝ) ≤ c := by simp
        have hmd : (min c d : ℝ) ≤ d := by simp
        simp only [Nat.cast_min] at hmr hmc hmd
        simp only [localSaving,hcd,false_and,ite_false,add_zero]
        linarith

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (p : ι → O)

theorem local_nonzero_of_global [∀ i, (Ideal.span {p i}).IsMaximal]
    (hp : ∀ i, Supported (Ideal.span {p i}))
    (hcop : Pairwise (Function.onFun IsCoprime p)) (c d : ι → ℕ) (w)
    (hne : actualCorrelation (∏ i, p i^c i) (∏ i, p i^d i)
      (supported_product _ (fun i => supported_power (p i) (hp i) (c i)))
      (supported_product _ (fun i => supported_power (p i) (hp i) (d i)))
      ((∏ i, p i^min (c i) (d i))*w) ≠ 0) (i : ι) :
    actualCorrelation (p i^c i) (p i^d i) (supported_power (p i) (hp i) (c i))
      (supported_power (p i) (hp i) (d i))
      (p i^min (c i) (d i)*dividedFrequency p c d w i) ≠ 0 := by
  have hn := norm_ne_zero_iff.mpr hne
  rw [actualCorrelation_product_norm (fun i => p i^c i) (fun i => p i^d i)
    (fun i => supported_power (p i) (hp i) (c i))
    (fun i => supported_power (p i) (hp i) (d i))
    (supported_product _ (fun i => supported_power (p i) (hp i) (c i)))
    (supported_product _ (fun i => supported_power (p i) (hp i) (d i))) (by
        intro i j hij
        exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop hij).pow) (by
        intro i j hij
        exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop hij).pow) (by
        intro i j hij
        dsimp only [Function.onFun]
        rw [← pow_add,← pow_add]
        exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop hij).pow)] at hn
  have hi := (Finset.prod_ne_zero_iff.mp hn) i (Finset.mem_univ i)
  rw [commonFrequency_factor p c d w i] at hi
  exact norm_ne_zero_iff.mp hi

omit [DecidableEq ι] in
theorem log_norm_power_product (hp : ∀ i, Supported (Ideal.span {p i}))
    (c : ι → ℕ) (Z) :
    Real.logb Z (Ideal.absNorm (∏ i, Ideal.span {p i}^c i) : ℝ) =
      ∑ i, (c i : ℝ)*Real.logb Z (Ideal.absNorm (Ideal.span {p i}) : ℝ) := by
  simp only [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow]
  rw [Real.logb_prod _ _ (fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1)))]
  simp only [Real.logb_pow]

section
variable (c d : ι → ℕ) (w : O)

def secondSaving (Z)  :=
  ∑ i, Real.logb Z (Ideal.absNorm (Ideal.span {p i})) *
    localSaving (c i) (d i) (p i ∣ dividedFrequency p c d w i)

def actualUnitSet  :=
  Finset.univ.filter (fun i => c i=d i ∧ ¬6∣c i ∧ ¬p i∣dividedFrequency p c d w i)

def actualNonunitSet  :=
  Finset.univ.filter (fun i => c i=d i ∧ ¬6∣c i ∧ p i∣dividedFrequency p c d w i)

end

variable (hp : ∀ i, Supported (Ideal.span {p i}))
include hp

omit [Fintype ι] [DecidableEq ι] in
theorem log_norm_radical
    (S) (Z) :
    Real.logb Z (Ideal.absNorm (∏ i ∈ S, Ideal.span {p i})) =
      ∑ i ∈ S, Real.logb Z (Ideal.absNorm (Ideal.span {p i})) := by
  simp only [map_prod,Nat.cast_prod]
  exact Real.logb_prod _ _ (fun i _ => Nat.cast_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1))

theorem secondSaving_eq_norm_ledger (c d) (w) (Z) :
    secondSaving p c d w Z =
      Real.logb Z (Ideal.absNorm (∏ i, Ideal.span {p i}^c i)) +
      Real.logb Z (Ideal.absNorm (∏ i, Ideal.span {p i}^d i)) -
      5*Real.logb Z (Ideal.absNorm (CenteredMomentPartitionNorm.commonIdeal p c d))/6 -
      Real.logb Z (Ideal.absNorm (∏ i, Ideal.span {p i})) +
      Real.logb Z (Ideal.absNorm (CenteredMomentPartitionNorm.unitIdeal p (actualUnitSet p c d w))) +
      Real.logb Z (Ideal.absNorm (CenteredMomentPartitionNorm.unitIdeal p (actualNonunitSet p c d w)))/6 +
      Real.logb Z (Ideal.absNorm (CenteredMomentForcing.forcingIdeal
        (fun i => Ideal.span {p i}) c d (actualNonunitSet p c d w)))/3 := by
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
       then Real.logb Z (Ideal.absNorm (Ideal.span {p i})) else 0) =
      if c i=d i ∧ c i=1 ∧ p i∣dividedFrequency p c d w i
       then Real.logb Z (Ideal.absNorm (Ideal.span {p i})) else 0 := by
    grind
  simp_rw [hf]
  rw [show ∑ i, c i *Real.logb Z (Ideal.absNorm (Ideal.span {p i})) +
      ∑ i, d i *Real.logb Z (Ideal.absNorm (Ideal.span {p i})) =
      ∑ i, (c i + d i)*Real.logb Z (Ideal.absNorm (Ideal.span {p i})) by
      simp only [add_mul,Finset.sum_add_distrib]]
  simp only [Finset.mul_sum,Finset.sum_div]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [localSaving,Nat.cast_min]
  grind
