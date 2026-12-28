module

public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalCount
public import OAI.NumberTheory.DirichletL.Moments.RankinRadical

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentFixedQForcingCount

open HeckeFamily ConcretePrimeRowBridge CenteredMomentForcing CenteredMomentChildRows CenteredMomentRankinRadical UniqueFactorizationMonoid

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (Q : Ideal O) (P : ι → Ideal O) (c d : ι → ℕ) (V : Finset ι)

def goodSet  :=
  (forcingSet c d V).filter (fun i => IsCoprime Q (P i))

def excludedSet  :=
  (forcingSet c d V).filter (fun i => ¬IsCoprime Q (P i))

def goodIdeal  :=
  ∏ i ∈ goodSet Q P c d V, P i

def excludedIdeal  :=
  ∏ i ∈ excludedSet Q P c d V, P i

end

section
variable (P : ι → Ideal O) (hp : ∀ i, Prime (P i))
include hp

omit [Fintype ι] [DecidableEq ι] in
lemma prime_product_squarefree
    (hinj : Function.Injective P) (S) : Squarefree (∏ i ∈ S, P i) := by
  simpa [forcingIdeal, forcingSet] using
    by
        apply Finset.squarefree_prod_of_pairwise_isCoprime
        · intro i hi j hj hij
          let : (P i).IsMaximal := (Ideal.isPrime_of_prime (hp i)).isMaximal (hp i).ne_zero
          let : (P j).IsMaximal := (Ideal.isPrime_of_prime (hp j)).isMaximal (hp j).ne_zero
          exact (Ideal.isCoprime_of_isMaximal (hinj.ne hij)).isRelPrime
        · intro i hi
          exact (hp i).squarefree

omit [Fintype ι] [DecidableEq ι] in
lemma prime_product_mem
    (S) (R) (hR : R ∈ normalizedFactors (∏ i ∈ S, P i)) :
    ∃ i ∈ S, R = P i := by
  simpa [forcingIdeal, forcingSet] using
    show ∃ i ∈ forcingSet (fun _ => 1) (fun _ => 1) S, R = P i by
        have hQ : R ∈ normalizedFactors (forcingIdeal P (fun _ => 1) (fun _ => 1) S) := (by
            simpa [forcingIdeal, forcingSet] using hR)
        rw [show normalizedFactors (forcingIdeal P (fun _ => 1) (fun _ => 1) S) = (forcingSet (fun _ => 1) (fun _ => 1) S).val.map P by
            apply normalizedFactors_prod_of_prime
            intro R hR
            obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hR
            exact hp i] at hQ
        obtain ⟨i,hi,hPi⟩ := Multiset.mem_map.mp hQ
        grind

end

section
variable (Q : Ideal O)

omit [Fintype ι] [DecidableEq ι] in
lemma goodIdeal_ne_zero (P : ι → Ideal O) (hp : ∀ i, Prime (P i))
    (c d : ι → ℕ) (V : Finset ι) : goodIdeal Q P c d V ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => (hp i).ne_zero)

omit [Fintype ι] [DecidableEq ι] in
lemma forcing_norm_le (hQ : Q ≠ 0)
    (P : ι → Ideal O) (hp : ∀ i, Prime (P i)) (hinj : Function.Injective P)
    (c d : ι → ℕ) (V : Finset ι) :
    Ideal.absNorm (forcingIdeal P c d V) ≤
      (Ideal.absNorm (goodIdeal Q P c d V) : ℝ) * Ideal.absNorm (commonRadical Q Q) := by
  exact_mod_cast by simpa using Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mul_ne_zero (goodIdeal_ne_zero Q P hp c d V) (commonRadical_ne_zero Q Q)))) (map_dvd Ideal.absNorm (by
      rw [← show goodIdeal Q P c d V * excludedIdeal Q P c d V = forcingIdeal P c d V from Finset.prod_filter_mul_prod_filter_not _ _ _]
      exact mul_dvd_mul_left _ (by
          apply (CenteredMomentDivisorAllocation.squarefree_dvd_iff _ _
            (prime_product_squarefree P hp hinj _)).mpr
          intro R hR
          obtain ⟨i,hi,rfl⟩ := prime_product_mem P hp _ R (Multiset.mem_toFinset.mp hR)
          have hm : P i ∈ IdealMobiusDivisorSum.primeSupport Q := by
            simpa only [IdealMobiusDivisorSum.primeSupport, Multiset.mem_toFinset, mem_normalizedFactors_iff hQ,
              hp i, true_and] using by
                  have hP := (hp i)
                  let : (P i).IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
                  exact Ideal.dvd_iff_le.mpr (le_sup_left.trans_eq (Ideal.IsMaximal.eq_of_le inferInstance (by simpa only [Ideal.isCoprime_iff_sup_eq] using (Finset.mem_filter.mp hi).2) le_sup_right).symm)
          exact Finset.dvd_prod_of_mem id (Finset.mem_inter.mpr ⟨hm,hm⟩))))

end

lemma fixed_radical_power_loss (Z M f g r) (hZ : 1 < Z)
    (hf : 0 < f) (hg : 0 < g) (hr : 0 < r) (hfg : f ≤ g*r) :
    Z ^ ((M-4*Real.logb Z g)/6) ≤
      r^(2/3:ℝ) * Z^((M-4*Real.logb Z f)/6) := by
  have hz := zero_lt_one.trans hZ
  have hl := Real.logb_le_logb_of_le hZ hf hfg
  rw [Real.logb_mul hg.ne' hr.ne'] at hl
  calc
    _ ≤ Z^(Real.logb Z r*(2/3)+(M-4*Real.logb Z f)/6) :=
      Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith)
    _ = _ := by
      rw [Real.rpow_add hz,Real.rpow_mul hz.le,Real.rpow_logb hz hZ.ne' hr]

theorem actual_forcing_exceptional_count_fixedQ (p : ι → O)
    (hp : ∀ i, Prime (Ideal.span {p i})) (hinj : Function.Injective (fun i => Ideal.span {p i}))
    (c d) (V)
    (η) (χ)
    (Q : Ideal O) (hQ0 : Q ≠ 0) (hQ : Q ≠ ⊤) (hQ72 : Q ≤ Ideal.span {(72 : O)})
    (m e : O) (hm : m ≠ 0) (hmLam : goodLambda ∣ m) (hm2 : 2 ∣ m)
    (he : elementCoeff η e ≠ 0) (rows : Finset O) (hrows : ∀ z ∈ rows, z ≠ 0)
    (hex : ∀ z ∈ rows, CenteredExceptionalProfile.FixedInducingRow
      (childCharacter η χ) Q m (movingElement p c d V) z)
    (hgood : ∀ i ∈ forcingSet c d V,
      goodLambda ∉ Ideal.span {p i} ∧ 2 ∉ Ideal.span {p i} ∧
      Ideal.span {p i} ∣ Ideal.span {e})
    (Z Cr M) (hZ : 1 < Z) (hCr : 0 ≤ Cr)
    (hN : ∀ z ∈ rows, (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ Cr * Z ^ M) :
    (rows.card : ℝ) ≤ (Ideal.absNorm (commonRadical Q Q):ℝ)^(2/3:ℝ) *
      (768 * (6 : ℝ) ^ (normalizedFactors Q).toFinset.card * Cr^(1/6:ℝ) *
        Z^((M-4*Real.logb Z (Ideal.absNorm
          (forcingIdeal (fun i => Ideal.span {p i}) c d V):ℝ))/6)) := by
  let P : ι → Ideal O := fun i => Ideal.span {p i}
  let G := goodIdeal Q P c d V
  have hGn := CenteredExceptionalCount.norm_pos (goodIdeal_ne_zero Q P hp c d V)
  have hb := separated_exceptional_count η χ Q hQ0 hQ hQ72
    m (movingElement p c d V) e hm (by
        apply Ideal.span_singleton_eq_bot.not.mp
        rw [movingElement_span]
        unfold movingIdeal
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hp i).ne_zero))
          (Finset.prod_ne_zero_iff.mpr (fun i _ => (hp i).ne_zero))) hmLam hm2 he rows hrows hex G
    (prime_product_squarefree P hp hinj _) (by
      intro R hR
      obtain ⟨i,hi,rfl⟩ := prime_product_mem P hp _ R hR
      obtain ⟨hif,hQi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hl,h2,hd⟩ := hgood i hif
      refine ⟨hl,h2,hQi,hd,?_⟩
      rw [movingElement_span, show CenteredExceptionalCount.valuation (movingIdeal P c d V) (P i) = 2 by
          obtain ⟨hiV,hc,hd⟩ := Finset.mem_filter.mp ((Finset.mem_filter.mp hi).1)
          grind [movingIdeal_valuation]])
    Z Cr M (2*Real.logb Z (Ideal.absNorm G)) (zero_lt_one.trans hZ) hCr (by
      rw [show 2*Real.logb Z (Ideal.absNorm G) /2=Real.logb Z (Ideal.absNorm G) by ring,
        Real.rpow_logb (zero_lt_one.trans hZ) hZ.ne' hGn]) hN
  have hs := fixed_radical_power_loss Z M _ _ _ hZ (by
      apply CenteredExceptionalCount.norm_pos
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hp i).ne_zero)) hGn (CenteredExceptionalCount.norm_pos (commonRadical_ne_zero Q Q))
    (forcing_norm_le Q hQ0 P hp hinj c d V)
  apply (show rows.card ≤ 768*6^(normalizedFactors Q).toFinset.card*Cr^(1/6:ℝ)* Z^((M-4*Real.logb Z (Ideal.absNorm G:ℝ))/6) by grind).trans
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring
