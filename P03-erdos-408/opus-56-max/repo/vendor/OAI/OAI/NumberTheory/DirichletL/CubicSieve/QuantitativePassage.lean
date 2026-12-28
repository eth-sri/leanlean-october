module

public import OAI.NumberTheory.DirichletL.MeanSquare.InputEnergy

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal NumberField Set

namespace CompletedGauss

section

open IdealMobiusDivisorSum

theorem completed_branch_count_small_power (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(I : Ideal O),I≠0 → ∀{ι : Type*} [Fintype ι]
      (P : ι→Ideal O) [∀i,(P i).IsMaximal],Function.Injective P →
      (∀i,P i∣I) → 6 ^(2*Fintype.card ι)≤C* Ideal.absNorm I ^ε := by
  obtain ⟨C,hC,hbound⟩ := SquarefreeDivisorBound.prime_support_subsets_bound (ε/6) (by positivity)
  refine ⟨C^6,by positivity,?_⟩
  intro I hI ι _ P _ hinj hd
  let f : ι→primeSupport I := fun i => ⟨P i,by
    exact Multiset.mem_toFinset.mpr ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hI).mpr
      ⟨Ideal.prime_of_isPrime (NeZero.ne (P i)) inferInstance,hd i⟩)⟩
  calc
    _ = (36:ℝ)^Fintype.card ι := by rw [pow_mul]; norm_num
    _ ≤ (64:ℝ)^Fintype.card ι := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((2:ℝ)^Fintype.card ι)^6 := by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ((pow_le_pow_right₀ (by norm_num) (show Fintype.card ι≤(primeSupport I).card by
        simpa  using Fintype.card_le_of_injective f (by
            intro i j hij
            grind))).trans (hbound I hI)) 6
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast (show 0<(Ideal.absNorm I:ℝ) by exact_mod_cast Nat.pos_of_ne_zero (fun hz => hI (Ideal.absNorm_eq_zero_iff.mp hz))).le]
      congr 2
      ring

end

open CanonicalQuadraticSieve IdealMobiusDivisorSum

theorem rowMaskPart_image_card (S : Finset (Ideal O)) (Q) (hQ : Q≠0) :
    (S.image (fun I => rowMaskPart I Q)).card≤(idealDivisors Q).card := by
  apply Finset.card_le_card
  intro T hT
  obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hT
  exact (mem_idealDivisors hQ).mpr (rowMaskPart_dvd I Q)

end CompletedGauss

namespace CompletedDyadic

def kernelTerm (t s A : ℝ) (n)  := (2 ^n)^s/(1+t* 2 ^n)^A

theorem pow_rpow_comm (s : ℝ) (n) : (2 ^n)^s=((2:ℝ)^s)^n := by
  rw [←Real.rpow_natCast_mul (by norm_num),←Real.rpow_mul_natCast (by norm_num)]
  congr 1
  ring

theorem kernelTerm_le_tail (t s A) (ht : 0<t) (hA : 0≤A) (n) :
    kernelTerm t s A n≤t^(-A)*(2 ^(s-A))^n := by
  have hn : 0<(2:ℝ)^n := by positivity
  calc
    _ ≤ ((2:ℝ)^n)^s/(t*(2:ℝ)^n)^A := by
      unfold kernelTerm
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow (by positivity) (by linarith) hA)
    _ = t^(-A)*(((2:ℝ)^n)^s/((2:ℝ)^n)^A) := by
      rw [Real.mul_rpow ht.le hn.le,Real.rpow_neg ht.le]
      ring
    _ = _ := by rw [←Real.rpow_sub hn,pow_rpow_comm]

theorem ratio_lt_one (s A : ℝ) (hsA : s<A) : (2:ℝ)^(s-A)<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hsA)

theorem kernel_summable (t s A) (ht : 0<t) (hA : 0≤A) (hsA : s<A) :
    Summable (kernelTerm t s A) := ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) (s-A)) (ratio_lt_one s A hsA)).mul_left (t^(-A))).of_nonneg_of_le (by
        intro n
        unfold kernelTerm
        positivity) (kernelTerm_le_tail t s A ht hA)

theorem kernel_sum_bound (s A) (hs : 0<s) (hsA : s<A) :
    ∃C,0<C ∧ ∀t,0<t →
      Summable (kernelTerm t s A) ∧ ∑'n : ℕ,kernelTerm t s A n ≤C*t^(-s) := by
  let r : ℝ := 2^s
  let q : ℝ := 2^(s-A)
  have hr : 1<r := Real.one_lt_rpow (by norm_num) hs
  have hq := ratio_lt_one s A hsA
  have hq0 : 0≤q := by positivity
  let C := r/(r-1)+1/(1-q)
  refine ⟨C,by positivity,?_⟩
  intro t ht
  have hA : 0≤A := by linarith
  have hsum := kernel_summable t s A ht hA hsA
  refine ⟨hsum,?_⟩
  by_cases ht1 : 1≤t
  · have hb := hsum.tsum_le_tsum (kernelTerm_le_tail t s A ht hA) ((summable_geometric_of_lt_one hq0 hq).mul_left (t^(-A)))
    rw [tsum_mul_left,tsum_geometric_of_lt_one hq0 hq] at hb
    calc
      _ ≤ t^(-A)/(1-q) := by grind
      _ ≤ t^(-s)/(1-q) := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (by linarith)
      _ ≤ _ := by
        have hp : 0≤r/(r-1)*t^(-s) := by positivity
        grind
  · have ht_le : t≤1 := le_of_not_ge ht1
    obtain ⟨N,hN,hN'⟩ := exists_nat_pow_near ((one_le_div ht).mpr ht_le) (by norm_num : (1:ℝ)<2)
    have hb := show ∑'n : ℕ,kernelTerm t s A n ≤ ((2:ℝ)^s)^(N+1)/((2:ℝ)^s-1)+t^(-A)*((2:ℝ)^(s-A))^(N+1)/(1-(2:ℝ)^(s-A)) by
        have hA : 0≤A := by linarith
        have hp : 1<(2:ℝ)^s := Real.one_lt_rpow (by norm_num) hs
        have hq := ratio_lt_one s A hsA
        have hq0 : 0≤(2:ℝ)^(s-A) := by positivity
        have hsum := kernel_summable t s A ht hA hsA
        have hhead : ∑n∈Finset.range (N+1),kernelTerm t s A n ≤(2^s)^(N+1)/(2^s-1) := by
          apply (Finset.sum_le_sum (fun n _ => show kernelTerm t s A n≤((2:ℝ)^s)^n by
              rw [kernelTerm,←pow_rpow_comm]
              exact div_le_self (Real.rpow_nonneg (by positivity) _)
                (Real.one_le_rpow (by nlinarith [pow_pos (by norm_num : (0:ℝ)<2) n]) hA))).trans
          rw [geom_sum_eq hp.ne']
          exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hp.le)
        have htail : ∑'n : ℕ,kernelTerm t s A (n+(N+1)) ≤
            t^(-A)*(2^(s-A))^(N+1)/(1-(2:ℝ)^(s-A)) := by
          have hb := Summable.tsum_le_tsum (fun n => by
              simpa only [pow_add,mul_assoc,mul_left_comm,mul_comm] using kernelTerm_le_tail t s A ht hA (n+(N+1)))
            ((summable_nat_add_iff (N+1)).mpr hsum) ((summable_geometric_of_lt_one hq0 hq).mul_left (t^(-A)*(2^(s-A))^(N+1)))
          rw [tsum_mul_left,tsum_geometric_of_lt_one hq0 hq] at hb
          grind
        rw [←hsum.sum_add_tsum_nat_add (N+1)]
        linarith
    calc
      _ ≤ _ := hb
      _ ≤ _ := add_le_add
        (div_le_div_of_nonneg_right (by
            change (2^s)^(N+1)≤2^s*t^(-s)
            rw [←pow_rpow_comm]
            calc
              _ ≤ (2/t)^s := by
                apply Real.rpow_le_rpow (by positivity) _ hs.le
                rw [pow_succ]
                grind
              _ = _ := by rw [Real.div_rpow (by norm_num) ht.le,Real.rpow_neg ht.le]; ring) (by linarith))
        (div_le_div_of_nonneg_right (by
            change t^(-A)*(2^(s-A))^(N+1)≤t^(-s)
            rw [←pow_rpow_comm]
            calc
              _ ≤ _ := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (by positivity) hN'.le (by linarith)) (by positivity)
              _ = _ := by rw [one_div,Real.inv_rpow ht.le,←Real.rpow_neg ht.le]
              _ = _ := by rw [←Real.rpow_add ht]; ring) (by linarith))
      _ = _ := by ring
