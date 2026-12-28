module

public import OAI.NumberTheory.DirichletL.Mellin.CompactWeights
public import OAI.NumberTheory.DirichletL.QuadraticSieve.CoefficientCancellation

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

open scoped FourierTransform SchwartzMap Classical ContDiff

namespace QuadraticInitialBound

open EisensteinSchwartzPoisson

section
variable {α : Type*}

section
variable (P : α → Ideal O) [∀ i, (P i).IsMaximal] (hg : ∀ i, lambda ∉ P i) (S : Finset α) (z : O)

def quadraticRow  :=
  finiteSquarefreeRow P hg S z ^ 3

theorem quadraticRow_eq_canonical :
    quadraticRow P hg S z =
      finiteSexticRow (fun i : S => P i.val) (fun i => hg i.val) (fun _ => 3) z := by
  simp only [quadraticRow, finiteSexticRow, finiteSquarefreeRow,
    MulChar.pow_apply' _ (by decide : (3 : ℕ) ≠ 0), Finset.prod_pow]
  rw [Finset.prod_coe_sort (s := S) (f := fun i => canonicalSextic (P i) (hg i) (Ideal.Quotient.mk (P i) z))]

theorem quadraticRow_star :
    star (quadraticRow P hg S z) = quadraticRow P hg S z := by
  rw [quadraticRow_eq_canonical]
  simp only [finiteSexticRow, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [canonicalSextic_pow_three_quadratic]
  simp

end

section
variable [DecidableEq α] (P : α → Ideal O) [∀ i, (P i).IsMaximal] (hg : ∀ i, lambda ∉ P i) (S T : Finset α)

theorem quadraticRow_disjoint_union (hd : Disjoint S T) (z) :
    quadraticRow P hg (S ∪ T) z = quadraticRow P hg S z * quadraticRow P hg T z := by
  simp only [quadraticRow, finiteSquarefreeRow, Finset.prod_union hd, mul_pow]

theorem quadraticRow_pair_kernel (z) :
    star (quadraticRow P hg S z) * quadraticRow P hg T z =
      rowCoprimeMask P (S ∩ T) z *
        finiteSexticRow (activePrimes P S T) (fun i => hg i.val) (fun _ => 3) z := by
  have h := congrArg (fun v => v ^ 3) (finiteSquarefreeRow_pair_kernel P hg S T z)
  have hd : Disjoint (S \ T) (T \ S) := by
    apply Finset.disjoint_left.mpr
    grind
  simp only [mul_pow, ← star_pow, show rowCoprimeMask P (S ∩ T) z ^ 3 = rowCoprimeMask P (S ∩ T) z by
      unfold rowCoprimeMask
      simp] at h
  change star (quadraticRow P hg S z) * quadraticRow P hg T z =
    rowCoprimeMask P (S ∩ T) z * star (quadraticRow P hg (S \ T) z) *
      quadraticRow P hg (T \ S) z at h
  simp only [quadraticRow_star] at h ⊢
  rw [← quadraticRow_eq_canonical]
  change _ = rowCoprimeMask P (S ∩ T) z * quadraticRow P hg (S \ T ∪ T \ S) z
  grind [quadraticRow_disjoint_union]

end

def supportNorm (P : α → Ideal O) (S : Finset α) : ℝ :=
  Ideal.absNorm (∏ i ∈ S, P i)

theorem divisor_conductor_bound [DecidableEq α]
    (P : α → Ideal O) [∀ i, (P i).IsMaximal] (S T)
    (N) (hN : 0 ≤ N) (hS : supportNorm P S ≤ N) (hT : supportNorm P T ≤ N) :
    2 ^ (S ∩ T).card *
      ‖eisEmbedding (finitePrimeModulus (activePrimes P S T))‖ ≤ N := by
  have hid := congrArg (fun I => (Ideal.absNorm I : ℝ))
    (show (∏ i ∈ activeSupport S T, P i) * (∏ i ∈ S ∩ T, P i) ^ 2 = (∏ i ∈ S, P i) * ∏ i ∈ T, P i by
        calc
          _ = (∏ i ∈ activeSupport S T, P i) * (∏ i ∈ S ∩ T, P i) *
            ∏ i ∈ S ∩ T, P i := by rw [pow_two, mul_assoc]
          _ = _ := by
            rw [show activeSupport S T = (S ∪ T) \ (S ∩ T) by
                ext i
                simp only [activeSupport, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
                tauto, Finset.prod_sdiff (Finset.inter_subset_left.trans Finset.subset_union_left)]
          _ = _ := Finset.prod_union_inter)
  simp only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow] at hid
  rw [← activePrimeModulus_norm_sq] at hid
  change ‖eisEmbedding (finitePrimeModulus (activePrimes P S T))‖ ^ 2 *
    supportNorm P (S ∩ T) ^ 2 = supportNorm P S * supportNorm P T at hid
  nlinarith [pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (S ∩ T).card ≤ supportNorm P (S ∩ T) by
      have hnorm (i : α) : (2 : ℝ) ≤ Ideal.absNorm (P i) := by
        have h0 : Ideal.absNorm (P i) ≠ 0 := by
          rw [ne_eq, Ideal.absNorm_eq_zero_iff]
          exact NeZero.ne (P i)
        have h1 : Ideal.absNorm (P i) ≠ 1 := by
          rw [ne_eq, Ideal.absNorm_eq_one_iff]
          exact (inferInstance : (P i).IsMaximal).ne_top
        exact_mod_cast by omega
      change (2 : ℝ) ^ (S ∩ T).card ≤ Ideal.absNorm (∏ i ∈ S ∩ T, P i)
      rw [map_prod, Nat.cast_prod]
      calc
        _ = _ := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hnorm i)) (norm_nonneg (eisEmbedding (finitePrimeModulus (activePrimes P S T))))) 2, mul_le_mul hS hT (Nat.cast_nonneg _) hN]

end

section
variable (W : 𝓢(ℝ, ℂ))

def diagonalControl  :=
  16 * (1 + Real.pi) ^ 2 *
    (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W

theorem diagonalControl_nonneg : 0 ≤ diagonalControl W := by
  unfold diagonalControl
  positivity

theorem radial_weight_lattice_bound (M) (hM : 1 ≤ M) :
    ∑' z : O, ‖W (‖eisEmbedding z‖ ^ 2 / M)‖ ≤ diagonalControl W * M := by
  have hMp : 0 < M := by linarith
  let t := M⁻¹
  have ht : 0 < t := inv_pos.mpr hMp
  have ht1 : t ≤ 1 := (inv_le_one₀ hMp).mpr hM
  let B := 4 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  have hB : 0 ≤ B := by positivity
  have hp (z : O) : ‖W (‖eisEmbedding z‖ ^ 2 / M)‖ ≤
      B * ((1 + t * ‖eisEmbedding z‖ ^ 2) ^ 2)⁻¹ := by
    have hq : 0 ≤ ‖eisEmbedding z‖ ^ 2 / M := by positivity
    have hh := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (2, 0)) (k := 2) (n := 0) le_rfl le_rfl W (‖eisEmbedding z‖ ^ 2 / M)
    simp only [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hq] at hh
    norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num] at hh
    change (1 + ‖eisEmbedding z‖ ^ 2 / M) ^ 2 * ‖W (‖eisEmbedding z‖ ^ 2 / M)‖ ≤ B at hh
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    grind
  have hb := (show Summable (fun z => ‖W (‖eisEmbedding z‖ ^ 2 / M)‖) by
      simpa  using
        actual_eisenstein_summable_norm (scaledRadialTest W M hMp)).tsum_le_tsum hp ((scaled_eisenstein_cauchy_summable t ht).mul_left B)
  rw [tsum_mul_left] at hb
  have hmul := mul_le_mul_of_nonneg_left hb ht.le
  have hcontrol := mul_le_mul_of_nonneg_left (scaled_eisenstein_cauchy_small t ht ht1) hB
  have hfinal : t * ∑' z : O, ‖W (‖eisEmbedding z‖ ^ 2 / M)‖ ≤ diagonalControl W := by
    unfold diagonalControl
    grind
  simpa only [t, ← mul_assoc, mul_inv_cancel₀ hMp.ne', one_mul, mul_comm] using mul_le_mul_of_nonneg_left hfinal hMp.le

end

section
variable {α : Type*} (P : α → Ideal O) [∀ i, (P i).IsMaximal] (hg : ∀ i, lambda ∉ P i) (S : Finset α)

theorem quadraticRow_norm_le_one (z) :
    ‖quadraticRow P hg S z‖ ≤ 1 := by
  rw [quadraticRow_eq_canonical]
  exact finiteSexticRow_norm_le_one _ _ _ _

theorem quadratic_pair_summable (T)
    (W : 𝓢(ℝ, ℂ)) (M) (hM : 0 < M) :
    Summable (fun z : O => star (quadraticRow P hg S z) * quadraticRow P hg T z *
      W (‖eisEmbedding z‖ ^ 2 / M)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (by
      simpa  using
        actual_eisenstein_summable_norm (scaledRadialTest W M hM))
  intro z
  rw [norm_mul, norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_mul (quadraticRow_norm_le_one P hg S z) (quadraticRow_norm_le_one P hg T z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

end

def sieveBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def sieveCutoff : 𝓢(ℝ, ℂ) := by
  have hc : HasCompactSupport (fun t : ℝ => (sieveBump t : ℂ)) :=
    sieveBump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ (fun t : ℝ => (sieveBump t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp sieveBump.contDiff
  exact hc.toSchwartzMap hs

@[simp] theorem sieveCutoff_apply (t : ℝ) : sieveCutoff t = (sieveBump t : ℂ) := rfl

theorem sieveBump_eq_one {t } (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : sieveBump t = 1 := by
  apply sieveBump.one_of_mem_closedBall
  change dist t 0 ≤ 1
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0] using ht1

theorem quadratic_initial_finite_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → Ideal O) [∀ i, (P i).IsMaximal] (hinj : Function.Injective P)
    (hg : ∀ i, lambda ∉ P i) (hc : ∀ i, ringChar (O ⧸ P i) ≠ 2)
    (C : Finset β) (support : β → Finset α) (hsupp : Set.InjOn support (↑C : Set β))
    (N : ℝ) (hN : 0 ≤ N) (hNorm : ∀ n ∈ C, supportNorm P (support n) ≤ N)
    (a : β → ℂ) (M : ℝ) (hM : 1 ≤ M) (R : Finset O)
    (hR : ∀ z ∈ R, ‖eisEmbedding z‖ ^ 2 ≤ M) :
    ∑ z ∈ R, ‖∑ n ∈ C, a n * quadraticRow P hg (support n) z‖ ^ 2 ≤
      (diagonalControl sieveCutoff * M + pvControl sieveCutoff * N * C.card) *
        ∑ n ∈ C, ‖a n‖ ^ 2 := by
  have hMp : 0 < M := by linarith
  let E : O → ℝ := fun z => ‖∑ n ∈ C, a n * quadraticRow P hg (support n) z‖ ^ 2
  let F : O → ℝ := fun z => sieveBump (‖eisEmbedding z‖ ^ 2 / M) * E z
  let H : O → ℂ := fun z => sieveCutoff (‖eisEmbedding z‖ ^ 2 / M) * E z
  have hF (z : O) : 0 ≤ F z := mul_nonneg sieveBump.nonneg (sq_nonneg _)
  have hH (z : O) : H z = F z := by
    simp only [H, F, sieveCutoff_apply, Complex.ofReal_mul]
  have hHs : Summable H := show Summable (fun z : O => sieveCutoff (‖eisEmbedding z‖ ^ 2 / M) * (↑(‖∑ n ∈ C, a n * quadraticRow P hg (support n) z‖ ^ 2) : ℂ)) by
      apply (summable_sum (s := C) (fun n hn => summable_sum (s := C) (fun m hm =>
            (quadratic_pair_summable P hg (support n) (support m) sieveCutoff M hMp).mul_left (star (a n) * a m)))).congr
      intro z
      rw [OAI.ActualEisensteinCubic.norm_sq_finite_row_sum]
      simp only [Finset.mul_sum]
      grind
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z hz
      simp only [F, sieveBump_eq_one (by positivity) ((div_le_one hMp).mpr (hR z hz)), one_mul, E]
    _ ≤ _ := (hHs.norm.congr (fun z => by
          rw [hH, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF z)])).sum_le_tsum R (fun z _ => hF z)
    _ = _ := (show ‖∑' z : O, H z‖ = ∑' z : O, F z by
        rw [tsum_congr hH, ← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (tsum_nonneg hF)]).symm
    _ ≤ _ := by
        have hMp : 0 < M := by linarith
        let D := diagonalControl sieveCutoff * M
        let B := pvControl sieveCutoff * N
        have hB : 0 ≤ B := mul_nonneg (pvControl_nonneg sieveCutoff) hN
        let K : β → β → ℂ := fun n m => ∑' z : O,
          star (quadraticRow P hg (support n) z) * quadraticRow P hg (support m) z *
            sieveCutoff (‖eisEmbedding z‖ ^ 2 / M)
        have hK (n : β) (hn : n ∈ C) (m : β) (hm : m ∈ C) :
            ‖K n m‖ ≤ (if n = m then D else 0) + B := by
          by_cases hnm : n = m
          · subst m
            simp only [ite_true]
            exact (show ‖∑' z : O, star (quadraticRow P hg (support n) z) * quadraticRow P hg (support n) z * sieveCutoff (‖eisEmbedding z‖ ^ 2 / M)‖ ≤ diagonalControl sieveCutoff * M by
                have hMp : 0 < M := by linarith
                have hs := (quadratic_pair_summable P hg (support n) (support n) sieveCutoff M hMp).norm
                refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum ?_ (by
                    simpa  using
                      actual_eisenstein_summable_norm (scaledRadialTest sieveCutoff M hMp))).trans
                  (radial_weight_lattice_bound sieveCutoff M hM))
                intro z
                rw [norm_mul, norm_mul, norm_star]
                exact mul_le_of_le_one_left (norm_nonneg _)
                  ((mul_le_mul (quadraticRow_norm_le_one P hg (support n) z) (quadraticRow_norm_le_one P hg (support n) z)
                    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))).trans (le_add_of_nonneg_right hB)
          · simp only [hnm, ite_false, zero_add]
            apply (show ‖∑' z : O, star (quadraticRow P hg (support n) z) * quadraticRow P hg (support m) z * sieveCutoff (‖eisEmbedding z‖ ^ 2 / M)‖ ≤ (2 : ℝ) ^ (support n ∩ support m).card * (pvControl sieveCutoff * ‖eisEmbedding (finitePrimeModulus (activePrimes P (support n) (support m)))‖) by
                let : Nonempty (activeSupport (support n) (support m)) := (activeSupport_nonempty_of_ne (fun h => hnm (hsupp hn hm h))).to_subtype
                simp_rw [quadraticRow_pair_kernel P hg (support n) (support m)]
                exact canonical_masked_polya_vinogradov P hinj (support n ∩ support m) (activePrimes P (support n) (support m))
                  (activePrimes_pairwise_isCoprime P hinj (support n) (support m)) (fun i => hg i.val)
                  (fun i => hc i.val) (fun _ => 3) (fun _ => by decide) (fun _ => by decide) sieveCutoff M hMp).trans
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left (divisor_conductor_bound P (support n) (support m) N hN (hNorm n hn) (hNorm m hm))
              (pvControl_nonneg sieveCutoff)
        have heq (n : β) (hn : n ∈ C) :
            ∑ m ∈ C, ‖a n‖ * ‖a m‖ * ((if n = m then D else 0) + B) =
              D * ‖a n‖ ^ 2 + B * ‖a n‖ * ∑ m ∈ C, ‖a m‖ := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
          simp only [Finset.sum_ite_eq,  hn, ite_true]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring
        have hcalc : ∑ n ∈ C, ∑ m ∈ C,
            ‖a n‖ * ‖a m‖ * ((if n = m then D else 0) + B) =
            D * ∑ n ∈ C, ‖a n‖ ^ 2 + B * (∑ n ∈ C, ‖a n‖) ^ 2 := by
          rw [Finset.sum_congr rfl heq]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        rw [show ∑' z : O, sieveCutoff (‖eisEmbedding z‖ ^ 2 / M) * (↑(‖∑ n ∈ C, a n * quadraticRow P hg (support n) z‖ ^ 2) : ℂ) = ∑ n ∈ C, ∑ m ∈ C, star (a n) * a m * ∑' z : O, star (quadraticRow P hg (support n) z) * quadraticRow P hg (support m) z * sieveCutoff (‖eisEmbedding z‖ ^ 2 / M) by
            let f : β → β → O → ℂ := fun n m z => star (a n) * a m *
              (star (quadraticRow P hg (support n) z) * quadraticRow P hg (support m) z *
                sieveCutoff (‖eisEmbedding z‖ ^ 2 / M))
            have hf (n m : β) : Summable (f n m) :=
              (quadratic_pair_summable P hg _ _ sieveCutoff M hMp).mul_left _
            have heq (z : O) : sieveCutoff (‖eisEmbedding z‖ ^ 2 / M) *
                ↑(‖∑ n ∈ C, a n * quadraticRow P hg (support n) z‖ ^ 2) =
                  ∑ n ∈ C, ∑ m ∈ C, f n m z := by
              rw [OAI.ActualEisensteinCubic.norm_sq_finite_row_sum]
              simp only [Finset.mul_sum]
              grind
            rw [tsum_congr heq, Summable.tsum_finsetSum (fun n hn => summable_sum (fun m hm => hf n m))]
            apply Finset.sum_congr rfl
            intro n hn
            rw [Summable.tsum_finsetSum (fun m hm => hf n m)]
            apply Finset.sum_congr rfl
            intro m hm
            exact tsum_mul_left]
        calc
          _ ≤ ∑ n ∈ C, ∑ m ∈ C, ‖ star (a n) * a m * K n m‖ := by
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
          _ ≤ ∑ n ∈ C, ∑ m ∈ C, ‖a n‖ * ‖a m‖ * ((if n = m then D else 0) + B) := by
            apply Finset.sum_le_sum
            intro n hn
            apply Finset.sum_le_sum
            intro m hm
            simp only [norm_mul, norm_star]
            exact mul_le_mul_of_nonneg_left (hK n hn m hm) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = D * ∑ n ∈ C, ‖a n‖ ^ 2 + B * (∑ n ∈ C, ‖a n‖) ^ 2 := hcalc
          _ ≤ D * ∑ n ∈ C, ‖a n‖ ^ 2 + B * (C.card * ∑ n ∈ C, ‖a n‖ ^ 2) := by
            apply add_le_add le_rfl
            apply mul_le_mul_of_nonneg_left _ hB
            simpa only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm] using
              Finset.sum_mul_sq_le_sq_mul_sq C (fun n => ‖a n‖) (fun _ => (1 : ℝ))
          _ = _ := by ring

open ConcretePrimeRowBridge ShortDraftHeckeBridge

def initialSieveConstant  :=
  diagonalControl sieveCutoff + 128 * pvControl sieveCutoff + 1

theorem initialSieveConstant_pos : 0 < initialSieveConstant := by
  have := diagonalControl_nonneg sieveCutoff
  have := pvControl_nonneg sieveCutoff
  unfold initialSieveConstant
  positivity

theorem ideal_initial_quadratic_sieve
    (F : Finset (Ideal O)) (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F, ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ P)
    (hsq : ∀ I ∈ F, Squarefree I)
    (hchar : ∀ i : primePool F, ringChar (O ⧸ i.val) ≠ 2)
    (N) (hN : 1 ≤ N) (hnorm : ∀ I ∈ F, Ideal.absNorm I ≤ N)
    (a : Ideal O → ℂ) (M) (hM : 1 ≤ M) (R : Finset O)
    (hR : ∀ z ∈ R, ‖eisEmbedding z‖ ^ 2 ≤ M) :
    ∑ z ∈ R, ‖∑ I ∈ F, a I * idealSexticRow F hFpos hFgood I z ^ 3‖ ^ 2 ≤
      initialSieveConstant * (M + (N : ℝ) ^ 2) * ∑ I ∈ F, ‖a I‖ ^ 2 := by
  let : ∀ i : primePool F, (i.val).IsMaximal := primePool_maximal F hFpos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNorm (I : Ideal O) (hI : I ∈ F) :
      supportNorm (fun i => i.val) (idealSupport F I) ≤ N := by
    unfold supportNorm
    rw [idealSupport_product_eq F hI (hsq I hI)]
    exact_mod_cast hnorm I hI
  have hb := quadratic_initial_finite_bound _
    Subtype.val_injective (primePool_good F hFgood) hchar F _ (by
        intro I hI J hJ h
        exact idealSupport_injective_on_squarefree F hI hJ (hsq I hI) (hsq J hJ) h)
    _ (by positivity) hNorm a M hM R hR
  change ∑ z ∈ R, ‖∑ I ∈ F, a I * idealSexticRow F hFpos hFgood I z ^ 3‖ ^ 2 ≤
    (diagonalControl sieveCutoff * M + pvControl sieveCutoff * N * F.card) *
      ∑ I ∈ F, ‖a I‖ ^ 2 at hb
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hdiag := diagonalControl_nonneg sieveCutoff
  have hpv := pvControl_nonneg sieveCutoff
  have hmul := mul_le_mul_of_nonneg_left (show (F.card : ℝ) ≤ 128 * (N : ℝ) by
      have hh : (F.card : ℝ) ≤ 64 * ((N : ℝ) + 1) := by exact_mod_cast ((Finset.card_le_card (by
              intro I hI
              apply mem_idealsUpTo.mpr
              constructor
              · apply Nat.one_le_iff_ne_zero.mpr
                rw [ne_eq, Ideal.absNorm_eq_zero_iff]
                grind
              grind)).trans (CompactScaleBridge.idealsUpTo_card_le N))
      linarith) (mul_nonneg hpv (by positivity : (0 : ℝ) ≤ N))
  unfold initialSieveConstant
  nlinarith

end QuadraticInitialBound

namespace CubicReflectionKernel

def gammaMultiplier (s)  :=
  Complex.Gamma (7 / 6 + s) * Complex.Gamma (5 / 6 + s) /
    (Complex.Gamma (7 / 6 - s) * Complex.Gamma (5 / 6 - s))

section
variable (a u : ℝ)

theorem Gamma_vertical_ne_zero (ha : 0 < a) :
    Complex.Gamma (a + u * Complex.I) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  simpa using ha

theorem Gamma_vertical_conj :
    Complex.Gamma (a - u * Complex.I) =
      star (Complex.Gamma (a + u * Complex.I)) := by
  change _ = (starRingEnd ℂ) (Complex.Gamma (a + u * Complex.I))
  rw [← Complex.Gamma_conj]
  congr 1
  simp [sub_eq_add_neg]

end

theorem gammaMultiplier_norm_imaginary (u : ℝ) :
    ‖gammaMultiplier (u * Complex.I)‖ = 1 := by
  have ha := Gamma_vertical_ne_zero (7 / 6) u (by norm_num)
  have hb := Gamma_vertical_ne_zero (5 / 6) u (by norm_num)
  have hca := Gamma_vertical_conj (7 / 6) u
  have hcb := Gamma_vertical_conj (5 / 6) u
  push_cast at ha hb hca hcb
  rw [gammaMultiplier, hca, hcb, norm_div, norm_mul, norm_mul, norm_star, norm_star]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb))

theorem Gamma_vertical_continuous (a : ℝ) (ha : 0 < a) :
    Continuous (fun u : ℝ => Complex.Gamma (a + u * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply (Complex.continuousAt_Gamma _ ?_).comp
  · fun_prop
  · intro n hn
    have heq := congrArg Complex.re hn
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.neg_re, Complex.natCast_re] at heq
    grind

section
variable (u : ℝ)

def axisMultiplier  := gammaMultiplier ((2 * Real.pi * u : ℝ) * Complex.I)

theorem axisMultiplier_norm : ‖axisMultiplier u‖ = 1 :=
  gammaMultiplier_norm_imaginary _

end

theorem axisMultiplier_continuous : Continuous axisMultiplier := by
  have hne (u : ℝ) :
      Complex.Gamma ((7 / 6 : ℝ) + (-(2 * Real.pi * u) : ℝ) * Complex.I) *
      Complex.Gamma ((5 / 6 : ℝ) + (-(2 * Real.pi * u) : ℝ) * Complex.I) ≠ 0 :=
    by grind [Gamma_vertical_ne_zero]
  convert (((Gamma_vertical_continuous (7 / 6) (by norm_num)).comp
        (show Continuous (fun u => 2 * Real.pi * u) by fun_prop)).mul ((Gamma_vertical_continuous (5 / 6) (by norm_num)).comp
        (show Continuous (fun u => 2 * Real.pi * u) by fun_prop))).div (((Gamma_vertical_continuous (7 / 6) (by norm_num)).comp
              (show Continuous (fun u => -(2 * Real.pi * u)) by fun_prop)).mul ((Gamma_vertical_continuous (5 / 6) (by norm_num)).comp
            (show Continuous (fun u => -(2 * Real.pi * u)) by fun_prop))) hne using 1
  ext u
  simp only [axisMultiplier, gammaMultiplier, Function.comp_def, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg,
    Pi.div_apply, Pi.mul_apply]

variable (logSource : SchwartzMap ℝ ℂ)

section
variable (u : ℝ)

def spectralProfile  := axisMultiplier u * (𝓕 logSource) u

theorem spectralProfile_norm :
    ‖spectralProfile logSource u‖ = ‖(𝓕 logSource) u‖ := by
  rw [spectralProfile, norm_mul, axisMultiplier_norm, one_mul]

end

section
variable (j : ℕ)

theorem spectralProfile_moment_integrable :
    Integrable (fun u => ‖u‖ ^ j * ‖spectralProfile logSource u‖) := by
  simpa only [spectralProfile_norm] using (𝓕 logSource).integrable_pow_mul volume j

theorem spectralProfile_pow_integrable :
    Integrable (fun u => u ^ j • spectralProfile logSource u) := by
  apply (spectralProfile_moment_integrable logSource j).mono'
    ((show Continuous (fun u : ℝ => u ^ j • spectralProfile logSource u) by
      exact (continuous_id.pow j).smul (axisMultiplier_continuous.mul (𝓕 logSource).continuous)).aestronglyMeasurable)
  simp

end

def reflectedLogProfile  := 𝓕 (spectralProfile logSource)

theorem reflectedLogProfile_deriv (j) :
    iteratedDeriv j (reflectedLogProfile logSource) =
      𝓕 (fun u => (-2 * Real.pi * Complex.I * u) ^ j * spectralProfile logSource u) := by
  simpa only [reflectedLogProfile, smul_eq_mul] using
    Real.iteratedDeriv_fourier (N := (⊤))
      (fun n _ => spectralProfile_pow_integrable logSource n) (by simp)
