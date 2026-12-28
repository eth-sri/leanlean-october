module

public import OAI.NumberTheory.DirichletL.CubicSieve.Poisson
public import OAI.NumberTheory.DirichletL.CubicSieve.Algebra

@[expose] public section

namespace OAI.SevenEighths.CubicSieve

open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson CompletedGauss ConcretePrimeRowBridge QuadraticInitialBound

open scoped Classical SchwartzMap

noncomputable section

local notation "O" => ActualEisensteinCubic.O

section
variable {α : Type*}

section
variable (P : α → Ideal O) [∀ i, (P i).IsMaximal] (hg : ∀ i, goodLambda ∉ P i) (S : Finset α) (z : O)

def cubicFiniteRow  :=
  finiteSquarefreeRow P hg S z ^ 2

theorem cubicFiniteRow_eq_canonical :
    cubicFiniteRow P hg S z =
      finiteSexticRow (fun i : S => P i.val) (fun i => hg i.val) (fun _ => 2) z := by
  simp only [cubicFiniteRow, finiteSexticRow, finiteSquarefreeRow,
    MulChar.pow_apply' _ (by decide : (2 : ℕ) ≠ 0), Finset.prod_pow]
  rw [Finset.prod_coe_sort (s := S) (f := fun i => actualSextic (P i) (hg i) (Ideal.Quotient.mk (P i) z))]

end

section
variable [DecidableEq α]

def activeCubicExponent
    (S T : Finset α) (i : activeSupport S T)  :=
  if i.val ∈ S \ T then 4 else 2

theorem cubicFiniteRow_pair_kernel
    (P : α → Ideal O) [∀ i, (P i).IsMaximal]
    (hg : ∀ i, goodLambda ∉ P i) (S T) (z) :
    star (cubicFiniteRow P hg S z) * cubicFiniteRow P hg T z =
      rowCoprimeMask P (S ∩ T) z *
        finiteSexticRow (activePrimes P S T) (fun i => hg i.val)
          (activeCubicExponent S T) z := by
  have h := congrArg (fun v : ℂ => v ^ 2) (finiteSquarefreeRow_pair_activeSupport P hg S T z)
  have hm : rowCoprimeMask P (S ∩ T) z ^ 2 = rowCoprimeMask P (S ∩ T) z := by
    unfold rowCoprimeMask
    simp
  simpa only [mul_pow, ← star_pow, hm, show finiteSexticRow (activePrimes P S T) (fun i => hg i.val) (activeExponent S T) z ^ 2 = finiteSexticRow (activePrimes P S T) (fun i => hg i.val) (activeCubicExponent S T) z by
      unfold finiteSexticRow
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      have h6 : actualSextic (P i.val) (hg i.val) ^ 6 = 1 :=
        (pow_mul _ 2 3).trans <|
          (congrArg (fun φ : MulChar (O ⧸ P i.val) ℂ => φ ^ 3)
            (canonicalSextic_pow_two (P i.val) (hg i.val))).trans <|
              (MulChar.ringHomComp_pow _ _ _).trans <|
                (congrArg (fun φ => φ.ringHomComp eisEmbedding)
                  (cubicChar_pow_three (P i.val) (hg i.val))).trans
                    (MulChar.ringHomComp_one eisEmbedding)
      rw [← MulChar.pow_apply' _ (by decide : 2 ≠ 0)]
      apply congrArg (fun χ : MulChar (O ⧸ P i.val) ℂ => χ (Ideal.Quotient.mk (P i.val) z))
      change (actualSextic (P i.val) (hg i.val) ^ activeExponent S T i) ^ 2 = _
      unfold activeExponent activeCubicExponent
      split_ifs
      · rw [← pow_mul, show (5 * 2 : ℕ) = 4 + 6 by decide, pow_add, h6, mul_one]
      · simp, cubicFiniteRow] using h

end

section
variable (P : α → Ideal O) [∀ i, (P i).IsMaximal] (hg : ∀ i, goodLambda ∉ P i) (S : Finset α)

theorem cubicFiniteRow_norm_le_one (z) :
    ‖cubicFiniteRow P hg S z‖ ≤ 1 := by
  rw [cubicFiniteRow_eq_canonical]
  exact finiteSexticRow_norm_le_one _ _ _ _

theorem cubic_pair_summable (T)
    (W : 𝓢(ℝ, ℂ)) (M) (hM : 0 < M) :
    Summable (fun z : O => star (cubicFiniteRow P hg S z) * cubicFiniteRow P hg T z *
      W (‖eisEmbedding z‖ ^ 2 / M)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (by
      simpa  using
        actual_eisenstein_summable_norm (scaledRadialTest W M hM))
  intro z
  rw [norm_mul, norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_mul (cubicFiniteRow_norm_le_one P hg S z) (cubicFiniteRow_norm_le_one P hg T z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

end

theorem cubic_initial_finite_bound {β : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → Ideal O) [∀ i, (P i).IsMaximal] (hinj : Function.Injective P)
    (hg : ∀ i, goodLambda ∉ P i)
    (C : Finset β) (support : β → Finset α) (hsupp : Set.InjOn support (↑C : Set β))
    (N : ℝ) (hN : 0 ≤ N) (hNorm : ∀ n ∈ C, supportNorm P (support n) ≤ N)
    (a : β → ℂ) (M : ℝ) (hM : 1 ≤ M) (R : Finset O)
    (hR : ∀ z ∈ R, ‖eisEmbedding z‖ ^ 2 ≤ M) :
    ∑ z ∈ R, ‖∑ n ∈ C, a n * cubicFiniteRow P hg (support n) z‖ ^ 2 ≤
      (diagonalControl sieveCutoff * M + pvControl sieveCutoff * N * C.card) *
        ∑ n ∈ C, ‖a n‖ ^ 2 := by
  have hMp : 0 < M := by linarith
  let E : O → ℝ := fun z => ‖∑ n ∈ C, a n * cubicFiniteRow P hg (support n) z‖ ^ 2
  let F : O → ℝ := fun z => sieveBump (‖eisEmbedding z‖ ^ 2 / M) * E z
  let H : O → ℂ := fun z => sieveCutoff (‖eisEmbedding z‖ ^ 2 / M) * E z
  have hF (z : O) : 0 ≤ F z := mul_nonneg sieveBump.nonneg (sq_nonneg _)
  have hH (z : O) : H z = F z := by
    simp only [H, F, sieveCutoff_apply, Complex.ofReal_mul]
  have hHs : Summable H := show Summable (fun z : O => sieveCutoff (‖eisEmbedding z‖ ^ 2 / M) * (↑(‖∑ n ∈ C, a n * cubicFiniteRow P hg (support n) z‖ ^ 2) : ℂ)) by
      apply (summable_sum (s := C) (fun n hn => summable_sum (s := C) (fun m hm =>
            (cubic_pair_summable P hg (support n) (support m) sieveCutoff M hMp).mul_left (star (a n) * a m)))).congr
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
          star (cubicFiniteRow P hg (support n) z) * cubicFiniteRow P hg (support m) z *
            sieveCutoff (‖eisEmbedding z‖ ^ 2 / M)
        have hK (n : β) (hn : n ∈ C) (m : β) (hm : m ∈ C) :
            ‖K n m‖ ≤ (if n = m then D else 0) + B := by
          by_cases hnm : n = m
          · subst m
            simp only [ite_true]
            exact (show ‖∑' z : O, star (cubicFiniteRow P hg (support n) z) * cubicFiniteRow P hg (support n) z * sieveCutoff (‖eisEmbedding z‖ ^ 2 / M)‖ ≤ diagonalControl sieveCutoff * M by
                have hMp : 0 < M := by linarith
                have hs := (cubic_pair_summable P hg (support n) (support n) sieveCutoff M hMp).norm
                refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum ?_ (by
                    simpa  using
                      actual_eisenstein_summable_norm (scaledRadialTest sieveCutoff M hMp))).trans
                  (radial_weight_lattice_bound sieveCutoff M hM))
                intro z
                rw [norm_mul, norm_mul, norm_star]
                exact mul_le_of_le_one_left (norm_nonneg _)
                  ((mul_le_mul (cubicFiniteRow_norm_le_one P hg (support n) z) (cubicFiniteRow_norm_le_one P hg (support n) z)
                    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))).trans (le_add_of_nonneg_right hB)
          · simp only [hnm, ite_false, zero_add]
            apply (show ‖∑' z : O, star (cubicFiniteRow P hg (support n) z) * cubicFiniteRow P hg (support m) z * sieveCutoff (‖eisEmbedding z‖ ^ 2 / M)‖ ≤ (2 : ℝ) ^ (support n ∩ support m).card * (pvControl sieveCutoff * ‖eisEmbedding (finitePrimeModulus (activePrimes P (support n) (support m)))‖) by
                let : Nonempty (activeSupport (support n) (support m)) := (activeSupport_nonempty_of_ne (fun h => hnm (hsupp hn hm h))).to_subtype
                simp_rw [cubicFiniteRow_pair_kernel P hg (support n) (support m)]
                exact canonical_masked_polya_vinogradov_of_nontrivial P hinj (support n ∩ support m) (activePrimes P (support n) (support m))
                  (activePrimes_pairwise_isCoprime P hinj (support n) (support m)) (fun i => hg i.val)
                  (activeCubicExponent (support n) (support m)) (by
                      intro i
                      have h := cubicExponent_nonprincipal (P i.val) (hg i.val)
                        (decide (i.val ∈ support n \ support m))
                      simpa only [cubicExponent, activeCubicExponent, decide_eq_true_eq] using h) sieveCutoff M hMp).trans
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left (divisor_conductor_bound P (support n) (support m) N hN (hNorm n hn) (hNorm m hm))
              (pvControl_nonneg sieveCutoff)
        have heq (n : β) (hn : n ∈ C) :
            ∑ m ∈ C, ‖a n‖ * ‖a m‖ * ((if n = m then D else 0) + B) =
              D * ‖a n‖ ^ 2 + B * ‖a n‖ * ∑ m ∈ C, ‖a m‖ := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
          simp only [Finset.sum_ite_eq, hn, ite_true]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring
        have hcalc : ∑ n ∈ C, ∑ m ∈ C,
            ‖a n‖ * ‖a m‖ * ((if n = m then D else 0) + B) =
            D * ∑ n ∈ C, ‖a n‖ ^ 2 + B * (∑ n ∈ C, ‖a n‖) ^ 2 := by
          rw [Finset.sum_congr rfl heq]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        rw [show ∑' z : O, sieveCutoff (‖eisEmbedding z‖ ^ 2 / M) * (↑(‖∑ n ∈ C, a n * cubicFiniteRow P hg (support n) z‖ ^ 2) : ℂ) = ∑ n ∈ C, ∑ m ∈ C, star (a n) * a m * ∑' z : O, star (cubicFiniteRow P hg (support n) z) * cubicFiniteRow P hg (support m) z * sieveCutoff (‖eisEmbedding z‖ ^ 2 / M) by
            let f : β → β → O → ℂ := fun n m z => star (a n) * a m *
              (star (cubicFiniteRow P hg (support n) z) * cubicFiniteRow P hg (support m) z *
                sieveCutoff (‖eisEmbedding z‖ ^ 2 / M))
            have hf (n m : β) : Summable (f n m) :=
              (cubic_pair_summable P hg _ _ sieveCutoff M hMp).mul_left _
            have heq (z : O) : sieveCutoff (‖eisEmbedding z‖ ^ 2 / M) *
                ↑(‖∑ n ∈ C, a n * cubicFiniteRow P hg (support n) z‖ ^ 2) =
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

end

theorem ideal_initial_cubic_sieve
    (F : Finset (Ideal O)) (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F, ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ P)
    (hsq : ∀ I ∈ F, Squarefree I)
    (N : ℕ) (hN : 1 ≤ N) (hnorm : ∀ I ∈ F, Ideal.absNorm I ≤ N)
    (a : Ideal O → ℂ) (M : ℝ) (hM : 1 ≤ M) (R : Finset O)
    (hR : ∀ z ∈ R, ‖eisEmbedding z‖ ^ 2 ≤ M) :
    ∑ z ∈ R, ‖∑ I ∈ F, a I * idealSexticRow F hFpos hFgood I z ^ 2‖ ^ 2 ≤
      initialSieveConstant * (M + (N : ℝ) ^ 2) * ∑ I ∈ F, ‖a I‖ ^ 2 := by
  let : ∀ i : primePool F, (i.val).IsMaximal := primePool_maximal F hFpos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNorm (I : Ideal O) (hI : I ∈ F) :
      supportNorm (fun i => i.val) (idealSupport F I) ≤ N := by
    unfold supportNorm
    rw [idealSupport_product_eq F hI (hsq I hI)]
    exact_mod_cast hnorm I hI
  have hb := cubic_initial_finite_bound _
    Subtype.val_injective (primePool_good F hFgood) F _ (by
        intro I hI J hJ h
        exact idealSupport_injective_on_squarefree F hI hJ (hsq I hI) (hsq J hJ) h)
    _ (by positivity) hNorm a M hM R hR
  change ∑ z ∈ R, ‖∑ I ∈ F, a I * idealSexticRow F hFpos hFgood I z ^ 2‖ ^ 2 ≤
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
