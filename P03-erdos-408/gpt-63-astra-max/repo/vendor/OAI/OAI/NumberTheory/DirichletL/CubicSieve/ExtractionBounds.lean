module

public import OAI.NumberTheory.DirichletL.CubicSieve.Poisson
public import OAI.NumberTheory.DirichletL.CubicSieve.Ideal

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve
open scoped Classical SchwartzMap ContDiff
open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson CompletedGauss
open ConcretePrimeRowBridge QuadraticInitialBound

section
variable {α : Type*}

section
variable (P : α → EisIdeal) [∀ i, P i |>.IsMaximal] (hg : ∀ i, goodLambda ∉ P i) (S : Finset α)
  (z : Eis)

def cubicFiniteRow : ℂ :=
  finiteSquarefreeRow P hg S z ^ 2

theorem cubicFiniteRow_eq_canonical :
    cubicFiniteRow P hg S z =
      finiteSexticRow (fun i : S => P i.val) (fun i => hg i.val) (fun _ => 2) z := by
  simp only [cubicFiniteRow, finiteSexticRow, finiteSquarefreeRow,
    MulChar.pow_apply' _ (by decide : (2 : ℕ) ≠ 0), Finset.prod_pow]
  rw [Finset.prod_coe_sort (s := S) (f := fun i => actualSextic (P i) (hg i) <| Ideal.Quotient.mk (P i) z)]

end

section
variable [DecidableEq α]

def activeCubicExponent (S T : Finset α) (i : activeSupport S T) : ℕ :=
  if i.val ∈ S \ T then 4 else 2

variable (P : α → EisIdeal) [∀ i, P i |>.IsMaximal]

section
variable (hg : ∀ i, goodLambda ∉ P i) (S T : Finset α)

theorem activeCubicExponent_nonprincipal (i : activeSupport S T) :
    actualSextic (P i.val) (hg i.val) ^ activeCubicExponent S T i ≠ 1 := by
  simpa only [cubicExponent, activeCubicExponent, decide_eq_true_eq] using (cubicExponent_nonprincipal (P i.val) (hg i.val)
    <| decide (i.val ∈ S \ T))

theorem cubicFiniteRow_pair_kernel (z : Eis) :
    star (cubicFiniteRow P hg S z) * cubicFiniteRow P hg T z =
      rowCoprimeMask P (S ∩ T) z *
        finiteSexticRow (activePrimes P S T) (fun i => hg i.val)
          (activeCubicExponent S T) z := by
  have h := congrArg (· ^ 2) <| finiteSquarefreeRow_pair_activeSupport P hg S T z
  have hm : rowCoprimeMask P (S ∩ T) z ^ 2 = rowCoprimeMask P (S ∩ T) z := by
    unfold rowCoprimeMask
    split_ifs <;> simp
  have hrow : finiteSexticRow (activePrimes P S T) (fun i => hg i.val)
        (activeExponent S T) z ^ 2 =
      finiteSexticRow (activePrimes P S T) (fun i => hg i.val)
        (activeCubicExponent S T) z := by
    unfold finiteSexticRow
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    have h6 : actualSextic (P i.val) (hg i.val) ^ 6 = 1 :=
      (pow_mul _ 2 3).trans <|
        (congrArg (· ^ 3)
          <| canonicalSextic_pow_two (P i.val) <| hg i.val).trans <|
            (MulChar.ringHomComp_pow _ _ _).trans <|
              congrArg (fun φ : MulChar (Eis ⧸ P i.val) Eis => φ.ringHomComp eisEmbedding)
                (cubicChar_pow_three (P i.val) <| hg i.val) |>.trans
                  <| MulChar.ringHomComp_one eisEmbedding
    rw [← MulChar.pow_apply' _ (by decide : (2 : ℕ) ≠ 0)]
    apply congrArg fun χ : MulChar (Eis ⧸ P i.val) ℂ => χ <| Ideal.Quotient.mk (P i.val) z
    change (actualSextic (P i.val) (hg i.val) ^ activeExponent S T i) ^ 2 = _
    unfold activeExponent activeCubicExponent
    split_ifs
    · rw [← pow_mul, show (5 * 2 : ℕ) = 4 + 6 by decide, pow_add, h6, mul_one]
    · simp
  simpa only [mul_pow, ← star_pow, hm, hrow, cubicFiniteRow] using h

end

variable (hinj : Function.Injective P) (hg : ∀ i, goodLambda ∉ P i) (S T : Finset α)
  (hne : S ≠ T) (N : ℝ) (hN : 0 ≤ N) (hS : supportNorm P S ≤ N) (hT : supportNorm P T ≤ N)
  (W : 𝒮ℂ) (M : ℝ) (hM : 0 < M)
include hinj hne hM

theorem cubic_gram_offdiagonal :
    ‖∑' z : Eis, star (cubicFiniteRow P hg S z) * cubicFiniteRow P hg T z *
        W (‖eisEmbedding z‖ ^ 2 / M)‖ ≤
      (2 : ℝ) ^ (S ∩ T).card *
        (pvControl W * ‖eisEmbedding <| finitePrimeModulus <| activePrimes P S T‖) := by
  let := activeSupport_nonempty_of_ne hne |>.to_subtype
  simp_rw [cubicFiniteRow_pair_kernel P hg S T]
  exact canonical_masked_polya_vinogradov_of_nontrivial P hinj (S ∩ T) (activePrimes P S T)
    (activePrimes_pairwise_isCoprime P hinj S T) (fun i => hg i.val)
    (activeCubicExponent S T) (activeCubicExponent_nonprincipal P hg S T) W M hM

include hN hS hT in
theorem cubic_gram_offdiagonal_of_norm_le :
    ‖∑' z : Eis, star (cubicFiniteRow P hg S z) * cubicFiniteRow P hg T z *
        W (‖eisEmbedding z‖ ^ 2 / M)‖ ≤ pvControl W * N := by
  apply cubic_gram_offdiagonal P hinj hg S T hne W M hM |>.trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (divisor_conductor_bound P S T N hN hS hT)
    <| pvControl_nonneg W

end

variable (P : α → EisIdeal) [∀ i, P i |>.IsMaximal] (hg : ∀ i, goodLambda ∉ P i)

theorem cubicFiniteRow_norm_le_one (S : Finset α) (z : Eis) :
    ‖cubicFiniteRow P hg S z‖ ≤ 1 := by
  rw [cubicFiniteRow_eq_canonical]
  apply finiteSexticRow_norm_le_one

theorem cubic_pair_summable (S T : Finset α)
    (W : 𝒮ℂ) (M : ℝ) (hM : 0 < M) :
    Summable fun z : Eis => star (cubicFiniteRow P hg S z) * cubicFiniteRow P hg T z *
      W (‖eisEmbedding z‖ ^ 2 / M) := by
  have hW : Summable fun z : Eis => ‖W <| ‖eisEmbedding z‖ ^ 2 / M‖ := by
    simpa only [scaledRadialTest_apply] using
      actual_eisenstein_summable_norm <| scaledRadialTest W M hM
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hW
  intro z
  rw [norm_mul, norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _)
    <| mul_le_mul (cubicFiniteRow_norm_le_one P hg S z) (cubicFiniteRow_norm_le_one P hg T z)
      (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul 1

theorem cubic_gram_diagonal (S : Finset α)
    (W : 𝒮ℂ) (M : ℝ) (hM : 1 ≤ M) :
    ‖∑' z : Eis, star (cubicFiniteRow P hg S z) * cubicFiniteRow P hg S z *
        W (‖eisEmbedding z‖ ^ 2 / M)‖ ≤ diagonalControl W * M := by
  have hMp : 0 < M := by linarith
  have hs := cubic_pair_summable P hg S S W M hMp |>.norm
  refine norm_tsum_le_tsum_norm hs |>.trans <| hs.tsum_le_tsum ?_ (by
    simpa only [scaledRadialTest_apply] using
      actual_eisenstein_summable_norm <| scaledRadialTest W M hMp) |>.trans
    <| radial_weight_lattice_bound W M hM
  intro z
  rw [norm_mul, norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _)
    <| mul_le_mul (cubicFiniteRow_norm_le_one P hg S z) (cubicFiniteRow_norm_le_one P hg S z)
      (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul 1

end

private theorem norm_sq_finite_sum {β : Type*} (C : Finset β) (a r : β → ℂ) :
    (↑(‖∑ n ∈ C, a n * r n‖ ^ 2) : ℂ) =
      ∑ n ∈ C, ∑ m ∈ C, star (a n) * a m * (star (r n) * r m) := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp only [map_sum, map_mul, starRingEnd_apply]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro m hm
  ring

section
variable {α β : Type*}

section
variable (P : α → EisIdeal) [∀ i, P i |>.IsMaximal] (hg : ∀ i, goodLambda ∉ P i) (C : Finset β)
  (support : β → Finset α) (a : β → ℂ) (W : 𝒮ℂ) (M : ℝ) (hM : 0 < M)
include hM

theorem cubic_mean_summable :
    Summable fun z : Eis => W (‖eisEmbedding z‖ ^ 2 / M) *
      (↑(‖∑ n ∈ C, a n * cubicFiniteRow P hg (support n) z‖ ^ 2) : ℂ) := by
  have hs := summable_sum (s := C) fun n hn => summable_sum (s := C) fun m hm =>
    cubic_pair_summable P hg (support n) (support m) W M hM |>.mul_left <| star (a n) * a m
  apply hs.congr
  intro z
  rw [norm_sq_finite_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro m hm
  ring

theorem cubic_mean_expand :
    (∑' z : Eis, W (‖eisEmbedding z‖ ^ 2 / M) *
      (↑(‖∑ n ∈ C, a n * cubicFiniteRow P hg (support n) z‖ ^ 2) : ℂ)) =
      ∑ n ∈ C, ∑ m ∈ C, star (a n) * a m *
        ∑' z : Eis, star (cubicFiniteRow P hg (support n) z) * cubicFiniteRow P hg (support m) z *
          W (‖eisEmbedding z‖ ^ 2 / M) := by
  let f := fun n m z => star (a n) * a m *
    (star (cubicFiniteRow P hg (support n) z) * cubicFiniteRow P hg (support m) z *
      W (‖eisEmbedding z‖ ^ 2 / M))
  have hf (n m : β) : Summable <| f n m :=
    cubic_pair_summable P hg (support n) (support m) W M hM |>.mul_left _
  have heq (z : Eis) : W (‖eisEmbedding z‖ ^ 2 / M) *
      (↑(‖∑ n ∈ C, a n * cubicFiniteRow P hg (support n) z‖ ^ 2) : ℂ) =
        ∑ n ∈ C, ∑ m ∈ C, f n m z := by
    rw [norm_sq_finite_sum]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [f]
    ring
  rw [tsum_congr heq, Summable.tsum_finsetSum fun n hn => summable_sum fun m hm => hf n m]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Summable.tsum_finsetSum fun m hm => hf n m]
  apply Finset.sum_congr rfl
  intro m hm
  exact tsum_mul_left

end

variable [DecidableEq α] [DecidableEq β] (P : α → EisIdeal) [∀ i, P i |>.IsMaximal]
  (hinj : Function.Injective P) (hg : ∀ i, goodLambda ∉ P i) (C : Finset β)
  (support : β → Finset α) (hsupp : Set.InjOn support (↑C : Set β)) (N : ℝ) (hN : 0 ≤ N)
  (hNorm : ∀ n ∈ C, supportNorm P (support n) ≤ N) (a : β → ℂ) (W : 𝒮ℂ) (M : ℝ) (hM : 1 ≤ M)
include hinj hsupp hN hNorm hM

theorem cubic_initial_mean_bound :
    ‖∑' z : Eis, W (‖eisEmbedding z‖ ^ 2 / M) *
      (↑(‖∑ n ∈ C, a n * cubicFiniteRow P hg (support n) z‖ ^ 2) : ℂ)‖ ≤
        (diagonalControl W * M + pvControl W * N * C.card) * ∑ n ∈ C, ‖a n‖ ^ 2 := by
  have hMp : 0 < M := by linarith
  let D := diagonalControl W * M
  let B := pvControl W * N
  have hB := mul_nonneg (pvControl_nonneg W) hN
  let K := fun n m => ∑' z : Eis,
    star (cubicFiniteRow P hg (support n) z) * cubicFiniteRow P hg (support m) z *
      W (‖eisEmbedding z‖ ^ 2 / M)
  have hK (n : β) (hn : n ∈ C) (m : β) (hm : m ∈ C) :
      ‖K n m‖ ≤ (if n = m then D else 0) + B := by
    by_cases hnm : n = m
    · subst m
      simp only [ite_true]
      exact cubic_gram_diagonal P hg (support n) W M hM |>.trans <| le_add_of_nonneg_right hB
    · simp only [hnm, ite_false, zero_add]
      exact cubic_gram_offdiagonal_of_norm_le P hinj hg _ _
        (fun h => hnm <| hsupp hn hm h) N hN (hNorm n hn) (hNorm m hm) W M hMp
  have heq (n : β) (hn : n ∈ C) :
      (∑ m ∈ C, ‖a n‖ * ‖a m‖ * ((if n = m then D else 0) + B)) =
        D * ‖a n‖ ^ 2 + B * ‖a n‖ * ∑ m ∈ C, ‖a m‖ := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, hn, ite_true]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hcalc : (∑ n ∈ C, ∑ m ∈ C,
      ‖a n‖ * ‖a m‖ * ((if n = m then D else 0) + B)) =
      D * (∑ n ∈ C, ‖a n‖ ^ 2) + B * (∑ n ∈ C, ‖a n‖) ^ 2 := by
    rw [Finset.sum_congr rfl heq]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [cubic_mean_expand P hg C support a W M hMp]
  calc
    _ ≤ ∑ n ∈ C, ∑ m ∈ C, ‖star (a n) * a m * K n m‖ := norm_sum_le _ _ |>.trans <| Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ D * (∑ n ∈ C, ‖a n‖ ^ 2) + B * (∑ n ∈ C, ‖a n‖) ^ 2 :=
      le_of_le_of_eq (by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro m hm
      simp only [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (hK n hn m hm) <| mul_nonneg (norm_nonneg _) <| norm_nonneg _) hcalc
    _ ≤ D * (∑ n ∈ C, ‖a n‖ ^ 2) + B * ((C.card : ℝ) * ∑ n ∈ C, ‖a n‖ ^ 2) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hB
      simpa only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm] using
        Finset.sum_mul_sq_le_sq_mul_sq C (‖a ·‖) fun _ => (1 : ℝ)
    _ = _ := by ring

theorem cubic_initial_finite_bound (R : Finset Eis)
    (hR : ∀ z ∈ R, ‖eisEmbedding z‖ ^ 2 ≤ M) :
    (∑ z ∈ R, ‖∑ n ∈ C, a n * cubicFiniteRow P hg (support n) z‖ ^ 2) ≤
      (diagonalControl sieveCutoff * M + pvControl sieveCutoff * N * C.card) *
        ∑ n ∈ C, ‖a n‖ ^ 2 := by
  have hMp : 0 < M := by linarith
  let E : Eis → ℝ := fun z => ‖∑ n ∈ C, a n * cubicFiniteRow P hg (support n) z‖ ^ 2
  let F : Eis → ℝ := fun z => sieveBump (‖eisEmbedding z‖ ^ 2 / M) * E z
  let H : Eis → ℂ := fun z => sieveCutoff (‖eisEmbedding z‖ ^ 2 / M) * (E z : ℂ)
  have hF (z : Eis) : 0 ≤ F z := mul_nonneg sieveBump.nonneg <| sq_nonneg _
  have hH (z : Eis) : H z = (F z : ℂ) := by
    simp only [H, F, sieveCutoff_apply, Complex.ofReal_mul]
  have hHs : Summable H := cubic_mean_summable P hg C support a sieveCutoff M hMp
  have hFs : Summable F := hHs.norm.congr fun z => by
    rw [hH, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| hF z]
  have hsum : ‖∑' z : Eis, H z‖ = ∑' z : Eis, F z := by
    rw [tsum_congr hH, ← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg <| tsum_nonneg hF]
  calc
    _ = ∑ z ∈ R, F z := by
      apply Finset.sum_congr rfl
      intro z hz
      have ht0 : 0 ≤ ‖eisEmbedding z‖ ^ 2 / M := div_nonneg (sq_nonneg _) hMp.le
      have ht1 : ‖eisEmbedding z‖ ^ 2 / M ≤ 1 := div_le_one hMp |>.mpr <| hR z hz
      simp only [F, sieveBump_eq_one ht0 ht1, one_mul, E]
    _ ≤ ∑' z : Eis, F z := hFs.sum_le_tsum R fun z _ => hF z
    _ = ‖∑' z : Eis, H z‖ := hsum.symm
    _ ≤ _ := cubic_initial_mean_bound P hinj hg C support hsupp N hN hNorm
      a sieveCutoff M hM

end

theorem ideal_initial_cubic_sieve
    (F : EisIdeals) (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F, ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ P)
    (hsq : ∀ I ∈ F, Squarefree I)
    (N : ℕ) (hN : 1 ≤ N) (hnorm : ∀ I ∈ F, Ideal.absNorm I ≤ N)
    (a : EisIdeal → ℂ) (M : ℝ) (hM : 1 ≤ M) (R : Finset Eis)
    (hR : ∀ z ∈ R, ‖eisEmbedding z‖ ^ 2 ≤ M) :
    (∑ z ∈ R, ‖∑ I ∈ F, a I * idealSexticRow F hFpos hFgood I z ^ 2‖ ^ 2) ≤
      initialSieveConstant * (M + (N : ℝ) ^ 2) * ∑ I ∈ F, ‖a I‖ ^ 2 := by
  let := primePool_maximal F hFpos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsupp : Set.InjOn (idealSupport F) (↑F : Set EisIdeal) := fun I hI J hJ h => idealSupport_injective_on_squarefree F hI hJ (hsq I hI) (hsq J hJ) h
  have hNorm (I : EisIdeal) (hI : I ∈ F) :
      supportNorm (fun i : primePool F => i.val) (idealSupport F I) ≤ (N : ℝ) := by
    unfold supportNorm
    rw [idealSupport_product_eq F hI <| hsq I hI]
    exact_mod_cast hnorm I hI
  have hb := cubic_initial_finite_bound (fun i : primePool F => i.val)
    Subtype.val_injective (primePool_good F hFgood) F (idealSupport F) hsupp
    (N : ℝ) (by positivity) hNorm a M hM R hR
  change (∑ z ∈ R, ‖∑ I ∈ F, a I * idealSexticRow F hFpos hFgood I z ^ 2‖ ^ 2) ≤
    (diagonalControl sieveCutoff * M + pvControl sieveCutoff * (N : ℝ) * F.card) *
      ∑ I ∈ F, ‖a I‖ ^ 2 at hb
  have hsub : F ⊆ idealsUpTo N := by
    intro I hI
    apply mem_idealsUpTo.mpr
    constructor
    · apply Nat.one_le_iff_ne_zero.mpr
      rw [ne_eq, Ideal.absNorm_eq_zero_iff]
      exact hFpos I hI
    · exact hnorm I hI
  have hcard : (F.card : ℝ) ≤ 128 * (N : ℝ) := by
    have hh : (F.card : ℝ) ≤ 64 * ((N : ℝ) + 1) := by exact_mod_cast (Finset.card_le_card hsub |>.trans <| CompactScaleBridge.idealsUpTo_card_le N)
    linarith
  refine hb.trans <| mul_le_mul_of_nonneg_right ?_ <| Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiag := diagonalControl_nonneg sieveCutoff
  have hpv := pvControl_nonneg sieveCutoff
  have hmul := mul_le_mul_of_nonneg_left hcard <| mul_nonneg hpv (by positivity : (0 : ℝ) ≤ N)
  unfold initialSieveConstant
  nlinarith [mul_nonneg hdiag (sq_nonneg (N : ℝ)),
    mul_nonneg hpv (show 0 ≤ M by linarith)]

theorem primaryGenerator_inj_on_cubic_admissible {I J : EisIdeal}
    (hI : Admissible I) (hJ : Admissible J)
    (heq : primaryGenerator I = primaryGenerator J) : I = J := Eq.trans
    (primaryGenerator_spec I hI.2).1.symm
    <| Eq.trans (by rw [heq]) (primaryGenerator_spec J hJ.2).1

theorem idealSymbol_eq_idealSexticRow_sq
    (F : EisIdeals) (hFp : ∀ I ∈ F, I ≠ ⊥)
    (hFg : ∀ I ∈ F, ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ P)
    (I : EisIdeal) (hI : I ∈ F) (hsq : Squarefree I) (z : Eis) :
    eisEmbedding (CubicJacobiGlobal.idealSymbol I z) =
      idealSexticRow F hFp hFg I z ^ 2 := by
  rw [← CanonicalRowCompletion.idealRowHom_square]
  congr 1
  conv_lhs => rw [← idealSupport_product_eq F hI hsq, map_prod]
  unfold idealSexticRow finiteSquarefreeRow
  apply Finset.prod_congr rfl
  intro i hi
  apply CanonicalRowCompletion.idealRowHom_prime

theorem sieveNorm_initial (M N : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    sieveNorm M N ≤ QuadraticInitialBound.initialSieveConstant * (M + (⌈N⌉₊ : ℝ) ^ 2) := by
  let F := idealRange N
  let R := (idealRange M).image primaryGenerator
  have hF : ∀ I ∈ F, Admissible I := fun I hI => (mem_idealRange.mp hI).1
  have hFp := fun I hI => primaryGenerator_ne_zero_ideal I (hF I hI).2
  have hFg :=
    fun I hI P hP => (primaryPrime_spec P
      (primaryPrime_factor_ne_zero I P (hF I hI).2 hP)).2.1
  have hnat : 1 ≤ ⌈N⌉₊ := Nat.one_le_ceil_iff.mpr <| by linarith
  have hnorm : ∀ I ∈ F, Ideal.absNorm I ≤ ⌈N⌉₊ := fun I hI => Nat.cast_le.mp <| (mem_idealRange.mp hI).2.trans <| Nat.le_ceil N
  have hR : ∀ z ∈ R, ‖eisEmbedding z‖ ^ 2 ≤ M := by
    intro z hz
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hz
    rw [primaryGenerator_norm_sq I ((mem_idealRange.mp hI).1.2)]
    exact (mem_idealRange.mp hI).2
  have hgen : Set.InjOn primaryGenerator <| idealRange M := fun I hI J hJ heq => primaryGenerator_inj_on_cubic_admissible (mem_idealRange.mp hI).1 (mem_idealRange.mp hJ).1 heq
  apply FiniteSieveOperator.squared_norm_le_of_energy <| idealMatrix M N
  · have hc := (QuadraticInitialBound.initialSieveConstant_pos).le
    positivity
  intro a
  let aext (I : EisIdeal) : ℂ := if h : I ∈ F then a ⟨I, h⟩ else 0
  have hinner (z : Eis) :
      (∑ I ∈ F, aext I * (idealSexticRow F hFp hFg I z) ^ 2) =
        ∑ J : F, eisEmbedding (CubicJacobiGlobal.idealSymbol J.val z) * a J := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro J _
    rw [idealSymbol_eq_idealSexticRow_sq F hFp hFg J.val J.property (hF J.val J.property).1 z]
    simp only [aext, dite_eq_left J.property]
    change a J * (idealSexticRow F hFp hFg J.val z) ^ 2 =
      (idealSexticRow F hFp hFg J.val z) ^ 2 * a J
    exact mul_comm _ _
  have he := ideal_initial_cubic_sieve F hFp hFg
    (fun I hI => (hF I hI).1) ⌈N⌉₊ hnat hnorm aext M hM R hR
  have heR : (∑ z ∈ R, ‖∑ I ∈ F, aext I * (idealSexticRow F hFp hFg I z) ^ 2‖ ^ 2) =
      ∑ I : idealRange M, ‖∑ J : F, eisEmbedding (CubicJacobiGlobal.idealSymbol J.val <| primaryGenerator I.val) * a J‖ ^ 2 := by
    dsimp only [R]
    rw [Finset.sum_image fun I hI J hJ heq => hgen hI hJ heq]
    simp_rw [hinner]
    exact (Finset.sum_coe_sort _ _).symm
  rw [heR, show (∑ I ∈ F, ‖aext I‖ ^ 2) = ∑ J : F, ‖a J‖ ^ 2 by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro J _
    simp only [aext, dite_eq_left J.property]
    rfl] at he
  exact he

theorem extracted_norm_product (I : EisIdeal) (hI : I ≠ 0) :
    𝒩 I = 𝒩 (firstPart I) *
      𝒩 (secondPart I) ^ 2 * 𝒩 (cubePart I) ^ 3 := by
  conv_lhs => rw [cubic_factorization I hI]
  simp

theorem sieveNorm_mono {M N M' N' : ℝ} (hM : M ≤ M') (hN : N ≤ N') :
    sieveNorm M N ≤ sieveNorm M' N' := by
  apply family_squared_norm_le (fun I : idealRange M => I.val)
    (fun J : idealRange N => J.val) Subtype.val_injective Subtype.val_injective M' N'
  · intro I
    exact ⟨mem_idealRange.mp I.property |>.1, mem_idealRange.mp I.property |>.2.trans hM⟩
  · intro J
    exact ⟨mem_idealRange.mp J.property |>.1, mem_idealRange.mp J.property |>.2.trans hN⟩

section
variable (I : EisIdeal) (hI : primaryGenerator I ≠ 0)

def elementCharacter : Eis →* ℂ where
  toFun x := eisEmbedding <| CubicJacobiGlobal.idealSymbol I x
  map_one' := by rw [CubicJacobiGlobal.idealSymbol_map_one I hI, map_one]
  map_mul' x y := by rw [CubicJacobiGlobal.idealSymbol_map_mul I hI, map_mul]

theorem elementCharacter_norm_le_one (x : Eis) :
    ‖elementCharacter I hI x‖ ≤ 1 := by
  change ‖eisEmbedding <| CubicJacobiGlobal.idealSymbol I x‖ ≤ 1
  rw [← CanonicalRowCompletion.idealRowHom_square, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (CanonicalRowCompletion.idealRowHom_norm x I) 2 |>.trans_eq <| by norm_num

end

theorem element_block_energy_le {a b c n : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype n]
    [DecidableEq a] [DecidableEq b] [DecidableEq n]
    (A : a → EisIdeal) (B : b → EisIdeal) (D : c → Eis)
    (cols : n → EisIdeal) (hc : ∀ j, primaryGenerator (cols j) ≠ 0) (coef : n → ℂ) :
    (∑ l, ∑ k, ∑ i, ‖∑ j, coef j * elementCharacter (cols j) (hc j)
      (primaryGenerator (A i) * primaryGenerator (B k) ^ 2 * D l)‖ ^ 2) ≤
      (Fintype.card c : ℝ) *
        min ((Fintype.card b : ℝ) * squaredNorm (fun i j => idealKernel (cols j) <| A i))
          ((Fintype.card a : ℝ) * squaredNorm (fun k j => idealKernel (cols j) <| B k)) *
        ∑ j, ‖coef j‖ ^ 2 := by
  have he (i : a) (k : b) (l : c) :
      (∑ j, coef j * elementCharacter (cols j) (hc j)
        (primaryGenerator (A i) * primaryGenerator (B k) ^ 2 * D l)) =
      ∑ j, idealKernel (cols j) (A i) * star (idealKernel (cols j) <| B k) *
        coef j * elementCharacter (cols j) (hc j) (D l) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, map_mul, map_pow]
    change coef j * (idealKernel (cols j) (A i) * idealKernel (cols j) (B k) ^ 2 *
      elementCharacter (cols j) (hc j) (D l)) = _
    rw [idealKernel_square_eq_star]
    ring
  simp_rw [he]
  apply cube_family_block_energy_le
  · exact fun i j => idealKernel_norm_le_one _ _
  · exact fun k j => idealKernel_norm_le_one _ _
  · exact fun l j => elementCharacter_norm_le_one _ _ _

section
variable (I : EisIdeal)

def goodPart : EisIdeal := CanonicalQuadraticSieve.goodSquarefreePart I

def badPart : EisIdeal :=
  ∏ P ∈ CanonicalQuadraticSieve.badPrimeSupport I, P

theorem goodPart_admissible : Admissible <| goodPart I := by
  have h := CanonicalQuadraticSieve.goodSquarefreePart_admissible I
  exact ⟨h.2.1, CanonicalQuadraticSieve.primaryGenerator_admissible _ h⟩

theorem badPart_mul_goodPart (hI : Squarefree I) :
    badPart I * goodPart I = I := CanonicalQuadraticSieve.squarefree_bad_good_product I hI

def extractedGenerator : Eis :=
  primaryGenerator (goodPart <| firstPart I) *
    primaryGenerator (goodPart <| secondPart I) ^ 2 *
    idealGenerator (cubePart I) ^ 3 *
    (idealGenerator (badPart <| firstPart I) * idealGenerator (badPart <| secondPart I) ^ 2)

theorem span_extractedGenerator (hI : I ≠ 0) :
    ⟮extractedGenerator I⟯ = I := by
  change CanonicalRowCompletion.principalIdealHom (extractedGenerator I) = I
  unfold extractedGenerator
  simp only [map_mul, map_pow]
  change ⟮primaryGenerator (goodPart <| firstPart I)⟯ *
    ⟮primaryGenerator (goodPart <| secondPart I)⟯ ^ 2 *
    ⟮idealGenerator (cubePart I)⟯ ^ 3 *
    (⟮idealGenerator (badPart <| firstPart I)⟯ *
      ⟮idealGenerator (badPart <| secondPart I)⟯ ^ 2) = I
  rw [primaryGenerator_spec _ (goodPart_admissible <| firstPart I).2 |>.1,
    primaryGenerator_spec _ (goodPart_admissible <| secondPart I).2 |>.1,
    span_idealGenerator, span_idealGenerator, span_idealGenerator]
  calc
    _ = badPart (firstPart I) * goodPart (firstPart I) *
        (badPart (secondPart I) * goodPart (secondPart I)) ^ 2 * cubePart I ^ 3 := by
      grind
    _ = I :=
      Eq.trans (by
      rw [badPart_mul_goodPart _ <| firstPart_squarefree I,
        badPart_mul_goodPart _ <| secondPart_squarefree I]) (cubic_factorization I hI).symm

end

theorem element_cubic_extraction (z : Eis) (hz : z ≠ 0) :
    ∃ u : Eisˣ, z = u.val * extractedGenerator ⟮z⟯ := by
  have ha :=
    Ideal.span_singleton_eq_span_singleton.mp <| span_extractedGenerator _ <| Ideal.span_singleton_eq_bot.not.mpr hz
  obtain ⟨u, hu⟩ := ha
  exact ⟨u, by simpa only [mul_comm] using hu.symm⟩

theorem badPart_sector (I : EisIdeal) :
    ∃ E : CanonicalQuadraticSieve.fixedBadPrimes.powerset, badPart I = ∏ P ∈ E.val, P := ⟨⟨CanonicalQuadraticSieve.badPrimeSupport I,
    Finset.mem_powerset.mpr <| CanonicalQuadraticSieve.badPrimeSupport_subset I⟩, rfl⟩

section
variable (R : Finset Eis)

def firstImage : EisIdeals :=
  R.image fun z => goodPart <| firstPart ⟮z⟯

def secondImage : EisIdeals :=
  R.image fun z => goodPart <| secondPart ⟮z⟯

def cubeImage : EisIdeals :=
  R.image fun z => cubePart ⟮z⟯

def sourceFactor (d : Eisˣ × CanonicalQuadraticSieve.fixedBadPrimes.powerset ×
      CanonicalQuadraticSieve.fixedBadPrimes.powerset × cubeImage R) : Eis :=
  d.1.val * idealGenerator d.2.2.2.val ^ 3 *
    (idealGenerator (∏ P ∈ d.2.1.val, P) * idealGenerator (∏ P ∈ d.2.2.1.val, P) ^ 2)

end

theorem full_element_extraction_energy {n : Type*} [Fintype n] [DecidableEq n]
    (R : Finset Eis) (hR : ∀ z ∈ R, z ≠ 0)
    (cols : n → EisIdeal) (hc : ∀ j, primaryGenerator (cols j) ≠ 0) (coef : n → ℂ) :
    (∑ z ∈ R, ‖∑ j, coef j * elementCharacter (cols j) (hc j) z‖ ^ 2) ≤
      (96 : ℝ) * (cubeImage R).card *
        min ((secondImage R).card * squaredNorm
            (fun (i : firstImage R) j => idealKernel (cols j) i.val))
          ((firstImage R).card * squaredNorm
            (fun (k : secondImage R) j => idealKernel (cols j) k.val)) *
        ∑ j, ‖coef j‖ ^ 2 := by
  let := PrimaryIdealUnitReindex.finite_units
  let : Fintype Eisˣ := Fintype.ofFinite _
  let D := Eisˣ × CanonicalQuadraticSieve.fixedBadPrimes.powerset ×
    CanonicalQuadraticSieve.fixedBadPrimes.powerset × cubeImage R
  let T := D × secondImage R × firstImage R
  let reconstruct : T → Eis := fun p => primaryGenerator p.2.2.val *
    primaryGenerator p.2.1.val ^ 2 * sourceFactor R p.1
  let E := fun z => ‖∑ j, coef j * elementCharacter (cols j) (hc j) z‖ ^ 2
  have hcover : R ⊆ Finset.univ.image reconstruct := by
    intro z hz
    let I : EisIdeal := ⟮z⟯
    obtain ⟨u, hu⟩ := element_cubic_extraction z <| hR z hz
    obtain ⟨e, he⟩ := badPart_sector <| firstPart I
    obtain ⟨f, hf⟩ := badPart_sector <| secondPart I
    let a : firstImage R := ⟨goodPart <| firstPart I, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
    let b : secondImage R := ⟨goodPart <| secondPart I, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
    let c : cubeImage R := ⟨cubePart I, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
    refine Finset.mem_image.mpr ⟨((u, e, f, c), b, a), Finset.mem_univ _, ?_⟩
    change primaryGenerator (goodPart <| firstPart I) *
      primaryGenerator (goodPart <| secondPart I) ^ 2 *
        (u.val * idealGenerator (cubePart I) ^ 3 *
          (idealGenerator (∏ P ∈ e.val, P) * idealGenerator (∏ P ∈ f.val, P) ^ 2)) = z
    rw [hu]
    change _ = u.val * extractedGenerator I
    unfold extractedGenerator
    rw [he, hf]
    ring
  have hsum : (∑ z ∈ R, E z) ≤ ∑ p : T, E (reconstruct p) := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => sq_nonneg _)
      <| Finset.sum_image_le_of_nonneg fun _ _ => sq_nonneg _
  have hb := element_block_energy_le
    (fun i : firstImage R => i.val) (fun k : secondImage R => k.val)
    (sourceFactor R) cols hc coef
  have hcard : Fintype.card D = 96 * (cubeImage R).card := by
    simp only [D, Fintype.card_prod, Fintype.card_coe, show Fintype.card Eisˣ = 6 by
      simpa only [Nat.card_eq_fintype_card] using PrimaryIdealUnitReindex.card_units_eq_six,
      CanonicalQuadraticSieve.fixedBadPrimes_powerset_card]
    omega
  have heq : (∑ p : T, E (reconstruct p)) =
      ∑ l : D, ∑ k : secondImage R, ∑ i : firstImage R,
        ‖∑ j, coef j * elementCharacter (cols j) (hc j)
          (primaryGenerator i.val * primaryGenerator k.val ^ 2 * sourceFactor R l)‖ ^ 2 := by
    simp only [T, Fintype.sum_prod_type, E, reconstruct]
  rw [heq] at hsum
  apply hsum.trans
  dsimp only [D] at hcard
  convert hb using 1
  simp only [hcard, Nat.cast_mul, Nat.cast_ofNat, Fintype.card_coe]

theorem extracted_parts_ne_zero (I : EisIdeal) (hI : I ≠ 0) :
    firstPart I ≠ 0 ∧ secondPart I ≠ 0 ∧ cubePart I ≠ 0 := by
  rw [cubic_factorization I hI, mul_ne_zero_iff, mul_ne_zero_iff,
    pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0),
    pow_ne_zero_iff (by decide : (3 : ℕ) ≠ 0)] at hI
  grind

theorem goodPart_norm_le (I : EisIdeal) (hI : Squarefree I) :
    𝒩 (goodPart I) ≤ Ideal.absNorm I := by
  exact_mod_cast CanonicalQuadraticSieve.goodSquarefreePart_norm_le I hI

theorem full_element_extraction_norm_bound {n : Type*} [Fintype n] [DecidableEq n]
    (R : Finset Eis) (hR : ∀ z ∈ R, z ≠ 0)
    (X Y H N : ℝ) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hH : 1 ≤ H)
    (hfirst : ∀ z ∈ R, 𝒩 (firstPart ⟮z⟯) ≤ X)
    (hsecond : ∀ z ∈ R, 𝒩 (secondPart ⟮z⟯) ≤ Y)
    (hcube : ∀ z ∈ R, 𝒩 (cubePart ⟮z⟯) ≤ H)
    (cols : n → EisIdeal) (hinj : Function.Injective cols)
    (hcols : ∀ j, Admissible (cols j) ∧ 𝒩 (cols j) ≤ N)
    (coef : n → ℂ) :
    (∑ z ∈ R, ‖∑ j, coef j * elementCharacter (cols j) (hcols j).1.2 z‖ ^ 2) ≤
      (96 * 128 ^ 2 : ℝ) * H *
        min (Y * sieveNorm X N) (X * sieveNorm Y N) * ∑ j, ‖coef j‖ ^ 2 := by
  have ha : ∀ I ∈ firstImage R, Admissible I ∧ 𝒩 I ≤ X := by
    intro I hI
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨goodPart_admissible _, goodPart_norm_le _ (firstPart_squarefree _) |>.trans <| hfirst z hz⟩
  have hb : ∀ I ∈ secondImage R, Admissible I ∧ 𝒩 I ≤ Y := by
    intro I hI
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨goodPart_admissible _, goodPart_norm_le _ (secondPart_squarefree _) |>.trans <| hsecond z hz⟩
  have hca :=
    DescentFiberCost.finite_ideal_count_real _ X hX
      (fun I hI => primaryGenerator_ne_zero_ideal I (ha I hI).1.2) fun I hI => ha I hI |>.2
  have hcb :=
    DescentFiberCost.finite_ideal_count_real _ Y hY
      (fun I hI => primaryGenerator_ne_zero_ideal I (hb I hI).1.2) fun I hI => hb I hI |>.2
  have hcc : (cubeImage R |>.card : ℝ) ≤ 128 * H := by
    apply DescentFiberCost.finite_ideal_count_real _ H hH
    · intro I hI
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hI
      exact extracted_parts_ne_zero _ (Ideal.span_singleton_eq_bot.not.mpr <| hR z hz) |>.2.2
    · intro I hI
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hI
      exact hcube z hz
  have hna := family_squared_norm_le (fun I : firstImage R => I.val) cols
    Subtype.val_injective hinj X N (fun I => ha I.val I.property) hcols
  have hmin : min ((secondImage R).card * squaredNorm
      (fun (i : firstImage R) j => idealKernel (cols j) i.val))
      ((firstImage R).card * squaredNorm
      (fun (k : secondImage R) j => idealKernel (cols j) k.val)) ≤
      128 * min (Y * sieveNorm X N) (X * sieveNorm Y N) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 128)]
    apply min_le_min
    · exact le_of_le_of_eq (mul_le_mul hcb hna (squaredNorm_nonneg _) <| by positivity) <| by ring
    · exact le_of_le_of_eq (mul_le_mul hca (family_squared_norm_le (fun I : secondImage R => I.val) cols
          Subtype.val_injective hinj Y N (fun I => hb I.val I.property) hcols) (squaredNorm_nonneg _) <| by positivity) <| by ring
  have hn : 0 ≤ min ((secondImage R).card * squaredNorm
      (fun (i : firstImage R) j => idealKernel (cols j) i.val))
      ((firstImage R).card * squaredNorm
      (fun (k : secondImage R) j => idealKernel (cols j) k.val)) := le_min (mul_nonneg (Nat.cast_nonneg _) <| squaredNorm_nonneg _)
      <| mul_nonneg (Nat.cast_nonneg _) <| squaredNorm_nonneg _
  calc
    _ ≤ _ := full_element_extraction_energy R hR cols (fun j => hcols j |>.1.2) coef
    _ ≤ 96 * (128 * H) * (128 * min (Y * sieveNorm X N) (X * sieveNorm Y N)) *
        ∑ j, ‖coef j‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ <| Finset.sum_nonneg fun _ _ => sq_nonneg _
      gcongr <;> linarith
    _ = _ := by ring

theorem cubePart_norm_le_of_block (I : EisIdeal) (hI : I ≠ 0)
    (X Y H : ℝ) (hX : 0 < X) (hY : 0 < Y) (hH : 0 ≤ H)
    (hx : X ≤ 𝒩 (firstPart I))
    (hy : Y ≤ 𝒩 (secondPart I))
    (hN : 𝒩 I ≤ X * Y ^ 2 * H ^ 3) :
    𝒩 (cubePart I) ≤ H := by
  have hp := extracted_norm_product I hI
  have hxy :=
    mul_le_mul hx (pow_le_pow_left₀ hY.le hy 2) (sq_nonneg _) <| Nat.cast_nonneg _
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hH
  apply mul_le_mul_iff_right₀ (mul_pos hX <| sq_pos_of_pos hY) |>.mp
  exact le_trans (mul_le_mul_of_nonneg_right hxy <| by positivity) <| le_of_eq_of_le hp.symm hN

theorem full_element_dyadic_block_bound {n : Type*} [Fintype n] [DecidableEq n]
    (R : Finset Eis) (hR : ∀ z ∈ R, z ≠ 0)
    (M X Y N : ℝ) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hXY : X * Y ^ 2 ≤ M)
    (hfirst : ∀ z ∈ R, X ≤ 𝒩 (firstPart ⟮z⟯) ∧
      𝒩 (firstPart ⟮z⟯) ≤ 2 * X)
    (hsecond : ∀ z ∈ R, Y ≤ 𝒩 (secondPart ⟮z⟯) ∧
      𝒩 (secondPart ⟮z⟯) ≤ 2 * Y)
    (hnorm : ∀ z ∈ R, 𝒩 ⟮z⟯ ≤ M)
    (cols : n → EisIdeal) (hinj : Function.Injective cols)
    (hcols : ∀ j, Admissible (cols j) ∧ 𝒩 (cols j) ≤ N)
    (coef : n → ℂ) :
    (∑ z ∈ R, ‖∑ j, coef j * elementCharacter (cols j) (hcols j).1.2 z‖ ^ 2) ≤
      (192 * 128 ^ 2 : ℝ) * (M / (X * Y ^ 2)) ^ᵣ (1 / 3) *
        min (Y * sieveNorm (2 * X) N) (X * sieveNorm (2 * Y) N) * ∑ j, ‖coef j‖ ^ 2 := by
  have hp : 0 < X * Y ^ 2 := by positivity
  have hq : 1 ≤ M / (X * Y ^ 2) := le_div_iff₀ hp |>.mpr <| by simpa using hXY
  have hH : 1 ≤ (M / (X * Y ^ 2)) ^ᵣ (1 / 3) :=
    Real.one_le_rpow hq <| by norm_num
  have hpow : ((M / (X * Y ^ 2)) ^ᵣ (1 / 3)) ^ 3 = M / (X * Y ^ 2) := by
    simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (by linarith : 0 ≤ M / (X * Y ^ 2)) (by decide : (3 : ℕ) ≠ 0)
  have hcube : ∀ z ∈ R, 𝒩 (cubePart ⟮z⟯) ≤
      (M / (X * Y ^ 2)) ^ᵣ (1 / 3) := by
    intro z hz
    apply cubePart_norm_le_of_block _ (Ideal.span_singleton_eq_bot.not.mpr <| hR z hz)
      X Y _ (by linarith) (by linarith) (by linarith) (hfirst z hz).1 (hsecond z hz).1
    rw [hpow, mul_div_cancel₀ _ hp.ne']
    exact hnorm z hz
  have hb := full_element_extraction_norm_bound R hR (2 * X) (2 * Y) _ N
    (by linarith) (by linarith) hH (fun z hz => hfirst z hz |>.2)
    (fun z hz => hsecond z hz |>.2) hcube cols hinj hcols coef
  convert hb using 1
  grind

end OAI.SevenEighths.CubicSieve
