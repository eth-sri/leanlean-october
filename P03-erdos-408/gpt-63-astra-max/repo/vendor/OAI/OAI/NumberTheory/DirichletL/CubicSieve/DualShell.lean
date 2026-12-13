module

public import OAI.NumberTheory.DirichletL.CubicSieve.GaussNorm
public import OAI.NumberTheory.DirichletL.CubicSieve.FullNorm

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge

def pairPrime (I J : EisIdeal) : PrimeIndex I ⊕ PrimeIndex J → EisIdeal :=
  Sum.elim Subtype.val Subtype.val

instance pairPrime_maximal (I J : EisIdeal) (P : PrimeIndex I ⊕ PrimeIndex J) :
    pairPrime I J P |>.IsMaximal := by
  cases P <;> exact primeIndexMaximal _ _

section
variable (I J : EisIdeal)

section
variable (hI : Admissible I) (hJ : Admissible J)
include hI hJ

lemma pairPrime_good
    (P : PrimeIndex I ⊕ PrimeIndex J) : goodLambda ∉ pairPrime I J P := by
  cases P with
  | inl P => exact primeIndex_good I hI.2 P
  | inr P => exact primeIndex_good J hJ.2 P

lemma pairPrime_coprime
    (hcop : IsCoprime I J) : Pairwise <| Function.onFun IsCoprime <| pairPrime I J := by
  have cross (P : PrimeIndex I) (Q : PrimeIndex J) : IsCoprime P.val Q.val := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply top_unique
    rw [← hcop.sup_eq]
    exact sup_le_sup (primeIndex_le I (primaryGenerator_ne_zero_ideal I hI.2) P)
      <| primeIndex_le J (primaryGenerator_ne_zero_ideal J hJ.2) Q
  intro P Q hPQ
  cases P with
  | inl P => cases Q with
    | inl Q =>
      exact CanonicalRowCompletion.primeIndex_pairwise_coprime I fun he => hPQ <| congrArg Sum.inl he
    | inr Q => exact cross P Q
  | inr P => cases Q with
    | inl Q => exact cross Q P |>.symm
    | inr Q =>
      exact CanonicalRowCompletion.primeIndex_pairwise_coprime J fun he => hPQ <| congrArg Sum.inr he

lemma pairPrime_product :
    (∏ P, pairPrime I J P) = I * J := by
  rw [Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) (primeIndex_product I hI) <| primeIndex_product J hJ

end

def pairExponent : PrimeIndex I ⊕ PrimeIndex J → ℕ :=
  Sum.elim (fun _ => 4) fun _ => 2

lemma pairExponent_nonprincipal (hI : Admissible I) (hJ : Admissible J)
    (P : PrimeIndex I ⊕ PrimeIndex J) :
    actualSextic (pairPrime I J P) (pairPrime_good I J hI hJ P) ^ pairExponent I J P ≠ 1 := by
  cases P with
  | inl P => exact cubicExponent_nonprincipal P.val (primeIndex_good I hI.2 P) true
  | inr P => exact cubicExponent_nonprincipal P.val (primeIndex_good J hJ.2 P) false

end

section
variable (I : EisIdeal) (hI : Admissible I) (z : Eis)

lemma primeIndex_cubic_row :
    finiteSexticRow (fun P : PrimeIndex I => P.val) (primeIndex_good I hI.2) (fun _ => 2) z =
      cubicRow I z := CompletedGauss.cubicRow_mk I hI.2 z |>.symm.trans
    <| CubicEisenstein.cubicRow_eq_idealSymbol I hI.2 hI.1 z

lemma primeIndex_conjugate_cubic_row :
    finiteSexticRow (fun P : PrimeIndex I => P.val) (primeIndex_good I hI.2) (fun _ => 4) z =
      star (cubicRow I z) := by
  have he : finiteSexticRow (fun P : PrimeIndex I => P.val) (primeIndex_good I hI.2) (fun _ => 4) z =
      finiteSexticRow (fun P : PrimeIndex I => P.val) (primeIndex_good I hI.2) (fun _ => 2) z ^ 2 := by
    simp only [finiteSexticRow, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro P hP
    rw [MulChar.pow_apply' _ (by decide : (4 : ℕ) ≠ 0),
      MulChar.pow_apply' _ (by decide : (2 : ℕ) ≠ 0), ← pow_mul]
  rw [he, primeIndex_cubic_row I hI, cubicRow_square_eq_star]

end

section
variable (I J : EisIdeal) (hI : Admissible I) (hJ : Admissible J)
include hI hJ

lemma pairPrime_row (z : Eis) :
    finiteSexticRow (pairPrime I J) (pairPrime_good I J hI hJ) (pairExponent I J) z =
      star (cubicRow I z) * cubicRow J z := by
  unfold finiteSexticRow
  rw [Fintype.prod_sum_type]
  change finiteSexticRow (fun P : PrimeIndex I => P.val) (primeIndex_good I hI.2) (fun _ => 4) z *
    finiteSexticRow (fun P : PrimeIndex J => P.val) (primeIndex_good J hJ.2) (fun _ => 2) z = _
  rw [primeIndex_conjugate_cubic_row I hI, primeIndex_cubic_row J hJ]

lemma pairPrime_modulus :
    ⟮primaryGenerator I * primaryGenerator J⟯ = ∏ P, pairPrime I J P := by
  rw [pairPrime_product I J hI hJ, ← Ideal.span_singleton_mul_span_singleton,
    primaryGenerator_spec I hI.2 |>.1, primaryGenerator_spec J hJ.2 |>.1]

end
open scoped SchwartzMap
open ConcreteTraceCRT EisensteinSchwartzPoisson GaussGeneratorTransport

section
variable (I J : EisIdeal) (hI : Admissible I) (hJ : Admissible J) (hcop : IsCoprime I J)
include hcop

def pairPrincipalRow : Eis ⧸ ⟮primaryGenerator I * primaryGenerator J⟯ → ℂ :=
  principalSexticRow (pairPrime I J) (pairPrime_coprime I J hI hJ hcop)
    (pairPrime_good I J hI hJ) (pairExponent I J) (primaryGenerator I * primaryGenerator J)
    <| pairPrime_modulus I J hI hJ

lemma pairPrincipalRow_mk (z : Eis) :
    pairPrincipalRow I J hI hJ hcop (Ideal.Quotient.mk _ z) =
      star (cubicRow I z) * cubicRow J z := by
  unfold pairPrincipalRow
  rw [principalSexticRow_mk (pairPrime I J) (pairPrime_coprime I J hI hJ hcop)
    (pairPrime_good I J hI hJ) (pairExponent I J) _ (pairPrime_modulus I J hI hJ) z,
    pairPrime_row I J hI hJ]

lemma pairPrincipalGauss_eq :
    principalNormalizedGauss (pairPrime I J) (pairPrime_coprime I J hI hJ hcop)
      (pairPrime_good I J hI hJ) (pairExponent I J)
      (primaryGenerator I * primaryGenerator J) (pairPrime_modulus I J hI hJ)
      (mul_ne_zero hI.2 hJ.2) = cubicPairGauss I J hI hJ := by
  let a := primaryGenerator I
  let b := primaryGenerator J
  let := finite_quotient_span <| mul_ne_zero hI.2 hJ.2
  let : Fintype <| Eis ⧸ ⟮a * b⟯ := Fintype.ofFinite _
  let := finite_quotient_product hI.2 hJ.2
  let : Fintype <| Eis ⧸ ⟮a⟯ * ⟮b⟯ := Fintype.ofFinite _
  let := finite_quotient_span hI.2
  let e :=
    Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton a b).symm
  have hnorm : (‖eisEmbedding <| a * b‖ : ℂ) = (‖eisEmbedding a‖ : ℂ) * (‖eisEmbedding b‖ : ℂ) := by
    rw [map_mul, norm_mul, Complex.ofReal_mul]
  dsimp only [principalNormalizedGauss, cubicPairGauss]
  rw [hnorm]
  congr 1
  rw [← Equiv.sum_comp e.toEquiv]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  change pairPrincipalRow I J hI hJ hcop (Ideal.Quotient.mk _ z) * _ = _
  rw [pairPrincipalRow_mk]
  simp only [e, a, b, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, Ideal.quotEquivOfEq_mk, Ideal.Quotient.factor_mk]
  rw [← MulChar.star_apply', principalCubicCharacter_mk I hI, principalCubicCharacter_mk J hJ]
  congr 1

lemma pairPrincipalGauss_separation :
    principalNormalizedGauss (pairPrime I J) (pairPrime_coprime I J hI hJ hcop)
      (pairPrime_good I J hI hJ) (pairExponent I J)
      (primaryGenerator I * primaryGenerator J) (pairPrime_modulus I J hI hJ)
      (mul_ne_zero hI.2 hJ.2) = star (gaussTwo I hI.2) * gaussTwo J hJ.2 := by
  rw [pairPrincipalGauss_eq I J hI hJ hcop, cubicPairGauss_separation I J hI hJ hcop]

theorem cubic_pair_poisson (W : 𝒮ℂ) (M : ℝ) (hM : 0 < M) :
    (∑' z : Eis, star (cubicRow I z) * cubicRow J z * W (‖eisEmbedding z‖ ^ 2 / M)) =
      (M : ℂ) * (star (gaussTwo I hI.2) * gaussTwo J hJ.2) /
        (‖eisEmbedding <| primaryGenerator I * primaryGenerator J‖ : ℂ) *
      ∑' h : Eis, cubicRow I h * star (cubicRow J h) *
        paperRadialFourier W (M * ‖eisEmbedding h‖ ^ 2 /
          ‖eisEmbedding <| primaryGenerator I * primaryGenerator J‖ ^ 2) := by
  let c := primaryGenerator I * primaryGenerator J
  have hc0 : c ≠ 0 := mul_ne_zero hI.2 hJ.2
  let := finite_quotient_span hc0
  let : Fintype <| Eis ⧸ ⟮c⟯ := Fintype.ofFinite _
  let e := Ideal.quotEquivOfEq <| pairPrime_modulus I J hI hJ
  let := Fintype.ofEquiv (Eis ⧸ ⟮c⟯) e.toEquiv
  let (P : PrimeIndex I ⊕ PrimeIndex J) : Fintype <| Eis ⧸ pairPrime I J P := Fintype.ofFinite _
  let row := pairPrincipalRow I J hI hJ hcop
  let ψ := eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates c hc0
  let G := ∑ r : Eis ⧸ ⟮c⟯, row r * ψ r
  have ht (h : Eis) :
      (∑ r : Eis ⧸ ⟮c⟯, row r * ψ (Ideal.Quotient.mk ⟮c⟯ h * r)) =
        cubicRow I h * star (cubicRow J h) * G := by
    have hh := canonical_principal_gauss_transform_of_nontrivial (pairPrime I J)
      (pairPrime_coprime I J hI hJ hcop) (pairPrime_good I J hI hJ) (pairExponent I J)
      (pairExponent_nonprincipal I J hI hJ) c (pairPrime_modulus I J hI hJ) ψ
      <| Ideal.Quotient.mk ⟮c⟯ h
    change (∑ r, row r * ψ (Ideal.Quotient.mk ⟮c⟯ h * r)) =
      star (row <| Ideal.Quotient.mk ⟮c⟯ h) * G at hh
    change (∑ r, row r * ψ (Ideal.Quotient.mk ⟮c⟯ h * r)) =
      star (pairPrincipalRow I J hI hJ hcop <| Ideal.Quotient.mk _ h) * G at hh
    rw [pairPrincipalRow_mk I J hI hJ hcop h, star_mul, star_star,
      mul_comm (star <| cubicRow J h) <| cubicRow I h] at hh
    exact hh
  have hp := actual_radial_paper_poisson_trace W M hM c hc0 row
  change (∑' z : Eis, row (Ideal.Quotient.mk ⟮c⟯ z) * W (‖eisEmbedding z‖ ^ 2 / M)) =
      (M / ‖eisEmbedding c‖ ^ 2 : ℝ) • ∑' h : Eis,
        (∑ r : Eis ⧸ ⟮c⟯, row r * ψ (Ideal.Quotient.mk ⟮c⟯ h * r)) *
          paperRadialFourier W (M * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) at hp
  simp_rw [ht] at hp
  have hsum : (∑' h : Eis, cubicRow I h * star (cubicRow J h) * G *
      paperRadialFourier W (M * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2)) =
      G * ∑' h : Eis, cubicRow I h * star (cubicRow J h) *
        paperRadialFourier W (M * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro h
    ring
  rw [hsum] at hp
  have hrow (z : Eis) : row (Ideal.Quotient.mk ⟮c⟯ z) =
      star (cubicRow I z) * cubicRow J z :=
    pairPrincipalRow_mk I J hI hJ hcop z
  simp_rw [hrow] at hp
  rw [hp]
  have hn :=
    Complex.ofReal_ne_zero.mpr <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero hc0
  have hGauss := pairPrincipalGauss_separation I J hI hJ hcop
  change G / (‖eisEmbedding c‖ : ℂ) = star (gaussTwo I hI.2) * gaussTwo J hJ.2 at hGauss
  have hG := div_eq_iff hn |>.mp hGauss
  change ((M / ‖eisEmbedding c‖ ^ 2 : ℝ) : ℂ) * (G * _) = _
  rw [← mul_assoc]
  congr 1
  change ((M / ‖eisEmbedding c‖ ^ 2 : ℝ) : ℂ) * G =
    (M : ℂ) * (star (gaussTwo I hI.2) * gaussTwo J hJ.2) / (‖eisEmbedding c‖ : ℂ)
  rw [hG]
  push_cast
  field_simp [hn]

end
open FourierBridge

theorem cubic_radial_kernel_transfer (W : 𝒮ℂ) (Lr Lc : ℝ)
    (hLr : 0 ≤ Lr) (hLc : 0 ≤ Lc) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
        (ε : ℝ) (hε : 0 < ε) (M N : ℝ) (_hN : 0 ≤ N)
        (rows : m → Eis) (cols : n → EisIdeal)
        (_hr : Function.Injective rows) (_hc : Function.Injective cols)
        (_hrows : ∀ i, rows i ≠ 0 ∧ 𝒩 ⟮rows i⟯ ≤ M)
        (_hcols : ∀ j, Admissible (cols j) ∧ 𝒩 (cols j) ≤ N)
        (a b : n → ℂ) (E : ℝ) (_hE : 0 ≤ E)
        (_ha : (∑ j, ‖a j‖ ^ 2) ≤ E) (_hb : (∑ j, ‖b j‖ ^ 2) ≤ E)
        (x : m → ℝ) (y : n → ℝ) (_hx : ∀ i, |x i| ≤ Lr) (_hy : ∀ j, |y j| ≤ Lc),
        (1 + R) ^ A *
          (∑ i, ‖∑ j, ∑ k, (if IsCoprime (cols j) <| cols k then
            star (cubicRow (cols j) (rows i) * a j) *
              (cubicRow (cols k) (rows i) * b k) else 0) *
            paperRadialFourier W (R * Real.exp (x i + (y j + y k)))‖) ≤
          C * (elementSieveNorm M N *
            (IdealCoprimeSieveOperator.supportConstant ε hε * N ^ ε) * E) := by
  obtain ⟨C, hC, htransfer⟩ := QuadraticKernelTransfer.radial_matrix_kernel_transfer
    W Lr (2 * Lc) hLr (by positivity) A
  refine ⟨C, hC, ?_⟩
  intro R hR m n _ _ _ _ ε hε M N hN rows cols hr hc hrows hcols a b E hE ha hb x y hx hy
  let c : m → n × n → ℂ := fun i p => if IsCoprime (cols p.1) <| cols p.2 then
    star (cubicRow (cols p.1) (rows i) * a p.1) *
      (cubicRow (cols p.2) (rows i) * b p.2) else 0
  let H := elementSieveNorm M N * (IdealCoprimeSieveOperator.supportConstant ε hε * N ^ ε) * E
  have hfac : 0 ≤ elementSieveNorm M N * (IdealCoprimeSieveOperator.supportConstant ε hε * N ^ ε) :=
    mul_nonneg (elementSieveNorm_nonneg _ _)
      <| mul_nonneg (IdealCoprimeSieveOperator.supportConstant_pos ε hε).le <| Real.rpow_nonneg hN _
  have hH := mul_nonneg hfac hE
  have hyy (p : n × n) : |y p.1 + y p.2| ≤ 2 * Lc :=
    abs_add_le _ _ |>.trans <| by linarith [hy p.1, hy p.2]
  have hphase (t : ℝ) : (∑ i, ‖∑ p : n × n, c i p * logPhase t (y p.1 + y p.2)‖) ≤ H := by
    let aTwist : n → ℂ := fun j => a j * star (logPhase t <| y j)
    let bTwist : n → ℂ := fun j => b j * logPhase t (y j)
    have ha' : (∑ j, ‖aTwist j‖ ^ 2) ≤ E := by simpa only [aTwist, norm_mul, norm_star, logPhase_norm, mul_one] using ha
    have hb' : (∑ j, ‖bTwist j‖ ^ 2) ≤ E := by simpa only [bTwist, norm_mul, logPhase_norm, mul_one] using hb
    have he (i : m) : (∑ p : n × n, c i p * logPhase t (y p.1 + y p.2)) =
        ∑ j, ∑ k, if IsCoprime (cols j) <| cols k then
          star (cubicRow (cols j) (rows i) * aTwist j) *
            (cubicRow (cols k) (rows i) * bTwist k) else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [c, aTwist, bTwist]
      split_ifs
      · rw [logPhase_add]
        simp only [star_mul, star_star]
        ring
      · simp
    simp_rw [he]
    have hbil := element_coprime_bilinear_bound ε hε M N hN rows cols hr hc hrows hcols aTwist bTwist
    apply sq_le_sq₀ (by positivity) hH |>.mp
    apply hbil.trans
    exact le_of_le_of_eq (mul_le_mul (mul_le_mul_of_nonneg_left ha' hfac) (mul_le_mul_of_nonneg_left hb' hfac)
          (by positivity) hH) <| by ring
  have ht := htransfer R hR c x (fun p => y p.1 + y p.2) H hH hx hyy hphase
  simpa only [Fintype.sum_prod_type, c, H] using ht

lemma log_shell_ratio (K q : ℝ) (hK : 0 < K) (hq : K / 2 ≤ q ∧ q ≤ K) :
    |Real.log <| q / K| ≤ 4 := by
  apply CanonicalQuadraticSieve.middleRatio_log_bound
  constructor
  · apply le_div_iff₀ hK |>.mpr
    linarith [hq.1]
  · apply div_le_iff₀ hK |>.mpr
    linarith [hq.2]

lemma log_inverse_shell_ratio (N q : ℝ) (hN : 0 < N) (hq : N / 2 ≤ q ∧ q ≤ N) :
    |Real.log <| N / q| ≤ 4 := by
  have hq0 : 0 < q := by linarith [hq.1]
  apply CanonicalQuadraticSieve.middleRatio_log_bound
  constructor
  · apply le_div_iff₀ hq0 |>.mpr
    linarith [hq.2]
  · apply div_le_iff₀ hq0 |>.mpr
    linarith [hq.1]

lemma radial_product_log_identity (M K N q u v : ℝ)
    (hK : 0 < K) (hN : 0 < N) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) :
    M * K / N ^ 2 * Real.exp (Real.log (q / K) + (Real.log (N / u) + Real.log (N / v))) =
      M * q / (u * v) := by
  rw [Real.exp_add, Real.exp_add, Real.exp_log <| div_pos hq hK,
    Real.exp_log <| div_pos hN hu, Real.exp_log <| div_pos hN hv]
  field_simp

theorem cubic_frequency_shell_bound (W : 𝒮ℂ) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
        (ε : ℝ) (hε : 0 < ε) (M K N : ℝ) (_hM : 0 < M) (_hK : 0 < K) (_hN : 0 < N)
        (rows : m → Eis) (cols : n → EisIdeal)
        (_hr : Function.Injective rows) (_hc : Function.Injective cols)
        (_hrows : ∀ i, K / 2 ≤ 𝒩 ⟮rows i⟯ ∧
          𝒩 ⟮rows i⟯ ≤ K)
        (_hcols : ∀ j, Admissible (cols j) ∧ N / 2 ≤ 𝒩 (cols j) ∧
          𝒩 (cols j) ≤ N)
        (a b : n → ℂ) (E : ℝ) (_hE : 0 ≤ E)
        (_ha : (∑ j, ‖a j‖ ^ 2) ≤ E) (_hb : (∑ j, ‖b j‖ ^ 2) ≤ E),
        (1 + M * K / N ^ 2) ^ A *
          (∑ i, ‖∑ j, ∑ k, (if IsCoprime (cols j) <| cols k then
            star (cubicRow (cols j) (rows i) * a j) *
              (cubicRow (cols k) (rows i) * b k) else 0) *
            paperRadialFourier W (M * 𝒩 ⟮rows i⟯ /
              (𝒩 (cols j) * 𝒩 (cols k)))‖) ≤
          C * (elementSieveNorm K N *
            (IdealCoprimeSieveOperator.supportConstant ε hε * N ^ ε) * E) := by
  obtain ⟨C, hC, ht⟩ := cubic_radial_kernel_transfer W 4 4 (by norm_num) (by norm_num) A
  refine ⟨C, hC, ?_⟩
  intro m n _ _ _ _ ε hε M K N hM hK hN rows cols hr hc hrows hcols a b E hE ha hb
  have hq (i : m) : 0 < 𝒩 ⟮rows i⟯ := by linarith [(hrows i).1]
  have hn (j : n) : 0 < 𝒩 (cols j) := by linarith [(hcols j).2.1]
  have hr0 (i : m) : rows i ≠ 0 := by
    intro hz
    simpa [hz] using hq i
  have hp := ht (M * K / N ^ 2) (by positivity) ε hε K N hN.le rows cols hr hc
    (fun i => ⟨hr0 i, hrows i |>.2⟩) (fun j => ⟨hcols j |>.1, hcols j |>.2.2⟩)
    a b E hE ha hb
    (fun i => Real.log <| 𝒩 ⟮rows i⟯ / K)
    (fun j => Real.log <| N / 𝒩 (cols j))
    (fun i => log_shell_ratio K _ hK <| hrows i)
    fun j => log_inverse_shell_ratio N _ hN (hcols j).2
  simp_rw [radial_product_log_identity M K N _ _ _ hK hN (hq _) (hn _) <| hn _] at hp
  exact hp

section
variable {n : Type*}

section
variable (cols : n → EisIdeal) (hc : ∀ j, Admissible <| cols j) (a : n → ℂ) (j : n)

def cubicDualCoefficient : ℂ :=
  star (a j * gaussTwo (cols j) (hc j).2) / (‖eisEmbedding <| primaryGenerator <| cols j‖ : ℂ)

lemma cubicDualCoefficient_norm_sq :
    ‖cubicDualCoefficient cols hc a j‖ ^ 2 = ‖a j‖ ^ 2 / 𝒩 (cols j) := by
  simp only [cubicDualCoefficient, norm_div, norm_star, norm_mul, gaussTwo_norm_one _ <| hc j,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| norm_nonneg _, div_pow,
    primaryGenerator_norm_sq _ (hc j).2]

end

variable [Fintype n] (cols : n → EisIdeal) (hc : ∀ j, Admissible <| cols j) (a : n → ℂ)

lemma cubicDualCoefficient_energy
    (N : ℝ) (hN : 0 < N) (hcols : ∀ j, N / 2 ≤ 𝒩 (cols j)) :
    (∑ j, ‖cubicDualCoefficient cols hc a j‖ ^ 2) ≤ 2 / N * ∑ j, ‖a j‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [cubicDualCoefficient_norm_sq]
  exact le_of_le_of_eq (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) <| hcols j) <| by field_simp

variable (W : 𝒮ℂ) (M : ℝ) (h : Eis)

def cubicDualRow : ℂ :=
  ∑ j, ∑ k, if IsCoprime (cols j) <| cols k then
    star (a j) * a k * (star (gaussTwo (cols j) (hc j).2) * gaussTwo (cols k) (hc k).2) /
      ((‖eisEmbedding <| primaryGenerator <| cols j‖ : ℂ) * (‖eisEmbedding <| primaryGenerator <| cols k‖ : ℂ)) *
      (cubicRow (cols j) h * star (cubicRow (cols k) h)) *
      paperRadialFourier W (M * 𝒩 ⟮h⟯ /
        (𝒩 (cols j) * 𝒩 (cols k))) else 0

lemma cubicDualRow_eq_gram :
    cubicDualRow cols hc a W M h =
      ∑ j, ∑ k, (if IsCoprime (cols j) <| cols k then
        star (cubicRow (cols j) h * cubicDualCoefficient cols hc a j) *
          (cubicRow (cols k) h * cubicDualCoefficient cols hc a k) else 0) *
        paperRadialFourier W (M * 𝒩 ⟮h⟯ /
          (𝒩 (cols j) * 𝒩 (cols k))) := by
  unfold cubicDualRow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [isCoprime_comm (x := cols k) (y := cols j)]
  by_cases hcop : IsCoprime (cols j) (cols k)
  · rw [ite_eq_left hcop, ite_eq_left hcop]
    have hscale : 𝒩 (cols k) * 𝒩 (cols j) =
        𝒩 (cols j) * 𝒩 (cols k) := mul_comm _ _
    rw [hscale]
    congr 1
    simp only [cubicDualCoefficient, star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  · simp only [ite_eq_right hcop, zero_mul]

end

lemma cubicRow_zero_of_ne_one (I : EisIdeal) (hI : Admissible I) (hI1 : I ≠ 1) :
    cubicRow I 0 = 0 := by
  have hI_top : I ≠ ⊤ := by simpa only [Ideal.one_eq_top] using hI1
  have hcop : ¬ IsCoprime I ⟮(0 : Eis)⟯ := by
    simpa only [Ideal.isCoprime_iff_sup_eq, Ideal.span_singleton_zero, sup_bot_eq] using hI_top
  have h := idealSymbol_cube_mask I 0 hI.2
  rw [ite_eq_right hcop] at h
  exact eq_zero_of_pow_eq_zero h

lemma cubicDualRow_zero {n : Type*} [Fintype n]
    (cols : n → EisIdeal) (hc : ∀ j, Admissible <| cols j)
    (hunit : ∀ j, cols j ≠ 1) (a : n → ℂ) (W : 𝒮ℂ) (M : ℝ) :
    cubicDualRow cols hc a W M 0 = 0 := by
  unfold cubicDualRow
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro k hk
  rw [cubicRow_zero_of_ne_one _ (hc j) <| hunit j]
  simp

theorem cubic_dual_shell_bound (W : 𝒮ℂ) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
        (ε : ℝ) (hε : 0 < ε) (M K N : ℝ) (_hM : 0 < M) (_hK : 0 < K) (_hN : 0 < N)
        (rows : m → Eis) (cols : n → EisIdeal)
        (_hr : Function.Injective rows) (_hc : Function.Injective cols)
        (_hrows : ∀ i, K / 2 ≤ 𝒩 ⟮rows i⟯ ∧
          𝒩 ⟮rows i⟯ ≤ K)
        (hcols : ∀ j, Admissible (cols j) ∧ N / 2 ≤ 𝒩 (cols j) ∧
          𝒩 (cols j) ≤ N) (a : n → ℂ),
        (1 + M * K / N ^ 2) ^ A *
          (∑ i, ‖cubicDualRow cols (fun j => hcols j |>.1) a W M <| rows i‖) ≤
          C * (elementSieveNorm K N *
            (IdealCoprimeSieveOperator.supportConstant ε hε * N ^ ε) *
              (2 / N * ∑ j, ‖a j‖ ^ 2)) := by
  obtain ⟨C, hC, hb⟩ := cubic_frequency_shell_bound W A
  refine ⟨C, hC, ?_⟩
  intro m n _ _ _ _ ε hε M K N hM hK hN rows cols hr hc hrows hcols a
  have he := cubicDualCoefficient_energy cols (fun j => hcols j |>.1) a N hN
    fun j => hcols j |>.2.1
  simpa only [cubicDualRow_eq_gram] using (hb ε hε M K N hM hK hN rows cols hr hc hrows hcols
    (cubicDualCoefficient cols (fun j => hcols j |>.1) a)
    (cubicDualCoefficient cols (fun j => hcols j |>.1) a)
    (2 / N * ∑ j, ‖a j‖ ^ 2) (by positivity) he he)

end OAI.SevenEighths.CubicSieve
