module

public import OAI.NumberTheory.DirichletL.CubicSieve.ScaleCaps

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal NumberField Set

open scoped SchwartzMap Classical

namespace CanonicalQuadraticSieve

section

theorem hasSieveExponent_one_of_approximation
    (happrox : ∀ η, 0<η → ∃ α, α≤1+η ∧ HasSieveExponent α) :
    HasSieveExponent 1 := by
  intro ε hε
  have he : 0<ε/2 := by positivity
  obtain ⟨α,hα,h⟩ := happrox _ he
  obtain ⟨C,hC,hbound⟩ := h _ he
  refine ⟨C,hC,?_⟩
  intro M N hM hN
  have hNmn : N≤M*N := by nlinarith
  have hQ : 1≤(M*N)^(ε/2) := Real.one_le_rpow (by nlinarith) he.le
  have hnα : N^α ≤ (M*N)^(ε/2)*N := by
    calc
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN hα
      _ = _ := by rw [Real.rpow_add (by linarith),Real.rpow_one]
      _ ≤ _ := by gcongr
      _ = _ := mul_comm _ _
  have hsum : M+N^α ≤ (M*N)^(ε/2)*(M+N) := by
    nlinarith
  calc
    _ ≤ _ := hbound M N hM hN
    _ ≤ C*(M*N)^(ε/2)*((M*N)^(ε/2)*(M+N)) := by gcongr
    _ = C*(M*N)^ε*(M+N^(1:ℝ)) := by
      rw [Real.rpow_one]
      have hp : (M*N)^(ε/2)*(M*N)^(ε/2) = (M*N)^ε := by
        rw [← Real.rpow_add (by positivity : 0<M*N)]
        congr 1
        ring
      grind

section
variable (n : ℕ)

def bootstrapExponent  := 1+1/((n:ℝ)+1)

theorem bootstrapExponent_gt_one : 1<bootstrapExponent n := by
  unfold bootstrapExponent
  have h : 0<1/((n:ℝ)+1) := by positivity
  linarith

theorem bootstrapExponent_le_two : bootstrapExponent n≤2 := by
  have h : 1/(n+1)≤(1:ℝ) := by
    apply (div_le_one (by positivity)).mpr
    simp
  unfold bootstrapExponent
  linarith

theorem bootstrapExponent_step :
    bootstrapExponent (n+1) = 2-1/bootstrapExponent n := by
  unfold bootstrapExponent
  push_cast
  field_simp
  ring

end

theorem hasSieveExponent_one_of_improvement
    (himprove : ∀ α, 1<α → α≤2 → HasSieveExponent α → HasSieveExponent (2-1/α)) :
    HasSieveExponent 1 := by
  apply hasSieveExponent_one_of_approximation
  intro η hη
  obtain ⟨n,hnη⟩ := exists_nat_one_div_lt hη
  refine ⟨bootstrapExponent n,?_,(show ∀ n : ℕ, HasSieveExponent (bootstrapExponent n) by
      intro n
      induction n with
      | zero => norm_num [bootstrapExponent]; exact hasSieveExponent_two
      | succ n ih =>
        grind [bootstrapExponent_step, bootstrapExponent_gt_one, bootstrapExponent_le_two]) n⟩
  unfold bootstrapExponent
  linarith

section

open ConcretePrimeRowBridge IdealMobiusDivisorSum EisensteinSchwartzPoisson

def divisorTwist {n : Type} (cols : n → Ideal O) (a : n → ℂ) (q : Ideal O)  :=
  fun j => a j*quadraticRow (cols j) (idealGenerator q)

def centeredRetainedDual {n } [Fintype n] [DecidableEq n]
    (W) (cols) (a : n → ℂ) (M K) (q)  :=
  6 *retainedDualPrincipalSum (quadraticTransformedSquareProfile W)
    (fun I : squarefreeIdealRange K => I.val) cols (divisorTwist cols a q) M (Ideal.absNorm q) -
  paperRadialFourier (quadraticTransformedSquareProfile W) 0 *
    unrestrictedPrincipalDensity (fun I : squarefreeIdealRange K => I.val) cols cols
      (divisorTwist cols a q) (divisorTwist cols a q) (M/ Ideal.absNorm q)

def centeredMaskedSource {n } [Fintype n] [DecidableEq n]
    (G) (W) (cols) (a : n → ℂ) (M K)  :=
  maskedPrincipalSourceSum G (quadraticSquareProfile W)
    (fun I : coprimeSquarefreeRange G K => I.val) cols a M -
  paperRadialFourier (quadraticSquareProfile W) 0 *
    maskedSourceDensity G (fun I : coprimeSquarefreeRange G K => I.val) cols a M

def maskedPoissonDifference {n } [Fintype n] [DecidableEq n]
    (G) (W) (cols) (a : n → ℂ) (M K)  :=
  maskedDualFamily G cols a W M - 6 ⁻¹ *
    maskedPrincipalSourceSum G (quadraticSquareProfile W)
      (fun I : coprimeSquarefreeRange G K => I.val) cols a M

lemma finite_centering_identity {ι } (S) (w R D : ι → ℂ) (c h) :
    ∑ q∈S, w q*(c*R q-h*D q) = c* ∑ q∈S,w q*R q -h* ∑ q∈S,w q*D q := by
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  grind

theorem maskedPoissonDifference_norm_le {n } [Fintype n] [DecidableEq n]
    (G : Ideal O) (hG : G≠0) (W : 𝓢(ℝ,ℂ)) (cols : n → Ideal O) (a)
    (M K) (hM : 0<M) (hcols : ∀ j, Admissible (cols j))
    (hray : ∀ j k, columnRay (cols j)=columnRay (cols k))
    (hGc : ∀ j, IsCoprime G (cols j)) (hbad : ∀ P∈fixedBadPrimes, P∣G) :
    ‖(6:ℂ)*maskedPoissonDifference G W cols a M K‖ ≤
      ∑ q∈idealDivisors G, ‖centeredRetainedDual W cols a M K q‖ +
      6*‖maskedDualTailFamily G cols a W M K‖ + ‖centeredMaskedSource G W cols a M K‖ +
      ‖paperRadialFourier (quadraticSquareProfile W) 0‖ *
        ‖(Real.sqrt M:ℂ)*actualPrincipalDifference cols (densityColumn cols a) G K‖ := by
  rw [show (6:ℂ)*maskedPoissonDifference G W cols a M K = ∑ q∈idealDivisors G, (UniqueFactorizationMonoid.moebius q:ℂ)*centeredRetainedDual W cols a M K q + (6:ℂ)*maskedDualTailFamily G cols a W M K - centeredMaskedSource G W cols a M K + paperRadialFourier (quadraticSquareProfile W) 0 * ((Real.sqrt M:ℂ)*actualPrincipalDifference cols (densityColumn cols a) G K) by
      rw [← show ∑ q ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius q:ℂ)* unrestrictedPrincipalDensity (fun I : squarefreeIdealRange K => I.val) cols cols (fun j => a j*quadraticRow (cols j) (idealGenerator q)) (fun j => a j*quadraticRow (cols j) (idealGenerator q)) (M/(Ideal.absNorm q:ℝ)) - maskedSourceDensity G (fun I : coprimeSquarefreeRange G K => I.val) cols a M = (Real.sqrt M : ℂ)*actualPrincipalDifference cols (densityColumn cols a) G K by
          have hM := hM.le
          rw [show ∑ q ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius q:ℂ)* unrestrictedPrincipalDensity (fun I : squarefreeIdealRange K => I.val) cols cols (fun j => a j*quadraticRow (cols j) (idealGenerator q)) (fun j => a j*quadraticRow (cols j) (idealGenerator q)) (M/(Ideal.absNorm q:ℝ)) = (Real.sqrt M : ℂ)*densityPairSum cols a (fun I J => normalizedPairPartial I J K*normalizedPairDivisors I J G) by
              simp_rw [unrestrictedPrincipalDensity_twisted_squarefree cols a _ M K hM hcols]
              calc
                _ = Real.sqrt M *∑ q ∈ idealDivisors G, UniqueFactorizationMonoid.moebius q *
                    densityPairSum cols a (fun I J => normalizedPairPartial I J K*normalizedIdealPair I J q) := by
                  rw [Finset.mul_sum]
                  grind
                _ = _ := by
                  rw [densityPairSum_weighted_sum]
                  rfl,
            show maskedSourceDensity G (fun I : coprimeSquarefreeRange G K => I.val) cols a M = (Real.sqrt M : ℂ)*primePoolDensity G* densityPairSum cols a (fun I J => normalizedPairCoprimePartial I J G K) by
                rw [maskedSourceDensity_eq G hG _ cols a M]
                · rw [unrestrictedPrincipalDensity_eq _ _ _ _ hM]
                  unfold normalizedPairCoprimePartial
                  ring
                · intro I
                  exact admissible_supported ((mem_idealRange.mp
                    (coprimeSquarefreeRange_subset_idealRange G hbad K I.property)).1)
                · exact hcols
                · exact hray
                · exact hGc,
            show actualPrincipalDifference cols (densityColumn cols a) G K = (∑ j, ∑ k, if IsCoprime (cols j) (cols k) then star (a j)*a k*primePoolDensity (cols j*cols k)* (normalizedPairPartial (cols j) (cols k) K * normalizedPairDivisors (cols j) (cols k) G) else 0) - primePoolDensity G * ∑ j, ∑ k, if IsCoprime (cols j) (cols k) then star (a j)*a k*primePoolDensity (cols j*cols k)* normalizedPairCoprimePartial (cols j) (cols k) G K else 0 by
                have hcols := (fun j => (hcols j).1)
                have hcop := (fun j => (hGc j).symm)
                unfold actualPrincipalDifference
                rw [Finset.mul_sum,← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro j _
                rw [Finset.mul_sum,← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro k _
                by_cases hjk : IsCoprime (cols j) (cols k)
                · simp only [hjk,ite_true,densityColumn,star_mul,primePoolDensity_star,
                    primePoolDensity_mul _ _ (hcols j) (hcols k) hjk,
                    show normalizedPairDensity (cols j) (cols k) G = primePoolDensity G by
                        rw [normalizedPairDensity,primePoolDensity_eq_support]
                        apply Finset.prod_congr rfl
                        intro P hP
                        have hPG : P ∣ G := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
                          (Multiset.mem_toFinset.mp hP)
                        rw [idealZeroMask_generator_eq_one (cols j) P ((hcop j).of_isCoprime_of_dvd_right hPG),
                          idealZeroMask_generator_eq_one (cols k) P ((hcop k).of_isCoprime_of_dvd_right hPG),one_mul]]
                  ring
                grind]
          change _ = Real.sqrt M *(densityPairSum cols a
            (fun I J => normalizedPairPartial I J K*normalizedPairDivisors I J G) -
            primePoolDensity G*densityPairSum cols a (fun I J => normalizedPairCoprimePartial I J G K))
          ring]
      unfold maskedPoissonDifference centeredRetainedDual centeredMaskedSource divisorTwist
      rw [maskedDualFamily_retained G hG cols a W M K hM hcols hray]
      simp only [quadraticSquareProfile_principal_equal]
      rw [finite_centering_identity]
      ring]
  have hs : ‖∑ q∈idealDivisors G, UniqueFactorizationMonoid.moebius q *centeredRetainedDual W cols a M K q‖ ≤
      ∑ q∈idealDivisors G, ‖centeredRetainedDual W cols a M K q‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro q hq
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (QuadraticInitialBound.norm_ideal_moebius_le_one q)
  calc
    _ ≤ ‖∑ q∈idealDivisors G, UniqueFactorizationMonoid.moebius q *centeredRetainedDual W cols a M K q‖ +
        ‖6*maskedDualTailFamily G cols a W M K‖ + ‖centeredMaskedSource G W cols a M K‖ +
        ‖paperRadialFourier (quadraticSquareProfile W) 0 *
          (Real.sqrt M *actualPrincipalDifference cols (densityColumn cols a) G K)‖ := by
      have h1 := norm_add_le
        (∑ q∈idealDivisors G, UniqueFactorizationMonoid.moebius q *centeredRetainedDual W cols a M K q +
          6*maskedDualTailFamily G cols a W M K - centeredMaskedSource G W cols a M K)
        (paperRadialFourier (quadraticSquareProfile W) 0 *
          (Real.sqrt M *actualPrincipalDifference cols (densityColumn cols a) G K))
      have h2 := norm_sub_le
        (∑ q∈idealDivisors G, UniqueFactorizationMonoid.moebius q *centeredRetainedDual W cols a M K q +
          6*maskedDualTailFamily G cols a W M K) (centeredMaskedSource G W cols a M K)
      have h3 := norm_add_le
        (∑ q∈idealDivisors G, UniqueFactorizationMonoid.moebius q *centeredRetainedDual W cols a M K q)
        (6*maskedDualTailFamily G cols a W M K)
      linarith
    _ ≤ _ := by
      norm_num
      gcongr

open IdealCoprimeSieveOperator

theorem divisorTwist_norm_le {n : Type} (cols : n → Ideal O) (a)
    (q) (j) : ‖divisorTwist cols a q j‖≤‖a j‖ := by
  rw [divisorTwist,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (quadraticRow_norm_le_one _ _)

end

open ConcretePrimeRowBridge IdealMobiusDivisorSum EisensteinSchwartzPoisson IdealCoprimeSieveOperator

def poissonComparisonMajorant {n } [Fintype n]
    (sD sS sT : Finset (ℕ×ℕ)) (CD CS CT CP) (l A)
    {α } (hexp : HasSieveExponent α) (deltaLoss : ℝ) (hδ : 0<deltaLoss) (ε : ℝ) (hε : 0<ε)
    (G : Ideal O) (K N M T) (a : n → ℂ) (W)  :=
  (idealDivisors G).card*(columnDyadicLength K+1:ℕ)*
    retainedDualMajorant sD CD l hexp deltaLoss hδ ε hε (2*K) N M 1 T a (quadraticTransformedSquareProfile W) +
  6*(256*M*(idealDivisors G).card*
    (CT*sT.sup (schwartzSeminormFamily ℝ ℝ ℂ) W /
      (min 1 (M/(Ideal.absNorm G *N*N)) ^2*
        (1+ M/(Ideal.absNorm G *N*N) *K)^A))*∑j, ‖a j‖^2) +
  (columnDyadicLength K+1:ℕ)*
    sourcePrincipalMajorant sS CS l hexp deltaLoss hδ ε hε G (2*K) N M T a (quadraticSquareProfile W) +
  ‖paperRadialFourier (quadraticSquareProfile W) 0‖ *
    ((idealDivisors G).card ^2*(supportConstant ε hε*N^ε)*CP*(K*N)^deltaLoss*
      (Real.sqrt (M/K)*N+Real.sqrt M*K^(α-1/2))*∑j, ‖a j‖^2)

theorem HasSieveExponent.masked_poisson_complete {α } (hexp : HasSieveExponent α)
    (hα : 1/2≤α) (deltaLoss) (hδ : 0<deltaLoss) (l A) :
    ∃ (sD sS sT : Finset (ℕ×ℕ)) (CD CS CT CP : ℝ),
      0<CD ∧ 0<CS ∧ 0<CT ∧ 0<CP ∧
      ∀ {n : Type} [Fintype n] [DecidableEq n] (ε : ℝ) (hε : 0<ε)
        (G : Ideal O), Squarefree G → (∀P∈fixedBadPrimes,P∣G) →
      ∀ (K N M T : ℝ), 1≤K → 1≤N → 1≤M → 4≤T →
      ∀ (cols : n → Ideal O), Function.Injective cols →
        (∀j, Admissible (cols j) ∧ N/2≤ Ideal.absNorm (cols j) ∧ Ideal.absNorm (cols j) ≤N) →
        (∀j k, columnRay (cols j)=columnRay (cols k)) → (∀j, IsCoprime G (cols j)) →
      ∀ (a : n → ℂ) (W : 𝓢(ℝ,ℂ)), W 0=0 →
        ‖ 6 *maskedPoissonDifference G W cols a M K‖ ≤
          poissonComparisonMajorant sD sS sT CD CS CT CP l A hexp deltaLoss hδ ε hε G K N M T a W := by
  obtain ⟨sD,CD,hCD,hdual⟩ := show ∃ (s : Finset (ℕ×ℕ)) (C : ℝ), 0<C ∧ ∀ {n : Type} [Fintype n] [DecidableEq n] {α : ℝ} (hexp : HasSieveExponent α), 1/2≤α → ∀ (deltaLoss : ℝ) (hδ : 0<deltaLoss) (ε : ℝ) (hε : 0<ε) (G : Ideal O), G≠0 → ∀ (K N M T : ℝ), 1≤K → 1≤N → 0<M → 4≤T → ∀ (cols : n → Ideal O), Function.Injective cols → (∀j, Admissible (cols j) ∧ N/2≤(Ideal.absNorm (cols j):ℝ) ∧ (Ideal.absNorm (cols j):ℝ)≤N) → (∀j k, columnRay (cols j)=columnRay (cols k)) → ∀ (a : n → ℂ) (W : 𝓢(ℝ,ℂ)), ∑q∈idealDivisors G, ‖centeredRetainedDual W cols a M K q‖ ≤ (idealDivisors G).card*(columnDyadicLength K+1:ℕ)* retainedDualMajorant s C l hexp deltaLoss hδ ε hε (2*K) N M 1 T a (quadraticTransformedSquareProfile W) by
      obtain ⟨s,C,hC,hbound⟩ := show ∃ (s : Finset (ℕ×ℕ)) (C : ℝ), 0<C ∧ ∀ {n : Type} [Fintype n] [DecidableEq n] {α : ℝ} (hexp : HasSieveExponent α), 1/2≤α → ∀ (deltaLoss : ℝ) (hδ : 0<deltaLoss) (ε : ℝ) (hε : 0<ε) (K N M F T : ℝ), 1≤K → 1≤N → 0<M → 0<F → 4≤T → ∀ (cols : n → Ideal O), Function.Injective cols → (∀ j, Admissible (cols j) ∧ N/2≤(Ideal.absNorm (cols j):ℝ) ∧ (Ideal.absNorm (cols j):ℝ)≤N) → (∀ j k, columnRay (cols j)=columnRay (cols k)) → ∀ (a : n → ℂ) (W : 𝓢(ℝ,ℂ)), ‖(6:ℂ)*retainedDualPrincipalSum W (fun I : squarefreeIdealRange K => I.val) cols a M F - paperRadialFourier W 0*unrestrictedPrincipalDensity (fun I : squarefreeIdealRange K => I.val) cols cols a a (M/F)‖ ≤ (columnDyadicLength K+1:ℕ)*retainedDualMajorant s C l hexp deltaLoss hδ ε hε (2*K) N M F T a W by
          obtain ⟨s,C,hC,hbound⟩ := show ∃ (s : Finset (ℕ×ℕ)) (C : ℝ), 0<C ∧ ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {α : ℝ} (hexp : HasSieveExponent α), 1/2 ≤ α → ∀ (deltaLoss : ℝ) (hδ : 0<deltaLoss) (ε : ℝ) (hε : 0<ε) (B N M F T : ℝ), 1≤B → 1≤N → 0<M → 0<F → 4≤T → ∀ (rows : m → Ideal O) (cols : n → Ideal O), Function.Injective rows → Function.Injective cols → (∀ i, Squarefree (rows i) ∧ B/2 ≤ (Ideal.absNorm (rows i):ℝ) ∧ (Ideal.absNorm (rows i):ℝ) ≤ B) → (∀ j, Admissible (cols j) ∧ N/2 ≤ (Ideal.absNorm (cols j):ℝ) ∧ (Ideal.absNorm (cols j):ℝ) ≤ N) → (∀ j k, columnRay (cols j)=columnRay (cols k)) → ∀ (a : n → ℂ) (W : 𝓢(ℝ,ℂ)), ‖(6:ℂ)*retainedDualPrincipalSum W rows cols a M F - paperRadialFourier W 0*unrestrictedPrincipalDensity rows cols cols a a (M/F)‖ ≤ ‖paperRadialFourier W 0‖*(4*smallPrincipalMajorant hexp deltaLoss hδ ε hε B N M F (1/2) a a) + ‖W 0‖*(4*smallPrincipalMajorant hexp deltaLoss hδ ε hε B N M F T a a) + 4*dualMiddleMajorant hexp deltaLoss hδ ε hε B N M F T a a W + 16384*B*N*(2*M/(F*N) *(supportConstant ε hε*(N*N)^ε * (C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/T^l))*∑ j, ‖a j‖^2 by
              obtain ⟨s,C,hC,herr⟩ := show ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n], ∀ (ε : ℝ) (hε : 0 < ε) (B N M F T : ℝ), 1 ≤ B → 1 ≤ N → 0 < M → 0 < F → 4 ≤ T → ∀ (rows : m → Ideal O) (cols : n → Ideal O), Function.Injective rows → Function.Injective cols → (∀ i, rows i ≠ 0 ∧ (Ideal.absNorm (rows i) : ℝ) ≤ B) → (∀ j, Admissible (cols j) ∧ N / 2 ≤ (Ideal.absNorm (cols j) : ℝ) ∧ (Ideal.absNorm (cols j) : ℝ) ≤ N) → ∀ (a : n → ℂ) (W : 𝓢(ℝ, ℂ)), ‖unrestrictedDualPrincipalErrorSum rows cols a W M F N T‖ ≤ 16384 * B * N * (2 * M / (F * N) * (supportConstant ε hε * (N * N) ^ ε * (C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W) / T ^ l)) * ∑ j, ‖a j‖ ^ 2 by
                  obtain ⟨s, C, hC, hb⟩ := primePool_symmetric_error_bound l
                  refine ⟨s, C, hC, ?_⟩
                  intro m n _ _ _ _ ε hε B N M F T hB hN hM hF hT rows cols hr hc hrows hcols a W
                  let E₀ := supportConstant ε hε * (N * N) ^ ε *
                    (C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W) / T ^ l
                  let error : m → n → n → ℂ := fun i j k =>
                    ((M / (Real.sqrt (Ideal.absNorm (cols j) * Ideal.absNorm (cols k)) * F) : ℝ) *
                      OAI.TruncatedPrincipalPoisson.truncationError (fun P : primePool {cols j * cols k} => P.val) Finset.univ W
                        (Real.sqrt (F * Ideal.absNorm (cols j) * Ideal.absNorm (cols k) /
                          (M * Ideal.absNorm (rows i))))
                        (N * Real.sqrt (F / (M * Ideal.absNorm (rows i))) / T)
                        (T * (N * Real.sqrt (F / (M * Ideal.absNorm (rows i))))) (T ^ 4))
                  have hsc := (supportConstant_pos ε hε).le
                  have herr (i : m) (j k : n) : ‖error i j k‖ ≤ 2 * M / (F * N) * E₀ := by
                    obtain ⟨hX₀, hlo, hhi⟩ := dual_truncation_reference_bounds M F (Ideal.absNorm (rows i)) N
                      (Ideal.absNorm (cols j)) (Ideal.absNorm (cols k)) hM hF (by exact_mod_cast Nat.pos_of_ne_zero (fun h => (hrows i).1 (Ideal.absNorm_eq_zero_iff.mp h))) (by linarith) (hcols j).2 (hcols k).2
                    have hh := hb ε hε (cols j * cols k) (mul_ne_zero (hcols j).1.1 (hcols k).1.1) W
                      _ _ T hX₀ hlo hhi hT
                    simp only [map_mul, Nat.cast_mul] at hh
                    have he : ‖OAI.TruncatedPrincipalPoisson.truncationError (fun P : primePool {cols j * cols k} => P.val) Finset.univ W
                        (Real.sqrt (F * (Ideal.absNorm (cols j) : ℝ) * (Ideal.absNorm (cols k) : ℝ) /
                          (M * (Ideal.absNorm (rows i) : ℝ))))
                        (N * Real.sqrt (F / (M * (Ideal.absNorm (rows i) : ℝ))) / T)
                        (T * (N * Real.sqrt (F / (M * (Ideal.absNorm (rows i) : ℝ))))) (T ^ 4)‖ ≤ E₀ := by
                      apply hh.trans
                      dsimp only [E₀]
                      gcongr
                      · exact (hcols j).2.2
                      · exact (hcols k).2.2
                    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                    exact mul_le_mul
                      (dual_truncation_prefactor_bound M F N (Ideal.absNorm (cols j)) (Ideal.absNorm (cols k))
                        hM hF (by linarith) (hcols j).2 (hcols k).2) he (norm_nonneg _) (by positivity)
                  exact unrestricted_pair_error_ideal_bound rows cols hr hc B N hB hN hrows
                    (fun j => ⟨(hcols j).1.1, (hcols j).2.2⟩) a _ (by positivity) error herr
              refine ⟨s,C,hC,?_⟩
              intro m n _ _ _ _ α hexp hα deltaLoss hδ ε hε B N M F T hB hN hM hF hT rows cols hr hc hrows hcols hray a W
              let Z := fun i => T*(N*Real.sqrt (F/(M*(Ideal.absNorm (rows i):ℝ))))
              let Y := fun i => N*Real.sqrt (F/(M*(Ideal.absNorm (rows i):ℝ))) /T
              have hT0 : 0≤T := by linarith
              rw [show 6*retainedDualPrincipalSum W rows cols a M F - paperRadialFourier W 0*unrestrictedPrincipalDensity rows cols cols a a (M/F) = -(paperRadialFourier W 0*unrestrictedLargePrincipalSum rows cols cols a a M F Z) - W 0*unrestrictedSmallPrincipalSum rows cols cols a a M F (fun d i => Ideal.absNorm d ≤Z i) + unrestrictedDualTruncatedMiddle W rows cols cols a a M F Y Z (T^4) + unrestrictedDualPrincipalErrorSum rows cols a W M F N T by
                  rw [show (6:ℂ)*retainedDualPrincipalSum W rows cols a M F = unrestrictedDualPrincipalTruncation W rows cols cols a a M F (fun i => T*(N*Real.sqrt (F/(M*(Ideal.absNorm (rows i):ℝ))))) + unrestrictedDualTruncatedMiddle W rows cols cols a a M F (fun i => N*Real.sqrt (F/(M*(Ideal.absNorm (rows i):ℝ))) /T) (fun i => T*(N*Real.sqrt (F/(M*(Ideal.absNorm (rows i):ℝ))))) (T^4) + unrestrictedDualPrincipalErrorSum rows cols a W M F N T by
                      have hcols := (fun j => (hcols j).1)
                      have hpos (I : Ideal O) (hI : I ≠ 0) : 0 < Ideal.absNorm I := by
                        exact_mod_cast Nat.pos_iff_ne_zero.mpr (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))
                      unfold retainedDualPrincipalSum unrestrictedDualPrincipalTruncation
                        unrestrictedDualTruncatedMiddle unrestrictedDualPrincipalErrorSum
                      simp only [Finset.mul_sum,←Finset.sum_add_distrib]
                      apply Finset.sum_congr rfl
                      intro i _
                      apply Finset.sum_congr rfl
                      intro j _
                      apply Finset.sum_congr rfl
                      intro k _
                      rw [dualPrincipalIdeal_truncated_all_conductors (cols j) (cols k) (hcols j) (hcols k)]
                      · ring
                      · have hi := hpos _ ((fun i => (hrows i).1.ne_zero) i)
                        have hj := hpos _ (hcols j).1
                        have hk := hpos _ (hcols k).1
                        exact Real.sqrt_pos.mpr (by positivity),unrestrictedDualPrincipalTruncation_eq W rows cols cols a a M F Z hM hF
                        (fun i => (hrows i).1.ne_zero) (fun j => (hcols j).1) (fun k => (hcols k).1)]
                  ring]
              apply (norm_four_correction_terms _ _ _ _).trans
              rw [norm_mul,norm_mul]
              exact add_le_add (add_le_add (add_le_add
                (mul_le_mul_of_nonneg_left (hexp.unrestricted_large_principal_sum hα deltaLoss hδ ε hε B N M F T hB hN hM hF hT
                      rows cols cols hr hc hc hrows (fun j => ⟨(hcols j).1,(hcols j).2.2⟩)
                      (fun k => ⟨(hcols k).1,(hcols k).2.2⟩) hray a a Z (fun _ => le_rfl)) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hexp.unrestricted_small_principal_sum hα deltaLoss hδ ε hε B N M F T hB hN hM hF hT0
                      rows cols cols hr hc hc hrows hcols hcols hray a a (fun d i => Ideal.absNorm d ≤Z i)
                      (fun _ _ h => h)) (norm_nonneg _))) (hexp.unrestricted_dual_truncated_middle hα deltaLoss hδ ε hε B N M F T hB hN hM hF hT0
                      rows cols cols hr hc hc hrows a a W Y Z (T^4) hcols hcols hray (fun _ => le_rfl))) (herr ε hε B N M F T hB hN hM hF hT rows cols hr hc
                            (fun i => ⟨(hrows i).1.ne_zero,(hrows i).2.2⟩) hcols a W)
          refine ⟨s,C,hC,?_⟩
          intro n _ _ α hexp hα deltaLoss hδ ε hε K N M F T hK hN hM hF hT cols hc hcols hray a W
          classical
          let S := squarefreeIdealRange K
          let R := retainedDualMajorant s C l hexp deltaLoss hδ ε hε (2*K) N M F T a W
          have hS (I : Ideal O) (hI : I∈S) : 1≤(Ideal.absNorm I:ℝ) ∧ (Ideal.absNorm I:ℝ)≤K := by
            have hi := mem_squarefreeIdealRange.mp hI
            refine ⟨?_,hi.2⟩
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hi.1.ne_zero (Ideal.absNorm_eq_zero_iff.mp h))
          have hR : 0≤R := show 0≤retainedDualMajorant s C l hexp deltaLoss hδ ε hε (2 * K) N M F T a W by
              have hB : 0≤ 2 * K := (by linarith)
              have hN : 0≤N := (by linarith)
              have hM := hM.le
              have hF := hF.le
              have hT : 0≤T := (by linarith)
              have hs0 := smallPrincipalMajorant_nonneg hexp deltaLoss hδ ε hε (2 * K) N M F (1/2) a a hB hN hM hF (by norm_num)
              have hs1 := smallPrincipalMajorant_nonneg hexp deltaLoss hδ ε hε (2 * K) N M F T a a hB hN hM hF hT
              have hm := dualMiddleMajorant_nonneg hexp deltaLoss hδ ε hε (2 * K) N M F T a a W hB hN hM hF hT
              have hc := (supportConstant_pos ε hε).le
              unfold retainedDualMajorant
              positivity
          have hb (j : Fin (columnDyadicLength K+1)) :
              ‖(6:ℂ)*retainedDualPrincipalSum W (fun I : divisorDyadicBin S K j => I.val) cols a M F -
                paperRadialFourier W 0*unrestrictedPrincipalDensity
                  (fun I : divisorDyadicBin S K j => I.val) cols cols a a (M/F)‖ ≤ R := by
            by_cases hj : (divisorDyadicBin S K j).Nonempty
            · let B := 2*divisorDyadicScale j.val
              have hB : 1≤B := by linarith [divisorDyadicScale_ge_one j.val]
              have hBK : B≤2*K := by
                exact mul_le_mul_of_nonneg_left (divisorDyadicBin_scale_le S K hS j hj) (by norm_num)
              have hrows (I : divisorDyadicBin S K j) : Squarefree I.val ∧
                  B/2≤ Ideal.absNorm I.val ∧ Ideal.absNorm I.val ≤B := by
                have hi := divisorDyadicBin_bounds S K hS j I.val I.property
                refine ⟨(mem_squarefreeIdealRange.mp (Finset.mem_filter.mp I.property).1).1,?_,hi.2⟩
                linarith
              apply (hbound hexp hα deltaLoss hδ ε hε B N M F T hB hN hM hF hT
                    (fun I : divisorDyadicBin S K j => I.val) cols Subtype.val_injective hc hrows hcols hray a W).trans
              exact show retainedDualMajorant s C l hexp deltaLoss hδ ε hε B N M F T a W ≤ retainedDualMajorant s C l hexp deltaLoss hδ ε hε (2*K) N M F T a W by
                  have hC := hC.le
                  have hB' : 0≤B := (by linarith)
                  have hN : 0≤N := (by linarith)
                  have hM := hM.le
                  have hF := hF.le
                  have hT : 0≤T := (by linarith)
                  have hB0 := hB'.trans hBK
                  have he := divisorEnergyFactor_nonneg ε hε N a a
                  have hc := (divisorExponentConstant_pos hexp deltaLoss hδ).le
                  have hs := (supportConstant_pos ε hε).le
                  have hlat := nonzeroLatticeEnvelopeConstant_nonneg
                  have hW := dualMiddleDecayConstant_nonneg W
                  unfold retainedDualMajorant smallPrincipalMajorant dualMiddleMajorant
                  gcongr
            · have he := Finset.not_nonempty_iff_eq_empty.mp hj
              have : IsEmpty (divisorDyadicBin S K j) := by
                refine ⟨fun I => ?_⟩
                have hi := I.property
                simp only [he,Finset.notMem_empty] at hi
              simpa only [retainedDualPrincipalSum,unrestrictedPrincipalDensity,Finset.univ_eq_empty,
                Finset.sum_empty,mul_zero,sub_zero,norm_zero] using hR
          rw [show (6:ℂ)*retainedDualPrincipalSum W (fun I : (squarefreeIdealRange K) => I.val) cols a M F - paperRadialFourier W 0*unrestrictedPrincipalDensity (fun I : (squarefreeIdealRange K) => I.val) cols cols a a (M/F) = ∑ j : Fin (columnDyadicLength K+1), ((6:ℂ)*retainedDualPrincipalSum W (fun I : divisorDyadicBin (squarefreeIdealRange K) K j => I.val) cols a M F - paperRadialFourier W 0*unrestrictedPrincipalDensity (fun I : divisorDyadicBin (squarefreeIdealRange K) K j => I.val) cols cols a a (M/F)) by
              classical
              have h := sum_ideal_subtype_dyadic (A := ℂ) (squarefreeIdealRange K) K (fun I =>
                6*retainedDualPrincipalSum W (fun _ : Unit => I) cols a M F -
                  paperRadialFourier W 0*unrestrictedPrincipalDensity (fun _ : Unit => I) cols cols a a (M/F))
              simpa only [retainedDualPrincipalSum,unrestrictedPrincipalDensity,unrestrictedPairTerm,
                Finset.mul_sum,←Finset.sum_sub_distrib,Fintype.sum_unique] using h]
          apply (norm_sum_le _ _).trans
          calc
            _ ≤ ∑ _j : Fin (columnDyadicLength K+1), R := Finset.sum_le_sum (fun j _ => hb j)
            _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,R]
      refine ⟨s,C,hC,?_⟩
      intro n _ _ α hexp hα deltaLoss hδ ε hε G hG K N M T hK hN hM hT cols hc hcols hray a W
      classical
      have hqbound (q : Ideal O) (hq : q∈idealDivisors G) :
          ‖centeredRetainedDual W cols a M K q‖ ≤
            (columnDyadicLength K+1:ℕ)*
              retainedDualMajorant s C l hexp deltaLoss hδ ε hε (2*K) N M 1 T a (quadraticTransformedSquareProfile W) := by
        have hqd := (mem_idealDivisors hG).mp hq
        have hq1 : 1≤(Ideal.absNorm q:ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => (show q≠0 by
              intro hz
              rw [hz,zero_dvd_iff] at hqd
              exact hG hqd) (Ideal.absNorm_eq_zero_iff.mp hz))
        apply (hbound hexp hα deltaLoss hδ ε hε K N M (Ideal.absNorm q:ℝ) T hK hN hM
              (by linarith) hT cols hc hcols hray (divisorTwist cols a q) (quadraticTransformedSquareProfile W)).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have ha := (divisorTwist_norm_le cols a q)
        have he := divisorEnergyFactor_mono_coefficients ε hε N a (OAI.CanonicalQuadraticSieve.divisorTwist cols a q) a (OAI.CanonicalQuadraticSieve.divisorTwist cols a q) ha ha
        have he1 := divisorEnergyFactor_nonneg ε hε N a a
        have hea : ∑j, ‖(OAI.CanonicalQuadraticSieve.divisorTwist cols a q) j‖^2 ≤∑j, ‖a j‖^2 :=
          Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (ha j) 2)
        have hs := (supportConstant_pos ε hε).le
        have hc := (divisorExponentConstant_pos hexp deltaLoss hδ).le
        have hlat := nonzeroLatticeEnvelopeConstant_nonneg
        have hW := dualMiddleDecayConstant_nonneg (OAI.EisensteinSchwartzPoisson.quadraticTransformedSquareProfile W)
        have hMF : M/ ↑(Ideal.absNorm q) ≤M := div_le_self hM.le hq1
        have hNF : N≤ ↑(Ideal.absNorm q) *N := by nlinarith
        have hMN : 2*M/(↑(Ideal.absNorm q) *N)≤2*M/N :=
          by gcongr
        unfold retainedDualMajorant smallPrincipalMajorant dualMiddleMajorant
        simp only [div_one,one_mul]
        gcongr
      calc
        _ ≤ ∑_q∈idealDivisors G, (columnDyadicLength K+1:ℕ)*
            retainedDualMajorant s C l hexp deltaLoss hδ ε hε (2*K) N M 1 T a (quadraticTransformedSquareProfile W) :=
          Finset.sum_le_sum hqbound
        _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
  obtain ⟨sS,CS,hCS,hsource⟩ := masked_source_principal_global l
  obtain ⟨sT,CT,hCT,htail⟩ := show ∃ (s : Finset (ℕ×ℕ)) (C : ℝ), 0<C ∧ ∀ {n : Type} [Fintype n] (G : Ideal O) (cols : n → Ideal O) (a : n → ℂ) (W : 𝓢(ℝ,ℂ)) (M N K : ℝ), G≠0 → Function.Injective cols → 0<M → 1≤N → 0≤K → (∀ j, cols j≠0 ∧ N/2≤(Ideal.absNorm (cols j):ℝ) ∧ (Ideal.absNorm (cols j):ℝ)≤N) → ‖maskedDualTailFamily G cols a W M K‖ ≤ 256*M*(idealDivisors G).card* (C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W / (min 1 (M/((Ideal.absNorm G:ℝ)*N*N)) ^2* (1+ M/((Ideal.absNorm G:ℝ)*N*N) *K)^A)) * ∑ j, ‖a j‖^2 by
      obtain ⟨s,C,hC,hbound⟩ := show ∃ (s : Finset (ℕ×ℕ)) (C : ℝ), 0<C ∧ ∀ (G I J : Ideal O) (W : 𝓢(ℝ,ℂ)) (M N K : ℝ), G≠0 → I≠0 → J≠0 → 0<M → 1≤N → 0≤K → N/2≤(Ideal.absNorm I:ℝ) → (Ideal.absNorm I:ℝ)≤N → N/2≤(Ideal.absNorm J:ℝ) → (Ideal.absNorm J:ℝ)≤N → ‖maskedPairDualTail G I J W M K‖ ≤ 2*M/N *(idealDivisors G).card* (C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W / (min 1 (M/((Ideal.absNorm G:ℝ)*N*N)) ^2* (1+ M/((Ideal.absNorm G:ℝ)*N*N) *K)^A)) by
          obtain ⟨s,C,hC,hbound⟩ := dualSquarefreeTail_bound A
          refine ⟨s,C,hC,?_⟩
          intro G I J W M N K hG hI hJ hM hN hK hIl hIu hJl hJu
          have hNG : 0< Ideal.absNorm G := by
            exact_mod_cast Nat.pos_iff_ne_zero.mpr (fun hz => hG (Ideal.absNorm_eq_zero_iff.mp hz))
          have hNI : 0<(Ideal.absNorm I:ℝ) := by
            linarith
          have hNJ : 0<(Ideal.absNorm J:ℝ) := by
            linarith
          let t0 := M/(Ideal.absNorm G *N*N)
          let T := C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W /(min 1 t0 ^2*(1+t0*K)^A)
          have hterm (q : Ideal O) (hq : q∈idealDivisors G) :
              ‖ UniqueFactorizationMonoid.moebius q *unrestrictedPairCharacter I J q/ Ideal.absNorm q *
                dualSquarefreeTail I J W
                  (M/((Ideal.absNorm q:ℝ)*(Ideal.absNorm I:ℝ)*(Ideal.absNorm J:ℝ))) K‖ ≤ T := by
            have hqG := (mem_idealDivisors hG).mp hq
            have hq1 : 1≤(Ideal.absNorm q:ℝ) := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => (show q≠0 by
                  intro hz
                  rw [hz,zero_dvd_iff] at hqG
                  exact hG hqG) (Ideal.absNorm_eq_zero_iff.mp hz))
            have hqN : (Ideal.absNorm q:ℝ)≤ Ideal.absNorm G := by
              exact_mod_cast Nat.le_of_dvd (by exact_mod_cast hNG) (map_dvd Ideal.absNorm hqG)
            have htlo : t0≤M/((Ideal.absNorm q:ℝ)*(Ideal.absNorm I:ℝ)*(Ideal.absNorm J:ℝ)) := by
              apply div_le_div_of_nonneg_left hM.le (by positivity)
              gcongr
            have hb : ‖dualSquarefreeTail I J W
                (M/((Ideal.absNorm q:ℝ)*(Ideal.absNorm I:ℝ)*(Ideal.absNorm J:ℝ))) K‖≤T := by
              apply (hbound I J W _ K (by positivity) hK).trans
              dsimp only [T]
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              gcongr
            rw [norm_mul]
            exact (mul_le_mul (by
                rw [norm_div,norm_mul,Complex.norm_natCast]
                have hp : ‖unrestrictedPairCharacter I J q‖≤1 := by
                  rw [unrestrictedPairCharacter,norm_mul]
                  exact (mul_le_mul (quadraticRow_norm_le_one _ _) (quadraticRow_norm_le_one _ _)
                    (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
                calc
                  _ ≤ 1*1 /(Ideal.absNorm q:ℝ) := by
                    gcongr
                    exact QuadraticInitialBound.norm_ideal_moebius_le_one q
                  _ ≤ 1 := by simpa only [one_mul,div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hq1) hb (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
          rw [maskedPairDualTail,norm_mul]
          calc
            _ ≤ _ := mul_le_mul (by
                simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM.le,
                  abs_of_nonneg (Real.sqrt_nonneg _)]
                simpa  using
                  dual_truncation_prefactor_bound M 1 N (Ideal.absNorm I) (Ideal.absNorm J)
                    hM (by norm_num) (by linarith) ⟨hIl,hIu⟩ ⟨hJl,hJu⟩)
              ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) (norm_nonneg _) (by positivity)
            _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,T,t0]; ring
      refine ⟨s,C,hC,?_⟩
      intro n _ G cols a W M N K hG hinj hM hN hK hcols
      let T := C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W /
        (min 1 (M/((Ideal.absNorm G:ℝ)*N*N)) ^2*(1+ M/((Ideal.absNorm G:ℝ)*N*N) *K)^A)
      have hn := finite_ideal_family_card_bound cols hinj N hN
        (fun j => (hcols j).1) (fun j => (hcols j).2.2)
      have herr (j k : n) : ‖maskedPairDualTail G (cols j) (cols k) W M K‖≤
          2*M/N *(idealDivisors G).card*T :=
        hbound G _ _ W M N K hG (hcols j).1 (hcols k).1 hM hN hK
          (hcols j).2.1 (hcols j).2.2 (hcols k).2.1 (hcols k).2.2
      calc
        _ ≤ _ :=
          coprime_pair_error_energy cols a _ (by positivity) _ herr
        _ ≤ 128*N *(2*M/N *(idealDivisors G).card*T)*∑ j, ‖a j‖^2 := by gcongr
        _ = _ := by dsimp only [T]; field_simp; ring
  obtain ⟨CP,hCP,hprincipal⟩ := hexp.actual_principal_difference deltaLoss hδ
  refine ⟨sD,sS,sT,CD,CS,CT,CP,hCD,hCS,hCT,hCP,?_⟩
  intro n _ _ ε hε G hG hbad K N M T hK hN hM hT cols hc hcols hray hGc a W hW
  have hM0 : 0<M := by linarith
  have hN0 : 0<N := by linarith
  have hcolsu : ∀j, Admissible (cols j) ∧ Ideal.absNorm (cols j) ≤N :=
    fun j => ⟨(hcols j).1,(hcols j).2.2⟩
  have he := densityColumn_energy_le cols a (fun j => (hcols j).1.1)
  have hsupp := (supportConstant_pos ε hε).le
  apply (maskedPoissonDifference_norm_le G hG.ne_zero W cols a M K hM0 (fun j => (hcols j).1) hray hGc hbad).trans
  exact add_le_add (add_le_add (add_le_add (hdual hexp hα deltaLoss hδ ε hε G hG.ne_zero K N M T hK hN hM0 hT cols hc hcols hray a W) (mul_le_mul_of_nonneg_left (htail G cols a W M N K hG.ne_zero hc hM0 hN (by linarith)
        (fun j => ⟨(hcols j).1.1,(hcols j).2⟩)) (by norm_num))) (hsource hexp hα deltaLoss hδ ε hε G hG K N M T hK hN hM0 hT
              (coprimeSquarefreeRange G K)
              (fun I hI => mem_idealRange.mp (coprimeSquarefreeRange_subset_idealRange G hbad K hI))
              cols hc hcolsu hGc a (quadraticSquareProfile W)
              (by simpa  using hW)))
    (mul_le_mul_of_nonneg_left (by
        apply (hprincipal cols hc M N K hM hN hK hcolsu hray
              (densityColumn cols a) G hG hbad ε hε).trans
        gcongr) (norm_nonneg _))

end

section

open ConcretePrimeRowBridge IdealMobiusDivisorSum DivisorBlockCauchy

variable {n : Type} [Fintype n]

section
variable (cols : n → Ideal O) (a : n → ℂ) (D : Ideal O)

theorem gcdRaySupport_energy_eq (c) :
    ∑j : gcdRaySupport cols a D c, ‖a j.val‖^2 =
      ∑j, if D∣cols j ∧ columnRay (cols j)=c then ‖a j‖^2 else 0 := by
  classical
  rw [Finset.sum_coe_sort (gcdRaySupport cols a D c) (fun j => ‖a j‖^2)]
  simp only [gcdRaySupport,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : a j=0
  · simp only [hz,norm_zero,ne_eq,not_true_eq_false,and_false,ite_self,zero_pow (by decide : 2≠0)]
  grind

theorem gcdRaySupport_energy_ray_sum :
    ∑c : EisensteinEPrimaryPhase.Coord, ∑j : gcdRaySupport cols a D c, ‖a j.val‖^2 =
      ∑j, ‖if D∣cols j then a j else 0‖^2 := by
  classical
  simp_rw [gcdRaySupport_energy_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hd : D∣cols j
  · simp only [hd,true_and,ite_true]
    simp
  · simp only [hd,false_and,ite_false,Finset.sum_const_zero,norm_zero,zero_pow (by decide : 2≠0)]

end

theorem gcdRaySupport_weighted_sum_bound
    (ε) (hε : 0<ε) (S) (cols)
    (hcols : ∀j, cols j≠0) (a : n → ℂ) (X C : ℝ) (hC : 0≤C)
    (hX : ∀j, a j≠0 → (Ideal.absNorm (cols j):ℝ)≤X)
    (F : Ideal O → EisensteinEPrimaryPhase.Coord → ℝ)
    (hF : ∀D∈S, ∀c, F D c≤C*∑j : gcdRaySupport cols a D c, ‖a j.val‖^2) :
    ∑c : EisensteinEPrimaryPhase.Coord, ∑D∈S, F D c ≤
      C*(divisorConstant ε hε*X^ε)*∑j, ‖a j‖^2 := by
  calc
    _ ≤ _ :=
      Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun D hD => hF D hD c))
    _ = _ := by simp only [Finset.mul_sum]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (show ∑c : EisensteinEPrimaryPhase.Coord, ∑D∈S, ∑j : gcdRaySupport cols a D c, ‖a j.val‖^2 ≤ divisorConstant ε hε*X^ε *∑j, ‖a j‖^2 by
          classical
          rw [Finset.sum_comm]
          simp_rw [gcdRaySupport_energy_ray_sum]
          apply (divisor_mask_energy S cols hcols a).trans
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro j _
          by_cases hz : a j=0
          · simp only [hz,norm_zero,zero_pow (by decide : 2≠0),mul_zero,le_refl]
          · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            apply ((IdealDivisorBound.ideal_divisor_small_power ε hε).choose_spec.2 (cols j) (hcols j)).trans
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (hX j hz) hε.le) (divisorConstant_pos ε hε).le) hC
    _ = _ := by ring

end

open IdealCoprimeSieveOperator DivisorBlockCauchy

theorem divisorEnergyFactor_diagonal {n } [Fintype n]
    (ε) (hε : 0<ε) (N) (a : n → ℂ) :
    divisorEnergyFactor ε hε N a a =
      256*(supportConstant ε hε*divisorConstant ε hε)*(N^ε)^2 *∑j, ‖a j‖^2 := by
  unfold divisorEnergyFactor
  have hs : 0≤∑j, ‖a j‖^2 := by positivity
  grind

theorem poissonComparisonMajorant_energy_factor {n } [Fintype n]
    (sD sS sT) (CD CS CT CP) (l A)
    {α } (hexp : HasSieveExponent α) (deltaLoss) (hδ : 0<deltaLoss) (ε) (hε : 0<ε)
    (G) (K N M T) (a : n → ℂ) (W) :
    poissonComparisonMajorant sD sS sT CD CS CT CP l A hexp deltaLoss hδ ε hε G K N M T a W =
      poissonComparisonMajorant sD sS sT CD CS CT CP l A hexp deltaLoss hδ ε hε G K N M T
        (fun _ : Unit => (1:ℂ)) W * ∑j, ‖a j‖^2 := by
  unfold poissonComparisonMajorant retainedDualMajorant sourcePrincipalMajorant
    smallPrincipalMajorant dualMiddleMajorant
  simp only [divisorEnergyFactor_diagonal,Fintype.sum_unique,norm_one,one_pow,mul_one]
  ring
