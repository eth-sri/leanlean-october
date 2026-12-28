module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.IdealQuotients

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Asymptotics MeasureTheory Real Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField RingOfIntegers Set

open scoped SchwartzMap Classical

namespace CanonicalQuadraticSieve

section

open IdealCoprimeSieveOperator DivisorBlockCauchy IdealDivisorBilinearBlocks

def quotientBlock {m n p } [Fintype m] [Fintype n] [Fintype p]
    (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (a) (b) (D E : Ideal O)  :=
  blockValue left right (fun D => quotientMatrix D rows left)
    (fun E => quotientMatrix E rows right) a b D E

end

section

open ConcretePrimeRowBridge

variable (I : Ideal O)

theorem quadraticRow_norm_le_one (z) : ‖quadraticRow I z‖ ≤ 1 := by
  by_cases hI : Admissible I
  · rw [quadraticRow, dite_eq_left hI]
    let : ∀ i : primePool ({I}), (i.val).IsMaximal := primePool_maximal ({I}) (singletonPositive I hI)
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    exact finiteSquarefreeRow_norm_le_one (fun i : primePool ({I}) => i.val)
      (primePool_good ({I}) (singletonGood I hI)) (idealSupport ({I}) I) z
  · simp [quadraticRow, hI]

theorem quadraticRow_mul (J) (hIJ : Admissible (I * J)) (z) :
    quadraticRow (I * J) z = quadraticRow I z * quadraticRow J z := by
  have hI : Admissible I := admissible_of_dvd hIJ (dvd_mul_right I J)
  have hJ : Admissible J := admissible_of_dvd hIJ (dvd_mul_left J I)
  let F : Finset (Ideal O) := {I, J, I * J}
  have hF : ∀ K ∈ F, Admissible K := by
    grind
  rw [quadraticRow_eq F hF (I * J) (by grind) z, quadraticRow_eq F hF I (by grind) z,
    quadraticRow_eq F hF J (by grind) z]
  unfold idealSexticRow finiteSquarefreeRow
  rw [show idealSupport F (I * J) = idealSupport F I ∪ idealSupport F J by
      ext P
      simp only [mem_idealSupport_iff, UniqueFactorizationMonoid.normalizedFactors_mul hI.1 hJ.1,
        Multiset.mem_add, Finset.mem_union], Finset.prod_union (by
      apply Finset.disjoint_left.mpr
      intro P hPI hPJ
      have hpI := (mem_idealSupport_iff F I P).mp hPI
      exact (UniqueFactorizationMonoid.prime_of_normalized_factor P.val hpI).not_isUnit ((IsRelPrime.of_squarefree_mul hIJ.2.1) (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hpI) (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors ((mem_idealSupport_iff F J P).mp hPJ)))), mul_pow]

theorem quadraticRow_divisor_factor (D) (hI : Admissible I) (hD : D ∣ I) (z) :
    quadraticRow I z = quadraticRow D z * quadraticRow (idealQuotient D I) z := by
  simpa only [idealQuotient_mul hD] using quadraticRow_mul D (idealQuotient D I) (by rwa [idealQuotient_mul hD]) z

end

open IdealDivisorBilinearBlocks CompletedGauss IdealCoprimeSieveOperator DivisorBlockCauchy

variable {m n : Type*}

def originalBlock {p } [Fintype m] [Fintype n] [Fintype p]
    (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (a) (b) (D E : Ideal O)  :=
  blockValue left right (fun _ i j => quadraticRow (left j) (primaryGenerator (rows i)))
    (fun _ i k => quadraticRow (right k) (primaryGenerator (rows i))) a b D E

theorem original_entry_factor (rows : m → Ideal O) (cols)
    (hcols : ∀ j, Admissible (cols j)) (a : n → ℂ) (D : Ideal O) (i : m) (j) :
    quadraticRow (cols j) (primaryGenerator (rows i)) * (if D ∣ cols j then a j else 0) =
      quadraticRow D (primaryGenerator (rows i)) *
        (quotientMatrix D rows cols i j * if D ∣ cols j then a j else 0) := by
  by_cases h : D ∣ cols j
  · simp only [h, ite_true, quotientMatrix]
    grind [quadraticRow_divisor_factor]
  grind

end CanonicalQuadraticSieve

namespace CanonicalQuadraticSieve

open ConcretePrimeRowBridge CompletedGauss QuadraticSquarefreeKernel FiniteSieveOperator

def Supported (I : Ideal O)  :=
  I ≠ 0 ∧ ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
    lambda ∉ P ∧ ringChar (O ⧸ P) ≠ 2

def fullRange (M : ℝ)  := (idealsUpTo ⌊M⌋₊).filter Supported

theorem mem_fullRange {M } {I } :
    I ∈ fullRange M ↔ Supported I ∧ Ideal.absNorm I ≤ M := by
  rw [fullRange, Finset.mem_filter, mem_idealsUpTo]
  constructor
  · rintro ⟨⟨hp, hN⟩, ha⟩
    refine ⟨ha, ?_⟩
    exact (Nat.cast_le.mpr hN).trans (Nat.floor_le (by
        by_contra hn
        have hz : ⌊M⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega))
  · rintro ⟨ha, hN⟩
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (fun h => ha.1 (Ideal.absNorm_eq_zero_iff.mp h)),
      Nat.le_floor hN⟩, ha⟩

theorem admissible_supported {I } (hI : Admissible I) : Supported I :=
  ⟨hI.1, hI.2.2⟩

def highKernelRange (M K : ℝ) : Finset (Ideal O) :=
  (fullRange M).filter (fun I => K < Ideal.absNorm (squarefreePart I))

theorem mem_highKernelRange {M K } {I } :
    I ∈ highKernelRange M K ↔
      Supported I ∧ Ideal.absNorm I ≤ M ∧ K < Ideal.absNorm (squarefreePart I) := by
  simp only [highKernelRange, Finset.mem_filter, mem_fullRange, and_assoc]

variable (M N K : ℝ)

def highKernelMatrix : Matrix (highKernelRange M K) (idealRange N) ℂ :=
  fun I J => quadraticRow J.val (primaryGenerator I.val)

def highKernelNorm  := ‖operator (highKernelMatrix M N K)‖ ^ 2

theorem highKernelNorm_nonneg : 0 ≤ highKernelNorm M N K := sq_nonneg _

end CanonicalQuadraticSieve

namespace QuadraticKernelTransfer

open FourierBridge EisensteinSchwartzPoisson

theorem radial_phase_integrable (b : 𝓢(ℝ, ℂ)) (c) (x y) :
    Integrable (fun t => b t * (logPhase t x * (c * logPhase t y))) := by
  apply (b.integrable.norm.mul_const ‖c‖).mono'
  · have hx := logPhase_continuous_left x
    have hy := logPhase_continuous_left y
    fun_prop
  · filter_upwards [] with t
    simp only [norm_mul, logPhase_norm, one_mul, mul_one]
    exact le_rfl

theorem radial_matrix_kernel_transfer (W : 𝓢(ℝ, ℂ))
    (L₁ L₂) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {m n : Type*} [Fintype m] [Fintype n]
        (c : m → n → ℂ) (x : m → ℝ) (y : n → ℝ) (H : ℝ),
        0 ≤ H → (∀ i, |x i| ≤ L₁) → (∀ j, |y j| ≤ L₂) →
        (∀ t, ∑ i, ‖∑ j, c i j * logPhase t (y j)‖ ≤ H) →
        (1 + R) ^ A * ∑ i, ‖∑ j, c i j *
          paperRadialFourier W (R * Real.exp (x i + y j))‖ ≤ C * H := by
  obtain ⟨C, hC, hs⟩ := show ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ b : 𝓢(ℝ, ℂ), (∀ x y : ℝ, |x| ≤ L₁ → |y| ≤ L₂ → paperRadialFourier W (R * Real.exp (x+y)) = ∫ t, logPhase t x * logPhase t y * b t) ∧ (1 + R) ^ A * ∫ t, ‖b t‖ ≤ C by
      let V₁ : ℝ → ℂ := fun x => if |x| ≤ L₁ then 1 else 0
      let V₂ : ℝ → ℂ := fun x => if |x| ≤ L₂ then 1 else 0
      let V : Bool → ℝ → ℂ := fun j => if j then V₂ else V₁
      let lengthScale : Bool → ℝ := fun j => if j then L₂ else L₁
      have hL : ∀ j, 0 ≤ lengthScale j := by grind
      have hV : ∀ j x, V j x ≠ 0 → |x| ≤ lengthScale j := by
        intro j x h
        cases j
        · grind
        grind
      obtain ⟨C, hC, hs⟩ := paperRadialFourier_log_separation_envelope W V (fun _ => 1) lengthScale hL hV A 0
      refine ⟨C, hC, ?_⟩
      intro R hR
      obtain ⟨b, hb, _, hmass, _⟩ := hs R hR
      refine ⟨b, ?_, ?_⟩
      · intro x y hx hy
        simpa only [V, V₁, V₂, lengthScale, Fintype.prod_bool, Fintype.sum_bool,
          Bool.false_eq_true, ↓reduceIte, ite_eq_left hx, ite_eq_left hy, one_mul, mul_one,
          add_comm, mul_comm, mul_left_comm, mul_assoc] using hb (fun j => if j then y else x)
      grind
  refine ⟨C, hC, ?_⟩
  intro R hR m n _ _ c x y H hH hx hy hphase
  obtain ⟨b, hb, hmass⟩ := hs R hR
  let φ : m → ℝ → ℂ := fun i t => logPhase t (x i) * ∑ j, c i j * logPhase t (y j)
  have hint (i : m) : Integrable (fun t => b t * φ i t) := by
    simpa only [φ, Finset.mul_sum] using integrable_finsetSum (Finset.univ : Finset n)
          (fun j _ => radial_phase_integrable b (c i j) (x i) (y j))
  have hid (i : m) : ∑ j, c i j * paperRadialFourier W (R * Real.exp (x i + y j)) =
      ∫ t, b t * φ i t := by
    rw [show (fun t => b t * φ i t) = fun t =>
      ∑ j, b t * (logPhase t (x i) * (c i j * logPhase t (y j))) by
        funext t; simp only [φ, Finset.mul_sum], integral_finsetSum _ (fun j _ => radial_phase_integrable b (c i j) (x i) (y j))]
    apply Finset.sum_congr rfl
    intro j _
    rw [hb _ _ (hx i) (hy j), ← integral_const_mul]
    grind
  have hp (t : ℝ) : ∑ i, ‖φ i t‖ ≤ H := by
    simpa only [φ, norm_mul, logPhase_norm, one_mul] using hphase t
  have hi := by
      calc
        _ ≤ _ := Finset.sum_le_sum (fun i _ => norm_integral_le_integral_norm _)
        _ = _ := (integral_finsetSum _ (fun i _ => (hint i).norm)).symm
        _ ≤ _ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => by positivity)) (b.integrable.norm.const_mul H)
          filter_upwards [] with t
          simp only [norm_mul, ← Finset.mul_sum]
          calc
            _ ≤ _ := mul_le_mul_of_nonneg_left (hp t) (norm_nonneg _)
            _ = _ := mul_comm _ _
        _ = _ := integral_const_mul _ _
  simp only [← hid] at hi
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass hH
    _ = _ := mul_comm _ _

end QuadraticKernelTransfer

namespace CanonicalQuadraticSieve

open IdealCoprimeSieveOperator DivisorBlockCauchy

section

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

def divisorBlockCost (ε : ℝ) (hε : 0 < ε) (D₁ D₂ M N) (a : n → ℂ) (b : p → ℂ)  :=
  256 ^ 2 * D₁ * D₂ * sieveNorm M (N / D₁) * sieveNorm M (N / D₂) *
    (supportConstant ε hε * divisorConstant ε hε) ^ 2 * (N ^ ε) ^ 4 *
    (∑ j, ‖a j‖ ^ 2) * ∑ k, ‖b k‖ ^ 2

end

end CanonicalQuadraticSieve

namespace CanonicalQuadraticSieve

open FourierBridge EisensteinSchwartzPoisson QuadraticKernelTransfer IdealCoprimeSieveOperator DivisorBlockCauchy IdealDivisorBilinearBlocks

section

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

section
variable (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O) (a : n → ℂ) (b : p → ℂ) (D E : Ideal O) (i : m) (j : n) (k : p)

def originalTerm  :=
  if IsCoprime (left j) (right k) then
    star (quadraticRow (left j) (CompletedGauss.primaryGenerator (rows i)) * if D ∣ left j then a j else 0) *
      (quadraticRow (right k) (CompletedGauss.primaryGenerator (rows i)) * if E ∣ right k then b k else 0) else 0

omit [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem originalTerm_phase
    (y : n → ℝ) (z : p → ℝ) (t) :
    originalTerm rows left right (fun j => a j * star (logPhase t (y j)))
      (fun k => b k * logPhase t (z k)) D E i j k =
    originalTerm rows left right a b D E i j k * logPhase t (y j + z k) := by
  unfold originalTerm
  rw [logPhase_add]
  by_cases hc : IsCoprime (left j) (right k) <;>
    by_cases hD : D ∣ left j <;> by_cases hE : E ∣ right k <;>
      simp only [hc, hD, hE, ↓reduceIte, mul_zero, zero_mul, star_zero, star_mul, star_star] ; ring

end

theorem canonical_original_divisor_block_phase_bound
    (ε) (hε : 0 < ε) (S T : Finset (Ideal O))
    (D₁ D₂ M N : ℝ) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hN : 1 ≤ N)
    (hS : ∀ D ∈ S, D₁ ≤ Ideal.absNorm D ∧ Ideal.absNorm D ≤ 2 * D₁)
    (hT : ∀ E ∈ T, D₂ ≤ Ideal.absNorm E ∧ Ideal.absNorm E ≤ 2 * D₂)
    (rows : m → Ideal O) (left) (right)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Admissible (rows i) ∧ (Ideal.absNorm (rows i) : ℝ) ≤ M)
    (hleft : ∀ j, Admissible (left j) ∧ (Ideal.absNorm (left j) : ℝ) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ (Ideal.absNorm (right k) : ℝ) ≤ N)
    (a) (b) (y : n → ℝ) (z : p → ℝ) (t) :
    ∑ D ∈ S, ∑ E ∈ T, ∑ i,
      ‖∑ j, ∑ k, originalTerm rows left right a b D E i j k * logPhase t (y j + z k)‖ ≤
      Real.sqrt (divisorBlockCost ε hε D₁ D₂ M N a b) := by
  have hb := show (∑ D ∈ S, ∑ E ∈ T, originalBlock rows left right (fun j => a j * star (logPhase t (y j))) (fun k => b k * logPhase t (z k)) D E) ^ 2 ≤ 256 ^ 2 * D₁ * D₂ * sieveNorm M (N / D₁) * sieveNorm M (N / D₂) * (supportConstant ε hε * divisorConstant ε hε) ^ 2 * (N ^ ε) ^ 4 * (∑ j, ‖(fun j => a j * star (logPhase t (y j))) j‖ ^ 2) * ∑ k, ‖(fun k => b k * logPhase t (z k)) k‖ ^ 2 from (show (∑ D ∈ S, ∑ E ∈ T, originalBlock rows left right (fun j => a j * star (logPhase t (y j))) (fun k => b k * logPhase t (z k)) D E) ^ 2 ≤ (∑ D ∈ S, ∑ E ∈ T, quotientBlock rows left right (fun j => a j * star (logPhase t (y j))) (fun k => b k * logPhase t (z k)) D E) ^ 2 by
              apply pow_le_pow_left₀
              · exact Finset.sum_nonneg (fun D _ => Finset.sum_nonneg (fun E _ =>
                  Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
              · apply Finset.sum_le_sum
                intro D hD
                exact Finset.sum_le_sum (fun E hE => by
                    apply Finset.sum_le_sum
                    intro i _
                    rw [show (∑ j, ∑ k, if IsCoprime (left j) (right k) then star (quadraticRow (left j) (OAI.CompletedGauss.primaryGenerator (rows i)) * if D ∣ left j then (fun j => a j * star (logPhase t (y j))) j else 0) * (quadraticRow (right k) (OAI.CompletedGauss.primaryGenerator (rows i)) * if E ∣ right k then (fun k => b k * logPhase t (z k)) k else 0) else 0) = star (quadraticRow D (OAI.CompletedGauss.primaryGenerator (rows i))) * quadraticRow E (OAI.CompletedGauss.primaryGenerator (rows i)) * ∑ j, ∑ k, if IsCoprime (left j) (right k) then star (quotientMatrix D rows left i j * if D ∣ left j then (fun j => a j * star (logPhase t (y j))) j else 0) * (quotientMatrix E rows right i k * if E ∣ right k then (fun k => b k * logPhase t (z k)) k else 0) else 0 by
                        simp only [Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro j _
                        apply Finset.sum_congr rfl
                        intro k _
                        by_cases h : IsCoprime (left j) (right k)
                        · rw [ite_eq_left h, ite_eq_left h, original_entry_factor rows left (fun j => (hleft j).1) (fun j => a j * star (logPhase t (y j))) D i j,
                            original_entry_factor rows right (fun k => (hright k).1) (fun k => b k * logPhase t (z k)) E i k, star_mul]
                          ring
                        grind, norm_mul]
                    apply mul_le_of_le_one_left (norm_nonneg _)
                    rw [norm_mul, norm_star]
                    exact (mul_le_mul (quadraticRow_norm_le_one D _) (quadraticRow_norm_le_one E _)
                      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))).trans
        (by
            have hS0 (D) (hD : D ∈ S) : D ≠ 0 := by
              intro hz
              have hh := (hS D hD).1
              simp only [hz, map_zero, Nat.cast_zero] at hh
              linarith
            have hT0 (E) (hE : E ∈ T) : E ≠ 0 := by
              intro hz
              have hh := (hT E hE).1
              simp only [hz, map_zero, Nat.cast_zero] at hh
              linarith
            have hA (D) (hD : D ∈ S) :
                ‖FiniteSieveOperator.operator (quotientMatrix D rows left)‖ ^ 2 ≤ sieveNorm M (N / D₁) := by
              apply (quotientMatrix_squared_norm_le D (hS0 D hD) rows left hr hl M N hrows hleft).trans
              exact sieveNorm_mono le_rfl (div_le_div_of_nonneg_left (by linarith) (by linarith) (hS D hD).1)
            have hB (E) (hE : E ∈ T) :
                ‖FiniteSieveOperator.operator (quotientMatrix E rows right)‖ ^ 2 ≤ sieveNorm M (N / D₂) := by
              apply (quotientMatrix_squared_norm_le E (hT0 E hE) rows right hr hri M N hrows hright).trans
              exact sieveNorm_mono le_rfl (div_le_div_of_nonneg_left (by linarith) (by linarith) (hT E hE).1)
            have hsCard := DescentFiberCost.finite_ideal_count_real S (2 * D₁) (by linarith)
              hS0 (fun D hD => (hS D hD).2)
            have htCard := DescentFiberCost.finite_ideal_count_real T (2 * D₂) (by linarith)
              hT0 (fun E hE => (hT E hE).2)
            have hh := divisor_block_bound ε hε S T left right (fun j => (hleft j).1.1)
              (fun k => (hright k).1.1) N N (by linarith) (by linarith)
              (fun j => (hleft j).2) (fun k => (hright k).2)
              (fun D => quotientMatrix D rows left) (fun E => quotientMatrix E rows right) (fun j => a j * star (logPhase t (y j))) (fun k => b k * logPhase t (z k))
              (sieveNorm M (N / D₁)) (sieveNorm M (N / D₂)) (sieveNorm_nonneg _ _) (sieveNorm_nonneg _ _) hA hB
            have hs := (supportConstant_pos ε hε).le
            have hd := (divisorConstant_pos ε hε).le
            have hb1 := sieveNorm_nonneg M (N / D₁)
            have hb2 := sieveNorm_nonneg M (N / D₂)
            apply hh.trans
            calc
              _ ≤ 128 * (2 * D₁) * (128 * (2 * D₂)) *
                  (sieveNorm M (N / D₁) * sieveNorm M (N / D₂) *
                    (supportConstant ε hε * N ^ ε) * (supportConstant ε hε * N ^ ε)) *
                  (divisorConstant ε hε * N ^ ε * ∑ j, ‖(fun j => a j * star (logPhase t (y j))) j‖ ^ 2) *
                  (divisorConstant ε hε * N ^ ε * ∑ k, ‖(fun k => b k * logPhase t (z k)) k‖ ^ 2) := by gcongr
              _ = _ := by ring)
  simp only [norm_mul, norm_star, logPhase_norm, mul_one] at hb
  change (∑ D ∈ S, ∑ E ∈ T, ∑ i, ‖∑ j, ∑ k,
    originalTerm rows left right (fun j => a j * star (logPhase t (y j)))
      (fun k => b k * logPhase t (z k)) D E i j k‖) ^ 2 ≤
    divisorBlockCost ε hε D₁ D₂ M N a b at hb
  simp only [originalTerm_phase] at hb
  nlinarith [Real.sq_sqrt ((sq_nonneg _).trans hb), Real.sqrt_nonneg (divisorBlockCost ε hε D₁ D₂ M N a b)]

end

theorem canonical_original_radial_divisor_block_bound
    (W : 𝓢(ℝ, ℂ)) (L₁ L₂ L₃) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) (A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
        [DecidableEq m] [DecidableEq n] [DecidableEq p]
        (ε : ℝ) (hε : 0 < ε) (S T : Finset (Ideal O))
        (D₁ D₂ M N : ℝ) (_hD₁ : 1 ≤ D₁) (_hD₂ : 1 ≤ D₂) (_hN : 1 ≤ N)
        (_hS : ∀ D ∈ S, D₁ ≤ Ideal.absNorm D ∧ Ideal.absNorm D ≤ 2 * D₁)
        (_hT : ∀ E ∈ T, D₂ ≤ Ideal.absNorm E ∧ Ideal.absNorm E ≤ 2 * D₂)
        (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
        (_hr : Function.Injective rows) (_hl : Function.Injective left) (_hri : Function.Injective right)
        (_hrows : ∀ i, Admissible (rows i) ∧ Ideal.absNorm (rows i) ≤ M)
        (_hleft : ∀ j, Admissible (left j) ∧ Ideal.absNorm (left j) ≤ N)
        (_hright : ∀ k, Admissible (right k) ∧ Ideal.absNorm (right k) ≤ N)
        (a : n → ℂ) (b : p → ℂ) (x : S → T → m → ℝ) (y : n → ℝ) (z : p → ℝ),
        (∀ D E i, |x D E i| ≤ L₁) → (∀ j, |y j| ≤ L₂) → (∀ k, |z k| ≤ L₃) →
        (1 + R) ^ A * ∑ D : S, ∑ E : T, ∑ i, ‖∑ j, ∑ k,
          originalTerm rows left right a b D.val E.val i j k *
            paperRadialFourier W (R * Real.exp (x D E i + (y j + z k)))‖ ≤
          C * Real.sqrt (divisorBlockCost ε hε D₁ D₂ M N a b) := by
  obtain ⟨C, hC, hker⟩ := radial_matrix_kernel_transfer W L₁ (L₂ + L₃) hL₁ (add_nonneg hL₂ hL₃) A
  refine ⟨C, hC, ?_⟩
  intro R hR m n p _ _ _ _ _ _ ε hε S T D₁ D₂ M N hD₁ hD₂ hN hS hT
    rows left right hr hl hri hrows hleft hright a b x y z hx hy hz
  let c : S × T × m → n × p → ℂ := fun i j =>
    originalTerm rows left right a b i.1.val i.2.1.val i.2.2 j.1 j.2
  have hp (t : ℝ) : ∑ i : S × T × m, ‖∑ j : n × p, c i j * logPhase t (y j.1 + z j.2)‖ ≤
      Real.sqrt (divisorBlockCost ε hε D₁ D₂ M N a b) := by
    have hb := canonical_original_divisor_block_phase_bound ε hε S T D₁ D₂ M N hD₁ hD₂ hN hS hT
      rows left right hr hl hri hrows hleft hright a b y z t
    simp only [c, Fintype.sum_prod_type]
    let v : Ideal O → Ideal O → ℝ := fun D E => ∑ i,
      ‖∑ j, ∑ k, originalTerm rows left right a b D E i j k * logPhase t (y j + z k)‖
    change ∑ D : S, ∑ E : T, v D.val E.val ≤ _
    rw [Finset.sum_coe_sort S (fun D => ∑ E : T, v D E.val)]
    have he (D : Ideal O) := Finset.sum_coe_sort T (v D)
    simp_rw [he]
    exact hb
  simpa only [c, Fintype.sum_prod_type] using hker R hR c (fun i => x i.1 i.2.1 i.2.2) (fun j => y j.1 + z j.2)
        (Real.sqrt (divisorBlockCost ε hε D₁ D₂ M N a b)) (Real.sqrt_nonneg _)
        (fun i => hx i.1 i.2.1 i.2.2)
        (fun j => (abs_add_le _ _).trans (add_le_add (hy j.1) (hz j.2))) hp
