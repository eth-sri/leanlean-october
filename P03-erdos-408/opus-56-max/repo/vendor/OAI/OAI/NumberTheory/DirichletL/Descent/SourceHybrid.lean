module

public import OAI.NumberTheory.DirichletL.Descent.FixedSquare

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open CanonicalQuadraticSieve CompletedGauss

open scoped Classical

noncomputable section

def sourceGridCoefficient (beta : Ideal Eis → Ideal Eis → ℂ)
    (t c m h)  := beta (c * m) (c * h * t ^ 2)

theorem finite_double_row_energy {I J } [Fintype I] [Fintype J]
    (rows) (F : I → J → Ideal Eis → ℂ) (E) (_hE : 0 ≤ E)
    (hF : ∀ i j, ∑ k ∈ rows, ‖F i j k‖ ^ 2 ≤ E) :
    ∑ k ∈ rows, ‖∑ i, ∑ j, F i j k‖ ^ 2 ≤
      (Fintype.card I * Fintype.card J) ^ 2 * E := by
  have hk (k : Ideal Eis) :
      ‖∑ i, ∑ j, F i j k‖ ^ 2 ≤
        (Fintype.card I : ℝ) * (Fintype.card J : ℝ) *
          ∑ i, ∑ j, ‖F i j k‖ ^ 2 := by
    simpa only [one_mul, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] using
      bounded_coefficient_sum_sq (fun _ : I × J => 1) (fun u => F u.1 u.2 k) (by simp)
  calc
    _ ≤ _ := Finset.sum_le_sum (fun k _ => hk k)
    _ = (Fintype.card I : ℝ) * (Fintype.card J : ℝ) *
        ∑ i, ∑ j, ∑ k ∈ rows, ‖F i j k‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ ≤ (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * ∑ _i : I, ∑ _j : J, E := by
      gcongr with i hi j hj
      exact hF i j
    _ = _ := by simp; ring

theorem supportedHybridRow_energy_log (ε : ℝ) (hε : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ K N B L : ℝ, 1 ≤ K → 1 ≤ N → 1 ≤ B →
    ∀ (rows : Finset (Ideal Eis)) (S : Finset (Ideal Eis × Ideal Eis))
      (Pset : Finset (Ideal Eis)) (a : Ideal Eis → ℂ) (beta : Ideal Eis → Ideal Eis → ℂ),
      (∀ k ∈ rows, Admissible k ∧ Ideal.absNorm k ≤ K) →
      (∀ p ∈ S, Squarefree p.1 ∧ primaryGenerator p.1 ≠ 0 ∧ primaryGenerator p.2 ≠ 0 ∧
        Ideal.absNorm p.1 ≤ N ∧ Ideal.absNorm p.2 ≤ B) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ Ideal.absNorm P ∧
        Ideal.absNorm P ≤ 2 * L) →
      (∀ P ∈ Pset, ‖a P‖ ≤ 1) → (∀ p ∈ S, ‖beta p.1 p.2‖ ≤ 1) →
      ∑ k ∈ rows, ‖supportedHybridRow S Pset a beta k‖ ^ 2 ≤
      C₀ * K ^ ε * (K * (N * B) * N) ^ ε * (K + N * B) * B *
        CubicSieve.sieveNorm N (2 * L) * (columnDyadicLength K + 1) ^ 2 *
          (columnDyadicLength N + 1) ^ 2 * (columnDyadicLength B + 1) ^ 2 := by
  obtain ⟨C₁, hC₁, hfixed⟩ := show ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ K N B L C T : ℝ, 1 ≤ K → 1 ≤ N → 1 ≤ B → 1 ≤ C → 1 ≤ T → ∀ (t : Ideal Eis), T ≤ (Ideal.absNorm t : ℝ) → ∀ (rows nset Pset : Finset (Ideal Eis)) (D : Finset HybridColumnData) (a : Ideal Eis → ℂ) (beta : Ideal Eis → Ideal Eis → Ideal Eis → ℂ), (∀ k ∈ rows, Admissible k ∧ (Ideal.absNorm k : ℝ) ≤ K) → (∀ n ∈ nset, CubicSieve.Admissible n ∧ (Ideal.absNorm n : ℝ) ≤ N) → (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ (Ideal.absNorm P : ℝ) ∧ (Ideal.absNorm P : ℝ) ≤ 2 * L) → (∀ P ∈ Pset, ‖a P‖ ≤ 1) → (∀ d ∈ D, d.square = t ∧ C ≤ (Ideal.absNorm d.common : ℝ) ∧ (Ideal.absNorm d.common : ℝ) ≤ 2 * C ∧ d.common * d.residualN ∈ nset ∧ (Ideal.absNorm (d.common * d.residualB * d.square ^ 2) : ℝ) ≤ B) → (∀ d ∈ D, ‖beta d.common d.residualN d.residualB‖ ≤ 1) → ∑ k ∈ rows, ‖maskedGridHybridRow (hybridGridSupport D) Pset a beta t k‖ ^ 2 ≤ C₀ * K ^ ε * (K * (N * B) * N) ^ ε * (K + N * B) * B / T ^ 2 * CubicSieve.sieveNorm N (2 * L) * (columnDyadicLength K + 1 : ℝ) ^ 2 by
      obtain ⟨C₁, hC₁, hblock⟩ := show ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ K N B L C T : ℝ, 1 ≤ K → 1 ≤ N → 1 ≤ B → 1 ≤ C → 1 ≤ T → ∀ (R r t : Ideal Eis), R ≠ 0 → r ≠ 0 → T ≤ (Ideal.absNorm t : ℝ) → ∀ (rows nset Pset : Finset (Ideal Eis)) (D : Finset HybridColumnData) (a : Ideal Eis → ℂ) (beta : Ideal Eis → Ideal Eis → Ideal Eis → ℂ), (∀ k ∈ rows, Admissible k ∧ (Ideal.absNorm k : ℝ) ≤ K) → (∀ n ∈ nset, CubicSieve.Admissible n ∧ (Ideal.absNorm n : ℝ) ≤ N) → (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ (Ideal.absNorm P : ℝ) ∧ (Ideal.absNorm P : ℝ) ≤ 2 * L) → (∀ P ∈ Pset, ‖a P‖ ≤ 1) → (∀ d ∈ D, d.square = t ∧ C ≤ (Ideal.absNorm d.common : ℝ) ∧ (Ideal.absNorm d.common : ℝ) ≤ 2 * C ∧ d.common * d.residualN ∈ nset ∧ (Ideal.absNorm (d.common * d.residualB * d.square ^ 2) : ℝ) ≤ B) → (∀ d ∈ D, ‖beta d.common d.residualN d.residualB‖ ≤ 1) → ∑ k ∈ quotientSupport (R * r) rows, ‖gridDivisorHybridBlock (hybridGridSupport D) Pset a beta t (R * r * k) R r‖ ^ 2 ≤ C₀ * (K * (N * B) * N) ^ ε * (K + N * B) * B / ((Ideal.absNorm R : ℝ) * (Ideal.absNorm r : ℝ) * T ^ 2) * CubicSieve.sieveNorm N (2 * L) by
          obtain ⟨C₀, hC₀, he⟩ := show ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ K N B L C T : ℝ, 1 ≤ K → 1 ≤ N → 1 ≤ B → 1 ≤ C → 1 ≤ T → ∀ (R r t : Ideal Eis), R ≠ 0 → r ≠ 0 → T ≤ (Ideal.absNorm t : ℝ) → ∀ (rows nset Pset : Finset (Ideal Eis)) (D : Finset HybridColumnData) (a : Ideal Eis → ℂ) (beta : Ideal Eis → Ideal Eis → Ideal Eis → ℂ), (∀ k ∈ rows, Admissible k ∧ (Ideal.absNorm k : ℝ) ≤ K) → (∀ n ∈ nset, CubicSieve.Admissible n ∧ (Ideal.absNorm n : ℝ) ≤ N) → (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ (Ideal.absNorm P : ℝ) ∧ (Ideal.absNorm P : ℝ) ≤ 2 * L) → (∀ P ∈ Pset, ‖a P‖ ≤ 1) → (∀ d ∈ D, d.square = t ∧ C ≤ (Ideal.absNorm d.common : ℝ) ∧ (Ideal.absNorm d.common : ℝ) ≤ 2 * C ∧ d.common * d.residualN ∈ nset ∧ (Ideal.absNorm (d.common * d.residualB * d.square ^ 2) : ℝ) ≤ B) → (∀ d ∈ D, ‖beta d.common d.residualN d.residualB‖ ≤ 1) → (quotientGridSupport r (hybridGridSupport D)).Nonempty → ∑ k ∈ quotientSupport (R * r) rows, ‖gridDivisorHybridBlock (hybridGridSupport D) Pset a beta t (R * r * k) R r‖ ^ 2 ≤ C₀ * (K * (N * B) * N) ^ ε * (K + N * B) * B / ((Ideal.absNorm R : ℝ) * (Ideal.absNorm r : ℝ) * T ^ 2) * CubicSieve.sieveNorm N (2 * L) by
              obtain ⟨C₁, hC₁, hblock⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ K X N L A H : ℝ, 1 ≤ K → 1 ≤ X → 1 ≤ N → 1 ≤ A → 1 ≤ H → ∀ (R r t : Ideal Eis), R ≠ 0 → r ≠ 0 → ∀ (rows nset Pset : Finset (Ideal Eis)) (pairs : Finset (Ideal Eis × Ideal Eis)) (cset : Ideal Eis → Finset (Ideal Eis)) (a : Ideal Eis → ℂ) (beta : Ideal Eis → Ideal Eis → Ideal Eis → ℂ), (∀ k ∈ rows, Admissible k ∧ (Ideal.absNorm k : ℝ) ≤ K) → (∀ n ∈ nset, CubicSieve.Admissible n ∧ (Ideal.absNorm n : ℝ) ≤ N) → (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ (Ideal.absNorm P : ℝ) ∧ (Ideal.absNorm P : ℝ) ≤ 2 * L) → (∀ P ∈ Pset, ‖a P‖ ≤ 1) → (∀ p ∈ pairs, Squarefree (p.1 * p.2) ∧ (Ideal.absNorm (p.1 * p.2) : ℝ) ≤ X) → (∀ p ∈ pairs, p.2 ≠ 0 ∧ (Ideal.absNorm p.2 : ℝ) ≤ H) → (∀ p ∈ pairs, ∀ c ∈ cset p.1, c ≠ 0 ∧ (Ideal.absNorm c : ℝ) ≤ A ∧ r * c * p.1 ∈ nset) → (∀ p ∈ pairs, ∀ c ∈ cset p.1, ‖beta (r * c) p.1 p.2‖ ≤ 1) → ∑ k ∈ quotientSupport (R * r) rows, ‖(Real.sqrt (Ideal.absNorm R : ℝ) : ℂ)⁻¹ * (∑ p ∈ pairs, quadraticRow k (OAI.CompletedGauss.primaryGenerator (p.1 * p.2)) * ∑ c ∈ cset p.1, hybridColumnCoefficient R r beta c p.1 p.2 * ∑ P ∈ quotientSupport R Pset, hybridCubicCoefficient R r p.2 t a P * inverseCubicKernel P (c * p.1))‖ ^ 2 ≤ C * (K * X * N) ^ ε * (K + X) * A * H / (Ideal.absNorm R : ℝ) * CubicSieve.sieveNorm N (2 * L) by
                  obtain ⟨C, hC, hblock⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ K X N L : ℝ, 1 ≤ K → 1 ≤ X → 1 ≤ N → ∀ (rows : Finset (Ideal Eis)) (pairs cubicPairs : Finset (Ideal Eis × Ideal Eis)) (Hset Jset Pset : Finset (Ideal Eis)), (∀ k ∈ rows, Admissible k ∧ (Ideal.absNorm k : ℝ) ≤ K) → (∀ p ∈ pairs, Squarefree (p.1 * p.2) ∧ (Ideal.absNorm (p.1 * p.2) : ℝ) ≤ X) → ∀ (B mBad : Ideal Eis) (cset : Ideal Eis → Finset (Ideal Eis)) (coef : Ideal Eis → Ideal Eis → ℂ) (beta : Ideal Eis → Ideal Eis → Ideal Eis → ℂ) (Cbound Ebound : ℝ), 0 ≤ Cbound → (∀ p ∈ pairs, ((cset p.1).card : ℝ) ≤ Cbound) → (∀ p ∈ pairs, ∀ c ∈ cset p.1, ‖beta c p.1 p.2‖ ≤ 1) → (∀ p ∈ pairs, p.2 ∈ Hset) → (∀ p ∈ pairs, ∀ c ∈ cset p.1, (p.1, c) ∈ cubicPairs) → (∀ u ∈ cubicPairs, u.2 * (mBad * u.1) ∈ Jset) → (∀ J ∈ Jset, CubicSieve.Admissible J ∧ (Ideal.absNorm J : ℝ) ≤ N) → (∀ P ∈ Pset, CubicSieve.Admissible P ∧ (Ideal.absNorm P : ℝ) ≤ L) → (∀ h ∈ Hset, ∑ P ∈ Pset, ‖coef h P‖ ^ 2 ≤ Ebound) → ∑ k ∈ rows, ‖∑ p ∈ pairs, quadraticRow k (OAI.CompletedGauss.primaryGenerator (B * (p.1 * p.2))) * (∑ c ∈ cset p.1, beta c p.1 p.2 * ∑ P ∈ Pset, coef p.2 P * inverseCubicKernel P (c * (mBad * p.1)))‖ ^ 2 ≤ C * (K * X * N) ^ ε * (K + X) * Cbound * (Hset.card : ℝ) * CubicSieve.sieveNorm N L * Ebound by
                      obtain ⟨Cq, hCq, hquad⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ K X : ℝ, 1 ≤ K → 1 ≤ X → ∀ (rows : Finset (Ideal Eis)) (pairs : Finset (Ideal Eis × Ideal Eis)), (∀ k ∈ rows, Admissible k ∧ (Ideal.absNorm k : ℝ) ≤ K) → (∀ p ∈ pairs, Squarefree (p.1 * p.2) ∧ (Ideal.absNorm (p.1 * p.2) : ℝ) ≤ X) → ∀ (B mBad : Ideal Eis) (cset : Ideal Eis → Finset (Ideal Eis)) (Pset : Finset (Ideal Eis)) (coef : Ideal Eis → Ideal Eis → ℂ) (beta : Ideal Eis → Ideal Eis → Ideal Eis → ℂ) (Cbound : ℝ), (∀ p ∈ pairs, ((cset p.1).card : ℝ) ≤ Cbound) → (∀ p ∈ pairs, ∀ c ∈ cset p.1, ‖beta c p.1 p.2‖ ≤ 1) → ∑ k ∈ rows, ‖∑ p ∈ pairs, quadraticRow k (OAI.CompletedGauss.primaryGenerator (B * (p.1 * p.2))) * (∑ c ∈ cset p.1, beta c p.1 p.2 * ∑ P ∈ Pset, coef p.2 P * inverseCubicKernel P (c * (mBad * p.1)))‖ ^ 2 ≤ C * (K * X) ^ ε * (K + X) * Cbound * ∑ p ∈ pairs, ∑ c ∈ cset p.1, ‖∑ P ∈ Pset, coef p.2 P * inverseCubicKernel P (c * (mBad * p.1))‖ ^ 2 by
                          obtain ⟨C, hC, hquadratic⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ K X : ℝ, 1 ≤ K → 1 ≤ X → ∀ (rows : Finset (Ideal Eis)) (pairs : Finset (Ideal Eis × Ideal Eis)), (∀ k ∈ rows, Admissible k ∧ (Ideal.absNorm k : ℝ) ≤ K) → (∀ p ∈ pairs, Squarefree (p.1 * p.2) ∧ (Ideal.absNorm (p.1 * p.2) : ℝ) ≤ X) → ∀ (B : Ideal Eis) (a : Ideal Eis × Ideal Eis → ℂ), ∑ k ∈ rows, ‖∑ p ∈ pairs, quadraticRow k (OAI.CompletedGauss.primaryGenerator (B * (p.1 * p.2))) * a p‖ ^ 2 ≤ C * (K * X) ^ ε * (K + X) * ∑ p ∈ pairs, ‖a p‖ ^ 2 by
                              obtain ⟨C, hC, hb⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ K X : ℝ, 1 ≤ K → 1 ≤ X → ∀ (rows : Finset (Ideal Eis)) (pairs : Finset (Ideal Eis × Ideal Eis)), (∀ k ∈ rows, Admissible k ∧ (Ideal.absNorm k : ℝ) ≤ K) → (∀ p ∈ pairs, Squarefree (p.1 * p.2) ∧ (Ideal.absNorm (p.1 * p.2) : ℝ) ≤ X) → ∀ a : Ideal Eis × Ideal Eis → ℂ, ∑ k ∈ rows, ‖∑ p ∈ pairs, quadraticRow k (OAI.CompletedGauss.primaryGenerator (p.1 * p.2)) * a p‖ ^ 2 ≤ C * (K * X) ^ ε * (K + X) * ∑ p ∈ pairs, ‖a p‖ ^ 2 by
                                  have hhalf : 0 < ε / 2 := by positivity
                                  obtain ⟨Cq, hCq, hquad⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ K X : ℝ, 1 ≤ K → 1 ≤ X → ∀ (rows cols : Finset (Ideal Eis)), (∀ k ∈ rows, Admissible k ∧ (Ideal.absNorm k : ℝ) ≤ K) → (∀ J ∈ cols, Squarefree J ∧ (Ideal.absNorm J : ℝ) ≤ X) → ∀ a : Ideal Eis → ℂ, ∑ k ∈ rows, ‖∑ J ∈ cols, quadraticRow k (OAI.CompletedGauss.primaryGenerator J) * a J‖ ^ 2 ≤ C * (K * X) ^ (ε / 2) * (K + X) * ∑ J ∈ cols, ‖a J‖ ^ 2 by
                                      obtain ⟨C, hC, hsharp⟩ := sieveNorm_sharp (ε / 2) hhalf
                                      refine ⟨4 * C, by positivity, ?_⟩
                                      intro K X hK hX rows cols hrows hcols a
                                      have hf := squarefree_all_column_energy (fun J : cols => J.val) Subtype.val_injective X K
                                        (fun J => hcols J.val J.property) (fun J => a J.val)
                                      have hi (k : idealRange K) :
                                          ∑ J : cols, quadraticRow k.val (OAI.CompletedGauss.primaryGenerator J.val) * a J.val =
                                            ∑ J ∈ cols, quadraticRow k.val (OAI.CompletedGauss.primaryGenerator J) * a J :=
                                        Finset.sum_coe_sort cols (fun J => quadraticRow k.val (OAI.CompletedGauss.primaryGenerator J) * a J)
                                      simp_rw [hi] at hf
                                      rw [Finset.sum_coe_sort (idealRange K)
                                        (fun k => ‖∑ J ∈ cols, quadraticRow k (OAI.CompletedGauss.primaryGenerator J) * a J‖ ^ 2),
                                        Finset.sum_coe_sort cols (fun J => ‖a J‖ ^ 2)] at hf
                                      have hr : rows ⊆ idealRange K := fun k hk => mem_idealRange.mpr (hrows k hk)
                                      apply ((show ∑ k ∈ rows, ‖∑ J ∈ cols, quadraticRow k (OAI.CompletedGauss.primaryGenerator J) * a J‖ ^ 2 ≤ ∑ k ∈ idealRange K, ‖∑ J ∈ cols, quadraticRow k (OAI.CompletedGauss.primaryGenerator J) * a J‖ ^ 2 by gcongr).trans hf).trans
                                      calc
                                        _ ≤ 4 * (C * (X * K) ^ (ε / 2) * (X + K)) * ∑ J ∈ cols, ‖a J‖ ^ 2 := by
                                          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                                          grind
                                        _ = _ := by ring
                                  obtain ⟨Cd, hCd, hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power (ε / 2) hhalf
                                  refine ⟨Cq * Cd, mul_pos hCq hCd, ?_⟩
                                  intro K X hK hX rows pairs hrows hpairs a
                                  let target := pairs.image (fun p => p.1 * p.2)
                                  have ht (J : Ideal Eis) (hJ : J ∈ target) :
                                      Squarefree J ∧ Ideal.absNorm J ≤ X := by
                                    grind
                                  have hfiber (J : Ideal Eis) (hJ : J ∈ target) :
                                      (pairs.filter (fun p => p.1 * p.2 = J)).card ≤ Cd * X ^ (ε / 2) := by
                                    apply (Nat.cast_le.mpr (product_fiber_card pairs J (ht J hJ).1.ne_zero)).trans
                                    exact (hdiv J (ht J hJ).1.ne_zero).trans (mul_le_mul_of_nonneg_left
                                      (Real.rpow_le_rpow (Nat.cast_nonneg _) (ht J hJ).2 hhalf.le) hCd.le)
                                  apply (column_fiber_sieve rows pairs target (fun p => p.1 * p.2)
                                        (fun k J => quadraticRow k (OAI.CompletedGauss.primaryGenerator J)) a
                                        (Cq * (K * X) ^ (ε / 2) * (K + X)) (Cd * X ^ (ε / 2)) (by positivity)
                                        (fun p hp => Finset.mem_image_of_mem _ hp) hfiber
                                        (hquad K X hK hX rows target hrows ht)).trans
                                  have hKX : 0 < K * X := by positivity
                                  have hpow : (K * X) ^ (ε / 2) * X ^ (ε / 2) ≤ (K * X) ^ ε := by
                                    calc
                                      _ ≤ (K * X) ^ (ε / 2) * (K * X) ^ (ε / 2) := by
                                        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hKX.le _)
                                        exact Real.rpow_le_rpow (by linarith) (le_mul_of_one_le_left (by linarith) hK) hhalf.le
                                      _ = _ := by rw [← Real.rpow_add hKX]; simp
                                  calc
                                    _ = Cq * Cd * ((K * X) ^ (ε / 2) * X ^ (ε / 2)) * (K + X) *
                                        ∑ p ∈ pairs, ‖a p‖ ^ 2 := by ring
                                    _ ≤ _ := by gcongr
                              refine ⟨C, hC, ?_⟩
                              intro K X hK hX rows pairs hrows hpairs B a
                              exact (show ∑ k ∈ rows, ‖∑ p ∈ pairs, quadraticRow k (OAI.CompletedGauss.primaryGenerator (B * (p.1 * p.2))) * a p‖ ^ 2 ≤ ∑ k ∈ rows, ‖∑ p ∈ pairs, quadraticRow k (OAI.CompletedGauss.primaryGenerator (p.1 * p.2)) * a p‖ ^ 2 by
                                  apply Finset.sum_le_sum
                                  intro k hk
                                  rw [show ∑ p ∈ pairs, quadraticRow k (OAI.CompletedGauss.primaryGenerator (B * (p.1 * p.2))) * a p = quadraticRow k (OAI.CompletedGauss.primaryGenerator B) * ∑ p ∈ pairs, quadraticRow k (OAI.CompletedGauss.primaryGenerator (p.1 * p.2)) * a p by
                                      simp only [OAI.CompletedGauss.primaryGenerator_mul,
                                        canonical_quadraticRow_argument_mul k ((fun k hk => (hrows k hk).1) k hk), Finset.mul_sum, mul_assoc]]
                                  apply pow_le_pow_left₀ (norm_nonneg _)
                                  rw [norm_mul]
                                  exact mul_le_of_le_one_left (norm_nonneg _) (quadraticRow_norm_le_one k _)).trans
                                (hb K X hK hX rows pairs hrows hpairs a)
                          refine ⟨C, hC, ?_⟩
                          intro K X hK hX rows pairs hrows hpairs B mBad cset Pset coef beta Cbound hcount hbeta
                          let F (p : Ideal Eis × Ideal Eis) (c : Ideal Eis) :=
                            ∑ P ∈ Pset, coef p.2 P * inverseCubicKernel P (c * (mBad * p.1))
                          apply (hquadratic K X hK hX rows pairs hrows hpairs B
                                (fun p => ∑ c ∈ cset p.1, beta c p.1 p.2 * F p c)).trans
                          have hlocal (p : Ideal Eis × Ideal Eis) (hp : p ∈ pairs) :
                              ‖∑ c ∈ cset p.1, beta c p.1 p.2 * F p c‖ ^ 2 ≤
                                Cbound * ∑ c ∈ cset p.1, ‖F p c‖ ^ 2 := (bounded_finset_coefficient_sum_sq (cset p.1)
                              (fun c => beta c p.1 p.2) (F p) (hbeta p hp)).trans
                                (mul_le_mul_of_nonneg_right (hcount p hp) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                          calc
                            _ ≤ _ := by
                              apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlocal)
                              positivity
                            _ = _ := by rw [← Finset.mul_sum]; ring
                      obtain ⟨D, hD, hcube⟩ := show ∃ D : ℝ, 0 < D ∧ ∀ N L : ℝ, 1 ≤ N → ∀ (pairs : Finset (Ideal Eis × Ideal Eis)) (Jset Pset : Finset (Ideal Eis)) (mBad : Ideal Eis), (∀ p ∈ pairs, p.2 * (mBad * p.1) ∈ Jset) → (∀ J ∈ Jset, CubicSieve.Admissible J ∧ (Ideal.absNorm J : ℝ) ≤ N) → (∀ P ∈ Pset, CubicSieve.Admissible P ∧ (Ideal.absNorm P : ℝ) ≤ L) → ∀ a : Ideal Eis → ℂ, ∑ p ∈ pairs, ‖∑ P ∈ Pset, a P * inverseCubicKernel P (p.2 * (mBad * p.1))‖ ^ 2 ≤ D * N ^ ε * CubicSieve.sieveNorm N L * ∑ P ∈ Pset, ‖a P‖ ^ 2 by
                          obtain ⟨D, hD, hb⟩ := show ∃ D : ℝ, 0 < D ∧ ∀ N : ℝ, 1 ≤ N → ∀ (pairs : Finset (Ideal Eis × Ideal Eis)) (Jset Pset : Finset (Ideal Eis)) (mBad : Ideal Eis) (S : ℝ), (∀ p ∈ pairs, p.2 * (mBad * p.1) ∈ Jset) → (∀ J ∈ Jset, CubicSieve.Admissible J ∧ (Ideal.absNorm J : ℝ) ≤ N) → (∀ a : Ideal Eis → ℂ, ∑ J ∈ Jset, ‖∑ P ∈ Pset, a P * inverseCubicKernel P J‖ ^ 2 ≤ S * ∑ P ∈ Pset, ‖a P‖ ^ 2) → ∀ a : Ideal Eis → ℂ, ∑ p ∈ pairs, ‖∑ P ∈ Pset, a P * inverseCubicKernel P (p.2 * (mBad * p.1))‖ ^ 2 ≤ D * N ^ ε * S * ∑ P ∈ Pset, ‖a P‖ ^ 2 by
                              obtain ⟨D, hD, hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power ε hε
                              refine ⟨D, hD, ?_⟩
                              intro N hN pairs Jset Pset mBad S hmap hJset hcubic a
                              let E (J : Ideal Eis) := ‖∑ P ∈ Pset, a P * inverseCubicKernel P J‖ ^ 2
                              have hfiber (J : Ideal Eis) (hJ : J ∈ Jset) :
                                  ∑ _p ∈ pairs with _p.2 * (mBad * _p.1) = J, 1 ≤ D * N ^ ε := by
                                have hJ0 := (hJset J hJ).1.1.ne_zero
                                have hd := (hdiv J hJ0).trans (mul_le_mul_of_nonneg_left
                                  (Real.rpow_le_rpow (Nat.cast_nonneg _) (hJset J hJ).2 hε.le) hD.le)
                                exact (by simpa using show ((pairs.filter (fun p => p.2 * (mBad * p.1) = J)).card : ℝ) ≤ ((IdealMobiusDivisorSum.idealDivisors J).card : ℝ) from Nat.cast_le.mpr (scaled_product_fiber_card pairs mBad J hJ0) :
                                  ∑ _p ∈ pairs with _p.2 * (mBad * _p.1) = J, 1 ≤
                                    ((IdealMobiusDivisorSum.idealDivisors J).card : ℝ)).trans hd
                              have hf := fiber_energy_bound pairs Jset (fun p => p.2 * (mBad * p.1))
                                (fun _ => 1) (fun _ => D * N ^ ε) E hmap (fun _ _ => sq_nonneg _) hfiber
                              simp only [one_mul, ← Finset.mul_sum] at hf
                              apply hf.trans
                              calc
                                _ ≤ _ :=
                                  mul_le_mul_of_nonneg_left (hcubic a) (by positivity)
                                _ = _ := by ring
                          refine ⟨D, hD, ?_⟩
                          intro N L hN pairs Jset Pset mBad hmap hJ hP a
                          exact hb N hN pairs Jset Pset mBad _ hmap hJ
                            (by
                                intro a
                                let A : Matrix Jset Pset ℂ := fun J P => CubicSieve.idealKernel P.val J.val
                                have he := CubicSieve.energy_le_squaredNorm (fun J P => star (A J P)) (fun P => a P.val)
                                rw [show CubicSieve.squaredNorm (fun J P => star (A J P)) = CubicSieve.squaredNorm A from congrArg (fun z : ℝ => z ^ 2) (CubicSieve.operator_conjugate_norm A)] at he
                                have he' := he.trans (mul_le_mul_of_nonneg_right (CubicSieve.family_squared_norm_le
                                      (fun J : Jset => J.val) (fun P : Pset => P.val)
                                      Subtype.val_injective Subtype.val_injective N L
                                      (fun J => hJ J.val J.property) (fun P => hP P.val P.property))
                                  (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                                have hinner (J : Jset) :
                                    ∑ P : Pset, star (A J P) * a P.val =
                                      ∑ P ∈ Pset, a P * inverseCubicKernel P J.val := by
                                  simp only [A, inverseCubicKernel, CubicSieve.idealKernel, mul_comm]
                                  exact Finset.sum_coe_sort Pset
                                    (fun P => a P * star (ConcreteTraceCRT.eisEmbedding
                                      (CubicJacobiGlobal.idealSymbol P (OAI.CompletedGauss.primaryGenerator J.val))))
                                simp_rw [hinner] at he'
                                rwa [Finset.sum_coe_sort Jset
                                  (fun J => ‖∑ P ∈ Pset, a P * inverseCubicKernel P J‖ ^ 2),
                                  Finset.sum_coe_sort Pset (fun P => ‖a P‖ ^ 2)] at he') a
                      refine ⟨Cq * D, mul_pos hCq hD, ?_⟩
                      intro K X N L hK hX hN rows pairs cubicPairs Hset Jset Pset hrows hpairs
                        B mBad cset coef beta Cbound Ebound hCbound hcount hbeta hH hmc hmap hJ hP hcoef
                      let E (h m c : Ideal Eis) := ‖∑ P ∈ Pset,
                        coef h P * inverseCubicKernel P (c * (mBad * m))‖ ^ 2
                      have hnorm : 0 ≤ CubicSieve.sieveNorm N L := sq_nonneg _
                      have he := hquad K X hK hX rows pairs hrows hpairs B mBad cset Pset coef beta
                        Cbound hcount hbeta
                      have hpos := positive_triple_enlarge pairs cset Hset cubicPairs E hH hmc
                        (fun _ _ _ => sq_nonneg _)
                      have htotal : ∑ p ∈ pairs, ∑ c ∈ cset p.1, E p.2 p.1 c ≤
                          (Hset.card : ℝ) * (D * N ^ ε * CubicSieve.sieveNorm N L * Ebound) := by
                        apply hpos.trans
                        calc
                          _ ≤ ∑ _h ∈ Hset, D * N ^ ε * CubicSieve.sieveNorm N L * Ebound := by
                            apply Finset.sum_le_sum
                            intro h hh
                            apply (hcube N L hN cubicPairs Jset Pset mBad hmap hJ hP (coef h)).trans
                            exact mul_le_mul_of_nonneg_left (hcoef h hh)
                              (mul_nonneg (mul_nonneg hD.le (Real.rpow_nonneg (by linarith) _)) hnorm)
                          _ = _ := by simp
                      apply he.trans
                      calc
                        _ ≤ Cq * (K * X) ^ ε * (K + X) * Cbound *
                            ((Hset.card : ℝ) * (D * N ^ ε * CubicSieve.sieveNorm N L * Ebound)) := by
                          gcongr
                        _ = _ := by
                          rw [Real.mul_rpow (show 0 ≤ K * X by positivity) (by linarith)]
                          ring
                  refine ⟨C * (128 * 128 * 256), by positivity, ?_⟩
                  intro K X N L A H hK hX hN hA hH R r t hR hr rows nset Pset pairs cset a beta
                    hrows hn hP ha hpairs hhs hcs hbeta
                  let Hset := pairs.image Prod.snd
                  let mc := (pairs.image Prod.fst).biUnion fun m => (cset m).image fun c => (m, c)
                  have hRr : R * r ≠ 0 := mul_ne_zero hR hr
                  have hn0 : ∀ n ∈ nset, n ≠ 0 := fun n hn' => (hn n hn').1.1.ne_zero
                  have hP0 := fun P hP' => (hP P hP').1.1.ne_zero
                  have hHcount : Hset.card ≤ 128 * H := by
                    apply DescentFiberCost.finite_ideal_count_real Hset H hH
                    · intro h hh
                      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
                      exact (hhs p hp).1
                    · intro h hh
                      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
                      exact (hhs p hp).2
                  have he := hblock K X N (2 * L) hK hX hN
                    (quotientSupport (R * r) rows) pairs mc Hset _
                    (quotientSupport R Pset)
                    (fun k hk => ⟨admissible_of_dvd ((fun k hk => (hrows k hk).1) (R * r * k) ((mem_quotientSupport (R * r) k hRr rows).mp hk))
                        (dvd_mul_left _ _),
                      quotientSupport_norm_le (R * r) hRr rows K
                        (fun k hk => (hrows k hk).1.1) (fun k hk => (hrows k hk).2) k hk⟩)
                    hpairs 1 1 cset (fun h => hybridCubicCoefficient R r h t a)
                    (hybridColumnCoefficient R r beta) _ 256 (by positivity) (show ∀ p ∈ pairs, (cset p.1).card ≤ 128 * A by
                        intro p hp
                        exact DescentFiberCost.finite_ideal_count_real (cset p.1) A hA
                          (fun c hc => (hcs p hp c hc).1) (fun c hc => (hcs p hp c hc).2.1))
                    (fun p hp c hc => by
                        simp only [hybridColumnCoefficient, norm_mul]
                        exact (mul_le_mul (show ‖beta _ p.1 p.2‖ * ‖CanonicalQuadraticSieve.quadraticRow (R * r) (CompletedGauss.primaryGenerator (p.1 * p.2))‖ ≤ 1 by
                            exact (mul_le_mul (hbeta p hp c hc) (CanonicalQuadraticSieve.quadraticRow_norm_le_one _ _)
                              (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)) (inverseCubicKernel_norm_le_one R (r * c * p.1))
                          (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
                    (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩) (by
                        intro p hp c hc
                        exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
                          Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩) (by
                        intro u hu
                        obtain ⟨m, hm, cu⟩ := Finset.mem_biUnion.mp hu
                        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
                        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp cu
                        apply (mem_quotientSupport r (c * (1 * p.1)) hr nset).mpr
                        simpa only [one_mul, mul_assoc] using (hcs p hp c hc).2.2)
                    (fun J hJ => ⟨quotientSupport_cubic_admissible r hr nset (fun n hn' => (hn n hn').1) J hJ,
                      quotientSupport_norm_le r hr nset N hn0 (fun n hn' => (hn n hn').2) J hJ⟩)
                    (fun P hP' => ⟨quotientSupport_cubic_admissible R hR Pset (fun P hP' => (hP P hP').1) P hP',
                      quotientSupport_norm_le R hR Pset (2 * L) hP0 (fun P hP' => (hP P hP').2.2) P hP'⟩)
                    (fun h _ => by
                        apply hybridCubicCoefficient_energy R r h t (quotientSupport R Pset)
                          (max 1 (L / Ideal.absNorm R)) (le_max_left _ _)
                        · intro J hJ
                          have hnD : 0 < (Ideal.absNorm R : ℝ) := by
                            exact_mod_cast Nat.pos_of_ne_zero (fun hz => hR (Ideal.absNorm_eq_zero_iff.mp hz))
                          have hs := (fun P hP' => (hP P hP').2) _ ((mem_quotientSupport R J hR Pset).mp hJ)
                          simp only [map_mul, Nat.cast_mul] at hs
                          constructor
                          · refine max_le (by
                              exact_mod_cast Nat.one_le_iff_ne_zero.mpr
                                (fun hz => (show J ≠ 0 by grind [mem_quotientSupport]) (Ideal.absNorm_eq_zero_iff.mp hz))) ((div_le_iff₀ hnD).mpr ?_)
                            linarith
                          · have hj : Ideal.absNorm J ≤ 2 * (L / (Ideal.absNorm R : ℝ)) := by
                              have hj := (le_div_iff₀ hnD).mpr (show
                                  Ideal.absNorm J * (Ideal.absNorm R : ℝ) ≤ 2 * L by
                                linarith)
                              grind
                            grind
                        grind [mem_quotientSupport])
                  simp only [one_mul] at he
                  simp_rw [norm_mul, mul_pow, show ‖(Real.sqrt (Ideal.absNorm R : ℝ) : ℂ)⁻¹‖ ^ 2 = (Ideal.absNorm R : ℝ)⁻¹ by simp]
                  rw [← Finset.mul_sum]
                  apply (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
                  calc
                    _ ≤ (Ideal.absNorm R : ℝ)⁻¹ *
                      (C * (K * X * N) ^ ε * (K + X) * (128 * A) * (128 * H) *
                        CubicSieve.sieveNorm N (2 * L) * 256) := by
                      gcongr
                      exact sq_nonneg _
                    _ = _ := by ring
              refine ⟨2 * C₁, by positivity, ?_⟩
              intro K N B L C T hK hN hB hC hT R r t hR hr ht rows nset Pset D a beta
                hrows hn hP ha hD hbeta hQ
              let Q := quotientGridSupport r (hybridGridSupport D)
              let X := N * B / (C ^ 2 * T ^ 2)
              let A := 2 * C / (Ideal.absNorm r : ℝ)
              let H := B / (C * T ^ 2)
              have hC0 : 0 < C := by linarith
              have hT0 : 0 < T := by linarith
              have hnr : 0 < (Ideal.absNorm r : ℝ) := by
                  exact_mod_cast Nat.pos_iff_ne_zero.mpr
                    (fun h => hr (Ideal.absNorm_eq_zero_iff.mp h))
              have hnorm (d : HybridColumnData) (hd : d ∈ D) :
                  (Ideal.absNorm d.residualN : ℝ) ≤ N / C ∧
                  (Ideal.absNorm d.residualB : ℝ) ≤ H ∧
                  (Ideal.absNorm (d.residualN * d.residualB) : ℝ) ≤ X := by
                have hd' := hD d hd
                apply d.residual_norm_bounds N B C T (by linarith) (by linarith) hC0 hT0
                  (hn _ hd'.2.2.2.1).2 hd'.2.2.2.2 hd'.2.1
                simpa only [hd'.1] using ht
              have hcBound (d : HybridColumnData) (hd : d ∈ D) (c : Ideal Eis)
                  (hdc : d.common = r * c) : c ≠ 0 ∧ (Ideal.absNorm c : ℝ) ≤ A := by
                have hcz : c ≠ 0 := by
                  intro hz
                  apply d.common_ne_zero
                  simp [hdc, hz]
                refine ⟨hcz, (le_div_iff₀ hnr).mpr ?_⟩
                have hdcN := (hD d hd).2.2.1
                rw [hdc, map_mul, Nat.cast_mul] at hdcN
                linarith
              have hpair (p : Ideal Eis × Ideal Eis) (hp : p ∈ Q.image Prod.fst) :
                  Squarefree (p.1 * p.2) ∧ (Ideal.absNorm (p.1 * p.2) : ℝ) ≤ X ∧
                  p.2 ≠ 0 ∧ (Ideal.absNorm p.2 : ℝ) ≤ H := by
                obtain ⟨u, hu, hup⟩ := Finset.mem_image.mp hp
                obtain ⟨d, hd, he, hdc⟩ := quotientGridSupport_origin r hr D u.1 u.2 hu
                have he' : (d.residualN, d.residualB) = p := he.trans hup
                have hm := congrArg Prod.fst he'
                have hh := congrArg Prod.snd he'
                have hdB : d.residualB ≠ 0 :=
                  ne_zero_of_dvd_ne_zero d.g_squarefree.ne_zero (dvd_mul_left _ _)
                exact ⟨by simpa only [← hm, ← hh] using squarefree_mul_iff.mpr ⟨d.residual_coprime.isRelPrime, (squarefree_mul_iff.mp d.n_squarefree).2.2, (squarefree_mul_iff.mp d.g_squarefree).2.2⟩,
                  by simpa only [← hm, ← hh] using (hnorm d hd).2.2,
                  by simpa only [← hh] using hdB,
                  by simpa only [← hh] using (hnorm d hd).2.1⟩
              have hcset (p : Ideal Eis × Ideal Eis) (hp : p ∈ Q.image Prod.fst)
                  (c : Ideal Eis) (hc : c ∈ gridCommonSupport Q p.1) :
                  c ≠ 0 ∧ (Ideal.absNorm c : ℝ) ≤ A ∧ r * c * p.1 ∈ nset := by
                obtain ⟨d, hd, hm, hdc⟩ := show ∃ d ∈ D, d.residualN = p.1 ∧ d.common = r * c by
                    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hc
                    grind [quotientGridSupport_origin]
                have hc' := hcBound d hd c hdc
                exact ⟨hc'.1, hc'.2, by simpa only [hdc, hm] using (hD d hd).2.2.2.1⟩
              obtain ⟨u₀, hu₀⟩ := hQ
              have hp₀ : u₀.1 ∈ Q.image Prod.fst := Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩
              have hc₀ : u₀.2 ∈ gridCommonSupport Q u₀.1.1 :=
                Finset.mem_image.mpr ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, rfl⟩, rfl⟩
              have hrow (k : Ideal Eis) (hk : k ∈ quotientSupport (R * r) rows) :=
                gridDivisorHybridBlock_extract (hybridGridSupport D) Pset a beta t k R r hR hr
                  (hrows _ ((mem_quotientSupport (R * r) k (mul_ne_zero hR hr) rows).mp hk)).1
                  (fun P hP' => (hP P hP').1)
              have hXupper : X ≤ N * B := by
                apply div_le_self (by positivity)
                exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hT)
              apply (show ∑ k ∈ quotientSupport (R * r) rows, ‖gridDivisorHybridBlock (hybridGridSupport D) Pset a beta t (R * r * k) R r‖ ^ 2 ≤ C₁ * (K * X * N) ^ ε * (K + X) * A * H / Ideal.absNorm R * CubicSieve.sieveNorm N (2 * L) by
                  calc
                    _ = _ := Finset.sum_congr rfl (fun k hk => congrArg (fun z => ‖z‖ ^ 2) (hrow k hk))
                    _ ≤ _ := hblock K X N L A H hK ((QuadraticMainBoundary.norm_one_le (hpair u₀.1 hp₀).1.ne_zero).trans (hpair u₀.1 hp₀).2.1) hN ((QuadraticMainBoundary.norm_one_le (hcset u₀.1 hp₀ u₀.2 hc₀).1).trans
                              (hcset u₀.1 hp₀ u₀.2 hc₀).2.1) ((QuadraticMainBoundary.norm_one_le (hpair u₀.1 hp₀).2.2.1).trans (hpair u₀.1 hp₀).2.2.2) R r t hR hr rows nset Pset
                          _ _ a
                          (extractedGridCoefficient (hybridGridSupport D) R t beta)
                          hrows hn hP ha (fun p hp => ⟨(hpair p hp).1, (hpair p hp).2.1⟩)
                          (fun p hp => (hpair p hp).2.2) hcset
                          (fun p _ c _ => show ‖extractedGridCoefficient (OAI.SevenEighths.InverseMoment.hybridGridSupport D) R t beta (r * c) p.1 p.2‖ ≤ 1 by
                              have hb : ∀ u ∈ OAI.SevenEighths.InverseMoment.hybridGridSupport D, ‖beta u.2 u.1.1 u.1.2‖ ≤ 1 := (by
                                    intro u hu
                                    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
                                    exact hbeta d hd)
                              unfold extractedGridCoefficient
                              split_ifs with hu hcop
                              · grind
                              · simp
                              · simp)).trans
              calc
                _ ≤ C₁ * (K * (N * B) * N) ^ ε * (K + N * B) * A * H /
                    Ideal.absNorm R * CubicSieve.sieveNorm N (2 * L) := by
                  have hs : 0 ≤ CubicSieve.sieveNorm N (2 * L) := sq_nonneg _
                  gcongr
                _ = _ := by
                  dsimp only [A, H]
                  field_simp
          refine ⟨C₀, hC₀, ?_⟩
          intro K N B L C T hK hN hB hC hT R r t hR hr ht rows nset Pset D a beta
            hrows hn hP ha hD hbeta
          by_cases hQ : (quotientGridSupport r (hybridGridSupport D)).Nonempty
          · exact he K N B L C T hK hN hB hC hT R r t hR hr ht
              rows nset Pset D a beta hrows hn hP ha hD hbeta hQ
          · simp only [gridDivisorHybridBlock_eq_zero_of_quotientGrid_empty _ _ _ _ _ _ _ _ (Finset.not_nonempty_iff_eq_empty.mp hQ),
              norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
            have hs : 0 ≤ CubicSieve.sieveNorm N (2 * L) := sq_nonneg _
            positivity
      obtain ⟨C₂, hC₂, hmask⟩ := maskedGridHybridRow_divisor_energy ε hε
      refine ⟨C₁ * C₂ * 256 ^ 2, by positivity, ?_⟩
      intro K N B L C T hK hN hB hC hT t ht rows nset Pset D a beta
        hrows hn hP ha hD hbeta
      have hr0 : ∀ k ∈ rows, k ≠ 0 ∧ Ideal.absNorm k ≤ K :=
        fun k hk => ⟨(hrows k hk).1.1, (hrows k hk).2⟩
      let E := C₁ * (K * (N * B) * N) ^ ε * (K + N * B) * B / T ^ 2 *
        CubicSieve.sieveNorm N (2 * L)
      have hs : 0 ≤ CubicSieve.sieveNorm N (2 * L) := sq_nonneg _
      have hterm (v : Ideal Eis × Ideal Eis) (hv : v ∈ hybridDivisorPairPool rows) :
          (∑ k ∈ rows, if v ∈ OAI.IdealMobiusDivisorSum.idealDivisors k ×ˢ OAI.IdealMobiusDivisorSum.idealDivisors k then
            ‖gridDivisorHybridBlock (hybridGridSupport D) Pset a beta t k v.1 v.2‖ ^ 2 else 0) ≤
          E * (1 / (Ideal.absNorm v.1 * Ideal.absNorm v.2)) := by
        have hp := Finset.mem_product.mp (hybridDivisorPairPool_subset rows hv)
        by_cases hcop : IsCoprime v.1 v.2
        · rw [double_divisor_row_reindex rows (fun k hk => (hr0 k hk).1) v.1 v.2 hcop]
          convert hblock K N B L C T hK hN hB hC hT v.1 v.2 t ((hybridDivisorPool_bounds rows K hr0 v.1 hp.1).1) ((hybridDivisorPool_bounds rows K hr0 v.2 hp.2).1) ht
                rows nset Pset D a beta hrows hn hP ha hD hbeta using 1
          ring
        · simp only [gridDivisorHybridBlock_zero_of_not_coprime _ _ _ _ _ _ _ _ hcop
              (fun P hPP => (hP P hPP).1.2) (show ∀ u ∈ hybridGridSupport D, primaryGenerator (u.2 * u.1.1) ≠ 0 by
                  intro u hu
                  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
                  exact (hn _ (hD d hd).2.2.2.1).1.2),
            norm_zero, zero_pow (by norm_num : 2 ≠ 0), ite_self, Finset.sum_const_zero]
          positivity
      apply (hmask K hK rows (hybridGridSupport D) Pset a beta t hr0).trans
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (by
              calc
                _ ≤ _ :=
                  Finset.sum_le_sum hterm
                _ = _ := by rw [Finset.mul_sum]
                _ ≤ _ := mul_le_mul_of_nonneg_left (by
                    have hb := hybridDivisorPool_bounds rows K hr0
                    calc
                      _ ≤ _ := by
                        apply Finset.sum_le_sum_of_subset_of_nonneg (hybridDivisorPairPool_subset rows)
                        intro D hD hn
                        positivity
                      _ = _ := by
                        rw [Finset.sum_product, pow_two, Finset.sum_mul_sum]
                        ring
                      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (finite_inverse_norm_sum (hybridDivisorPool rows) K
                            (fun D hD => (hb D hD).1) (fun D hD => (hb D hD).2)) 2) (by positivity)) (by positivity)
        _ = _ := by ring
  refine ⟨256 ^ 2 * C₁, by positivity, ?_⟩
  intro K N B L hK hN hB rows S Pset a beta hrows hS hP ha hbeta
  let nset := S.image Prod.fst
  let E := C₁ * K ^ ε * (K * (N * B) * N) ^ ε * (K + N * B) * B *
    CubicSieve.sieveNorm N (2 * L) * (columnDyadicLength K + 1 : ℝ) ^ 2
  let F (j : Fin (columnDyadicLength B + 1)) (i : Fin (columnDyadicLength N + 1))
      (k : Ideal Eis) : ℂ :=
    ∑ t ∈ divisorDyadicBin (hybridSquarePool S) B j,
      ∑ d ∈ hybridCommonBlock S N i t, ∑ P ∈ Pset, reconstructedHybridTerm a beta k P d
  have hs : 0 ≤ CubicSieve.sieveNorm N (2 * L) := sq_nonneg _
  have hE : 0 ≤ E := by positivity
  have hBsup : ∀ p ∈ S, (Ideal.absNorm p.2 : ℝ) ≤ B := fun p hp => (hS p hp).2.2.2.2
  have hlen : ∀ p ∈ S, Ideal.absNorm p.1 ≤ N ∧ (Ideal.absNorm p.2 : ℝ) ≤ B :=
    fun p hp => (hS p hp).2.2.2
  have hlabel (j : Fin (columnDyadicLength B + 1))
      (i : Fin (columnDyadicLength N + 1)) :
      ∑ k ∈ rows, ‖F j i k‖ ^ 2 ≤ 256 ^ 2 * E := by
    let Td := divisorDyadicScale j.val
    have hTd : 0 < Td := by dsimp only [Td]; linarith [divisorDyadicScale_ge_one j.val]
    have htEnergy (t : Ideal Eis) (ht : t ∈ divisorDyadicBin (hybridSquarePool S) B j) :
        ∑ k ∈ rows, ‖∑ d ∈ hybridCommonBlock S N i t,
          ∑ P ∈ Pset, reconstructedHybridTerm a beta k P d‖ ^ 2 ≤ E / Td ^ 2 := by
      let D := hybridCommonBlock S N i t
      have hD (d : HybridColumnData) (hd : d ∈ D) :
          d.square = t ∧ divisorDyadicScale i.val ≤ (Ideal.absNorm d.common : ℝ) ∧
          (Ideal.absNorm d.common : ℝ) ≤ 2 * divisorDyadicScale i.val ∧
          d.common * d.residualN ∈ nset ∧
          (Ideal.absNorm (d.common * d.residualB * d.square ^ 2) : ℝ) ≤ B := by
        obtain ⟨hdS, hdt, hdi⟩ := Finset.mem_filter.mp hd
        have hdorig := (mem_hybridColumnSupport S d).mp hdS
        have hb := hybridCommonBlock_bounds S N B (by linarith) (by linarith) hlen i j t ht d hd
        exact ⟨hdt, hb.1, hb.2.1, Finset.mem_image.mpr ⟨d.reconstruct, hdorig, rfl⟩,
          hBsup d.reconstruct hdorig⟩
      apply (show ∑ k ∈ rows, ‖∑ d ∈ D, ∑ P ∈ Pset, reconstructedHybridTerm a beta k P d‖ ^ 2 ≤ ∑ k ∈ rows, ‖maskedGridHybridRow (hybridGridSupport D) Pset a (sourceGridCoefficient beta t) t k‖ ^ 2 by
          have hD := (fun d hd => (hD d hd).1)
          apply Finset.sum_le_sum
          intro k hk
          rw [show ∑ d ∈ D, ∑ P ∈ Pset, reconstructedHybridTerm a beta k P d = (if IsCoprime k t then 1 else 0) * maskedGridHybridRow (hybridGridSupport D) Pset a (sourceGridCoefficient beta t) t k by
              unfold maskedGridHybridRow hybridGridSupport
              rw [Finset.sum_image]
              · simp only [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro d hd
                apply Finset.sum_congr rfl
                intro P hP
                simp only [reconstructedHybridTerm, HybridColumnData.gridIndex,
                  sourceGridCoefficient, hD d hd]
                ac_rfl
              · intro d hd e he hg
                exact HybridColumnData.gridIndex_injective_on_square t (hD d hd) (hD e he) hg]
          by_cases hkt : IsCoprime k t
          · grind
          · simp only [hkt, ite_false, zero_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
            exact sq_nonneg _).trans
      convert hfixed K N B L (divisorDyadicScale i.val) Td hK hN hB
            (divisorDyadicScale_ge_one i.val) (divisorDyadicScale_ge_one j.val) t
            (divisorDyadicBin_bounds (hybridSquarePool S) B (hybridSquarePool_bounds S B hBsup) j t ht).1
            rows nset Pset D a (sourceGridCoefficient beta t) hrows (by
                intro n hn
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
                exact ⟨⟨(hS p hp).1, (hS p hp).2.1⟩, (hS p hp).2.2.2.1⟩) hP ha hD (by
                intro d hd
                simpa only [sourceGridCoefficient, ← (hD d hd).1, HybridColumnData.reconstruct] using
                  hbeta d.reconstruct ((mem_hybridColumnSupport S d).mp (Finset.mem_filter.mp hd).1)) using 1 ; ring
    calc
      _ ≤ (256 * Td) ^ 2 * (E / Td ^ 2) := by
          let Tset := divisorDyadicBin (hybridSquarePool S) B j
          calc
            _ ≤ _ := by
              calc
                _ ≤ _ := by
                  apply Finset.sum_le_sum
                  intro k hk
                  simpa using bounded_finset_coefficient_sum_sq Tset (fun _ => 1) (fun t => (fun t k => ∑ d ∈ hybridCommonBlock S N i t, ∑ P ∈ Pset, reconstructedHybridTerm a beta k P d) t k)
                    (by simp)
                _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum htEnergy) (Nat.cast_nonneg _)
            _ = _ := by simp; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by
                have hscale := divisorDyadicScale_ge_one j.val
                have hb := divisorDyadicBin_bounds (hybridSquarePool S) B
                  (hybridSquarePool_bounds S B hBsup) j
                have hc := DescentFiberCost.finite_ideal_count_real
                  (divisorDyadicBin (hybridSquarePool S) B j) (2 * divisorDyadicScale j.val)
                  (by linarith) (fun t ht hz => by
                    have hp := (hb t ht).1
                    simp [hz] at hp
                    linarith) (fun t ht => (hb t ht).2)
                linarith) 2) (div_nonneg hE (sq_nonneg _))
      _ = 256 ^ 2 * E := by field_simp
  have hrow (k : Ideal Eis) (hk : k ∈ rows) :
      supportedHybridRow S Pset a beta k = ∑ j, ∑ i, F j i k := by
    rw [supportedHybridRow_reconstruct S Pset
      (fun p hp => ⟨(hS p hp).1,
        primaryGenerator_ne_zero_ideal p.2 (hS p hp).2.2.1,
        (hS p hp).2.1, (hS p hp).2.2.1⟩)
      (fun P hPP => (hP P hPP).1.2) a beta k (hrows k hk).1]
    have ht : ∑ d ∈ hybridColumnSupport S, (fun d => ∑ P ∈ Pset, OAI.SevenEighths.InverseMoment.reconstructedHybridTerm a beta k P d) d =
        ∑ t ∈ hybridSquarePool S, ∑ d ∈ hybridColumnSupport S with d.square = t, (fun d => ∑ P ∈ Pset, OAI.SevenEighths.InverseMoment.reconstructedHybridTerm a beta k P d) d := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun d hd => Finset.mem_image.mpr ⟨d, hd, rfl⟩) (fun d => ∑ P ∈ Pset, OAI.SevenEighths.InverseMoment.reconstructedHybridTerm a beta k P d)
    rw [ht, sum_divisorDyadicBins (hybridSquarePool S) B]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    have hi := Finset.sum_fiberwise
      ((hybridColumnSupport S).filter fun d => d.square = t)
      (fun d => divisorDyadicLabel N d.common) (fun d => ∑ P ∈ Pset, OAI.SevenEighths.InverseMoment.reconstructedHybridTerm a beta k P d)
    simpa only [Finset.filter_filter, hybridCommonBlock] using hi.symm
  calc
    _ = _ :=
      Finset.sum_congr rfl (fun k hk => congrArg (fun z => ‖z‖ ^ 2) (hrow k hk))
    _ ≤ _ :=
      finite_double_row_energy rows F _ (by positivity) hlabel
    _ = _ := by simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, E]; ring
