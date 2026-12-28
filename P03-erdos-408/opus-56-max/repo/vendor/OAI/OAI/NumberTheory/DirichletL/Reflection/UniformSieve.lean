module

public import OAI.NumberTheory.DirichletL.Reflection.SumMeasure

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment

open scoped Classical

noncomputable section

universe u v

variable {N a c : Eis} {mode : Bool}

variable (ε : ℝ) (hε : 0 < ε)
include hε

theorem bounded_column_hybrid_energy_extracted_type_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : Type u} [Fintype φ], ∀ X Y B L : ℝ, 1 ≤ X → 1 ≤ L →
    ∀ (F : PrimeFamily φ), Pairwise (Function.onFun IsCoprime F.ideal) →
    ∀ (jF : φ → ℕ) (e : φ → Fin 3) (A : Ideal Eis → Ideal Eis → ℂ),
      (∀ n b, ‖A n b‖ ≤ 1) →
    ∀ (rows nset bset Pset : Finset (Ideal Eis)) (aP : Ideal Eis → ℂ),
      (∀ K ∈ rows, Admissible K ∧ Ideal.absNorm K ≤ X) →
      (∀ n ∈ nset, CubicSieve.Admissible n ∧ Ideal.absNorm n ≤ Y) →
      (∀ b ∈ bset, primaryGenerator b ≠ 0 ∧ Ideal.absNorm b ≤ B) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ Ideal.absNorm P ∧ Ideal.absNorm P ≤ 2*L) →
      (∀ P ∈ Pset, ‖aP P‖ ≤ 1) →
      let Yq := extractedDualScale (frozenExtracted F jF e 1) Y
      let Bq := extractedDualScale (frozenExtracted F jF e 2) B
      ∑ K ∈ rows, ‖hybridRow Pset nset bset aP
        (frozenBranchColumn F jF e A) K‖^2 ≤
      frozenBranchScale F jF e ^2*
        (C*(X*Yq*Bq*L)^ε*(X+Yq*Bq)*Bq*(Yq+L+(Yq*L)^(2/3:ℝ))) := by
  obtain ⟨C,hC,he⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ K N B L : ℝ, 1 ≤ K → 1 ≤ N → 1 ≤ B → 1 ≤ L → ∀ (rows nset bset Pset : Finset (Ideal Eis)) (a : Ideal Eis → ℂ) (beta : Ideal Eis → Ideal Eis → ℂ), (∀ k ∈ rows, Admissible k ∧ (Ideal.absNorm k : ℝ) ≤ K) → (∀ n ∈ nset, CubicSieve.Admissible n ∧ (Ideal.absNorm n : ℝ) ≤ N) → (∀ b ∈ bset, primaryGenerator b ≠ 0 ∧ (Ideal.absNorm b : ℝ) ≤ B) → (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ (Ideal.absNorm P : ℝ) ∧ (Ideal.absNorm P : ℝ) ≤ 2 * L) → (∀ P ∈ Pset, ‖a P‖ ≤ 1) → (∀ n ∈ nset, ∀ b ∈ bset, ‖beta n b‖ ≤ 1) → ∑ k ∈ rows, ‖hybridRow Pset nset bset a beta k‖ ^ 2 ≤ C * (K * N * B * L) ^ ε * (K + N * B) * B * (N + L + (N * L) ^ (2 / 3 : ℝ)) by
      obtain ⟨C0, hC0, he⟩ := hybridRow_energy_sieve_norm (ε / 2) (by positivity)
      obtain ⟨C1, hC1, hc⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ K N B L : ℝ, 1 ≤ K → 1 ≤ N → 1 ≤ B → 1 ≤ L → (K * N * B) ^ (ε / 2) * CubicSieve.sieveNorm N (2 * L) ≤ C * (K * N * B * L) ^ ε * (N + L + (N * L) ^ (2 / 3 : ℝ)) by
          obtain ⟨C, hC, hb⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N → OAI.SevenEighths.CubicSieve.sieveNorm M N ≤ C*(M*N)^(ε / 2)*(M+N+(M*N)^(2/3 : ℝ)) by
              obtain ⟨C,hC,hb⟩ := OAI.SevenEighths.CubicSieve.hasCubicExponent_four_thirds (ε / 2) (by positivity)
              refine ⟨2*C,by positivity,?_⟩
              intro M N hM hN
              by_cases hNM : N ≤ M
              · have hh := OAI.SevenEighths.CubicSieve.four_thirds_le_cross M N hM hN hNM
                calc
                  _ ≤ _ := hb M N hM hN
                  _ ≤ C*(M*N)^(ε / 2)*(2*(M+N+(M*N)^(2/3 : ℝ))) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                  _ = _ := by ring
              · have hh := OAI.SevenEighths.CubicSieve.four_thirds_le_cross N M hN hM (le_of_not_ge hNM)
                calc
                  _ = _ := OAI.SevenEighths.CubicSieve.sieveNorm_reciprocity M N
                  _ ≤ _ := hb N M hN hM
                  _ ≤ _ :=
                    mul_le_mul_of_nonneg_left (show N+M^(4/3)+(N*M)^(2/3) ≤ 2*(M+N+(M*N)^(2/3 : ℝ)) by grind) (by positivity)
                  _ = _ := by ring
          refine ⟨2 * C * 2 ^ (ε / 2), by positivity, ?_⟩
          intro K N B L hK hN hB hL
          let Q := K * N * B * L
          have hQ0 : 0 < Q := by positivity
          have hdouble (t : ℝ) : (N * (2 * L)) ^ t = 2 ^ t * (N * L) ^ t := by
            rw [show N * (2 * L) = 2 * (N * L) by ring, Real.mul_rpow (by norm_num) (by positivity)]
          have hshape : N + 2 * L + (N * (2 * L)) ^ (2 / 3 : ℝ) ≤
              2 * (N + L + (N * L) ^ (2 / 3 : ℝ)) := by
            rw [hdouble]
            have hh := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 by
                calc
                  _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one _) (Real.rpow_nonneg (by positivity : 0 ≤ N * L) (2 / 3 : ℝ))
            linarith
          have hcost : (K * N * B) ^ (ε / 2) * (N * L) ^ (ε / 2) ≤ Q ^ ε := by
            calc
              _ ≤ Q ^ (ε / 2) * Q ^ (ε / 2) := by
                exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity))
                  (Real.rpow_le_rpow (by positivity) (by
                      nlinarith [one_le_mul_of_one_le_of_one_le hK hB]) (by positivity))
                  (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hQ0.le _)
              _ = _ := by rw [← Real.rpow_add hQ0]; simp
          calc
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left (hb N (2 * L) hN (by linarith)) (Real.rpow_nonneg (by positivity) _)
            _ ≤ (K * N * B) ^ (ε / 2) *
                (C * (N * (2 * L)) ^ (ε / 2) * (2 * (N + L + (N * L) ^ (2 / 3 : ℝ)))) := by
              gcongr
            _ = 2 * C * 2 ^ (ε / 2) *
                ((K * N * B) ^ (ε / 2) * (N * L) ^ (ε / 2)) * (N + L + (N * L) ^ (2 / 3 : ℝ)) := by
              grind
            _ ≤ _ := by gcongr
      refine ⟨C0 * C1, mul_pos hC0 hC1, ?_⟩
      intro K N B L hK hN hB hL rows nset bset Pset a beta hrows hn hb hP ha hbeta
      apply (he K N B L hK hN hB rows nset bset Pset a beta hrows hn hb hP ha hbeta).trans
      have hh := mul_le_mul_of_nonneg_left (hc K N B L hK hN hB hL)
        (show 0 ≤ C0 * (K + N * B) * B by positivity)
      grind
  refine ⟨C,hC,?_⟩
  intro φ _ X Y B L hX hL F hF jF e A hA rows nset bset Pset aP hrows hn hb hP ha
  let D1 := frozenExtracted F jF e 1
  let D2 := frozenExtracted F jF e 2
  let Yq := extractedDualScale D1 Y
  let Bq := extractedDualScale D2 B
  have hD1 : D1 ≠ 0 := frozenExtracted_ne_zero F jF e 1
  have hD2 := frozenExtracted_ne_zero F jF e 2
  have hh := he X Yq Bq L hX (le_max_left _ _) (le_max_left _ _) hL rows
    _ _ Pset
    _
    _
    hrows (by
        intro n hn'
        exact ⟨quotientSupport_cubic_admissible D1 hD1 nset (fun n h => (hn n h).1) n hn',
          (quotientSupport_norm_div D1 hD1 nset Y (fun n h => (hn n h).2) n hn').trans (le_max_right _ _)⟩) (by
        intro b hb'
        have hsource := hb (D2*b) ((mem_quotientSupport D2 b hD2 bset).mp hb')
        rw [primaryGenerator_mul] at hsource
        exact ⟨(mul_ne_zero_iff.mp hsource.1).2,
          (quotientSupport_norm_div D2 hD2 bset B (fun b h => (hb b h).2) b hb').trans (le_max_right _ _)⟩) hP (by
        intro P hP'
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha P hP')).trans (show ‖extractedSlotFactor D1 D2 P‖ ≤ 1 by
            unfold extractedSlotFactor
            split_ifs
            · simpa  using inverseCubicKernel_norm_le_one P D1
            · simp)) (fun n _ b _ => (extractedFrozenColumn_norm_le_one F jF e A hA) n b)
  apply le_trans (Finset.sum_le_sum (fun K hK => ?_))
    (by rw [← Finset.mul_sum]; gcongr)
  rw [hybridRow_frozen_extraction F hF jF e _ nset bset Pset
    (fun n h => (hn n h).1.2) (fun b h => (hb b h).1) aP K (hrows K hK).1
    (fun P h => (hP P h).1.2)]
  have hs := extractedRowFactor_norm_le_one D1 D2 K
  have hs2 : ‖extractedRowFactor D1 D2 K‖^2 ≤ 1 := by
    nlinarith [norm_nonneg (extractedRowFactor D1 D2 K)]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (frozenBranchScale_pos F jF e),mul_pow]
  change frozenBranchScale F jF e ^2*‖extractedRowFactor D1 D2 K‖^2* _ ≤ _
  calc
    _ ≤ frozenBranchScale F jF e ^2*1 *_ := by gcongr
    _ = _ := by ring

theorem actual_weighted_reflected_branch_energy_type_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ], ∀ (X Y B L : ℝ), 1 ≤ X → 1 ≤ Y → 1 ≤ B → 1 ≤ L →
    ∀ (F : PrimeFamily φ) (jF : φ → ℕ) (e : φ → Fin 3)
      (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))
      (hc : c ≠ 0), 9 *c ∣ N →
      (if mode then λ₀^2 ∣ a-1 else λ₀^2 ∣ c-1) → IsCoprime a c →
      Pairwise (Function.onFun IsCoprime F.ideal) →
      (∀ f, IsCoprime (Ideal.span {N}) (F.ideal f)) →
      (∀ f, ringChar (Eis ⧸ F.ideal f) ≠ 2) → (∀ f, jF f < 6) →
    ∀ {ι : Type*} [Fintype ι] (G0 : PrimeFamily ι)
      (D0 : ControlledStratumArithmetic G0.generator N a c mode)
      (u : Eisˣ) (m : ℕ) (rows nset bset Pset : Finset (Ideal Eis))
      (S : Ideal Eis → PrimeFamily σ)
      (r aw : Ideal Eis → ℂ) (w : Ideal Eis → Ideal Eis → ℂ),
      (∀ K ∈ rows, Admissible K ∧ Ideal.absNorm K ≤ X) →
      (∀ K ∈ rows, (∀ f, IsCoprime (F.ideal f) K) ∧ IsCoprime (Ideal.span {N}) K) →
      (∀ P ∈ Pset, ∏ i, (S P).ideal i = P) →
      (∀ P ∈ Pset, Pairwise (Function.onFun IsCoprime (F.sum (S P)).ideal)) →
      (∀ P ∈ Pset, ∀ i, IsCoprime (Ideal.span {N}) ((F.sum (S P)).ideal i)) →
      (∀ P ∈ Pset, ∀ i, ringChar (Eis ⧸ (F.sum (S P)).ideal i) ≠ 2) →
      (∀ n ∈ nset, CubicSieve.Admissible n ∧ Ideal.absNorm n ≤ Y) →
      (∀ b ∈ bset, primaryGenerator b ≠ 0 ∧ Ideal.absNorm b ≤ B) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ Ideal.absNorm P ∧ Ideal.absNorm P ≤ 2*L) →
      (∀ K ∈ rows, ‖r K‖ ≤ 1) → (∀ P ∈ Pset, ‖aw P‖ ≤ 1) → (∀ n b, ‖w n b‖ ≤ 1) →
      let Yq := extractedDualScale (frozenExtracted F jF e 1) Y
      let Bq := extractedDualScale (frozenExtracted F jF e 2) B
      ∑ K ∈ rows, ‖weightedReflectedBranchHybridRow F jF e S s D0.fixedFactor
        (actualCuspColumn D0 s hc u m) r aw w u m Pset nset bset K‖^2 ≤
      frozenBranchScale F jF e ^2*
        (C*(X*Yq*Bq*L)^ε*(X+Yq*Bq)*Bq*(Yq+L+(Yq*L)^(2/3:ℝ))) := by
  obtain ⟨C,hC,he⟩ := bounded_column_hybrid_energy_extracted_type_uniform  ε hε
  refine ⟨C,hC,?_⟩
  intro φ σ _ _ X Y B L hX _hY _hB hL F jF e s hc hN hbase hac hF hNF hcharF hj
    ι _ G0 D0 u m rows nset bset Pset S r aw w hrows hrowcop _hproducts hScop hSN hSchar hn hb hP hr haw hw
  have hrow (K : Ideal Eis) (hK : K ∈ rows) : ‖actualRowPhaseExtension F jF s u m K‖ ≤ 1 := by
    rw [actualRowPhaseExtension,dite_eq_left (hrows K hK).1]
    exact actualRowPhase_norm_le_one F K (hrows K hK).1 jF s hc hN hbase hac hF
      (hrowcop K hK).1 hNF (hrowcop K hK).2 hcharF u m
  have hslot (P : Ideal Eis) (hP : P ∈ Pset) : ‖actualSlotPhase F (S P) jF s u m*aw P‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (two_block_phase_bounds F (S P) jF s hc hN hbase hac (hScop P hP) (hSN P hP) (hSchar P hP) u m).2).trans
      (haw P hP)
  apply le_trans (Finset.sum_le_sum (fun K hK => ?_))
    (he X Y B L hX hL F hF jF e _ (by
        intro n b
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (actualCuspColumn_norm_le_one D0 s hc u m n b)).trans (hw n b))
      rows nset bset Pset _ hrows hn hb hP hslot)
  have hphase : ‖(-1)^ Fintype.card σ *actualFrozenPhase F jF D0.fixedFactor s u m*
      actualRowPhaseExtension F jF s u m K*r K‖ ≤ 1 := by
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (by
          have hκ := (D0.fixedFactor_norm hN G0.generator_product_primary hbase).le
          obtain ⟨D⟩ := F.exists_controlled N a c mode hc hN hbase hac hF hNF
          rwa [actualFrozenPhase,norm_mul,norm_mul,norm_star,
            frozenCore_norm D _ _ (by
                intro i
                exact (congrArg (fun I : Ideal Eis => ringChar (Eis ⧸ I)) (F.generator_span i)).symm ▸ hcharF i) (by simpa only [PrimeFamily.generator_span] using hF) _ _ (fun i _ => hj i),ramifiedBlock_norm,mul_one,mul_one])).trans (hrow K hK))).trans (hr K hK)
  have hphase0 := norm_nonneg ((-1)^ Fintype.card σ *actualFrozenPhase F jF D0.fixedFactor s u m*
      actualRowPhaseExtension F jF s u m K*r K)
  have hs : ‖(-1)^ Fintype.card σ *actualFrozenPhase F jF D0.fixedFactor s u m*
      actualRowPhaseExtension F jF s u m K*r K‖^2 ≤ 1 := by nlinarith
  rw [weightedReflectedBranchHybridRow,norm_mul,mul_pow]
  nlinarith
