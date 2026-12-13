module

public import OAI.NumberTheory.DirichletL.Descent.DyadicBlock

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss IdealMobiusDivisorSum

theorem hybrid_fixed_square_grid_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ K N B L C T : ℝ,
      1 ≤ K → 1 ≤ N → 1 ≤ B → 1 ≤ C → 1 ≤ T →
    ∀ (t : EisIdeal), T ≤ 𝒩 t →
    ∀ (rows nset Pset : EisIdeals) (D : Finset HybridColumnData)
      (a : EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → EisIdeal → ℂ),
      (∀ k ∈ rows, Admissible k ∧ 𝒩 k ≤ K) →
      (∀ n ∈ nset, CubicSieve.Admissible n ∧ 𝒩 n ≤ N) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ 𝒩 P ∧
        𝒩 P ≤ 2 * L) →
      (∀ P ∈ Pset, ‖a P‖ ≤ 1) →
      (∀ d ∈ D, d.square = t ∧ C ≤ 𝒩 d.common ∧
        𝒩 d.common ≤ 2 * C ∧ d.common * d.residualN ∈ nset ∧
        𝒩 (d.common * d.residualB * d.square ^ 2) ≤ B) →
      (∀ d ∈ D, ‖beta d.common d.residualN d.residualB‖ ≤ 1) →
      (∑ k ∈ rows, ‖maskedGridHybridRow (hybridGridSupport D) Pset a beta t k‖ ^ 2) ≤
      C₀ * K ^ ε * (K * (N * B) * N) ^ ε * (K + N * B) * B / T ^ 2 *
        CubicSieve.sieveNorm N (2 * L) * (columnDyadicLength K + 1 : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁, hblock⟩ := hybrid_extracted_dyadic_block ε hε
  obtain ⟨C₂, hC₂, hmask⟩ := maskedGridHybridRow_divisor_energy ε hε
  refine ⟨C₁ * C₂ * 256 ^ 2, by positivity, ?_⟩
  intro K N B L C T hK hN hB hC hT t ht rows nset Pset D a beta
    hrows hn hP ha hD hbeta
  have hr0 : ∀ k ∈ rows, k ≠ 0 ∧ 𝒩 k ≤ K :=
    fun k hk => ⟨hrows k hk |>.1.1, hrows k hk |>.2⟩
  let E := C₁ * (K * (N * B) * N) ^ ε * (K + N * B) * B / T ^ 2 *
    CubicSieve.sieveNorm N (2 * L)
  have hs : 0 ≤ CubicSieve.sieveNorm N (2 * L) := sq_nonneg _
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hTprim : ∀ u ∈ hybridGridSupport D, primaryGenerator (u.2 * u.1.1) ≠ 0 := by
    intro u hu
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    exact hn _ (hD d hd).2.2.2.1 |>.1.2
  have hterm (v : EisIdeal × EisIdeal) (hv : v ∈ hybridDivisorPairPool rows) :
      (∑ k ∈ rows, if v ∈ (idealDivisors k) ×ˢ (idealDivisors k) then
        ‖gridDivisorHybridBlock (hybridGridSupport D) Pset a beta t k v.1 v.2‖ ^ 2 else 0) ≤
      E * (1 / (𝒩 v.1 * 𝒩 v.2)) := by
    have hp := Finset.mem_product.mp <| hybridDivisorPairPool_subset rows hv
    have hR := hybridDivisorPool_bounds rows K hr0 v.1 hp.1 |>.1
    have hr := hybridDivisorPool_bounds rows K hr0 v.2 hp.2 |>.1
    by_cases hcop : IsCoprime v.1 v.2
    · rw [double_divisor_row_reindex rows (fun k hk => hr0 k hk |>.1) v.1 v.2 hcop]
      convert (hblock K N B L C T hK hN hB hC hT v.1 v.2 t hR hr ht
        rows nset Pset D a beta hrows hn hP ha hD hbeta) using 1
      ring
    · simp only [gridDivisorHybridBlock_zero_of_not_coprime _ _ _ _ _ _ _ _ hcop
          (fun P hPP => hP P hPP |>.1.2) hTprim,
        norm_zero, zero_pow (by norm_num : 2 ≠ 0), ite_self, Finset.sum_const_zero]
      exact mul_nonneg hE <| by positivity
  have he := hmask K hK rows (hybridGridSupport D) Pset a beta t hr0
  have hsum : (∑ v ∈ hybridDivisorPairPool rows,
      ∑ k ∈ rows, if v ∈ (idealDivisors k) ×ˢ (idealDivisors k) then
        ‖gridDivisorHybridBlock (hybridGridSupport D) Pset a beta t k v.1 v.2‖ ^ 2 else 0) ≤
      E * (256 * (columnDyadicLength K + 1 : ℝ)) ^ 2 := le_trans (Finset.sum_le_sum hterm) <| le_of_eq_of_le (by rw [Finset.mul_sum]) <| mul_le_mul_of_nonneg_left (hybrid_divisor_pair_inverse_norm_sum rows K hr0) hE
  apply he.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hsum <| by positivity) <| by ring

def sourceGridCoefficient (beta : EisIdeal → EisIdeal → ℂ)
    (t c m h : EisIdeal) : ℂ := beta (c * m) <| c * h * t ^ 2

section
variable (D : Finset HybridColumnData) (t : EisIdeal) (hD : ∀ d ∈ D, d.square = t)
include hD

theorem reconstructed_fixed_square_grid
    (Pset : EisIdeals) (a : EisIdeal → ℂ)
    (beta : EisIdeal → EisIdeal → ℂ) (k : EisIdeal) :
    (∑ d ∈ D, ∑ P ∈ Pset, reconstructedHybridTerm a beta k P d) =
      (if IsCoprime k t then 1 else 0) *
        maskedGridHybridRow (hybridGridSupport D) Pset a (sourceGridCoefficient beta t) t k := by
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
    exact HybridColumnData.gridIndex_injective_on_square t (hD d hd) (hD e he) hg

theorem reconstructed_fixed_square_energy_le
    (rows Pset : EisIdeals) (a : EisIdeal → ℂ)
    (beta : EisIdeal → EisIdeal → ℂ) :
    (∑ k ∈ rows, ‖∑ d ∈ D, ∑ P ∈ Pset, reconstructedHybridTerm a beta k P d‖ ^ 2) ≤
      ∑ k ∈ rows,
        ‖maskedGridHybridRow (hybridGridSupport D) Pset a (sourceGridCoefficient beta t) t k‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro k hk
  rw [reconstructed_fixed_square_grid D t hD Pset a beta k]
  by_cases hkt : IsCoprime k t
  · simp [*]
  · simp_all

end

theorem finite_double_row_energy {I J : Type*} [Fintype I] [Fintype J]
    (rows : EisIdeals) (F : I → J → EisIdeal → ℂ) (E : ℝ) (_hE : 0 ≤ E)
    (hF : ∀ i j, (∑ k ∈ rows, ‖F i j k‖ ^ 2) ≤ E) :
    (∑ k ∈ rows, ‖∑ i, ∑ j, F i j k‖ ^ 2) ≤
      ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) ^ 2 * E := by
  have hk (k : EisIdeal) :
      ‖∑ i, ∑ j, F i j k‖ ^ 2 ≤
        (Fintype.card I : ℝ) * (Fintype.card J : ℝ) *
          ∑ i, ∑ j, ‖F i j k‖ ^ 2 := by
    simpa only [one_mul, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] using
      bounded_coefficient_sum_sq (fun _ : I × J => 1) (fun u => F u.1 u.2 k) <| by simp
  calc
    _ ≤ (Fintype.card I : ℝ) * (Fintype.card J : ℝ) *
        ∑ i, ∑ j, ∑ k ∈ rows, ‖F i j k‖ ^ 2 :=
      le_of_le_of_eq (Finset.sum_le_sum fun k _ => hk k) <| by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ ≤ (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * ∑ _i : I, ∑ _j : J, E := by
      bound
    _ = _ := by simp; ring

variable (ε : ℝ) (hε : 0 < ε)
include hε

theorem supportedHybridRow_energy_log :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ K N B L : ℝ, 1 ≤ K → 1 ≤ N → 1 ≤ B →
    ∀ (rows : EisIdeals) (S : Finset (EisIdeal × EisIdeal))
      (Pset : EisIdeals) (a : EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → ℂ),
      (∀ k ∈ rows, Admissible k ∧ 𝒩 k ≤ K) →
      (∀ p ∈ S, Squarefree p.1 ∧ primaryGenerator p.1 ≠ 0 ∧ primaryGenerator p.2 ≠ 0 ∧
        𝒩 p.1 ≤ N ∧ 𝒩 p.2 ≤ B) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ 𝒩 P ∧
        𝒩 P ≤ 2 * L) →
      (∀ P ∈ Pset, ‖a P‖ ≤ 1) → (∀ p ∈ S, ‖beta p.1 p.2‖ ≤ 1) →
      (∑ k ∈ rows, ‖supportedHybridRow S Pset a beta k‖ ^ 2) ≤
      C₀ * K ^ ε * (K * (N * B) * N) ^ ε * (K + N * B) * B *
        CubicSieve.sieveNorm N (2 * L) * (columnDyadicLength K + 1 : ℝ) ^ 2 *
          (columnDyadicLength N + 1 : ℝ) ^ 2 * (columnDyadicLength B + 1 : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁, hfixed⟩ := hybrid_fixed_square_grid_energy ε hε
  refine ⟨256 ^ 2 * C₁, by positivity, ?_⟩
  intro K N B L hK hN hB rows S Pset a beta hrows hS hP ha hbeta
  let nset := S.image Prod.fst
  let E := C₁ * K ^ ε * (K * (N * B) * N) ^ ε * (K + N * B) * B *
    CubicSieve.sieveNorm N (2 * L) * (columnDyadicLength K + 1 : ℝ) ^ 2
  let F (j : Fin <| columnDyadicLength B + 1) (i : Fin <| columnDyadicLength N + 1)
      (k : EisIdeal) : ℂ :=
    ∑ t ∈ divisorDyadicBin (hybridSquarePool S) B j,
      ∑ d ∈ hybridCommonBlock S N i t, ∑ P ∈ Pset, reconstructedHybridTerm a beta k P d
  have hs : 0 ≤ CubicSieve.sieveNorm N (2 * L) := sq_nonneg _
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hnset : ∀ n ∈ nset, CubicSieve.Admissible n ∧ 𝒩 n ≤ N := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨⟨hS p hp |>.1, hS p hp |>.2.1⟩, hS p hp |>.2.2.2.1⟩
  have hBsup := fun p hp => hS p hp |>.2.2.2.2
  have hlabel (j : Fin <| columnDyadicLength B + 1)
      (i : Fin <| columnDyadicLength N + 1) :
      (∑ k ∈ rows, ‖F j i k‖ ^ 2) ≤ 256 ^ 2 * E := by
    let Td := divisorDyadicScale j.val
    have hTd : 0 < Td := by dsimp only [Td]; linarith [divisorDyadicScale_ge_one j.val]
    have htEnergy (t : EisIdeal) (ht : t ∈ divisorDyadicBin (hybridSquarePool S) B j) :
        (∑ k ∈ rows, ‖∑ d ∈ hybridCommonBlock S N i t,
          ∑ P ∈ Pset, reconstructedHybridTerm a beta k P d‖ ^ 2) ≤ E / Td ^ 2 := by
      let D := hybridCommonBlock S N i t
      have hD (d : HybridColumnData) (hd : d ∈ D) :
          d.square = t ∧ divisorDyadicScale i.val ≤ 𝒩 d.common ∧
          𝒩 d.common ≤ 2 * divisorDyadicScale i.val ∧
          d.common * d.residualN ∈ nset ∧
          𝒩 (d.common * d.residualB * d.square ^ 2) ≤ B := by
        obtain ⟨hdS, hdt, hdi⟩ := Finset.mem_filter.mp hd
        have hdorig := mem_hybridColumnSupport S d |>.mp hdS
        have hb := hybridCommonBlock_bounds S N B (by linarith) (by linarith) (fun p hp => hS p hp |>.2.2.2) i j t ht d hd
        exact ⟨hdt, hb.1, hb.2.1, Finset.mem_image.mpr ⟨d.reconstruct, hdorig, rfl⟩,
          hBsup d.reconstruct hdorig⟩
      have hfix := hfixed K N B L (divisorDyadicScale i.val) Td hK hN hB
        (divisorDyadicScale_ge_one i.val) (divisorDyadicScale_ge_one j.val) t
        (divisorDyadicBin_bounds (hybridSquarePool S) B (hybridSquarePool_bounds S B hBsup) j t ht).1
        rows nset Pset D a (sourceGridCoefficient beta t) hrows hnset hP ha hD <| by
          intro d hd
          have hdo := mem_hybridColumnSupport S d |>.mp (Finset.mem_filter.mp hd).1
          simpa only [sourceGridCoefficient, ← hD d hd |>.1, HybridColumnData.reconstruct] using
            hbeta d.reconstruct hdo
      apply reconstructed_fixed_square_energy_le D t (fun d hd => hD d hd |>.1) rows Pset a beta |>.trans
      convert hfix using 1 ; dsimp only [E] ; ring
    calc
      _ ≤ (256 * Td) ^ 2 * (E / Td ^ 2) := (hybrid_square_dyad_energy S B hBsup j rows
        (fun t k => ∑ d ∈ hybridCommonBlock S N i t,
          ∑ P ∈ Pset, reconstructedHybridTerm a beta k P d)
        (E / Td ^ 2) (div_nonneg hE <| sq_nonneg _) htEnergy)
      _ = 256 ^ 2 * E := by field_simp
  have hrow (k : EisIdeal) (hk : k ∈ rows) :
      supportedHybridRow S Pset a beta k = ∑ j, ∑ i, F j i k := by
    rw [supportedHybridRow_reconstruct S Pset
      (fun p hp => ⟨hS p hp |>.1,
        primaryGenerator_ne_zero_ideal p.2 (hS p hp).2.2.1,
        hS p hp |>.2.1, hS p hp |>.2.2.1⟩)
      (fun P hPP => hP P hPP |>.1.2) a beta k (hrows k hk).1]
    exact hybrid_dyadic_reindex S N B _
  exact le_of_eq_of_le
    (Finset.sum_congr rfl (fun k hk => congrArg (‖·‖ ^ 2) <| hrow k hk))
    <| le_of_le_of_eq
      (finite_double_row_energy rows F (256 ^ 2 * E) (by positivity) hlabel)
      <| by simp <;> ring

private theorem hybrid_log_cost_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ K N B : ℝ, 1 ≤ K → 1 ≤ N → 1 ≤ B →
      K ^ (ε / 9) * (K * (N * B) * N) ^ (ε / 9) *
        (columnDyadicLength K + 1 : ℝ) ^ 2 * (columnDyadicLength N + 1 : ℝ) ^ 2 *
          (columnDyadicLength B + 1 : ℝ) ^ 2 ≤ C * (K * N * B) ^ ε := by
  let δ := ε / 9
  let A := 2 + 1 / (δ * Real.log 2)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A ^ 6, pow_pos hA 6, ?_⟩
  intro K N B hK hN hB
  let Q := K * N * B
  have hQ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK hN) hB
  have hQ0 : 0 < Q := by linarith
  have hKQ :=
    le_mul_of_one_le_right (by linarith : 0 ≤ K) hN |>.trans
      <| le_mul_of_one_le_right (by positivity : 0 ≤ K * N) hB
  have hNQ :=
    le_mul_of_one_le_left (by linarith : 0 ≤ N) hK |>.trans
      <| le_mul_of_one_le_right (by positivity : 0 ≤ K * N) hB
  have hBQ := le_mul_of_one_le_left (by linarith)
    <| one_le_mul_of_one_le_of_one_le hK hN
  have hquad : K * (N * B) * N ≤ Q ^ 2 := le_of_eq_of_le (by ring) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hNQ hQ0.le) <| by ring
  have hlog (Y : ℝ) (hY : 1 ≤ Y) (hYQ : Y ≤ Q) := columnDyadicLength_small_power δ hδ Y hY |>.trans
      <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hYQ hδ.le) hA.le
  have hpow2 : (Q ^ 2) ^ δ = (Q ^ δ) ^ 2 := by
    rw [← Real.rpow_natCast_mul hQ0.le 2 δ, ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
    congr 1
    ring
  calc
    _ ≤ Q ^ δ * (Q ^ δ) ^ 2 * (A * Q ^ δ) ^ 2 * (A * Q ^ δ) ^ 2 * (A * Q ^ δ) ^ 2 := by
      have hbase := Real.rpow_le_rpow (by positivity : 0 ≤ K * (N * B) * N) hquad hδ.le
      rw [hpow2] at hbase
      gcongr
      · exact hlog K hK hKQ
      · exact hlog N hN hNQ
      · exact hlog B hB hBQ
    _ = A ^ 6 * (Q ^ δ) ^ 9 := by ring
  rw [show (Q ^ δ) ^ 9 = Q ^ ε by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
      congr 1
      dsimp only [δ]
      ring]

theorem supportedHybridRow_energy_sieve_norm :
    ∃ C : ℝ, 0 < C ∧ ∀ K N B L : ℝ, 1 ≤ K → 1 ≤ N → 1 ≤ B →
    ∀ (rows : EisIdeals) (S : Finset (EisIdeal × EisIdeal))
      (Pset : EisIdeals) (a : EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → ℂ),
      (∀ k ∈ rows, Admissible k ∧ 𝒩 k ≤ K) →
      (∀ p ∈ S, Squarefree p.1 ∧ primaryGenerator p.1 ≠ 0 ∧ primaryGenerator p.2 ≠ 0 ∧
        𝒩 p.1 ≤ N ∧ 𝒩 p.2 ≤ B) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ 𝒩 P ∧
        𝒩 P ≤ 2 * L) →
      (∀ P ∈ Pset, ‖a P‖ ≤ 1) → (∀ p ∈ S, ‖beta p.1 p.2‖ ≤ 1) →
      (∑ k ∈ rows, ‖supportedHybridRow S Pset a beta k‖ ^ 2) ≤
      C * (K * N * B) ^ ε * (K + N * B) * B * CubicSieve.sieveNorm N (2 * L) := by
  obtain ⟨C₀, hC₀, he⟩ := supportedHybridRow_energy_log (ε / 9) <| by positivity
  obtain ⟨C₁, hC₁, hlogs⟩ := hybrid_log_cost_bound ε hε
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro K N B L hK hN hB rows S Pset a beta hrows hS hP ha hbeta
  have hb := he K N B L hK hN hB rows S Pset a beta hrows hS hP ha hbeta
  apply hb.trans
  calc
    _ = C₀ * (K ^ (ε / 9) * (K * (N * B) * N) ^ (ε / 9) *
        (columnDyadicLength K + 1 : ℝ) ^ 2 * (columnDyadicLength N + 1 : ℝ) ^ 2 *
          (columnDyadicLength B + 1 : ℝ) ^ 2) *
        (K + N * B) * B * CubicSieve.sieveNorm N (2 * L) := by ring
    _ ≤ C₀ * (C₁ * (K * N * B) ^ ε) * (K + N * B) * B * CubicSieve.sieveNorm N (2 * L) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlogs K N B hK hN hB) hC₀.le)
            <| by positivity) <| by linarith) <| sq_nonneg _
    _ = _ := by ring

theorem hybridRow_energy_sieve_norm :
    ∃ C : ℝ, 0 < C ∧ ∀ K N B L : ℝ, 1 ≤ K → 1 ≤ N → 1 ≤ B →
    ∀ (rows nset bset Pset : EisIdeals)
      (a : EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → ℂ),
      (∀ k ∈ rows, Admissible k ∧ 𝒩 k ≤ K) →
      (∀ n ∈ nset, CubicSieve.Admissible n ∧ 𝒩 n ≤ N) →
      (∀ b ∈ bset, primaryGenerator b ≠ 0 ∧ 𝒩 b ≤ B) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ 𝒩 P ∧
        𝒩 P ≤ 2 * L) →
      (∀ P ∈ Pset, ‖a P‖ ≤ 1) → (∀ n ∈ nset, ∀ b ∈ bset, ‖beta n b‖ ≤ 1) →
      (∑ k ∈ rows, ‖hybridRow Pset nset bset a beta k‖ ^ 2) ≤
      C * (K * N * B) ^ ε * (K + N * B) * B * CubicSieve.sieveNorm N (2 * L) := by
  obtain ⟨C, hC, he⟩ := supportedHybridRow_energy_sieve_norm ε hε
  refine ⟨C, hC, ?_⟩
  intro K N B L hK hN hB rows nset bset Pset a beta hrows hn hb hP ha hbeta
  have hh := he K N B L hK hN hB rows (nset ×ˢ bset) Pset a beta hrows (by
    intro p hp
    obtain ⟨hpn, hpb⟩ := Finset.mem_product.mp hp
    exact ⟨hn p.1 hpn |>.1.1, hn p.1 hpn |>.1.2, hb p.2 hpb |>.1,
      hn p.1 hpn |>.2, hb p.2 hpb |>.2⟩) hP ha
    fun p hp => hbeta p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
  simpa only [supportedHybridRow_product] using hh

end OAI.SevenEighths.InverseMoment
