module

public import OAI.NumberTheory.DirichletL.Descent.ExtractedGrid

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open CanonicalQuadraticSieve CompletedGauss IdealMobiusDivisorSum UniqueFactorizationMonoid

open scoped Classical

noncomputable section

local notation "Grid" => Finset ((Ideal Eis × Ideal Eis) × Ideal Eis)

section
variable (T : Grid) (Pset : Finset (Ideal Eis)) (a : Ideal Eis → ℂ) (beta : Ideal Eis → Ideal Eis → Ideal Eis → ℂ) (t k : Ideal Eis)

def maskedGridHybridRow  :=
  ∑ u ∈ T, ∑ P ∈ Pset, (if IsCoprime k (P * u.2) then 1 else 0) *
    (a P / Real.sqrt (Ideal.absNorm P) * beta u.2 u.1.1 u.1.2 *
      (quadraticRow k (primaryGenerator (u.1.1 * u.1.2)) * inverseCubicKernel P (u.2 * u.1.1)) *
        if IsCoprime P (u.1.2 * t) then 1 else 0)

theorem gridDivisorHybridBlock_zero_of_not_coprime (R r) (hRr : ¬ IsCoprime R r)
    (hP : ∀ P ∈ Pset, primaryGenerator P ≠ 0)
    (hT : ∀ u ∈ T, primaryGenerator (u.2 * u.1.1) ≠ 0) :
    gridDivisorHybridBlock T Pset a beta t k R r = 0 := by
  unfold gridDivisorHybridBlock
  apply Finset.sum_eq_zero
  intro u hu
  by_cases hrc : r ∣ u.2
  · simp only [hrc, ite_true]
    apply Finset.sum_eq_zero
    intro P hPP
    by_cases hRP : R ∣ P
    · rw [show inverseCubicKernel P (u.2 * u.1.1) = 0 by
        apply inverseCubicKernel_eq_zero_of_not_coprime P (u.2 * u.1.1) (hP P hPP) (hT u hu)
        intro hcop
        have hPc := hcop.of_isCoprime_of_dvd_right (dvd_mul_right u.2 u.1.1)
        exact hRr ((hPc.of_isCoprime_of_dvd_left hRP).of_isCoprime_of_dvd_right hrc)]
      simp
    grind
  grind

end

theorem maskedGridHybridRow_divisor_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ K, 1 ≤ K →
    ∀ rows T Pset
      a beta t,
      (∀ k ∈ rows, k ≠ 0 ∧ (Ideal.absNorm k : ℝ) ≤ K) →
      ∑ k ∈ rows, ‖maskedGridHybridRow T Pset a beta t k‖ ^ 2 ≤
        C * K ^ ε *
          ∑ D ∈ rows.biUnion (fun k => idealDivisors k ×ˢ idealDivisors k),
            ∑ k ∈ rows, if D ∈ idealDivisors k ×ˢ idealDivisors k then
              ‖gridDivisorHybridBlock T Pset a beta t k D.1 D.2‖ ^ 2 else 0 := by
  obtain ⟨C, hC, hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power (ε / 2) (by positivity)
  refine ⟨C ^ 2, pow_pos hC 2, ?_⟩
  intro K hK rows T Pset a beta t hrows
  have he (k : Ideal Eis) (hk : k ∈ rows) :=
    show maskedGridHybridRow T Pset a beta t k = ∑ D ∈ idealDivisors k ×ˢ idealDivisors k, (moebius D.1 : ℂ) * (moebius D.2 : ℂ) * gridDivisorHybridBlock T Pset a beta t k D.1 D.2 by
        have hk := (hrows k hk).1
        have hm (P c : Ideal Eis) :
            (if IsCoprime k (P * c) then 1 else 0) =
            ∑ D ∈ idealDivisors k ×ˢ idealDivisors k,
              if D.1 ∣ P ∧ D.2 ∣ c then moebius D.1 * (moebius D.2 : ℂ) else 0 := by
          rw [show (if IsCoprime k (P * c) then (1 : ℂ) else 0) = ∑ R ∈ idealDivisors k, ∑ r ∈ idealDivisors k, if R ∣ P ∧ r ∣ c then (moebius R : ℂ) * (moebius r : ℂ) else 0 by
              rw [show (if IsCoprime k (P * c) then (1 : ℂ) else 0) = (if IsCoprime k P then 1 else 0) * if IsCoprime k c then 1 else 0 by
                  simp only [IsCoprime.mul_right_iff]
                  grind, ideal_coprime_mobius k P hk, ideal_coprime_mobius k c hk,
                Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro R hR
              rw [Finset.mul_sum]
              grind, Finset.sum_product]
        unfold maskedGridHybridRow
        simp_rw [hm, Finset.sum_mul]
        conv_lhs =>
          arg 2
          ext u
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro D hD
        unfold gridDivisorHybridBlock
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        by_cases hrc : D.2 ∣ u.2
        · simp only [hrc, ite_true, and_true, Finset.mul_sum]
          grind
        · simp [hrc]
  simp_rw [Finset.sum_congr rfl (fun k hk => congrArg (fun z => ‖z‖ ^ 2) (he k hk))]
  apply finite_expansion_energy rows
    (rows.biUnion (fun k => idealDivisors k ×ˢ idealDivisors k))
    (fun k => idealDivisors k ×ˢ idealDivisors k)
    (fun _ D => moebius D.1 * moebius D.2)
    (fun k D => gridDivisorHybridBlock T Pset a beta t k D.1 D.2) (C ^ 2 * K ^ ε)
  · grind
  · intro k hk D hD
    rw [norm_mul]
    calc
      _ ≤ _ := mul_le_mul
        (QuadraticInitialBound.norm_ideal_moebius_le_one D.1)
        (QuadraticInitialBound.norm_ideal_moebius_le_one D.2) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  · intro k hk
    calc
      _ = _ := by simp [Finset.card_product, pow_two]
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) ((hdiv k (hrows k hk).1).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (hrows k hk).2 (by positivity)) hC.le)) 2
      _ = _ := by
        rw [mul_pow, pow_two (K ^ (ε / 2)), ← Real.rpow_add (by linarith)]
        simp
