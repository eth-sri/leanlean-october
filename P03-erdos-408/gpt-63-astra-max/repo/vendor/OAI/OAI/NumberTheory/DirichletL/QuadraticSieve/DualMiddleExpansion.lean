module

public import OAI.NumberTheory.DirichletL.Eisenstein.CuspIntegration

@[expose] public noncomputable section

namespace OAI.CanonicalQuadraticSieve
open scoped Topology SchwartzMap Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open ConcretePrimeRowBridge EisensteinSchwartzPoisson TruncatedPrincipalPoisson
open IdealMobiusDivisorSum

section
variable (G : Ideal O) (hG : Squarefree G) (W : ℝ → ℂ)
include hG

theorem scaled_middleTruncation_eq_ideal_frequencies (c X Y Z lengthScale : ℝ) :
    (c : ℂ) * middleTruncation (fun P : primePool {G} => P.val) Finset.univ W X Y Z lengthScale =
      ∑ h ∈ rowNormDisk ⌊lengthScale⌋₊, ∑ d ∈ idealDivisors G,
        if Y < 𝒩 d ∧ 𝒩 d ≤ Z then
          (UniqueFactorizationMonoid.moebius d : ℂ) *
            (((c * X / 𝒩 d : ℝ) : ℂ) *
              paperRadialFourier W (X * ‖eisEmbedding h‖ ^ 2 / 𝒩 d))
        else 0 := by
  classical
  rw [middleTruncation_eq_ideal_frequencies G hG]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hp : Y < 𝒩 d ∧ 𝒩 d ≤ Z
  · simp <;> ring
  · simp only [hp, ite_false, mul_zero]

theorem dual_normalized_middle_expansion (M F b i j Y Z lengthScale : ℝ)
    (hM : 0 < M) (hF : 0 < F) (hb : 0 < b) (hi : 0 < i) (hj : 0 < j) :
    ((M / (Real.sqrt (i * j) * F) : ℝ) : ℂ) *
      middleTruncation (fun P : primePool {G} => P.val) Finset.univ W
        (Real.sqrt <| F * i * j / (M * b)) Y Z lengthScale =
      ∑ h ∈ rowNormDisk ⌊lengthScale⌋₊, ∑ d ∈ idealDivisors G,
        if Y < 𝒩 d ∧ 𝒩 d ≤ Z then
          (UniqueFactorizationMonoid.moebius d : ℂ) *
            (((Real.sqrt (M / F / b) / 𝒩 d : ℝ) : ℂ) *
              paperRadialFourier W
                (Real.sqrt (F * i * j / (M * b)) * ‖eisEmbedding h‖ ^ 2 / 𝒩 d))
        else 0 := by
  rw [scaled_middleTruncation_eq_ideal_frequencies G hG,
    dual_principal_prefactor_identity M F b i j hM hF hb hi hj]

end
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

section
variable (W : 𝒮ℂ)

def dualTruncatedMiddle
    (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (a : n → ℂ) (b : p → ℂ) (M F : ℝ) (Y Z : m → ℝ) (lengthScale : ℝ) : ℂ :=
  ∑ i, ∑ j, ∑ k, originalTerm rows left right a b 1 1 i j k *
    (((M / (Real.sqrt (𝒩 (left j) * 𝒩 (right k)) * F) : ℝ) : ℂ) *
      middleTruncation (fun P : primePool {left j * right k} => P.val) Finset.univ W
        (Real.sqrt <| F * 𝒩 (left j) * 𝒩 (right k) /
          (M * 𝒩 (rows i))) (Y i) (Z i) lengthScale)

variable (K : Finset <| Ideal O) (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
  (a : n → ℂ) (b : p → ℂ) (M F : ℝ) (Y Z : m → ℝ) (lengthScale : ℝ) (hM : 0 < M) (hF : 0 < F)
  (hrows : ∀ i, Admissible <| rows i) (hleft : ∀ j, Admissible <| left j)
  (hright : ∀ k, Admissible <| right k) (hK : ∀ j k d, d ∣ left j * right k → d ∈ K)
include hM hF hrows hleft hright hK

omit [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem dual_truncated_pair_expansion (i : m) (j : n) (k : p) :
    originalTerm rows left right a b 1 1 i j k *
      (((M / (Real.sqrt (𝒩 (left j) * 𝒩 (right k)) * F) : ℝ) : ℂ) *
        middleTruncation (fun P : primePool {left j * right k} => P.val) Finset.univ W
          (Real.sqrt <| F * 𝒩 (left j) * 𝒩 (right k) /
            (M * 𝒩 (rows i))) (Y i) (Z i) lengthScale) =
      ∑ h : rowNormDisk ⌊lengthScale⌋₊, ∑ d : K, (UniqueFactorizationMonoid.moebius d.val : ℂ) *
        (if Y i < 𝒩 d.val ∧ 𝒩 d.val ≤ Z i then
          if d.val ∣ left j * right k then
            originalTerm rows left right a b 1 1 i j k *
              dualPrincipalKernel W rows left right M F h.val d.val i j k
          else 0 else 0) := by
  classical
  rw [sum_two_finite_subtypes (rowNormDisk ⌊lengthScale⌋₊) K fun h d =>
    (UniqueFactorizationMonoid.moebius d : ℂ) *
      (if Y i < 𝒩 d ∧ 𝒩 d ≤ Z i then
        if d ∣ left j * right k then
          originalTerm rows left right a b 1 1 i j k * dualPrincipalKernel W rows left right M F h d i j k
        else 0 else 0)]
  by_cases hc : IsCoprime (left j) (right k)
  · have hsq :=
      squarefree_mul_iff.mpr ⟨hc.isRelPrime, hleft j |>.2.1, hright k |>.2.1⟩
    have hpos (I : Ideal O) (hI : Admissible I) : 0 < 𝒩 I := by
      exact_mod_cast Nat.pos_of_ne_zero fun h => hI.1 <| Ideal.absNorm_eq_zero_iff.mp h
    rw [dual_normalized_middle_expansion _ hsq _ _ _ _ _ _ _ _ _ hM hF
      (hpos _ <| hrows i) (hpos _ <| hleft j) <| hpos _ <| hright k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [← divisorPool_filter K (left j * right k) hsq.ne_zero <| hK j k, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hdv : d ∣ left j * right k
    · by_cases hp : Y i < 𝒩 d ∧ 𝒩 d ≤ Z i
      · simp only [hdv, hp, and_self, ite_true, dualPrincipalKernel]
        ring
      · simp [*]
    · simp [*]
  · simp only [show originalTerm rows left right a b 1 1 i j k = 0 by simp only [originalTerm, hc, ite_false], zero_mul, ite_self, mul_zero, Finset.sum_const_zero]

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem dualTruncatedMiddle_le_product_divisors :
    ‖dualTruncatedMiddle W rows left right a b M F Y Z lengthScale‖ ≤
      ∑ h ∈ rowNormDisk ⌊lengthScale⌋₊, dualProductDivisorMiddleAt W K rows left right a b M F
        (fun d i => Y i < 𝒩 d ∧ 𝒩 d ≤ Z i) h := by
  classical
  let A : m → n → p → rowNormDisk ⌊lengthScale⌋₊ → K → ℂ := fun i j k h d =>
    if Y i < 𝒩 d.val ∧ 𝒩 d.val ≤ Z i then
      if d.val ∣ left j * right k then
        originalTerm rows left right a b 1 1 i j k * dualPrincipalKernel W rows left right M F h.val d.val i j k
      else 0 else 0
  have he : dualTruncatedMiddle W rows left right a b M F Y Z lengthScale =
      ∑ i, ∑ j, ∑ k, ∑ h : rowNormDisk ⌊lengthScale⌋₊, ∑ d : K,
        (UniqueFactorizationMonoid.moebius d.val : ℂ) * A i j k h d := by
    unfold dualTruncatedMiddle
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    exact dual_truncated_pair_expansion W K rows left right a b M F Y Z lengthScale hM hF hrows hleft hright hK i j k
  rw [he]
  apply finite_middle_triangle (fun d => (UniqueFactorizationMonoid.moebius d.val : ℂ))
    (fun d => QuadraticInitialBound.norm_ideal_moebius_le_one d.val) A |>.trans_eq
  rw [Finset.sum_coe_sort (rowNormDisk ⌊lengthScale⌋₊) fun h => ∑ i, ∑ d : K,
    ‖∑ j, ∑ k, if Y i < 𝒩 d.val ∧ 𝒩 d.val ≤ Z i then
      if d.val ∣ left j * right k then
        originalTerm rows left right a b 1 1 i j k * dualPrincipalKernel W rows left right M F h d.val i j k
      else 0 else 0‖]
  apply Finset.sum_congr rfl
  intro h hh
  unfold dualProductDivisorMiddleAt
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_coe_sort K fun d =>
    ‖∑ j, ∑ k, if Y i < 𝒩 d ∧ 𝒩 d ≤ Z i then
      if d ∣ left j * right k then
        originalTerm rows left right a b 1 1 i j k * dualPrincipalKernel W rows left right M F h d i j k
      else 0 else 0‖]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hp : Y i < 𝒩 d ∧ 𝒩 d ≤ Z i <;>
    simp only [hp, and_self, ite_true, ite_false, Finset.sum_const_zero, norm_zero]

end

theorem HasSieveExponent.dual_truncated_middle {α : ℝ} (hexp : HasSieveExponent α)
    (deltaLoss : ℝ) (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε)
    (B N M F U : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hF : 0 < F) (hU : 0 ≤ U)
    (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Admissible (rows i) ∧ B / 2 ≤ 𝒩 (rows i) ∧ 𝒩 (rows i) ≤ B)
    (a : n → ℂ) (b : p → ℂ) (W : 𝒮ℂ) (Y Z : m → ℝ) (lengthScale : ℝ)
    (hleft : ∀ j, Admissible (left j) ∧ N / 2 ≤ 𝒩 (left j) ∧ 𝒩 (left j) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ N / 2 ≤ 𝒩 (right k) ∧ 𝒩 (right k) ≤ N)
    (hZ : ∀ i, Z i ≤ U * (N * Real.sqrt (F / (M * 𝒩 (rows i))))) :
    ‖dualTruncatedMiddle W rows left right a b M F Y Z lengthScale‖ ≤
      ((columnDyadicLength N + 1 : ℕ) : ℝ) ^ 2 *
        (2 * nonzeroLatticeEnvelopeConstant * dualMiddleDecayConstant W *
          divisorEnergyFactor ε hε N a b * (divisorExponentConstant hexp deltaLoss hδ * (B * N) ^ deltaLoss) *
            (M / F + 2 * U * Real.sqrt (M / F) * B ^ (α - 1 / 2))) := by
  let pairCols : n × p → Ideal O := fun x => left x.1 * right x.2
  let K := columnDivisorPool pairCols
  have hK (j : n) (k : p) (d : Ideal O) (hd : d ∣ left j * right k) :=
    mem_columnDivisorPool_of_dvd pairCols (fun x => mul_ne_zero (hleft x.1).1.1 (hright x.2).1.1) (j, k) d hd
  let P : Ideal O → m → Prop := fun d i =>
    Y i < 𝒩 d ∧ 𝒩 d ≤ Z i
  have hb := hexp.dual_product_divisor_middle deltaLoss hδ ε hε K B N M F U hB hN hM hF hU
    rows left right hr hl hri hrows a b (fun _ => a) (fun _ => b)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) W P hleft hright
    fun d hd i hp => hp.2.trans <| hZ i
  have hH (h : O) (hh : h ∈ rowNormDisk ⌊lengthScale⌋₊) : h ≠ 0 := by
    intro hz
    have hn := mem_rowNormDisk.mp hh |>.1
    simp [hz] at hn
  exact le_trans
    (dualTruncatedMiddle_le_product_divisors W K rows left right a b M F Y Z lengthScale hM hF (fun i => hrows i |>.1)
        (fun j => hleft j |>.1) (fun k => hright k |>.1) hK)
    <| le_trans
      (finite_nonzero_frequency_sum_le (rowNormDisk ⌊lengthScale⌋₊) hH _
        (dualProductDivisorMiddleAt_nonneg W K rows left right a b M F P) hb.1)
      hb.2

end OAI.CanonicalQuadraticSieve
