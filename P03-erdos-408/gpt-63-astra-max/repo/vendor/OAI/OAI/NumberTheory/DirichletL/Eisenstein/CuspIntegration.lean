module

public import OAI.NumberTheory.DirichletL.CubicSieve.LogarithmicTargets

@[expose] public noncomputable section

namespace OAI.CanonicalQuadraticSieve
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff

section
open ConcretePrimeRowBridge EisensteinSchwartzPoisson TruncatedPrincipalPoisson
open IdealMobiusDivisorSum

theorem sum_subtype_powerset_products (S : Finset <| Ideal O) (f : Ideal O → ℂ) :
    (∑ E ∈ (Finset.univ : Finset S).powerset, f (∏ P ∈ E, P.val)) =
      ∑ E ∈ S.powerset, f (∏ P ∈ E, P) := by
  classical
  conv_rhs => rw [← show (Finset.univ : Finset S).image Subtype.val = S by
    ext P
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop,
      exists_eq_right], Finset.powerset_image]
  rw [Finset.sum_image]
  · simp [*]
  · exact fun _ _ _ _ h => Finset.image_injective Subtype.val_injective h

variable (G : Ideal O)

theorem primePool_singleton_eq_primeSupport :
    primePool {G} = primeSupport G := by
  simp [primePool, primeSupport]

variable (hG : Squarefree G)
include hG

theorem primePool_subset_sum_eq_divisors (f : Ideal O → ℂ) :
    (∑ E ∈ (Finset.univ : Finset (primePool {G})).powerset,
      f (∏ P ∈ E, P.val)) = ∑ d ∈ idealDivisors G, f d := by
  rw [sum_subtype_powerset_products, primePool_singleton_eq_primeSupport]
  exact squarefree_divisor_sum_eq_support G hG f |>.symm

variable (W : ℝ → ℂ)

section
variable (X Y Z lengthScale : ℝ)

theorem middleTruncation_eq_ideal_divisors :
    middleTruncation (fun P : primePool {G} => P.val) Finset.univ W X Y Z lengthScale =
      (X : ℂ) * ∑ d ∈ idealDivisors G,
        if Y < 𝒩 d ∧ 𝒩 d ≤ Z then
          (UniqueFactorizationMonoid.moebius d : ℂ) / (Ideal.absNorm d : ℂ) *
            ∑ h ∈ rowNormDisk ⌊lengthScale⌋₊,
              paperRadialFourier W (X / 𝒩 d * ‖eisEmbedding h‖ ^ 2)
        else 0 := by
  classical
  let f : Ideal O → ℂ := fun d =>
    if Y < 𝒩 d ∧ 𝒩 d ≤ Z then
      (UniqueFactorizationMonoid.moebius d : ℂ) / (Ideal.absNorm d : ℂ) *
        ∑ h ∈ rowNormDisk ⌊lengthScale⌋₊,
          paperRadialFourier W (X / 𝒩 d * ‖eisEmbedding h‖ ^ 2)
    else 0
  change middleTruncation _ _ W X Y Z lengthScale = (X : ℂ) * ∑ d ∈ idealDivisors G, f d
  rw [← primePool_subset_sum_eq_divisors G hG f]
  unfold middleTruncation middleDivisors smallDivisors
  simp only [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro E hE
  dsimp only [f, subsetNorm, subsetMobius]
  push_cast
  grind

theorem middleTruncation_eq_ideal_frequencies :
    middleTruncation (fun P : primePool {G} => P.val) Finset.univ W X Y Z lengthScale =
      ∑ h ∈ rowNormDisk ⌊lengthScale⌋₊, ∑ d ∈ idealDivisors G,
        if Y < 𝒩 d ∧ 𝒩 d ≤ Z then
          (UniqueFactorizationMonoid.moebius d : ℂ) *
            (((X / 𝒩 d : ℝ) : ℂ) *
              paperRadialFourier W (X * ‖eisEmbedding h‖ ^ 2 / 𝒩 d))
        else 0 := by
  classical
  rw [middleTruncation_eq_ideal_divisors G hG, Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hc : Y < 𝒩 d ∧ 𝒩 d ≤ Z
  · simp only [hc, and_self, ite_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    simp <;> ring
  · simp [*]

end

theorem principalTruncation_eq_ideal_divisors (X Z : ℝ) :
    principalTruncation (fun P : primePool {G} => P.val) Finset.univ W X Z =
      (X : ℂ) * paperRadialFourier W 0 *
        (∏ P : primePool {G}, (1 - (1 : ℂ) / Ideal.absNorm P.val)) -
      (X : ℂ) * paperRadialFourier W 0 *
        (∑ d ∈ idealDivisors G, if Z < 𝒩 d then
          (UniqueFactorizationMonoid.moebius d : ℂ) / (Ideal.absNorm d : ℂ) else 0) -
      W 0 * (∑ d ∈ idealDivisors G, if 𝒩 d ≤ Z then
        (UniqueFactorizationMonoid.moebius d : ℂ) else 0) := by
  classical
  rw [← primePool_subset_sum_eq_divisors G hG
    fun d => if Z < 𝒩 d then
      (UniqueFactorizationMonoid.moebius d : ℂ) / (Ideal.absNorm d : ℂ) else 0,
    ← primePool_subset_sum_eq_divisors G hG
    fun d => if 𝒩 d ≤ Z then (UniqueFactorizationMonoid.moebius d : ℂ) else 0]
  unfold principalTruncation largeDivisors smallDivisors
  simp only [Finset.sum_filter, subsetNorm, subsetMobius, Complex.ofReal_natCast]

end

theorem finite_middle_triangle
    {m n p H D : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype H] [Fintype D]
    (muCoefficient : D → ℂ) (hμ : ∀ d, ‖muCoefficient d‖ ≤ 1) (A : m → n → p → H → D → ℂ) :
    ‖∑ i, ∑ j, ∑ k, ∑ h, ∑ d, muCoefficient d * A i j k h d‖ ≤
      ∑ h, ∑ i, ∑ d, ‖∑ j, ∑ k, A i j k h d‖ := by
  classical
  have he : (∑ i, ∑ j, ∑ k, ∑ h, ∑ d, muCoefficient d * A i j k h d) =
      ∑ h, ∑ i, ∑ d, muCoefficient d * (∑ j, ∑ k, A i j k h d) := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset p)) (t := (Finset.univ : Finset H)),
      Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset H)),
      Finset.sum_comm (s := (Finset.univ : Finset m)) (t := (Finset.univ : Finset H)),
      Finset.sum_comm (s := (Finset.univ : Finset p)) (t := (Finset.univ : Finset D)),
      Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset D))]
    simp only [Finset.mul_sum]
  rw [he]
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro h hh
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro i hi
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro d hd
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <| hμ d

theorem finite_nonzero_frequency_sum_le (H : Finset O) (hH : ∀ h ∈ H, h ≠ 0)
    (f : O → ℝ) (hf : ∀ h, 0 ≤ f h)
    (hs : Summable fun h : {h : O // h ≠ 0} => f h.val) :
    (∑ h ∈ H, f h) ≤ ∑' h : {h : O // h ≠ 0}, f h.val := by
  classical
  let e : H → {h : O // h ≠ 0} := fun h => ⟨h.val, hH h.val h.property⟩
  have he : Function.Injective e := by
    intro h k hh
    apply Subtype.ext
    exact congrArg (fun x : {h : O // h ≠ 0} => x.val) hh
  have hb := summable_of_hasFiniteSupport (Set.toFinite _) |>.tsum_le_tsum_of_inj e he (fun h _ => hf h.val) (fun _ => le_rfl) hs
  rw [tsum_fintype, Finset.sum_coe_sort H f] at hb
  exact hb

open ConcretePrimeRowBridge EisensteinSchwartzPoisson TruncatedPrincipalPoisson
open IdealMobiusDivisorSum

theorem sum_two_finite_subtypes {α β A : Type*} [AddCommMonoid A]
    (S : Finset α) (T : Finset β) (f : α → β → A) :
    (∑ a : S, ∑ b : T, f a.val b.val) = ∑ a ∈ S, ∑ b ∈ T, f a b := by
  rw [Finset.sum_coe_sort S (∑ b : T, f · b.val)]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort T <| f a

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

section
variable (W : 𝒮ℂ)

def originalTruncatedMiddle
    (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (a : n → ℂ) (b : p → ℂ) (M : ℝ) (Y Z : m → ℝ) (lengthScale : ℝ) : ℂ :=
  ∑ i, ∑ j, ∑ k, originalTerm rows left right a b 1 1 i j k *
    middleTruncation (fun P : primePool {left j * right k} => P.val) Finset.univ W
      (Real.sqrt <| M / 𝒩 (rows i)) (Y i) (Z i) lengthScale

variable (K : Finset <| Ideal O) (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
  (a : n → ℂ) (b : p → ℂ) (M : ℝ) (Y Z : m → ℝ) (lengthScale : ℝ)
  (hleft : ∀ j, Admissible <| left j) (hright : ∀ k, Admissible <| right k)
  (hK : ∀ j k d, d ∣ left j * right k → d ∈ K)
include hleft hright hK

omit [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem original_truncated_pair_expansion (i : m) (j : n) (k : p) :
    originalTerm rows left right a b 1 1 i j k *
      middleTruncation (fun P : primePool {left j * right k} => P.val) Finset.univ W
        (Real.sqrt <| M / 𝒩 (rows i)) (Y i) (Z i) lengthScale =
      ∑ h : rowNormDisk ⌊lengthScale⌋₊, ∑ d : K, (UniqueFactorizationMonoid.moebius d.val : ℂ) *
        (if Y i < 𝒩 d.val ∧ 𝒩 d.val ≤ Z i then
          if d.val ∣ left j * right k then
            originalTerm rows left right a b 1 1 i j k * originalPrincipalKernel W rows M h.val d.val i
          else 0 else 0) := by
  classical
  rw [sum_two_finite_subtypes (rowNormDisk ⌊lengthScale⌋₊) K fun h d =>
    (UniqueFactorizationMonoid.moebius d : ℂ) *
      (if Y i < 𝒩 d ∧ 𝒩 d ≤ Z i then
        if d ∣ left j * right k then
          originalTerm rows left right a b 1 1 i j k * originalPrincipalKernel W rows M h d i
        else 0 else 0)]
  by_cases hc : IsCoprime (left j) (right k)
  · have hsq :=
      squarefree_mul_iff.mpr ⟨hc.isRelPrime, hleft j |>.2.1, hright k |>.2.1⟩
    rw [middleTruncation_eq_ideal_frequencies _ hsq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [← divisorPool_filter K (left j * right k) hsq.ne_zero <| hK j k, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hdv : d ∣ left j * right k
    · by_cases hp : Y i < 𝒩 d ∧ 𝒩 d ≤ Z i
      · simp only [hdv, hp, and_self, ite_true, originalPrincipalKernel]
        ring
      · simp [*]
    · simp [*]
  · simp only [show originalTerm rows left right a b 1 1 i j k = 0 by simp only [originalTerm, hc, ite_false], zero_mul, ite_self, mul_zero, Finset.sum_const_zero]

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem originalTruncatedMiddle_le_product_divisors :
    ‖originalTruncatedMiddle W rows left right a b M Y Z lengthScale‖ ≤
      ∑ h ∈ rowNormDisk ⌊lengthScale⌋₊, originalProductDivisorMiddleAt W K rows left right a b M
        (fun d i => Y i < 𝒩 d ∧ 𝒩 d ≤ Z i) h := by
  classical
  let A : m → n → p → rowNormDisk ⌊lengthScale⌋₊ → K → ℂ := fun i j k h d =>
    if Y i < 𝒩 d.val ∧ 𝒩 d.val ≤ Z i then
      if d.val ∣ left j * right k then
        originalTerm rows left right a b 1 1 i j k * originalPrincipalKernel W rows M h.val d.val i
      else 0 else 0
  have he : originalTruncatedMiddle W rows left right a b M Y Z lengthScale =
      ∑ i, ∑ j, ∑ k, ∑ h : rowNormDisk ⌊lengthScale⌋₊, ∑ d : K,
        (UniqueFactorizationMonoid.moebius d.val : ℂ) * A i j k h d := by
    unfold originalTruncatedMiddle
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    exact original_truncated_pair_expansion W K rows left right a b M Y Z lengthScale hleft hright hK i j k
  rw [he]
  apply finite_middle_triangle (fun d => (UniqueFactorizationMonoid.moebius d.val : ℂ))
    (fun d => QuadraticInitialBound.norm_ideal_moebius_le_one d.val) A |>.trans_eq
  rw [Finset.sum_coe_sort (rowNormDisk ⌊lengthScale⌋₊) fun h => ∑ i, ∑ d : K,
    ‖∑ j, ∑ k, if Y i < 𝒩 d.val ∧ 𝒩 d.val ≤ Z i then
      if d.val ∣ left j * right k then
        originalTerm rows left right a b 1 1 i j k * originalPrincipalKernel W rows M h d.val i
      else 0 else 0‖]
  apply Finset.sum_congr rfl
  intro h hh
  unfold originalProductDivisorMiddleAt
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_coe_sort K fun d =>
    ‖∑ j, ∑ k, if Y i < 𝒩 d ∧ 𝒩 d ≤ Z i then
      if d ∣ left j * right k then
        originalTerm rows left right a b 1 1 i j k * originalPrincipalKernel W rows M h d i
      else 0 else 0‖]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hp : Y i < 𝒩 d ∧ 𝒩 d ≤ Z i <;>
    simp only [hp, and_self, ite_true, ite_false, Finset.sum_const_zero, norm_zero]

end

theorem HasSieveExponent.original_truncated_middle {α : ℝ} (hexp : HasSieveExponent α)
    (deltaLoss : ℝ) (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε)
    (B N M U : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hU : 0 ≤ U)
    (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Admissible (rows i) ∧ B / 2 ≤ 𝒩 (rows i) ∧ 𝒩 (rows i) ≤ B)
    (a : n → ℂ) (b : p → ℂ) (W : 𝒮ℂ) (Y Z : m → ℝ) (lengthScale : ℝ)
    (hleft : ∀ j, Admissible (left j) ∧ 𝒩 (left j) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ 𝒩 (right k) ≤ N)
    (hZ : ∀ i, Z i ≤ U * Real.sqrt (M / 𝒩 (rows i))) :
    ‖originalTruncatedMiddle W rows left right a b M Y Z lengthScale‖ ≤
      ((columnDyadicLength N + 1 : ℕ) : ℝ) ^ 2 *
        (2 * nonzeroLatticeEnvelopeConstant * originalMiddleDecayConstant W *
          divisorEnergyFactor ε hε N a b * (divisorExponentConstant hexp deltaLoss hδ * (B * N) ^ deltaLoss) *
            (N + 2 * U * Real.sqrt M * B ^ (α - 1 / 2))) := by
  let pairCols : n × p → Ideal O := fun x => left x.1 * right x.2
  let K := columnDivisorPool pairCols
  have hK (j : n) (k : p) (d : Ideal O) (hd : d ∣ left j * right k) :=
    mem_columnDivisorPool_of_dvd pairCols (fun x => mul_ne_zero (hleft x.1).1.1 (hright x.2).1.1) (j, k) d hd
  let P : Ideal O → m → Prop := fun d i =>
    Y i < 𝒩 d ∧ 𝒩 d ≤ Z i
  have hb := hexp.original_product_divisor_middle deltaLoss hδ ε hε K B N M U hB hN hM hU
    rows left right hr hl hri hrows a b (fun _ => a) (fun _ => b)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) W P hleft hright
    fun d hd i hp => hp.2.trans <| hZ i
  have hH (h : O) (hh : h ∈ rowNormDisk ⌊lengthScale⌋₊) : h ≠ 0 := by
    intro hz
    have hn := mem_rowNormDisk.mp hh |>.1
    simp [hz] at hn
  exact le_trans
    (originalTruncatedMiddle_le_product_divisors W K rows left right a b M Y Z lengthScale
        (fun j => hleft j |>.1) (fun k => hright k |>.1) hK)
    <| le_trans
      (finite_nonzero_frequency_sum_le (rowNormDisk ⌊lengthScale⌋₊) hH _
        (originalProductDivisorMiddleAt_nonneg W K rows left right a b M P) hb.1)
      hb.2

end OAI.CanonicalQuadraticSieve
