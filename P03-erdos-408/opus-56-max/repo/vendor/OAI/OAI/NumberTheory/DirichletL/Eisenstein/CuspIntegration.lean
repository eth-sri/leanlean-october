module

public import OAI.NumberTheory.DirichletL.CubicSieve.LogarithmicTargets

@[expose] public noncomputable section

namespace OAI

open Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT NumberField Set

open scoped SchwartzMap Classical

namespace CanonicalQuadraticSieve

section

open ConcretePrimeRowBridge EisensteinSchwartzPoisson TruncatedPrincipalPoisson IdealMobiusDivisorSum

theorem sum_subtype_powerset_products (S : Finset (Ideal O)) (f : Ideal O → ℂ) :
    ∑ E ∈ (Finset.univ : Finset S).powerset, f (∏ P ∈ E, P.val) =
      ∑ E ∈ S.powerset, f (∏ P ∈ E, P) := by
  classical
  conv_rhs => rw [← show (Finset.univ : Finset S).image Subtype.val = S by simp, Finset.powerset_image]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    simp
  · exact fun _ _ _ _ h => Finset.image_injective Subtype.val_injective h

variable (G : Ideal O)

theorem primePool_singleton_eq_primeSupport :
    primePool {G} = primeSupport G := by
  simp [primePool, primeSupport]

variable (hG : Squarefree G)
include hG

theorem primePool_subset_sum_eq_divisors (f : Ideal O → ℂ) :
    ∑ E ∈ (Finset.univ : Finset (primePool {G})).powerset,
      f (∏ P ∈ E, P.val) = ∑ d ∈ idealDivisors G, f d := by
  rw [sum_subtype_powerset_products, primePool_singleton_eq_primeSupport]
  exact (squarefree_divisor_sum_eq_support G hG f).symm

variable (W : ℝ → ℂ) (X : ℝ)

section
variable (Y Z lengthScale : ℝ)

theorem middleTruncation_eq_ideal_divisors :
    middleTruncation (fun P : primePool {G} => P.val) Finset.univ W X Y Z lengthScale =
      X * ∑ d ∈ idealDivisors G,
        if Y < Ideal.absNorm d ∧ Ideal.absNorm d ≤ Z then
          UniqueFactorizationMonoid.moebius d / Ideal.absNorm d *
            ∑ h ∈ rowNormDisk ⌊lengthScale⌋₊,
              paperRadialFourier W (X / Ideal.absNorm d * ‖eisEmbedding h‖ ^ 2)
        else 0 := by
  classical
  let f : Ideal O → ℂ := fun d =>
    if Y < Ideal.absNorm d ∧ Ideal.absNorm d ≤ Z then
      UniqueFactorizationMonoid.moebius d / Ideal.absNorm d *
        ∑ h ∈ rowNormDisk ⌊lengthScale⌋₊,
          paperRadialFourier W (X / Ideal.absNorm d * ‖eisEmbedding h‖ ^ 2)
    else 0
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
        if Y < Ideal.absNorm d ∧ Ideal.absNorm d ≤ Z then
          UniqueFactorizationMonoid.moebius d *
            ((X / Ideal.absNorm d : ℝ) *
              paperRadialFourier W (X * ‖eisEmbedding h‖ ^ 2 / Ideal.absNorm d))
        else 0 := by
  classical
  rw [middleTruncation_eq_ideal_divisors G hG, Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hc : Y < Ideal.absNorm d ∧ Ideal.absNorm d ≤ Z
  · simp only [hc, and_self, ite_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [show X / Ideal.absNorm d * ‖eisEmbedding h‖ ^ 2 = X * ‖eisEmbedding h‖ ^ 2 / Ideal.absNorm d by ring]
    push_cast
    ring
  · simp only [hc, ite_false, mul_zero, Finset.sum_const_zero]

end

theorem principalTruncation_eq_ideal_divisors (Z) :
    principalTruncation (fun P : primePool {G} => P.val) Finset.univ W X Z =
      X * paperRadialFourier W 0 *
        ∏ P : primePool {G}, (1 - (1 : ℂ) / Ideal.absNorm P.val) -
      X * paperRadialFourier W 0 *
        (∑ d ∈ idealDivisors G, if Z < Ideal.absNorm d then
          UniqueFactorizationMonoid.moebius d / (Ideal.absNorm d : ℂ) else 0) -
      W 0 * ∑ d ∈ idealDivisors G, if Ideal.absNorm d ≤ Z then
        (UniqueFactorizationMonoid.moebius d : ℂ) else 0 := by
  classical
  rw [← primePool_subset_sum_eq_divisors G hG
    _,
    ← primePool_subset_sum_eq_divisors G hG
    _]
  unfold principalTruncation largeDivisors smallDivisors
  simp only [Finset.sum_filter, subsetNorm, subsetMobius, Complex.ofReal_natCast]

end

theorem finite_middle_triangle
    {m n p H D } [Fintype m] [Fintype n] [Fintype p] [Fintype H] [Fintype D]
    (muCoefficient : D → ℂ) (hμ : ∀ d, ‖muCoefficient d‖ ≤ 1) (A : m → n → p → H → D → ℂ) :
    ‖∑ i, ∑ j, ∑ k, ∑ h, ∑ d, muCoefficient d * A i j k h d‖ ≤
      ∑ h, ∑ i, ∑ d, ‖∑ j, ∑ k, A i j k h d‖ := by
  classical
  rw [show ∑ i, ∑ j, ∑ k, ∑ h, ∑ d, muCoefficient d * A i j k h d = ∑ h, ∑ i, ∑ d, muCoefficient d * ∑ j, ∑ k, A i j k h d by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset p)) (t := (Finset.univ : Finset H)),
        Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset H)),
        Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset H)),
        Finset.sum_comm (s := (Finset.univ : Finset p)) (t := Finset.univ),
        Finset.sum_comm (s := (Finset.univ : Finset n)) (t := Finset.univ)]
      simp only [Finset.mul_sum]]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h hh
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hμ d)

theorem finite_nonzero_frequency_sum_le (H) (hH : ∀ h ∈ H, h ≠ 0)
    (f : O → ℝ) (hf : ∀ h, 0 ≤ f h)
    (hs : Summable (fun h : {h : O // h ≠ 0} => f h.val)) :
    ∑ h ∈ H, f h ≤ ∑' h : {h : O // h ≠ 0}, f h.val := by
  classical
  let e : H → {h : O // h ≠ 0} := fun h => ⟨h.val, hH h.val h.property⟩
  have hb := (summable_of_hasFiniteSupport (Set.toFinite _)).tsum_le_tsum_of_inj e (by
      intro h k hh
      grind) (fun h _ => hf h.val) (fun _ => le_rfl) hs
  rwa [tsum_fintype, Finset.sum_coe_sort H f] at hb

open ConcretePrimeRowBridge EisensteinSchwartzPoisson TruncatedPrincipalPoisson IdealMobiusDivisorSum

theorem sum_two_finite_subtypes {α β A } [AddCommMonoid A]
    (S : Finset α) (T : Finset β) (f : α → β → A) :
    ∑ a : S, ∑ b : T, f a.val b.val = ∑ a ∈ S, ∑ b ∈ T, f a b := by
  rw [Finset.sum_coe_sort S (fun a => ∑ b : T, f a b.val)]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_coe_sort T (f a))

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

def originalTruncatedMiddle (W : 𝓢(ℝ, ℂ))
    (rows) (left) (right)
    (a : n → ℂ) (b : p → ℂ) (M) (Y Z : m → ℝ) (lengthScale)  :=
  ∑ i, ∑ j, ∑ k, originalTerm rows left right a b 1 1 i j k *
    middleTruncation (fun P : primePool {left j * right k} => P.val) Finset.univ W
      (Real.sqrt (M / Ideal.absNorm (rows i))) (Y i) (Z i) lengthScale

theorem HasSieveExponent.original_truncated_middle {α } (hexp : HasSieveExponent α)
    (deltaLoss) (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε)
    (B N M U : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hU : 0 ≤ U)
    (rows : m → Ideal O) (left) (right)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Admissible (rows i) ∧ B / 2 ≤ Ideal.absNorm (rows i) ∧ Ideal.absNorm (rows i) ≤ B)
    (a : n → ℂ) (b : p → ℂ) (W : 𝓢(ℝ, ℂ)) (Y Z) (lengthScale)
    (hleft : ∀ j, Admissible (left j) ∧ Ideal.absNorm (left j) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ Ideal.absNorm (right k) ≤ N)
    (hZ : ∀ i, Z i ≤ U * Real.sqrt (M / Ideal.absNorm (rows i))) :
    ‖originalTruncatedMiddle W rows left right a b M Y Z lengthScale‖ ≤
      ((columnDyadicLength N + 1 : ℕ) : ℝ) ^ 2 *
        (2 * nonzeroLatticeEnvelopeConstant * originalMiddleDecayConstant W *
          divisorEnergyFactor ε hε N a b * (divisorExponentConstant hexp deltaLoss hδ * (B * N) ^ deltaLoss) *
            (N + 2 * U * Real.sqrt M * B ^ (α - 1 / 2))) := by
  let pairCols : n × p → Ideal O := fun x => left x.1 * right x.2
  let K := columnDivisorPool pairCols
  have hK (j : n) (k : p) (d : Ideal O) (hd : d ∣ left j * right k) : d ∈ K :=
    mem_columnDivisorPool_of_dvd pairCols (fun x => mul_ne_zero (hleft x.1).1.1 (hright x.2).1.1) (j, k) d hd
  let P : Ideal O → m → Prop := fun d i =>
    Y i < Ideal.absNorm d ∧ Ideal.absNorm d ≤ Z i
  have hb := hexp.original_product_divisor_middle deltaLoss hδ ε hε K B N M U hB hN hM hU
    rows left right hr hl hri hrows a b (fun _ => a) (fun _ => b)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) W P hleft hright
    (fun d hd i hp => hp.2.trans (hZ i))
  have hH (h : O) (hh : h ∈ rowNormDisk ⌊lengthScale⌋₊) : h ≠ 0 := by
    intro hz
    have hn := (mem_rowNormDisk.mp hh).1
    simp [hz] at hn
  calc
    _ ≤ _ :=
      show ‖originalTruncatedMiddle W rows left right a b M Y Z lengthScale‖ ≤ ∑ h ∈ rowNormDisk ⌊lengthScale⌋₊, originalProductDivisorMiddleAt W K rows left right a b M (fun d i => Y i < (Ideal.absNorm d : ℝ) ∧ (Ideal.absNorm d : ℝ) ≤ Z i) h by
          classical
          let A : m → n → p → rowNormDisk ⌊lengthScale⌋₊ → K → ℂ := fun i j k h d =>
            if Y i < (Ideal.absNorm d.val : ℝ) ∧ (Ideal.absNorm d.val : ℝ) ≤ Z i then
              if d.val ∣ left j * right k then
                originalTerm rows left right a b 1 1 i j k * originalPrincipalKernel W rows M h.val d.val i
              else 0 else 0
          rw [show originalTruncatedMiddle W rows left right a b M Y Z lengthScale = ∑ i, ∑ j, ∑ k, ∑ h : rowNormDisk ⌊lengthScale⌋₊, ∑ d : K, UniqueFactorizationMonoid.moebius d.val * A i j k h d by
              unfold originalTruncatedMiddle
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              apply Finset.sum_congr rfl
              intro k hk
              classical
              rw [sum_two_finite_subtypes (rowNormDisk ⌊lengthScale⌋₊) K (fun h d =>
                UniqueFactorizationMonoid.moebius d *
                  if Y i < Ideal.absNorm d ∧ Ideal.absNorm d ≤ Z i then
                    if d ∣ left j * right k then
                      originalTerm rows left right a b 1 1 i j k * originalPrincipalKernel W rows M h d i
                    else 0 else 0)]
              by_cases hc : IsCoprime (left j) (right k)
              · have hsq := squarefree_mul_iff.mpr ⟨hc.isRelPrime, ((fun j => (hleft j).1) j).2.1, ((fun k => (hright k).1) k).2.1⟩
                rw [middleTruncation_eq_ideal_frequencies _ hsq, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro h hh
                rw [← divisorPool_filter K (left j * right k) hsq.ne_zero (hK j k), Finset.sum_filter, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro d hd
                by_cases hdv : d ∣ left j * right k
                · by_cases hp : Y i < Ideal.absNorm d ∧ Ideal.absNorm d ≤ Z i
                  · simp only [hdv, hp, and_self, ite_true, originalPrincipalKernel]
                    ring
                  grind
                grind
              · simp only [show originalTerm rows left right a b 1 1 i j k = 0 by simp only [originalTerm, hc, ite_false], zero_mul, ite_self, mul_zero, Finset.sum_const_zero]]
          apply (finite_middle_triangle _
            (fun d => QuadraticInitialBound.norm_ideal_moebius_le_one d.val) A).trans_eq
          rw [Finset.sum_coe_sort (rowNormDisk ⌊lengthScale⌋₊) (fun h => ∑ i, ∑ d : K,
            ‖∑ j, ∑ k, if Y i < Ideal.absNorm d.val ∧ Ideal.absNorm d.val ≤ Z i then
              if d.val ∣ left j * right k then
                originalTerm rows left right a b 1 1 i j k * originalPrincipalKernel W rows M h d.val i
              else 0 else 0‖)]
          apply Finset.sum_congr rfl
          intro h hh
          unfold originalProductDivisorMiddleAt
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_coe_sort K (fun d =>
            ‖∑ j, ∑ k, if Y i < Ideal.absNorm d ∧ Ideal.absNorm d ≤ Z i then
              if d ∣ left j * right k then
                originalTerm rows left right a b 1 1 i j k * originalPrincipalKernel W rows M h d i
              else 0 else 0‖)]
          apply Finset.sum_congr rfl
          intro d hd
          by_cases hp : Y i < Ideal.absNorm d ∧ Ideal.absNorm d ≤ Z i <;>
            simp only [hp, and_self, ite_true, ite_false, Finset.sum_const_zero, norm_zero]
    _ ≤ _ :=
      finite_nonzero_frequency_sum_le _ hH _
        (originalProductDivisorMiddleAt_nonneg W K rows left right a b M P) hb.1
    _ ≤ _ := hb.2
