module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.LogarithmicSectors
public import OAI.NumberTheory.DirichletL.CubicSieve.PrincipalNormalization

@[expose] public noncomputable section

namespace OAI.CanonicalQuadraticSieve
open scoped Topology SchwartzMap
open Finset
open scoped Classical LSeries.notation ArithmeticFunction.Moebius ContDiff

section

section
open ConcretePrimeRowBridge IdealMobiusDivisorSum

section
variable {n p : Type} [Fintype n] [Fintype p] {α : ℝ} (hexp : HasSieveExponent α)

section
variable (deltaLoss : ℝ) (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε) (B N M F U : ℝ) (a : n → ℂ)
  (b : p → ℂ)

def smallPrincipalMajorant : ℝ :=
  ((columnDyadicLength N+1:ℕ):ℝ)^2 *
    (2*divisorEnergyFactor ε hε N a b*(divisorExponentConstant hexp deltaLoss hδ*(B*N)^deltaLoss)*
      (M/F+2*U*Real.sqrt (M/F)*B^(α-1/2)))

lemma smallPrincipalMajorant_nonneg
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hM : 0 ≤ M) (hF : 0 ≤ F) (hU : 0 ≤ U) :
    0 ≤ smallPrincipalMajorant hexp deltaLoss hδ ε hε B N M F U a b := by
  have he := divisorEnergyFactor_nonneg ε hε N a b
  have hc := divisorExponentConstant_pos hexp deltaLoss hδ |>.le
  unfold smallPrincipalMajorant
  positivity

end

lemma smallPrincipalMajorant_mono (hα : 1/2 ≤ α) (deltaLoss : ℝ) (hδ : 0 < deltaLoss)
    (ε : ℝ) (hε : 0 < ε) (B' B N M F U : ℝ) (a a' : n → ℂ) (b b' : p → ℂ)
    (hB' : 0 ≤ B') (hB : B' ≤ B) (hN : 0 ≤ N) (hM : 0 ≤ M) (hF : 0 ≤ F) (hU : 0 ≤ U)
    (ha : ∀ j, ‖a' j‖ ≤ ‖a j‖) (hb : ∀ k, ‖b' k‖ ≤ ‖b k‖) :
    smallPrincipalMajorant hexp deltaLoss hδ ε hε B' N M F U a' b' ≤
      smallPrincipalMajorant hexp deltaLoss hδ ε hε B N M F U a b := by
  have he := divisorEnergyFactor_mono_coefficients ε hε N a a' b b' ha hb
  have he1 := divisorEnergyFactor_nonneg ε hε N a b
  have hc := divisorExponentConstant_pos hexp deltaLoss hδ |>.le
  have hB0 := hB'.trans hB
  unfold smallPrincipalMajorant
  gcongr

end
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

section
variable (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O) (a : n → ℂ) (b : p → ℂ)
  (M F : ℝ) (P : Ideal O → m → Prop)

def unrestrictedSmallPrincipalSum : ℂ := by
  classical
  exact ∑ i, ∑ j, ∑ k, unrestrictedPairTerm rows left right a b i j k *
    ∑ d ∈ idealDivisors <| left j*right k, if P d i then
      (UniqueFactorizationMonoid.moebius d:ℂ)*
        ((M/(Real.sqrt (𝒩 (left j)*𝒩 (right k))*F):ℝ):ℂ) else 0

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
lemma unrestrictedSmallPrincipalSum_sector
    (hrows : ∀ i, Squarefree <| rows i) (hleft : ∀ j, Admissible <| left j) (hright : ∀ k, Admissible <| right k)
    (hray : ∀ j k, columnRay (left j) = columnRay (right k))
    (E : fixedBadPrimes.powerset) (hE : ∀ i, badPrimeSector (rows i) = E) :
    unrestrictedSmallPrincipalSum rows left right a b M F P =
      signedProductDivisorSum (fun i => goodSquarefreePart <| rows i) left right
        (fun j => a j*quadraticRow (left j) (idealGenerator <| sectorBadIdeal E))
        (fun k => b k*quadraticRow (right k) (idealGenerator <| sectorBadIdeal E)) P
        (fun _ _ j k => ((M/(Real.sqrt (𝒩 (left j)*𝒩 (right k))*F):ℝ):ℂ)) := by
  unfold unrestrictedSmallPrincipalSum signedProductDivisorSum
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [unrestrictedPairTerm_sector rows left right a b hrows hleft hright hray E hE i j k]

end

variable {α : ℝ} (hexp : HasSieveExponent α) (hα : 1/2 ≤ α) (deltaLoss : ℝ) (hδ : 0 < deltaLoss)
  (ε : ℝ) (hε : 0 < ε) (B N M F U : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hF : 0 < F)
  (hU : 0 ≤ U) (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
  (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
  (hrows : ∀ i, Squarefree (rows i) ∧ B/2 ≤ 𝒩 (rows i) ∧ 𝒩 (rows i) ≤ B)
  (hleft : ∀ j, Admissible (left j) ∧ N/2 ≤ 𝒩 (left j) ∧ 𝒩 (left j) ≤ N)
  (hright : ∀ k, Admissible (right k) ∧ N/2 ≤ 𝒩 (right k) ∧ 𝒩 (right k) ≤ N)
  (hray : ∀ j k, columnRay (left j) = columnRay (right k)) (a : n → ℂ) (b : p → ℂ)
  (P : Ideal O → m → Prop)
  (hP : ∀ d i, P d i → 𝒩 d ≤ U*(N*Real.sqrt (F/(M*𝒩 (rows i)))))
include hα hB hN hM hF hU hr hl hri hrows hleft hright hray hP

theorem HasSieveExponent.small_principal_sector
    (E : fixedBadPrimes.powerset) (hE : ∀ i, badPrimeSector (rows i) = E) :
    ‖unrestrictedSmallPrincipalSum rows left right a b M F P‖ ≤
      smallPrincipalMajorant hexp deltaLoss hδ ε hε B N M F U a b := by
  classical
  cases isEmpty_or_nonempty m with
  | inl hempty =>
    let := hempty
    simp only [unrestrictedSmallPrincipalSum, Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    exact smallPrincipalMajorant_nonneg hexp deltaLoss hδ ε hε B N M F U a b (by linarith) (by linarith) hM.le hF.le hU
  | inr hnonempty =>
    let i₀ := Classical.choice hnonempty
    let Q : ℝ := Ideal.absNorm <| sectorBadIdeal E
    let good := fun i => goodSquarefreePart <| rows i
    let a' := fun j => a j*quadraticRow (left j) (idealGenerator <| sectorBadIdeal E)
    let b' := fun k => b k*quadraticRow (right k) (idealGenerator <| sectorBadIdeal E)
    have hQ : 1 ≤ Q := by
      dsimp only [Q]
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr fun h => (sectorBadIdeal_ne_zero_of_row (rows i₀) (hrows i₀).1 E <| hE i₀) <| Ideal.absNorm_eq_zero_iff.mp h)
    have hQp : 0 < Q := by linarith
    have hn (i : m) : 𝒩 (rows i) = Q*𝒩 (good i) := by
      have hi := congrArg (fun I => 𝒩 I)
        <| sector_bad_good_product (rows i) (hrows i).1 E <| hE i
      simpa only [map_mul,Nat.cast_mul] using hi.symm
    have hgr : Function.Injective good := fun i k h => hr <| goodSquarefreePart_injective_on_sector _ _ (hrows i).1 (hrows k).1
        ((hE i).trans (hE k).symm) h
    have hg (i : m) : Admissible (good i) ∧ (B/Q)/2 ≤ 𝒩 (good i) ∧
        𝒩 (good i) ≤ B/Q := by
      refine ⟨goodSquarefreePart_admissible _, ?_, ?_⟩
      · rw [show B/Q/2 = (B/2)/Q by ring]
        apply (div_le_iff₀ hQp).2
        have hx := (hrows i).2.1
        rw [hn i] at hx
        nlinarith
      · exact (le_div_iff₀ hQp).2 <| by simpa only [mul_comm] using (hn i).symm.trans_le (hrows i).2.2
    have hBQ : 1 ≤ B/Q := by
      have hh : 1 ≤ 𝒩 (good i₀) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr fun h => (hg i₀).1.1 <| Ideal.absNorm_eq_zero_iff.mp h)
      exact hh.trans (hg i₀).2.2
    have hPg (d : Ideal O) (i : m) (hp : P d i) : 𝒩 d ≤
        U*(N*Real.sqrt (F/(M*𝒩 (good i)))) := by
      apply (hP d i hp).trans
      have hgoodpos : 0 < 𝒩 (good i) := by
        exact_mod_cast Nat.pos_iff_ne_zero.mpr fun h => (hg i).1.1 <| Ideal.absNorm_eq_zero_iff.mp h
      have hng : 𝒩 (good i) ≤ 𝒩 (rows i) :=
        Nat.cast_le.mpr <| goodSquarefreePart_norm_le (rows i) (hrows i).1
      gcongr
    rw [unrestrictedSmallPrincipalSum_sector rows left right a b M F P
      (fun i => (hrows i).1) (fun j => (hleft j).1) (fun k => (hright k).1) hray E hE]
    have hbnd := hexp.small_principal_divisor_sum deltaLoss hδ ε hε (B/Q) N M F U hBQ hN hM hF hU
      good left right hgr hl hri hg hleft hright a' b' P hPg
    change ‖signedProductDivisorSum good left right a' b' P _‖ ≤
      smallPrincipalMajorant hexp deltaLoss hδ ε hε B N M F U a b
    apply hbnd.trans
    apply smallPrincipalMajorant_mono hexp hα deltaLoss hδ ε hε (B/Q) B N M F U a a' b b'
      (by positivity) (div_le_self (by linarith) hQ) (by linarith) hM.le hF.le hU
    · intro j
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) <| quadraticRow_norm_le_one _ _
    · intro k
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) <| quadraticRow_norm_le_one _ _

theorem HasSieveExponent.unrestricted_small_principal_sum :
    ‖unrestrictedSmallPrincipalSum rows left right a b M F P‖ ≤
      4*smallPrincipalMajorant hexp deltaLoss hδ ε hε B N M F U a b := by
  classical
  let σ := fun i => badPrimeSector <| rows i
  have hs : unrestrictedSmallPrincipalSum rows left right a b M F P =
      ∑ E : fixedBadPrimes.powerset, unrestrictedSmallPrincipalSum
        (fun i : {i // σ i = E} => rows i.val) left right a b M F (fun d i => P d i.val) := by
    unfold unrestrictedSmallPrincipalSum
    exact Fintype.sum_fiberwise σ _ |>.symm
  have hb (E : fixedBadPrimes.powerset) :=
    hexp.small_principal_sector hα deltaLoss hδ ε hε B N M F U hB hN hM hF hU
      (fun i : {i // σ i = E} => rows i.val) left right (fun i k h => Subtype.ext <| hr h) hl hri
      (fun i => hrows i.val) hleft hright hray a b (fun d i => P d i.val) (fun d i => hP d i.val)
      E fun i => i.property
  rw [hs]
  apply norm_sum_le _ _ |>.trans
  exact le_of_le_of_eq (Finset.sum_le_sum fun E _ => hb E) <| by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe, fixedBadPrimes_powerset_card]
      norm_num

end

section
open ConcretePrimeRowBridge TruncatedPrincipalPoisson IdealMobiusDivisorSum

theorem weightedDivisorCorrection_coprime_mask (G C : Ideal O)
    (hG : G ≠ 0) (hC : C ≠ 0) (hGC : IsCoprime G C) (X Z : ℝ) :
    (∑ d ∈ idealDivisors <| G*C, if Z < 𝒩 d then
      (UniqueFactorizationMonoid.moebius d:ℂ)*((X/𝒩 d:ℝ):ℂ) else 0) =
    ∑ q ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius q:ℂ)*
      ∑ d ∈ idealDivisors C, if Z/𝒩 q < 𝒩 d then
        (UniqueFactorizationMonoid.moebius d:ℂ)*((X/𝒩 q/𝒩 d:ℝ):ℂ) else 0 := by
  classical
  rw [QuadraticDivisorSplit.sum_divisors_coprime_product G C hG hC hGC]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hqG := mem_idealDivisors hG |>.mp hq
  have hdC := mem_idealDivisors hC |>.mp hd
  have hq0 : q ≠ 0 := by intro he; rw [he,zero_dvd_iff] at hqG; exact hG hqG
  have hNq : 0 < 𝒩 q := by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr fun he => hq0 <| Ideal.absNorm_eq_zero_iff.mp he
  have hlow : Z < 𝒩 q*𝒩 d ↔
      Z/𝒩 q < 𝒩 d := by
    constructor
    · intro hz
      apply div_lt_iff₀ hNq |>.mpr
      simpa only [mul_comm] using hz
    · intro hz
      simpa only [mul_comm] using div_lt_iff₀ hNq |>.mp hz
  simp only [map_mul,Nat.cast_mul,hlow,hGC.mono hqG hdC |>.isRelPrime.moebius_mul,Int.cast_mul]
  by_cases hp : Z/𝒩 q < 𝒩 d
  · simp only [hp,ite_true]
    push_cast
    ring
  · simp only [hp,ite_false,mul_zero]

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

section
variable (G : Ideal O) (hG : G ≠ 0) (rows : m → Ideal O) (left : n → Ideal O)
  (right : p → Ideal O) (a : n → ℂ) (b : p → ℂ) (M : ℝ) (hM : 0 ≤ M) (Z : m → ℝ)

def maskedPrincipalDivisorCorrection : ℂ := by
  classical
  exact ∑ i, ∑ j, ∑ k, originalTerm rows left right a b 1 1 i j k *
    ∑ d ∈ idealDivisors <| G*(left j*right k), if Z i < 𝒩 d then
      (UniqueFactorizationMonoid.moebius d:ℂ)*
        ((Real.sqrt (M/𝒩 (rows i))/𝒩 d:ℝ):ℂ) else 0

include hG hM in
omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem maskedPrincipalDivisorCorrection_eq
    (hleft : ∀ j, left j ≠ 0) (hright : ∀ k, right k ≠ 0)
    (hGl : ∀ j, IsCoprime G <| left j) (hGr : ∀ k, IsCoprime G <| right k) :
    maskedPrincipalDivisorCorrection G rows left right a b M Z =
      ∑ q ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius q:ℂ)*
        principalDivisorCorrection rows left right a b (M/𝒩 q^2)
          (fun d i => Z i/𝒩 q < 𝒩 d) := by
  classical
  have ht (i : m) (j : n) (k : p) :
      (∑ d ∈ idealDivisors <| G*(left j*right k), if Z i < 𝒩 d then
        (UniqueFactorizationMonoid.moebius d:ℂ)*
          ((Real.sqrt (M/𝒩 (rows i))/𝒩 d:ℝ):ℂ) else 0) =
      ∑ q ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius q:ℂ)*
        ∑ d ∈ idealDivisors <| left j*right k, if Z i/𝒩 q < 𝒩 d then
          (UniqueFactorizationMonoid.moebius d:ℂ)*
            ((Real.sqrt (M/𝒩 q^2/𝒩 (rows i))/𝒩 d:ℝ):ℂ) else 0 := by
    rw [weightedDivisorCorrection_coprime_mask G _ hG (mul_ne_zero (hleft j) <| hright k)
      <| hGl j |>.mul_right <| hGr k]
    apply Finset.sum_congr rfl
    intro q hq
    have hqG := mem_idealDivisors hG |>.mp hq
    have hq0 : q ≠ 0 := by intro he; rw [he,zero_dvd_iff] at hqG; exact hG hqG
    rw [sqrt_norm_divisor_scale M _ _ hM (Nat.cast_nonneg _) <| by
      exact_mod_cast Nat.pos_iff_ne_zero.mpr fun he => hq0 <| Ideal.absNorm_eq_zero_iff.mp he]
  unfold maskedPrincipalDivisorCorrection
  simp_rw [ht,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ:Finset p)) (t := idealDivisors G),
    Finset.sum_comm (s := (Finset.univ:Finset n)) (t := idealDivisors G),
    Finset.sum_comm (s := (Finset.univ:Finset m)) (t := idealDivisors G)]
  simp only [principalDivisorCorrection,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring_nf

end

theorem HasSieveExponent.masked_source_large_principal_sum {α : ℝ} (hexp : HasSieveExponent α)
    (deltaLoss : ℝ) (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε) (G : Ideal O) (hG : G ≠ 0)
    (B N M T : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hT : 0 < T)
    (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Admissible (rows i) ∧ B/2 ≤ 𝒩 (rows i) ∧ 𝒩 (rows i) ≤ B)
    (hleft : ∀ j, Admissible (left j) ∧ 𝒩 (left j) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ 𝒩 (right k) ≤ N)
    (hGl : ∀ j, IsCoprime G <| left j) (hGr : ∀ k, IsCoprime G <| right k)
    (a : n → ℂ) (b : p → ℂ) (Z : m → ℝ)
    (hZ : ∀ i, T*Real.sqrt (M/𝒩 (rows i)) ≤ Z i) :
    ‖maskedPrincipalDivisorCorrection G rows left right a b M Z‖ ≤
      (idealDivisors G).card * (((columnDyadicLength N+1:ℕ):ℝ)^2 *
        (2*divisorEnergyFactor ε hε N a b*(divisorExponentConstant hexp deltaLoss hδ*(B*N)^deltaLoss)*
          (4*N/T+Real.sqrt M*B^(α-1/2)))) := by
  classical
  let V := ((columnDyadicLength N+1:ℕ):ℝ)^2 *
    (2*divisorEnergyFactor ε hε N a b*(divisorExponentConstant hexp deltaLoss hδ*(B*N)^deltaLoss)*
      (4*N/T+Real.sqrt M*B^(α-1/2)))
  have hqbound (q : Ideal O) (hq : q ∈ idealDivisors G) :
      ‖principalDivisorCorrection rows left right a b (M/𝒩 q^2)
        fun d i => Z i/𝒩 q < 𝒩 d‖ ≤ V := by
    have hqG := mem_idealDivisors hG |>.mp hq
    have hq0 : q ≠ 0 := by intro he; rw [he,zero_dvd_iff] at hqG; exact hG hqG
    have hq1 : 1 ≤ 𝒩 q := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun he => hq0 <| Ideal.absNorm_eq_zero_iff.mp he
    have hqpos : 0 < 𝒩 q := by linarith
    have hZq (i : m) : T*Real.sqrt (M/𝒩 q^2/𝒩 (rows i)) ≤
        Z i/𝒩 q := by
      rw [←sqrt_norm_divisor_scale M _ _ hM.le (Nat.cast_nonneg _) hqpos]
      exact le_of_eq_of_le (by ring)
        <| div_le_div_of_nonneg_right (hZ i) hqpos.le
    apply (hexp.source_large_principal_sum deltaLoss hδ ε hε B N (M/𝒩 q^2) T
      hB hN (by positivity) hT rows left right hr hl hri hrows hleft hright a b
        (Z ·/𝒩 q) hZq).trans
    have he := divisorEnergyFactor_nonneg ε hε N a b
    have hc := divisorExponentConstant_pos hexp deltaLoss hδ |>.le
    dsimp only [V]
    gcongr
    exact div_le_self hM.le <| one_le_pow₀ hq1
  rw [maskedPrincipalDivisorCorrection_eq G hG rows left right a b M hM.le Z
    (fun j => hleft j |>.1.1) (fun k => hright k |>.1.1) hGl hGr]
  apply norm_sum_le _ _ |>.trans
  calc
    _ ≤ ∑ q ∈ idealDivisors G, V := by
      apply Finset.sum_le_sum
      intro q hq
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (QuadraticInitialBound.norm_ideal_moebius_le_one q) |>.trans <| hqbound q hq
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,V]

end
open ConcretePrimeRowBridge IdealMobiusDivisorSum

lemma smallPrincipalMajorant_bad_scale {n p : Type} [Fintype n] [Fintype p]
    {α : ℝ} (hexp : HasSieveExponent α) (hα : 1/2 ≤ α) (deltaLoss : ℝ) (hδ : 0 < deltaLoss)
    (ε : ℝ) (hε : 0 < ε) (B N M F U Q : ℝ) (a a' : n → ℂ) (b b' : p → ℂ)
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hM : 0 < M) (hF : 0 < F) (hU : 0 ≤ U) (hQ : 1 ≤ Q)
    (ha : ∀ j, ‖a' j‖ ≤ ‖a j‖) (hb : ∀ k, ‖b' k‖ ≤ ‖b k‖) :
    1/Q*smallPrincipalMajorant hexp deltaLoss hδ ε hε (B/Q) N (M*Q) F U a' b' ≤
      smallPrincipalMajorant hexp deltaLoss hδ ε hε B N M F U a b := by
  have he := divisorEnergyFactor_mono_coefficients ε hε N a a' b b' ha hb
  have hp : (B/Q*N)^deltaLoss ≤ (B*N)^deltaLoss := by
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    exact mul_le_mul_of_nonneg_right (div_le_self hB hQ) hN
  have hs := dual_bad_sector_scale M F B Q U α hM hF hB hQ hU hα
  have he1 := divisorEnergyFactor_nonneg ε hε N a b
  have hc := divisorExponentConstant_pos hexp deltaLoss hδ |>.le
  unfold smallPrincipalMajorant
  calc
    _ = ((columnDyadicLength N+1:ℕ):ℝ)^2 *
      (2*divisorEnergyFactor ε hε N a' b'*(divisorExponentConstant hexp deltaLoss hδ*(B/Q*N)^deltaLoss)*
        (1/Q*(M*Q/F+2*U*Real.sqrt (M*Q/F)*(B/Q)^(α-1/2)))) := by ring
    _ ≤ _ := by gcongr

lemma sqrt_sector_scale (M F Q b : ℝ) (hM : 0 < M) (hF : 0 < F) (hQ : 0 < Q) (hb : 0 < b) :
    Real.sqrt (M/F/(Q*b)) = 1/Q*Real.sqrt (M*Q/F/b) := by
  apply sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity) |>.mp
  rw [mul_pow,Real.sq_sqrt <| show 0 ≤ M/F/(Q*b) by positivity,
    Real.sq_sqrt <| show 0 ≤ M*Q/F/b by positivity]
  field_simp

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

section
variable (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O) (a : n → ℂ) (b : p → ℂ)
  (M F : ℝ) (Z : m → ℝ)

def unrestrictedLargePrincipalSum : ℂ := by
  classical
  exact ∑ i, ∑ j, ∑ k, unrestrictedPairTerm rows left right a b i j k *
    ∑ d ∈ idealDivisors <| left j*right k, if Z i < 𝒩 d then
      (UniqueFactorizationMonoid.moebius d:ℂ)*
        ((Real.sqrt (M/F/𝒩 (rows i))/𝒩 d:ℝ):ℂ) else 0

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
lemma unrestrictedLargePrincipalSum_sector (hM : 0 < M) (hF : 0 < F)
    (hrows : ∀ i, Squarefree <| rows i) (hleft : ∀ j, Admissible <| left j) (hright : ∀ k, Admissible <| right k)
    (hray : ∀ j k, columnRay (left j) = columnRay (right k))
    (E : fixedBadPrimes.powerset) (hE : ∀ i, badPrimeSector (rows i) = E) (hQ : sectorBadIdeal E ≠ 0) :
    unrestrictedLargePrincipalSum rows left right a b M F Z =
      ((1/𝒩 (sectorBadIdeal E):ℝ):ℂ)*
        principalDivisorCorrection (fun i => goodSquarefreePart <| rows i) left right
          (fun j => a j*quadraticRow (left j) (idealGenerator <| sectorBadIdeal E))
          (fun k => b k*quadraticRow (right k) (idealGenerator <| sectorBadIdeal E))
          (M*𝒩 (sectorBadIdeal E)/F) (fun d i => Z i < 𝒩 d) := by
  classical
  have hQp : 0 < 𝒩 (sectorBadIdeal E) := by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr fun h => hQ <| Ideal.absNorm_eq_zero_iff.mp h
  unfold unrestrictedLargePrincipalSum principalDivisorCorrection
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [unrestrictedPairTerm_sector rows left right a b hrows hleft hright hray E hE i j k]
  have hn : 𝒩 (rows i) =
      𝒩 (sectorBadIdeal E)*𝒩 (goodSquarefreePart <| rows i) := by
    have hi := congrArg (fun I => 𝒩 I)
      <| sector_bad_good_product (rows i) (hrows i) E <| hE i
    simpa only [map_mul,Nat.cast_mul] using hi.symm
  rw [hn,sqrt_sector_scale M F _ _ hM hF hQp <| by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr fun h =>
      goodSquarefreePart_admissible (rows i) |>.1 <| Ideal.absNorm_eq_zero_iff.mp h]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : Z i < 𝒩 d
  · simp only [hd,ite_true,Complex.ofReal_div,Complex.ofReal_mul]
    ring
  · simp only [hd,ite_false,mul_zero]

end

variable {α : ℝ} (hexp : HasSieveExponent α) (hα : 1/2 ≤ α) (deltaLoss : ℝ) (hδ : 0 < deltaLoss)
  (ε : ℝ) (hε : 0 < ε) (B N M F T : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hF : 0 < F)
  (hT : 4 ≤ T) (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
  (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
  (hrows : ∀ i, Squarefree (rows i) ∧ B/2 ≤ 𝒩 (rows i) ∧ 𝒩 (rows i) ≤ B)
  (hleft : ∀ j, Admissible (left j) ∧ 𝒩 (left j) ≤ N)
  (hright : ∀ k, Admissible (right k) ∧ 𝒩 (right k) ≤ N)
  (hray : ∀ j k, columnRay (left j) = columnRay (right k)) (a : n → ℂ) (b : p → ℂ) (Z : m → ℝ)
  (hZ : ∀ i, T*(N*Real.sqrt (F/(M*𝒩 (rows i)))) ≤ Z i)
include hα hB hN hM hF hT hr hl hri hrows hleft hright hray hZ

theorem HasSieveExponent.large_principal_sector
    (E : fixedBadPrimes.powerset) (hE : ∀ i, badPrimeSector (rows i) = E) :
    ‖unrestrictedLargePrincipalSum rows left right a b M F Z‖ ≤
      smallPrincipalMajorant hexp deltaLoss hδ ε hε B N M F (1/2) a b := by
  classical
  cases isEmpty_or_nonempty m with
  | inl hempty =>
    let := hempty
    simp only [unrestrictedLargePrincipalSum,Finset.univ_eq_empty,Finset.sum_empty,norm_zero]
    exact smallPrincipalMajorant_nonneg hexp deltaLoss hδ ε hε B N M F (1/2) a b
      (by linarith) (by linarith) hM.le hF.le <| by norm_num
  | inr hnonempty =>
    let i₀ := Classical.choice hnonempty
    let Q : ℝ := Ideal.absNorm <| sectorBadIdeal E
    let good := fun i => goodSquarefreePart <| rows i
    let a' := fun j => a j*quadraticRow (left j) (idealGenerator <| sectorBadIdeal E)
    let b' := fun k => b k*quadraticRow (right k) (idealGenerator <| sectorBadIdeal E)
    have hQnz := sectorBadIdeal_ne_zero_of_row (rows i₀) (hrows i₀).1 E <| hE i₀
    have hQ : 1 ≤ Q := by
      dsimp only [Q]
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr fun h => hQnz <| Ideal.absNorm_eq_zero_iff.mp h)
    have hQp : 0 < Q := by linarith
    have hn (i : m) : 𝒩 (rows i) = Q*𝒩 (good i) := by
      have hi := congrArg (fun I => 𝒩 I)
        <| sector_bad_good_product (rows i) (hrows i).1 E <| hE i
      simpa only [map_mul,Nat.cast_mul] using hi.symm
    have hgr : Function.Injective good := fun i k h => hr <| goodSquarefreePart_injective_on_sector _ _ (hrows i).1 (hrows k).1
        (hE i |>.trans (hE k).symm) h
    have hg (i : m) : Admissible (good i) ∧ B/Q/2 ≤ 𝒩 (good i) ∧
        𝒩 (good i) ≤ B/Q := by
      refine ⟨goodSquarefreePart_admissible _, ?_, ?_⟩
      · rw [show B/Q/2 = B/2/Q by ring]
        apply div_le_iff₀ hQp |>.2
        have hx := hrows i |>.2.1
        rw [hn i] at hx
        nlinarith
      · exact le_div_iff₀ hQp |>.2 <| by simpa only [mul_comm] using hn i |>.symm.trans_le (hrows i).2.2
    have hBQ : 1 ≤ B/Q := by
      have hh : 1 ≤ 𝒩 (good i₀) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr fun h => hg i₀ |>.1.1 <| Ideal.absNorm_eq_zero_iff.mp h)
      exact hh.trans (hg i₀).2.2
    have hZg (i : m) : T*(N*Real.sqrt (F/(M*Q*𝒩 (good i)))) ≤ Z i := by
      simpa only [hn i,mul_assoc] using hZ i
    have hbnd := hexp.dual_large_principal_sum deltaLoss hδ ε hε (B/Q) N (M*Q) F T hBQ hN
      (by positivity) hF (by linarith) good left right hgr hl hri hg hleft hright a' b' Z hZg
    have hmajor : ‖principalDivisorCorrection good left right a' b' (M*Q/F)
        fun d i => Z i < 𝒩 d‖ ≤
      smallPrincipalMajorant hexp deltaLoss hδ ε hε (B/Q) N (M*Q) F (1/2) a' b' := by
      apply hbnd.trans
      have hlead : 4*(M*Q)/(F*T) ≤ M*Q/F := le_of_eq_of_le (by ring) <| mul_le_of_le_one_right (by positivity) <| div_le_one (by linarith : 0<T) |>.mpr hT
      have he := divisorEnergyFactor_nonneg ε hε N a' b'
      have hc := divisorExponentConstant_pos hexp deltaLoss hδ |>.le
      unfold smallPrincipalMajorant
      norm_num only [show (2:ℝ)*(1/2)=1 by norm_num,one_mul]
      gcongr
    have htr := unrestrictedLargePrincipalSum_sector rows left right a b M F Z hM hF
      (fun i => hrows i |>.1) (fun j => hleft j |>.1) (fun k => hright k |>.1) hray E hE hQnz
    change unrestrictedLargePrincipalSum rows left right a b M F Z =
      ((1/Q:ℝ):ℂ)*principalDivisorCorrection good left right a' b' (M*Q/F)
        (fun d i => Z i < 𝒩 d) at htr
    rw [htr,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/Q)]
    apply mul_le_mul_of_nonneg_left hmajor (by positivity) |>.trans
    apply smallPrincipalMajorant_bad_scale hexp hα deltaLoss hδ ε hε B N M F (1/2) Q a a' b b'
      (by linarith) (by linarith) hM hF (by norm_num) hQ
    · intro j
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) <| quadraticRow_norm_le_one _ _
    · intro k
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) <| quadraticRow_norm_le_one _ _

theorem HasSieveExponent.unrestricted_large_principal_sum :
    ‖unrestrictedLargePrincipalSum rows left right a b M F Z‖ ≤
      4*smallPrincipalMajorant hexp deltaLoss hδ ε hε B N M F (1/2) a b := by
  classical
  let σ := fun i => badPrimeSector <| rows i
  have hs : unrestrictedLargePrincipalSum rows left right a b M F Z =
      ∑ E : fixedBadPrimes.powerset, unrestrictedLargePrincipalSum
        (fun i : {i // σ i = E} => rows i.val) left right a b M F (fun i => Z i.val) := by
    unfold unrestrictedLargePrincipalSum
    exact Fintype.sum_fiberwise σ _ |>.symm
  have hb (E : fixedBadPrimes.powerset) :=
    hexp.large_principal_sector hα deltaLoss hδ ε hε B N M F T hB hN hM hF hT
      (fun i : {i // σ i = E} => rows i.val) left right (fun i k h => Subtype.ext <| hr h) hl hri
      (fun i => hrows i.val) hleft hright hray a b (fun i => Z i.val) (fun i => hZ i.val)
      E fun i => i.property
  rw [hs]
  apply norm_sum_le _ _ |>.trans
  exact le_of_le_of_eq (Finset.sum_le_sum fun E _ => hb E) <| by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe,fixedBadPrimes_powerset_card]
      norm_num

end
open ConcretePrimeRowBridge TruncatedPrincipalPoisson

lemma unrestrictedPairTerm_norm_le {m n p : Type}
    (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (a : n → ℂ) (b : p → ℂ) (i : m) (j : n) (k : p) :
    ‖unrestrictedPairTerm rows left right a b i j k‖ ≤ ‖a j‖*‖b k‖ := by
  classical
  unfold unrestrictedPairTerm
  split_ifs with hc
  · simp only [unrestrictedPairCharacter,norm_mul,norm_star]
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left
        (mul_le_mul (quadraticRow_norm_le_one _ _) (quadraticRow_norm_le_one _ _)
          (norm_nonneg _) <| by norm_num) <| by positivity) <| by ring
  · simp only [norm_zero]
    positivity

section
variable {m n : Type} [Fintype m] [Fintype n] (rows : m → Ideal O) (cols : n → Ideal O)
  (hr : Function.Injective rows) (hc : Function.Injective cols) (B N : ℝ) (hB : 1 ≤ B)
  (hN : 1 ≤ N) (hrows : ∀ i, rows i ≠ 0 ∧ 𝒩 (rows i) ≤ B)
  (hcols : ∀ j, cols j ≠ 0 ∧ 𝒩 (cols j) ≤ N) (a : n → ℂ) (E : ℝ) (hE : 0 ≤ E)
  (error : m → n → n → ℂ) (herr : ∀ i j k, ‖error i j k‖ ≤ E)
include hE herr

theorem unrestricted_pair_error_energy :
    ‖∑ i, ∑ j, ∑ k, unrestrictedPairTerm rows cols cols a a i j k * error i j k‖ ≤
      Fintype.card m * Fintype.card n * E * ∑ j, ‖a j‖ ^ 2 := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (‖a ·‖) fun _ => (1 : ℝ)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hs : (∑ j, ∑ k, ‖a j‖ * ‖a k‖ * E) = (∑ j, ‖a j‖) ^ 2 * E := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    ring
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ‖unrestrictedPairTerm rows cols cols a a i j k * error i j k‖ := by
      apply norm_sum_le _ _ |>.trans
      apply Finset.sum_le_sum
      intro i hi
      apply norm_sum_le _ _ |>.trans
      bound
    _ ≤ ∑ _i : m, ∑ j, ∑ k, ‖a j‖ * ‖a k‖ * E := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul (unrestrictedPairTerm_norm_le rows cols cols a a i j k) (herr i j k)
        (norm_nonneg _) <| by positivity
    _ = (Fintype.card m : ℝ) * ((∑ j, ‖a j‖) ^ 2 * E) := by
      simp [*]
    _ ≤ (Fintype.card m : ℝ) * ((∑ j, ‖a j‖ ^ 2) * Fintype.card n * E) := by gcongr
    _ = _ := by ring

include hr hc hB hN hrows hcols in
theorem unrestricted_pair_error_ideal_bound :
    ‖∑ i, ∑ j, ∑ k, unrestrictedPairTerm rows cols cols a a i j k * error i j k‖ ≤
      16384 * B * N * E * ∑ j, ‖a j‖ ^ 2 := by
  have hrc := finite_ideal_family_card_bound rows hr B hB (fun i => hrows i |>.1) fun i => hrows i |>.2
  have hcc := finite_ideal_family_card_bound cols hc N hN (fun j => hcols j |>.1) fun j => hcols j |>.2
  apply unrestricted_pair_error_energy rows cols a E hE error herr |>.trans
  calc
    _ ≤ 128 * B * (128 * N) * E * ∑ j, ‖a j‖ ^ 2 := by gcongr
    _ = _ := by ring

end
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def unrestrictedDualPrincipalErrorSum (rows : m → Ideal O) (cols : n → Ideal O) (a : n → ℂ)
    (W : 𝒮ℂ) (M F N T : ℝ) : ℂ :=
  ∑ i, ∑ j, ∑ k, unrestrictedPairTerm rows cols cols a a i j k *
    (((M / (Real.sqrt (𝒩 (cols j) * 𝒩 (cols k)) * F) : ℝ) : ℂ) *
      truncationError (fun P : primePool {cols j * cols k} => P.val) Finset.univ W
        (Real.sqrt <| F * 𝒩 (cols j) * 𝒩 (cols k) /
          (M * 𝒩 (rows i)))
        (N * Real.sqrt (F / (M * 𝒩 (rows i))) / T)
        (T * (N * Real.sqrt (F / (M * 𝒩 (rows i))))) (T ^ 4))

end OAI.CanonicalQuadraticSieve
