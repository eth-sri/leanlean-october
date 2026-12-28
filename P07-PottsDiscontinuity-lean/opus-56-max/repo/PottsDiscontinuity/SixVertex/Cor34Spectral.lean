module

public import Mathlib
public import PottsDiscontinuity.AnalyticTools.Continuity
public import PottsDiscontinuity.SixVertex.BlockPerronFrobenius
public import PottsDiscontinuity.SixVertex.InfinityLimit

/-!
# Corollary 3.4: analytic spectral family

This file proves the analyticity of the concrete Perron root on the finite-anisotropy range and
records the normalized matrix family at infinite anisotropy.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology
open PottsDiscontinuity.PerronFrobenius

namespace PottsDiscontinuity.SixVertex

private theorem cor34_transferBlock_sqrt_entry {N n : ℕ} (x y : State N n) {Δ : ℝ}
    (hΔ : Δ < 1) :
    transferBlock N (Real.sqrt (2 - 2 * Δ)) n x y =
      if x = y then 2 else
        if Interlaced x.1 y.1 then (2 - 2 * Δ) ^ (x.1 \ y.1).card else 0 := by
  classical
  rw [transferBlock_apply, transferMatrix_apply]
  by_cases hxy : x = y
  · grind
  have hval : x.1 ≠ y.1 := by grind
  by_cases hi : Interlaced x.1 y.1
  · have hcard : (Finset.univ.filter fun i => Psi x.1 i ≠ Psi y.1 i).card =
        2 * (x.1 \ y.1).card := by
      simpa [arrowDistance] using arrowDistance_state x y
    grind [pow_mul]
  grind

private theorem cor34_transferBlock_entry_analyticAt {N n : ℕ} (x y : State N n)
    {Δ : ℝ} (hΔ : Δ < -1) :
    AnalyticAt ℝ (fun d => transferBlock N (Real.sqrt (2 - 2 * d)) n x y) Δ := by
  classical
  let P : ℝ → ℝ := fun d =>
    if x = y then 2 else
      if Interlaced x.1 y.1 then (2 - 2 * d) ^ (x.1 \ y.1).card else 0
  have hP : AnalyticAt ℝ P Δ := by
    by_cases hxy : x = y
    · simpa [P, hxy] using
        (by fun_prop)
    by_cases hi : Interlaced x.1 y.1
    · have hpow : AnalyticAt ℝ
          (fun d  => (2 - 2 * d) ^ (x.1 \ y.1).card) Δ := by
        fun_prop
      grind
    simpa [P, hi] using
      (by fun_prop)
  have hEq :
      (fun d => transferBlock N (Real.sqrt (2 - 2 * d)) n x y) =ᶠ[𝓝 Δ] P := by
    filter_upwards [Iio_mem_nhds (show Δ < 1 by linarith)] with d hd
    grind [cor34_transferBlock_sqrt_entry]
  exact hP.congr hEq.symm

/-- For every `n ≤ N` and `Δ < -1`, the Perron root of the transfer block is a simple
characteristic root. The proof uses primitivity of the block at `c = √(2 - 2Δ)`. -/
theorem cor34_transferBlock_pfRoot_simple {N n : ℕ} (hn : n ≤ N) {Δ : ℝ}
    (hΔ : Δ < -1) :
    (transferBlock N (Real.sqrt (2 - 2 * Δ)) n).charpoly.rootMultiplicity
      (pfRoot (transferBlock N (Real.sqrt (2 - 2 * Δ)) n)) = 1 := by
  grind [Real.sqrt_pos, transferBlock_perronFrobenius]

/-- The transfer-block Perron root is real-analytic at every `Δ < -1`, hence real-analytic on
the whole source interval `(-∞,-1)`. -/
theorem cor34_analyticAt_pfRoot_transferBlock {N n : ℕ} (hn : n ≤ N) {Δ : ℝ}
    (hΔ : Δ < -1) :
    AnalyticAt ℝ (fun d => pfRoot (transferBlock N (Real.sqrt (2 - 2 * d)) n)) Δ := by
  classical
  have : Nonempty _ := ⟨packed hn⟩
  let A : ℝ → Matrix _ _ ℝ := fun d =>
    transferBlock N (Real.sqrt (2 - 2 * d)) n
  have hHerm : ∀ d, (A d).IsHermitian := fun d => transferBlock_isHermitian n
  have hanalytic := AnalyticTools.analyticAt_pfRoot_of_simple (by
      intro i j
      exact cor34_transferBlock_entry_analyticAt i j hΔ) (hHerm Δ)
    (Filter.Eventually.of_forall hHerm) (by
      grind [pfRoot, cor34_transferBlock_pfRoot_simple])
  assumption

/-- Polynomial extension in ε = 1/Δ of the normalized transfer block. -/
noncomputable def cor34_normalizedTransferBlock (N n : ℕ) (ε : ℝ) :
    Matrix (State N n) (State N n) ℝ :=
  fun x y =>
    if x = y then 2 * (-ε / 2) ^ n
    else if Interlaced x.1 y.1 then
      (-ε / 2) ^ (n - (x.1 \ y.1).card) * (1 - ε) ^ (x.1 \ y.1).card
    else 0

private theorem cor34_state_sdiff_le {N n : ℕ} (x y : State N n) :
    (x.1 \ y.1).card ≤ n :=
  by grind

/-- The polynomial family has the infinity block as its value at zero. -/
theorem cor34_normalizedTransferBlock_zero (N n : ℕ) :
    cor34_normalizedTransferBlock N n 0 = infinityBlock N n := by
  classical
  ext x y
  by_cases hxy : x = y
  · by_cases hn0 : n = 0
    · simp_all [cor34_normalizedTransferBlock]
    simp_all [cor34_normalizedTransferBlock]
  by_cases hi : Interlaced x.1 y.1
  · let m := (x.1 \ y.1).card
    have hdis : m = n ↔ Disjoint x.1 y.1 := by
      constructor
      · intro hm
        apply (arrowDistance_eq_two_mul_iff x y).1
        grind [arrowDistance_state]
      intro hd
      have h := (arrowDistance_eq_two_mul_iff x y).2 hd
      grind [arrowDistance_state]
    by_cases hd : Disjoint x.1 y.1
    · simp [cor34_normalizedTransferBlock, infinityBlock, hxy, hd, m, (hdis.mpr hd)]
    have hmn  := lt_of_le_of_ne (cor34_state_sdiff_le x y) (by grind)
    simp_all [cor34_normalizedTransferBlock, infinityBlock, Nat.sub_ne_zero_of_lt]
  grind [cor34_normalizedTransferBlock, infinityBlock]

/-- Every matrix entry of the normalized family is analytic at every real ε. -/
theorem cor34_normalizedTransferBlock_entry_analyticAt {N n : ℕ} (x y : State N n)
    (ε : ℝ) :
    AnalyticAt ℝ (fun t => cor34_normalizedTransferBlock N n t x y) ε := by
  classical
  by_cases hxy : x = y
  · simp [cor34_normalizedTransferBlock, hxy]
    fun_prop
  by_cases hi : Interlaced x.1 y.1
  · simp [cor34_normalizedTransferBlock, hxy, hi]
    fun_prop
  simpa [cor34_normalizedTransferBlock, hxy, hi] using
    (by fun_prop)

/-- The normalized family is symmetric for every ε. -/
theorem cor34_normalizedTransferBlock_symm {N n : ℕ} (ε : ℝ)
    (x y : State N n) :
    cor34_normalizedTransferBlock N n ε x y =
      cor34_normalizedTransferBlock N n ε y x := by
  grind [cor34_normalizedTransferBlock, interlaced_comm]

/-- The normalized family is Hermitian for every ε. -/
theorem cor34_normalizedTransferBlock_isHermitian {N n : ℕ} (ε : ℝ) :
    (cor34_normalizedTransferBlock N n ε).IsHermitian := by
  ext x y
  simp_all [cor34_normalizedTransferBlock_symm]

/-- The power identity for a normalized off diagonal transfer entry. -/
private theorem cor34_normalized_power_identity {n m : ℕ} (hm : m ≤ n)
    {ε : ℝ} (hε : ε < 0) :
    (-ε / 2) ^ (n - m) * (1 - ε) ^ m =
      ((-2 / ε) ^ n)⁻¹ * (2 - 2 / ε) ^ m := by
  let q : ℝ := -2 / ε
  have hεne  := hε.ne
  have hq : q ≠ 0 := by
    grind
  have hqinv : q⁻¹ = -ε / 2 := by
    grind
  have hbase : 2 - 2 / ε = q * (1 - ε) := by
    grind
  have hn : n = m + (n - m) := by omega
  have hqpow : q ^ n = q ^ m * q ^ (n - m) := by
    grind
  calc
    (-ε / 2) ^ (n - m) * (1 - ε) ^ m =
        (q⁻¹) ^ (n - m) * (1 - ε) ^ m := by grind
    _ = (q ^ (n - m))⁻¹ * (1 - ε) ^ m := by simp
    _ = (q ^ n)⁻¹ * (q ^ m * (1 - ε) ^ m) := by
      rw [hqpow]
      field_simp
    _ = (q ^ n)⁻¹ * (2 - 2 / ε) ^ m := by grind [mul_pow]
    _ = ((-2 / ε) ^ n)⁻¹ * (2 - 2 / ε) ^ m := by rfl

/-- For ε < 0, the polynomial matrix is exactly the transfer block divided by
(-2/ε)^n, that is, by (-2Δ)^n with Δ = 1/ε. -/
theorem cor34_normalizedTransferBlock_eq_scaled_transferBlock {N n : ℕ} (ε : ℝ)
    (hε : ε < 0) :
    cor34_normalizedTransferBlock N n ε =
      ((-2 / ε) ^ n)⁻¹ •
        transferBlock N (Real.sqrt (2 - 2 / ε)) n := by
  classical
  ext x y
  by_cases hxy : x = y
  · have hqinv : ((-2 / ε)⁻¹) = -ε / 2 := by
      grind
    grind [inv_pow, cor34_normalizedTransferBlock, Matrix.smul_apply, smul_eq_mul, transferBlock_apply_self]
  have hval : x.1 ≠ y.1 := by grind
  by_cases hi : Interlaced x.1 y.1
  · have hmle  := cor34_state_sdiff_le x y
    have hdelta : 1 / ε < 1 := by
      have hinv  := one_div_neg.mpr hε
      linarith
    grind [cor34_transferBlock_sqrt_entry, cor34_normalizedTransferBlock, Matrix.smul_apply, smul_eq_mul, cor34_normalized_power_identity]
  simp_all [cor34_normalizedTransferBlock, transferBlock_apply, transferMatrix_apply]

/-- Multiplication of a Hermitian matrix by a nonnegative real scales its largest spectral
value by the same factor. -/
private theorem cor34_pfRoot_smul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hA : A.IsHermitian) :
    pfRoot (q • A) = q * pfRoot A := by
  have hspec : (spectrum ℝ A).Nonempty := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.range_nonempty _
  change sSup _ = q * sSup _
  simp_all [spectrum.smul_eq_smul, Real.sSup_smul_of_nonneg]

/-- The normalized Perron root agrees exactly with the polynomial-family Perron root for
ε < 0. -/
theorem cor34_pfRoot_normalizedTransferBlock_eq {N n : ℕ} (hn : n ≤ N)
    {ε : ℝ} (hε : ε < 0) :
    pfRoot (cor34_normalizedTransferBlock N n ε) =
      pfRoot (transferBlock N (Real.sqrt (2 - 2 / ε)) n) / (-2 / ε) ^ n := by
  classical
  have : Nonempty _ := ⟨packed hn⟩
  have hbase : 0 < (-2 / ε) := by
    rw [show (-2) / ε = 2 / (-ε) by field_simp ]
    simp_all
  have hq : 0 ≤ ((-2 / ε) ^ n)⁻¹ :=
    by positivity
  grind [cor34_normalizedTransferBlock_eq_scaled_transferBlock, cor34_pfRoot_smul_nonneg, transferBlock_isHermitian]

end PottsDiscontinuity.SixVertex
