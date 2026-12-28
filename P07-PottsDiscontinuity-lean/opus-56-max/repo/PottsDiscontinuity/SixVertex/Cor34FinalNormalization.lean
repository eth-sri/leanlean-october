module

public import Mathlib
public import PottsDiscontinuity.SixVertex.Cor34BethePF
public import PottsDiscontinuity.SixVertex.Cor34FinalEigen

/-! # Corollary 3.4: normalize Theorem 3.1 for the infinite-anisotropy branch -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace PottsDiscontinuity.SixVertex

private theorem cor34_final_normalizedTransferBlock_scale {N n : ℕ} {ε : ℝ}
    (hε : ε < 0) :
    cor34_normalizedTransferBlock N n ε =
      (-ε / 2) ^ n • transferBlock N (Real.sqrt (2 - 2 / ε)) n := by
  rw [cor34_normalizedTransferBlock_eq_scaled_transferBlock ε hε]
  have hbase : ((-2 / ε)⁻¹) = -ε / 2 := by
    grind
  grind [inv_pow]

private theorem cor34_final_normalizedBlockWave_scale {N n : ℕ} {ε : ℝ}
    (hε : ε < 0) (p : Fin n → ℝ) :
    cor34_normalizedBlockWave (N := N) ε p =
      (((-ε / 2 : ℝ) : ℂ) ^ cor34_pairCount n) •
        BetheAnsatz.blockWave (N := N) (1 / ε) p := by
  funext x
  change cor34_normalizedCoordinate ε p _ = _
  rw [cor34_normalizedCoordinate_eq_scaled_coordinateWave ε p
    _ hε.ne]
  rfl

theorem cor34_final_normalizedRegularEigenvalue_scale {n : ℕ} {ε : ℝ}
    (hε : ε < 0) (p : Fin n → ℝ) :
    cor34_normalizedRegularEigenvalue ε p =
      ((-ε / 2 : ℝ) ^ n) *
        BetheAnsatz.eigenvalueRegular (Real.sqrt (2 - 2 / ε)) p := by
  let q : ℂ := (-ε / 2 : ℝ)
  let c : ℝ := Real.sqrt (2 - 2 / ε)
  have hroot : c ^ 2 = 2 - 2 / ε := by
    have hrec : 2 / ε < 0 := div_neg_of_pos_of_neg (by norm_num) hε
    grind
  have hcoeff : q * c ^ 2 = (1 - ε : ℝ) := by
    dsimp [q]
    exact_mod_cast (by
        grind)
  have hL (j : Fin n) :
      cor34_normalizedL ε (p j) = q * BetheAnsatz.L c (BetheAnsatz.z (p j)) := by
    grind [cor34_normalizedL, BetheAnsatz.L]
  have hM (j : Fin n) :
      cor34_normalizedM ε (p j) = q * BetheAnsatz.M c (BetheAnsatz.z (p j)) := by
    grind [cor34_normalizedM, BetheAnsatz.M]
  have hprodL :
      (∏ j : Fin n, cor34_normalizedL ε (p j)) =
        q ^ n * ∏ j : Fin n, BetheAnsatz.L c (BetheAnsatz.z (p j)) := by
    simp_all [Finset.prod_mul_distrib]
  have hprodM :
      (∏ j : Fin n, cor34_normalizedM ε (p j)) =
        q ^ n * ∏ j : Fin n, BetheAnsatz.M c (BetheAnsatz.z (p j)) := by
    simp_all [Finset.prod_mul_distrib]
  grind [cor34_normalizedRegularEigenvalue, BetheAnsatz.eigenvalueRegular]

private theorem cor34_final_scale_eigen_equation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {v : ι → ℂ} {μ a b : ℂ}
    (hEig : A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) :
    (a • A.map (algebraMap ℝ ℂ)) *ᵥ (b • v) = (a * μ) • (b • v) := by
  ext i
  have hi := congrFun hEig i
  have hi' : (∑ j, (A i j) * v j) = μ * v i := by
    assumption
  calc
    (∑ j, (a * A i j) * (b * v j)) =
        a * b * ∑ j, A i j * v j := by
          grind [Finset.mul_sum]
    _ = a * b * (μ * v i) := by grind
    _ = (a * μ) * (b * v i) := by ring

/-- The normalized even-branch coordinate wave satisfies the normalized block eigen-equation
at every physical parameter. -/
theorem cor34_final_even_normalized_eigen {N n : ℕ} {ε : ℝ}
    (hε : ε < 0) (hInv : 1 / ε < -1)
    (p : Fin n → ℝ) (hp : p ∈ Bethe.S_n n) (hn : Even n)
    (hBE : Bethe.DiscreteBetheEquation (1 / ε) N n p) :
    (cor34_normalizedTransferBlock N n ε).map (algebraMap ℝ ℂ) *ᵥ
        cor34_normalizedBlockWave ε p =
      cor34_normalizedRegularEigenvalue ε p • cor34_normalizedBlockWave ε p := by
  let c : ℝ := Real.sqrt (2 - 2 / ε)
  have hcSq : c ^ 2 = 2 - 2 / ε := by
    grind
  have hc : 2 < c := by
    have hconv : 2 / ε = 2 * (1 / ε) := by ring
    have hparam : 4 < 2 - 2 / ε := by linarith
    have hcpos : 0 < c := by positivity
    nlinarith 
  have hraw := cor34_final_even_block_eigen hc (by
      grind [BetheAnsatz.anisotropy]) p hp hn hBE
  have hmatrixC :
      (cor34_normalizedTransferBlock N n ε).map (algebraMap ℝ ℂ) =
        (((-ε / 2 : ℝ) : ℂ) ^ n) •
          (transferBlock N c n).map (algebraMap ℝ ℂ) := by
    rw [(cor34_final_normalizedTransferBlock_scale   hε)]
    ext x y
    simp [c]
  grind [cor34_final_normalizedBlockWave_scale, cor34_final_normalizedRegularEigenvalue_scale, cor34_final_scale_eigen_equation]

end PottsDiscontinuity.SixVertex
