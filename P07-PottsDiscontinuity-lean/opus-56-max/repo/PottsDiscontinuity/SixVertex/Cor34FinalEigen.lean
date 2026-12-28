module

public import Mathlib
public import PottsDiscontinuity.BetheAnsatz.Regular
public import PottsDiscontinuity.BetheAnsatz.OneParticle
public import PottsDiscontinuity.SixVertex.Cor34FinalEquations

/-! # Corollary 3.4: apply the coordinate Bethe Ansatz on the block -/

@[expose] public section

open Matrix

namespace PottsDiscontinuity.SixVertex

/-- Restrict a full transfer-matrix eigenvector supported on particle number `n` to the
`n`-particle block. -/
theorem cor34_final_restrict_full_eigen {N n : ℕ} {c Δ : ℝ}
    {p : Fin n → ℝ} {μ : ℂ}
    (hfull : (transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ
        BetheAnsatz.betheVector Δ p =
      μ • BetheAnsatz.betheVector Δ p) :
    (transferBlock N c n).map (algebraMap ℝ ℂ) *ᵥ
        BetheAnsatz.blockWave Δ p =
      μ • BetheAnsatz.blockWave Δ p := by
  classical
  ext x
  have hx := congrFun hfull x.1
  simp only [Matrix.mulVec, dotProduct] at hx
  have hcompl :
      (∑ y : {y : Finset _ // y.card ≠ n},
        ((transferMatrix N c).map (algebraMap ℝ ℂ)) x.1 y.1 *
          BetheAnsatz.betheVector Δ p y.1) = 0 := by
    grind [Finset.sum_eq_zero, BetheAnsatz.betheVector_eq_zero]
  have hrestr :
      (∑ y : State N n,
        ((transferMatrix N c).map (algebraMap ℝ ℂ)) x.1 y.1 *
          BetheAnsatz.betheVector Δ p y.1) =
      ∑ y : State N n,
        ((transferBlock N c n).map (algebraMap ℝ ℂ)) x y *
          BetheAnsatz.blockWave Δ p y := by
    simp_all [transferBlock, BetheAnsatz.betheVector]
  rw [← (Fintype.sum_subtype_add_sum_subtype
      (fun y : Finset _ => y.card = n)
      _), hcompl, add_zero] at hx
  simp_all [BetheAnsatz.betheVector, Matrix.mulVec, dotProduct]

/-- On the even branch, a Theorem 2.3 root tuple gives the regular Theorem 3.1
eigenvector equation on the transfer block. -/
theorem cor34_final_even_block_eigen {N n : ℕ} {c Δ : ℝ}
    (hc : 2 < c) (hΔ : BetheAnsatz.anisotropy c = Δ)
    (p : Fin n → ℝ) (hp : p ∈ Bethe.S_n n) (hn : Even n)
    (hBE : Bethe.DiscreteBetheEquation Δ N n p) :
    (transferBlock N c n).map (algebraMap ℝ ℂ) *ᵥ
        BetheAnsatz.blockWave Δ p =
      BetheAnsatz.eigenvalueRegular c p • BetheAnsatz.blockWave Δ p := by
  have hBA : BetheAnsatz.BetheEquations N (BetheAnsatz.anisotropy c) p := by
    rw [hΔ]
    exact cor34_discreteBetheEquation_to_betheEquations p hBE
  subst hΔ
  refine cor34_final_restrict_full_eigen ?_
  obtain _ | _ | n := n
  · exact BetheAnsatz.betheAnsatz_zero N c p
  · exact absurd hn (by decide)
  · exact BetheAnsatz.betheAnsatz_regular hc p (fun j => hp.1 j) (fun j => cor34_even_S_n_roots_nonzero hp hn j) hBA

end PottsDiscontinuity.SixVertex
