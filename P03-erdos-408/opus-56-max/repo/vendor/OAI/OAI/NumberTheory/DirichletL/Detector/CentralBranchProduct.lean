module

public import OAI.NumberTheory.DirichletL.PrimeRows.CentralExpansion

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeCentralBranchProduct

theorem three_branch_bound {N } (L R E)
    (A B T : Fin N→ℂ) (y p : Fin N→ℝ)
    (hL : 0≤L) (hR : 0≤R) (hE : 0≤E) (hy : ∀j,0≤y j) (hp : ∀j,1≤p j)
    (hA : ∀j,‖A j‖≤y j*p j) (hB : ∀j,‖B j‖≤y j*E)
    (hT : ∀J : Finset (Fin N),L* ∏j ∈ J,‖T j‖ ≤R* ∏j ∈ J,y j) :
    L*‖∏j : Fin N, (A j+B j+T j)‖≤R*(E+2)^N*(∏j : Fin N, y j)* ∏j : Fin N,p j := by
  have hpoint (j : Fin N) : ‖A j‖+‖B j‖ +y j≤y j*((E+2)*p j) := by
    have h := hp j
    have hm := mul_nonneg (hy j) (mul_nonneg (show 0≤E+1 by linarith) (show 0≤p j-1 by linarith))
    grind
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [norm_prod]
        apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
        intro j _
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hL
    _ ≤ _ := show L* ∏j : Fin N, ((fun j=>‖A j‖+‖B j‖) j+(fun j => ‖T j‖) j) ≤R* ∏j : Fin N, ((fun j=>‖A j‖+‖B j‖) j+y j) by
        rw [Finset.prod_add,Finset.prod_add,Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro J hJ
        calc
          _ = _ := by ring
          _ ≤ _ :=
            mul_le_mul_of_nonneg_left (hT _) (Finset.prod_nonneg (fun j _=>(fun j=>add_nonneg (norm_nonneg _) (norm_nonneg _)) j))
          _ = _ := by ring
    _ ≤ R* ∏j : Fin N, y j*((E+2)*p j) := by
      apply mul_le_mul_of_nonneg_left _ hR
      exact Finset.prod_le_prod₀ (fun j _=>add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (hy j)) (fun j _=>hpoint j)
    _ = _ := by simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin];ring
