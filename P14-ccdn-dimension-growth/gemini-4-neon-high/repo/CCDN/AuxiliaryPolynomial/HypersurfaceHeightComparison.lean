/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.HypersurfaceHeightDeterminant
import CCDN.Determinant.HomogeneousDeterminantComparison

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma hypersurface_homogeneous_rank_pos {n d M s : ℕ} (hd : 0 < d) (hdM : d ≤ M)
    (hr : s + (n + 2 + (M - d)).choose (M - d) = (n + 2 + M).choose M) : 0 < s := by
  rw [← Nat.choose_symm_add (a := n + 2) (b := M - d), ← Nat.choose_symm_add (a := n + 2) (b := M)] at hr
  have hmon := Nat.choose_le_choose (n + 2) (show n + 2 + (M - d) ≤ n + 1 + M by omega)
  have hpascal : (n + 2 + M).choose (n + 2) = (n + 1 + M).choose (n + 1) + (n + 1 + M).choose (n + 2) := by
    convert Nat.choose_succ_succ' (n + 1 + M) (n + 1) using 1; congr 1; omega
  have hp : 0 < (n + 1 + M).choose (n + 1) := Nat.choose_pos (by omega)
  omega

theorem hypersurface_no_auxiliary_height_comparison
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n d M t : ℕ}
    (order : MonomialOrder (Fin (n + 3))) (f : MvPolynomial (Fin (n + 3)) ℤ)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (hdM : d ≤ M)
    (hir : Irreducible (map (Int.castRingHom K) f))
    (H : ℝ) (hH : 1 ≤ H) (hcoeff : CoefficientHeightLE f H)
    {B : ℝ} {z : Fin t → IntPoint (n + 3)} (hzB : IsPrimitiveBoxZeroFamily f B z)
    (hrel : ∀ g : MvPolynomial (Fin (n + 3)) ℤ, g.IsHomogeneous M →
      (∀ i, eval (z i) g = 0) → f ∣ g) :
    ∃ s : ℕ, 0 < s ∧ s + (n + 2 + (M - d)).choose (M - d) = (n + 2 + M).choose M ∧
      ((n + 1).factorial : ℝ) ^ (1 / (n + 1 : ℝ)) / (n + 2 : ℝ) *
        (s : ℝ) ^ (1 + 1 / (n + 1 : ℝ)) *
          (Real.log s - (n + 1 : ℝ) * (4 * Real.log d + Real.log (1 + Real.log H / (d : ℝ) ^ 2)) -
            hypersurfaceHeightDeterminantError n) ≤
        Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log ((n + 2 + M).choose M) +
          s * M * Real.log B - (((n + 2 + M).choose M : ℝ) - s) *
            Real.log |((order.leadingCoeff f : ℤ) : ℝ)| := by
  obtain ⟨s, a, _, _, hr, hi, hupper⟩ :=
    homogeneous_no_auxiliary_box_comparison order f hf (fun h => hir.ne_zero (by rw [h, map_zero]))
      hdM z hzB.eval_eq_zero hzB.one_le_radius hzB.abs_le hrel
  have hs := hypersurface_homogeneous_rank_pos hd hdM hr
  let F := fun j => (monomial (homogeneousMonomials (n + 2) M j) 1 : MvPolynomial (Fin (n + 3)) ℤ)
  have he : (Matrix.of fun i j => eval ((z ∘ a) i) (F j)) =
      evaluationMatrix (homogeneousMonomials (n + 2) M) (z ∘ a) := by
    ext i j; simp [F, evaluationMatrix, eval_monomial]
  exact ⟨s, hs, hr, (he ▸ hypersurface_determinant_log_lower_height (z := z ∘ a) hs f hf hd hir H hH hcoeff
    ⟨fun j => isHomogeneous_monomial _ (homogeneousMonomials_degree (n + 2) M j),
      fun i => hzB.primitive (a i), fun i => hzB.eval_eq_zero (a i), he.symm ▸ hi⟩).trans hupper⟩

end
end CCDN
