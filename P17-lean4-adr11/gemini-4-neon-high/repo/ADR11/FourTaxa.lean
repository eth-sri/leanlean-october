module

public import ADR11.Computation.Toolkit
public import ADR11.SmallTrees

@[expose] public section

namespace ADR11

open Finset Real ADR11.Computation

private def qCode (a : ℕ) : List ℕ := unrootL 4 [1, 2, 4, 8, a, 15]

private theorem fourTaxa_aux (σ : SpeciesTree (Fin 4)) {H : Finset (Finset (Fin 4))}
    (hσ : σ.clusters = H) (T : BTree) (hwf : T.wfB 4 H = true) (htop : T.code = 15)
    {P₁ P₂ P₃ : List (ℚ × List (ℕ × ℕ))}
    (hc : certTargetsB 4 (T.unrootedL 4) [(qCode 3, P₁), (qCode 5, P₂), (qCode 9, P₃)] = true) :
    σ.unrootedDist id (treeOfClusters {{0, 1}}) = evalPoly σ.length P₁ ∧
    σ.unrootedDist id (treeOfClusters {{0, 2}}) = evalPoly σ.length P₂ ∧
    σ.unrootedDist id (treeOfClusters {{0, 3}}) = evalPoly σ.length P₃ :=
  ⟨unrootedDist_eq_of_certTargetsB σ hσ T hwf htop hc (t := qCode 3) (by simp) (by decide +kernel),
   unrootedDist_eq_of_certTargetsB σ hσ T hwf htop hc (t := qCode 5) (by simp) (by decide +kernel),
   unrootedDist_eq_of_certTargetsB σ hσ T hwf htop hc (t := qCode 9) (by simp) (by decide +kernel)⟩

theorem fourTaxa_balanced (σ : SpeciesTree (Fin 4)) (hσ : σ.clusters = balanced4) :
    σ.unrootedDist id (treeOfClusters {{0, 1}}) =
        1 - 2 / 3 * exp (-(σ.length {0, 1} + σ.length {2, 3})) ∧
    σ.unrootedDist id (treeOfClusters {{0, 2}}) =
        1 / 3 * exp (-(σ.length {0, 1} + σ.length {2, 3})) ∧
    σ.unrootedDist id (treeOfClusters {{0, 3}}) =
        1 / 3 * exp (-(σ.length {0, 1} + σ.length {2, 3})) := by
  have h := fourTaxa_aux σ hσ (.node 15 (.node 3 (.leaf 0) (.leaf 1)) (.node 12 (.leaf 2) (.leaf 3)))
    (by decide +kernel) rfl
    (P₁ := [(1, []), (-2 / 3, [(3, 1), (12, 1)])])
    (P₂ := [(1 / 3, [(3, 1), (12, 1)])])
    (P₃ := [(1 / 3, [(3, 1), (12, 1)])]) (by decide +kernel)
  have h3 : decC 4 3 = {0, 1} := by decide +kernel
  have h12 : decC 4 12 = {2, 3} := by decide +kernel
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h3, h12] at h
  refine ⟨?_, ?_, ?_⟩ <;> rw [neg_add, exp_add] <;> push_cast at h <;> linarith

theorem fourTaxa_caterpillar (σ : SpeciesTree (Fin 4)) (hσ : σ.clusters = caterpillar4) :
    σ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 - 2 / 3 * exp (-σ.length {0, 1}) ∧
    σ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 * exp (-σ.length {0, 1}) ∧
    σ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 * exp (-σ.length {0, 1}) := by
  have h := fourTaxa_aux σ hσ (.node 15 (.node 7 (.node 3 (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3))
    (by decide +kernel) rfl
    (P₁ := [(1, []), (-2 / 3, [(3, 1)])])
    (P₂ := [(1 / 3, [(3, 1)])])
    (P₃ := [(1 / 3, [(3, 1)])]) (by decide +kernel)
  have h3 : decC 4 3 = {0, 1} := by decide +kernel
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h3] at h
  refine ⟨?_, ?_, ?_⟩ <;> push_cast at h <;> linarith

end ADR11
