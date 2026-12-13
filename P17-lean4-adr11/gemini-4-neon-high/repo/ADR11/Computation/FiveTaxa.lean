module

public import ADR11.Computation.Toolkit
public import ADR11.SmallTrees

@[expose] public section

namespace ADR11.Computation

open Finset

private def T5code : ℕ → List ℕ
  | 0 => []
  | i + 1 => match t5List[i]? with
    | some (a, b, c) => unrootL 5 [1, 2, 4, 8, 16, 2 ^ a.val + 2 ^ b.val, 2 ^ a.val + 2 ^ b.val + 2 ^ c.val, 31]
    | none => []

private theorem decF_T5code : ∀ i ∈ Icc 1 15, decF 5 (T5code i) = T5 i := by decide +kernel

private theorem u_eq_evalPoly (σ : SpeciesTree (Fin 5)) {H : Finset (Finset (Fin 5))}
    (hσ : σ.clusters = H) (T : BTree) (hwf : T.wfB 5 H = true) (htop : T.code = 31)
    (P : ℕ → List (ℚ × List (ℕ × ℕ)))
    (hc : certTargetsB 5 (T.unrootedL 5) ((List.range' 1 15).map fun i => (T5code i, P i)) = true)
    {i : ℕ} (hi : i ∈ Icc 1 15) : u σ i = evalPoly σ.length (P i) :=
  unrootedDist_eq_of_certTargetsB σ hσ T hwf htop hc
    (List.mem_map.2 ⟨i, List.mem_range'_1.2 (by rw [mem_Icc] at hi; omega), rfl⟩) (decF_T5code i hi)

theorem decC_5 : decC 5 3 = {0, 1} ∧ decC 5 7 = {0, 1, 2} ∧ decC 5 15 = {0, 1, 2, 3} ∧
    decC 5 24 = {3, 4} ∧ decC 5 27 = {0, 1, 3, 4} := by decide +kernel

private def bal5Shape : BTree :=
  .node 31 (.node 7 (.node 3 (.leaf 0) (.leaf 1)) (.leaf 2)) (.node 24 (.leaf 3) (.leaf 4))

private def cat5Shape : BTree :=
  .node 31 (.node 15 (.node 7 (.node 3 (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)) (.leaf 4)

private def pseudo5Shape : BTree :=
  .node 31 (.node 27 (.node 3 (.leaf 0) (.leaf 1)) (.node 24 (.leaf 3) (.leaf 4))) (.leaf 2)

def bal5M : List (List (ℕ × ℕ)) :=
  [[], [(3, 1)], [(7, 1), (24, 1)], [(3, 1), (7, 1), (24, 1)], [(3, 1), (7, 3), (24, 1)]]

def cat5M : List (List (ℕ × ℕ)) :=
  [[], [(3, 1)], [(7, 1)], [(3, 1), (7, 1)], [(3, 1), (7, 3)], [(3, 1), (7, 3), (15, 6)]]

def pse5M : List (List (ℕ × ℕ)) :=
  [[], [(3, 1)], [(24, 1)], [(3, 1), (24, 1)], [(3, 1), (24, 1), (27, 6)]]

def bal5C : ℕ → List ℚ
  | 1 => [1, -2/3, -2/3, 1/3, 1/15]
  | 2 | 3 => [0, 0, 1/3, -1/6, -1/10]
  | 4 | 13 => [0, 1/3, 0, -1/3, 1/15]
  | 5 | 6 | 9 | 12 => [0, 0, 0, 1/6, -1/10]
  | _ => [0, 0, 0, 0, 1/15]

def cat5C : ℕ → List ℚ
  | 1 => [1, -2/3, -2/3, 1/3, 1/18, 1/90]
  | 2 => [0, 0, 1/3, -1/6, -1/9, 1/90]
  | 3 => [0, 0, 1/3, -1/6, -1/18, -2/45]
  | 4 | 13 => [0, 1/3, 0, -1/3, 1/18, 1/90]
  | 5 | 12 => [0, 0, 0, 1/6, -1/9, 1/90]
  | 6 | 9 => [0, 0, 0, 1/6, -1/18, -2/45]
  | _ => [0, 0, 0, 0, 1/18, 1/90]

def pse5C : ℕ → List ℚ
  | 1 => [1, -2/3, -2/3, 4/9, -2/45]
  | 2 | 3 => [0, 0, 1/3, -5/18, 1/90]
  | 4 | 13 => [0, 1/3, 0, -5/18, 1/90]
  | 8 | 11 => [0, 0, 0, 1/9, -2/45]
  | _ => [0, 0, 0, 1/18, 1/90]

theorem u_bal5 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = balanced5) {i : ℕ}
    (hi : i ∈ Icc 1 15) : u σ i = evalPoly σ.length ((bal5C i).zip bal5M) :=
  u_eq_evalPoly σ hσ bal5Shape (by decide +kernel) rfl (fun i => (bal5C i).zip bal5M) (by decide +kernel) hi

theorem u_cat5 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) {i : ℕ}
    (hi : i ∈ Icc 1 15) : u σ i = evalPoly σ.length ((cat5C i).zip cat5M) :=
  u_eq_evalPoly σ hσ cat5Shape (by decide +kernel) rfl (fun i => (cat5C i).zip cat5M) (by decide +kernel) hi

theorem u_pseudo5 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = pseudocaterpillar5) {i : ℕ}
    (hi : i ∈ Icc 1 15) : u σ i = evalPoly σ.length ((pse5C i).zip pse5M) :=
  u_eq_evalPoly σ hσ pseudo5Shape (by decide +kernel) rfl (fun i => (pse5C i).zip pse5M) (by decide +kernel) hi

end ADR11.Computation
