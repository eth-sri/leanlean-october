module

public import Erdos821.S2.MemoryHistory

/-! Cardinal accounting for old indices, stores and original ghost births. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem zeroBirthBatch_card {g : P.Group} {b } (p : Fin b → P.Prime g) :
    (zeroBirthBatch p).card = b := by
  simp [zeroBirthBatch]

theorem ghostChoiceValid_memory_card {M } {s t : P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) (g) :
    (t.2.2 g).card = (s.2.2 g).card - (c.1 g).card + (c.2.1 g).val := by
  have he := congrArg Multiset.card (hc g).2
  simp only [Multiset.card_add, deleteMemoryIndices_card, zeroBirthBatch_card] at he
  exact he.symm

/-- A generic finite recurrence accounts for each ghost increment exactly once. -/
theorem finite_growth_bound (n C : ℕ) (before after births : Fin (n + 1) → ℕ)
    (hzero : before 0 = 0)
    (hghost : ∀ i, after i ≤ before i + births i)
    (hedge : ∀ i : Fin n, before i.succ ≤ after i.castSucc + C) :
    ∀ i, before i ≤ (∑ j : Fin (n + 1), if j.val < i.val then births j else 0) + i.val * C ∧
      after i ≤ (∑ j : Fin (n + 1), if j.val ≤ i.val then births j else 0) + i.val * C := by
  have prefix_step (i : Fin (n + 1)) :
      (∑ j : Fin (n + 1), if j.val ≤ i.val then births j else 0) =
        (∑ j : Fin (n + 1), if j.val < i.val then births j else 0) + births i := by
    calc
      _ = ∑ j : Fin (n + 1), ((if j.val < i.val then births j else 0) +
          if j = i then births i else 0) := by
        grind
      _ = _ := by simp [Finset.sum_add_distrib]
  intro i
  induction i using Fin.induction with
  | zero =>
      grind
  | succ i ih =>
      have hp : (∑ j : Fin (n + 1), if j.val < i.succ.val then births j else 0) =
          ∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then births j else 0 := by
        simp
      have hb : before i.succ ≤
          (∑ j : Fin (n + 1), if j.val < i.succ.val then births j else 0) + i.succ.val * C := by
        calc
          _ ≤ _ := hedge i
          _ ≤ _ := Nat.add_le_add_right ih.2 C
          _ = _ := by
            grind
      grind

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

/-- Even the coarser bound M stores per edge is enough for the memory tail:
M is fixed before x tends to infinity. -/
theorem size_le_births_stores (hH : H.Valid) (i) :
    P.memorySize (H.before i) ≤ H.totalGhostBirths + i.val * ((J + F.ell) * Fintype.card P.BigGroup) ∧
    P.memorySize (H.after i) ≤ H.totalGhostBirths + i.val * ((J + F.ell) * Fintype.card P.BigGroup) := by
  have hg (i : Fin (n + 1)) := show P.memorySize (H.after i) ≤ P.memorySize (H.before i) + ghostBirthCount (H.ghost i) by
      simp only [PrimeGroups.memorySize, ghostBirthCount, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro g _
      have he := ghostChoiceValid_memory_card (H.ghost i) ((hH.2.2.1 i).2.2) g
      omega
  have he (i : Fin n) := show P.memorySize (H.before i.succ) ≤ P.memorySize (H.after i.castSucc) + (J + F.ell) * Fintype.card P.BigGroup by
      simp only [PrimeGroups.memorySize]
      calc
        _ ≤ ∑ g : P.BigGroup, (((H.after i.castSucc).2.2 g).card + (J + F.ell)) := by
          apply Finset.sum_le_sum
          intro g _
          have he := (rawEdgeValid_memory_card A (A.pattern (H.edge i).2.2.1) (edgeForward i)
                (H.edge i).2.2.2.1 (permuteActive (H.edge i).1 (H.after i.castSucc)) (permuteActive (H.edge i).2.1 (H.before i.succ)) (H.edge i).2.2.2.2 (hH.2.2.2 i).1) g
          simp only [permuteActive] at he
          have hstore := Finset.card_le_univ ((H.edge i).2.2.2.2.1 g)
          simp only [Fintype.card_fin] at hstore
          omega
        _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
  have hr := finite_growth_bound n _
    _ _
    _ (by simp [PrimeGroups.memorySize, hH.1]) hg he i
  constructor
  · apply hr.1.trans
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    grind
  · apply hr.2.trans
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    grind

variable (B : ℕ)

theorem ghostBatch_le (hH : H.Truncated B) (i) (g) :
    ((H.ghost i).2.1 g).val ≤ B := by
  have hg : ((H.after i).2.2 g).card ≤ P.memorySize (H.after i) := by
    unfold PrimeGroups.memorySize
    exact Finset.single_le_sum (f := fun h => ((H.after i).2.2 h).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  have hsize := (hH i).2
  omega

/-- Every path omitted by a cutoff needs a corresponding number of original
 ghost births, beyond the fixed total capacity of stores. -/
theorem tail_requires_births (hH : H.Valid) (htail : ¬ H.Truncated B) :
    B < H.totalGhostBirths + n * ((J + F.ell) * Fintype.card P.BigGroup) := by
  by_contra h
  apply htail
  intro i
  have hc := Nat.mul_le_mul_right ((J + F.ell) * Fintype.card P.BigGroup) (show i.val ≤ n by omega)
  have hg := H.size_le_births_stores hH i
  omega
