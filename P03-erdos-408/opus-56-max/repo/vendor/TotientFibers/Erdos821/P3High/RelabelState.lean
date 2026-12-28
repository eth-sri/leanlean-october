module

public import Erdos821.P3High.HistoryPath
public import Erdos821.P3High.Relabel

/-! Replacing one big active label of a memory state, and its effect on tilted products. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding permuteActive

open Erdos821.S2Core

variable {P : PrimeGroups}

section
variable {M : ℕ}

/-- Replace the label of big group `g` at slot `h`. -/
def relabelLabels (a : P.Labels M) (g : P.BigGroup) (h : Fin M) (p : P.Prime g.val) :
    P.Labels M :=
  Function.update a g.val (Function.update (a g.val) h p)

def relabelState (g : P.BigGroup) (h : Fin M) (p : P.Prime g.val)
    (t : P.MemoryState M) : P.MemoryState M :=
  (t.1, relabelLabels t.2.1 g h p, t.2.2)

section
variable (a : P.Labels M) (g : P.BigGroup) (h : Fin M)

section
variable (p : P.Prime g.val)

theorem relabelLabels_self : relabelLabels a g h p g.val h = p := by
  simp [relabelLabels]

theorem relabelLabels_ne_group (g') (hg : g' ≠ g.val) :
    relabelLabels a g h p g' = a g' := by
  simp [relabelLabels, Function.update_of_ne hg]

theorem relabelLabels_ne_slot (i) (hi : i ≠ h) :
    relabelLabels a g h p g.val i = a g.val i := by
  simp [relabelLabels, Function.update_of_ne hi]

/-- Away from the replaced big slot every label is unchanged. -/
theorem relabelLabels_of_ne (g') (i) (hx : (g', i) ≠ (g, h)) :
    relabelLabels a g h p g'.val i = a g'.val i := by
  by_cases hg : g' = g
  · grind [relabelLabels_ne_slot]
  · rw [relabelLabels_ne_group a g h p g'.val (by grind)]

theorem relabelLabels_relabel (q) :
    relabelLabels (relabelLabels a g h q) g h p = relabelLabels a g h p := by
  grind [relabelLabels_self, relabelLabels_ne_slot, relabelLabels_ne_group]

end

theorem relabelLabels_eq_self :
    relabelLabels a g h (a g.val h) = a := by
  grind [relabelLabels_self, relabelLabels_ne_slot, relabelLabels_ne_group]

end

section
variable (g : P.BigGroup) (h : Fin M)

theorem relabelState_relabel (p q)
    (t) :
    relabelState g h p (relabelState g h q t) = relabelState g h p t := by
  simp only [relabelState, relabelLabels_relabel]

theorem relabelState_eq_self (t) :
    relabelState g h (t.2.1 g.val h) t = t := by
  simp only [relabelState, relabelLabels_eq_self]

end

theorem memoryWeight_relabelState (v) (g) (h : Fin M)
    (p) (t) :
    P.memoryWeight v (relabelState g h p t) = P.memoryWeight v t := rfl

/-- Relabelling on the bounded state type. -/
def relabelB {B } (g : P.BigGroup) (h : Fin M) (p : P.Prime g.val)
    (t : BoundedMemoryState P M B) : BoundedMemoryState P M B :=
  ⟨relabelState g h p t.val, t.property⟩

/-- Relabelling commutes with the endpoint permutation, moving the slot. -/
theorem permuteActive_relabel (τ : P.Permutations M) (g : P.BigGroup) (h : Fin M)
    (p : P.Prime g.val) (t : P.MemoryState M) :
    permuteActive τ (relabelState g (τ g.val h) p t) =
      relabelState g h p (permuteActive τ t) := by
  simp only [permuteActive, relabelState, Prod.mk.injEq, true_and, and_true]
  funext g' i
  show relabelLabels t.2.1 g (τ g.val h) p g' (τ g' i) = relabelLabels (P.act τ t.2.1) g h p g' i
  by_cases hg : g' = g.val
  · subst hg
    by_cases hi : i = h
    · subst hi
      simp only [relabelLabels_self]
    · rw [relabelLabels_ne_slot _ g _ p _ (fun he => hi ((τ g.val).injective he)), relabelLabels_ne_slot _ g h p i hi]
      rfl
  · rw [relabelLabels_ne_group _ g _ p g' hg, relabelLabels_ne_group _ g h p g' hg]
    rfl

end

theorem prod_update_mul {ι } [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (x) (a) :
    (∏ y, Function.update f x a y) * f x = (∏ y, f y) * a := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ x),
    Finset.prod_eq_mul_prod_sdiff_singleton x f (fun hx => (hx (Finset.mem_univ x)).elim)]
  ring
