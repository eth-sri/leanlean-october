module
public import ADR11.Engine
public import Mathlib.Data.Fintype.Perm

/-! Binary plans for four labels and for the seven rootings of ab|c|de. -/
@[expose] public section
namespace ADR11
open Finset Plan

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

local infixl:67 " ⋈ " => Plan.join

namespace Four
abbrev A := Fin 4

def group (a b c d : A) : Finset (Plan A) :=
  let l := tip a ⋈ tip b
  let r := tip c ⋈ tip d
  {l ⋈ r,l ⋈ tip c ⋈ tip d,l ⋈ tip d ⋈ tip c,r ⋈ tip a ⋈ tip b,r ⋈ tip b ⋈ tip a}

def plans := group 0 1 2 3 ∪ group 0 2 1 3 ∪ group 0 3 1 2

def side (i : Fin 3) : Finset A := {0,i.succ}

scoped notation "U[" a "," b "," c "]" =>
  {{0,a},{b,c},{0},{1},{2},{3},{1,2,3},{0,2,3},{0,1,3},{0,1,2}}

def Q : Fin 3 → Family A := ![U[1,2,3],U[2,1,3],U[3,1,2]]

def factors (i : Fin 3) : Key A := {side i,(side i)ᶜ}

def formula (i : Fin 3) : Poly A :=
  {(0,1),(factors i,-1),(factors 0 + factors 1 + factors 2,1/3)}

theorem data : ∀ t ∈ plans, t.check ∧
    (∀ i, t.pack (t.mark (· = Q i)) = t.pack (formula i)) ∧
    ∀ a ∈ t.run, ∃ i, unroot a.2.2.2 = Q i := by decide +kernel

end Four

namespace Five
abbrev A := Fin 5

def group (a b d e : A) : Finset (Plan A) :=
  let t := tip a ⋈ tip b ⋈ tip 2
  {t ⋈ tip d ⋈ tip e,t ⋈ tip e ⋈ tip d,t ⋈ (tip d ⋈ tip e)}

def plans := insert (tip 0 ⋈ tip 1 ⋈ (tip 3 ⋈ tip 4) ⋈ tip 2) (group 0 1 3 4 ∪ group 3 4 0 1)

def ab : Finset A := {0,1}
def de : Finset A := {3,4}

def candidates : Family A := {ab,abᶜ,de,deᶜ} ∪ univ.image fun i : A => {i}ᶜ

/-!
Two disjoint pairs in a five-set form a quartet after deleting one label.
The graph on pairs defined by this relation has an odd cycle through
each vertex. The possible families of species pairs, up to relabelling,
are subsets of {ab,de}.
-/
def pairs : Family A := univ.filter fun B => #B = 2

def joined (a b : Finset A) := ∃ i : A, i ∉ a ∧ i ∉ b ∧ insert i a = bᶜ ∧ insert i b = aᶜ ∧
    (tr (skip i) a)ᶜ = tr (skip i) b ∧ #(tr (skip i) a) = 2

theorem cycle : ∀ a ∈ pairs, ∃ b ∈ pairs, joined a b ∧ ∃ c ∈ pairs, joined b c ∧
    ∃ d ∈ pairs, joined c d ∧ ∃ e ∈ pairs, joined d e ∧ joined e a := by unfold joined; decide +kernel

theorem normal : ∀ P ∈ pairs.powerset,
    (∀ b ∈ P, ∀ c ∈ P, ∃ d ∈ ({b,bᶜ} : Family A), ∃ e ∈ ({c,cᶜ} : Family A),
      d ⊆ e ∨ e ⊆ d ∨ Disjoint d e) →
    ∃ f ∈ permsOfFinset (univ : Finset A), ∀ B ∈ (univ : Family A),
      internal B → (#B = 2 → B ∈ P) → (#Bᶜ = 2 → Bᶜ ∈ P) → tr f B ∈ candidates := by decide +kernel

/-!
Only five entries of the five-taxon distribution are needed after quartet
recovery. Choose one gene tree for each middle label, avoiding both species
cherries. For these trees adding `adjust i` makes all five entries equal.
-/
abbrev event (i : A) (F : Family A) :=
  {i.succAbove 0,i.succAbove 2} ∈ F ∧ {i.succAbove 1,i.succAbove 3} ∈ F

/-- Triple across the cherry containing i. For the middle taxon use a
non-edge, whose time is always zero. -/
def opp (i : A) := if i ∈ ab then abᶜ else if i ∈ de then deᶜ else {0,3}

def adjust (i : A) : Poly A :=
  let k := ({ab,abᶜ,de,deᶜ,opp i,opp i} : Key A)
  {(k,1/9),(k + Multiset.replicate 6 {i}ᶜ,1/18)}

def corrected (t : Plan A) (i : A) := t.mark (event i) + adjust i

theorem data (t : Plan A) (ht : t ∈ plans) : t.check ∧
    ∀ i, t.pack (corrected t i) = t.pack (corrected t 2) := by
  simp only [corrected,Plan.mark,event,mem_unroot]
  simp [plans,group] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Five

variable {L : Type*} [Fintype L] [DecidableEq L]

abbrev covers (W : Finset (Plan L)) (Z : Family L) :=
  ∀ R ∈ Z.powerset, (∀ A ∈ R, ∀ B ∈ R, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) →
    ∃ t ∈ W, R ⊆ t.nodes

theorem covered {X : Type*} [DecidableEq X] [Fintype X] (σ : SpeciesTree X) (s : L → X)
    {Z : Family L} {W : Finset (Plan L)} (h : σ.levels s ⊆ Z) (c : covers W Z) :
    ∃ t ∈ W, σ.levels s ⊆ t.nodes := by
  apply c _ (mem_powerset.mpr h)
  grind [SpeciesTree.levels,→ σ.laminar,disjoint_left]

theorem cover4 : covers Four.plans (univ.filter internal) := by decide +kernel
theorem cover5 : covers Five.plans Five.candidates := by decide +kernel

end ADR11
