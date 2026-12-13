module

public import HypoellipticAleksandrov.Parabolic.HarnackChainGeometry
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite parabolic dyadic address grids

This file records the finite address tree for the reference rectangle
`(0, 1] × (-1, 1]^d`.  A refinement quarters time and bisects every velocity
coordinate.  Half-open cells are the exact finite partition objects; open
cells are recorded separately for later interior arguments.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open MeasureTheory Set

/-- One simultaneous parabolic refinement choice: four time children and two
velocity children in each coordinate. -/
abbrev ParabolicDyadicChild (d : ℕ) : Type :=
  Fin 4 × (Fin d → Fin 2)

/-- A generation-`n` parabolic cell is addressed by its `n` successive
refinement choices. -/
abbrev ParabolicDyadicIndex (d n : ℕ) : Type :=
  Fin n → ParabolicDyadicChild d

section
variable {d n : ℕ}

/-- Remove the final refinement choice from an address. -/
def parabolicDyadicParent :
    ParabolicDyadicIndex d (n + 1) → ParabolicDyadicIndex d n :=
  fun index j => index j.castSucc

/-- Append one simultaneous refinement choice to an address. -/
def parabolicDyadicChildIndex (index : ParabolicDyadicIndex d n)
    (child : ParabolicDyadicChild d) : ParabolicDyadicIndex d (n + 1) :=
  Fin.lastCases child index

@[simp] theorem parabolicDyadicParent_childIndex
    (index : ParabolicDyadicIndex d n) child :
    parabolicDyadicParent (parabolicDyadicChildIndex index child) = index := by
  funext j
  simp [parabolicDyadicParent, parabolicDyadicChildIndex]

@[simp] theorem parabolicDyadicChildIndex_last
    index (child : ParabolicDyadicChild d) :
    parabolicDyadicChildIndex index child (Fin.last n) = child := by
  simp [parabolicDyadicChildIndex]

/-- Decomposing an address into its prefix and final choice reconstructs it. -/
@[simp] theorem parabolicDyadicChildIndex_parent_last
    (index : ParabolicDyadicIndex d (n + 1)) :
    parabolicDyadicChildIndex (parabolicDyadicParent index) (index (Fin.last n)) = index := by
  funext j
  obtain ⟨k, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
  · simp [parabolicDyadicParent, parabolicDyadicChildIndex]
  simp

end

/-- The source branching number is four time choices times two choices in each
velocity coordinate. -/
theorem card_parabolicDyadicChild d :
    Fintype.card (ParabolicDyadicChild d) = 4 * 2 ^ d := by simp

/-- The generation cardinality in the paper's normalized power-of-two form. -/
theorem card_parabolicDyadicIndex_eq_two_pow d n :
    Fintype.card (ParabolicDyadicIndex d n) = 2 ^ ((d + 2) * n) := by
  have hbranch :=
    (card_parabolicDyadicChild d).symm.trans
      (by
        calc
          Fintype.card (ParabolicDyadicChild d) = 4 * 2 ^ d :=
            card_parabolicDyadicChild d
          _ = 2 ^ d * 4 := Nat.mul_comm _ _
          _ = 2 ^ d * 2 ^ 2 := by norm_num
          _ = 2 ^ (d + 2) := (pow_add 2 d 2).symm)
  calc
    Fintype.card (ParabolicDyadicIndex d n) = (4 * 2 ^ d) ^ n :=
      (by simp)
    _ = (2 ^ (d + 2)) ^ n := congrArg (· ^ n) hbranch
    _ = 2 ^ ((d + 2) * n) := (pow_mul 2 (d + 2) n).symm

section
variable {d : ℕ}

/-- Read the base-four time address from a refinement word. -/
def parabolicDyadicTimeCode : (n : ℕ) → ParabolicDyadicIndex d n → ℕ
  | 0, _ => 0
  | n + 1, index =>
      4 * parabolicDyadicTimeCode n (parabolicDyadicParent index) +
        (index (Fin.last n)).1.val

/-- Read the base-two address in one fixed velocity coordinate from a refinement word. -/
def parabolicDyadicVelocityCode : (n : ℕ) →
    ParabolicDyadicIndex d n → Fin d → ℕ
  | 0, _, _ => 0
  | n + 1, index, coordinate =>
      2 * parabolicDyadicVelocityCode n (parabolicDyadicParent index) coordinate +
        ((index (Fin.last n)).2 coordinate).val

end

section
variable {d n : ℕ}

/-- The time code lies in the base-four range for its generation. -/
theorem parabolicDyadicTimeCode_lt_pow (index : ParabolicDyadicIndex d n) :
    parabolicDyadicTimeCode n index < 4 ^ n := by
  induction n with
  | zero => simp [parabolicDyadicTimeCode]
  | succ n ih =>
      rw [parabolicDyadicTimeCode]
      grind

/-- Every coordinate's velocity code lies in the base-two range for its generation. -/
theorem parabolicDyadicVelocityCode_lt_pow
    index (coordinate : Fin d) :
    parabolicDyadicVelocityCode n index coordinate < 2 ^ n := by
  induction n with
  | zero => simp [parabolicDyadicVelocityCode]
  | succ n ih =>
      rw [parabolicDyadicVelocityCode]
      grind

/-- Appending a child appends its time digit in base four. -/
theorem parabolicDyadicTimeCode_childIndex
    index (child : ParabolicDyadicChild d) :
    parabolicDyadicTimeCode (n + 1) (parabolicDyadicChildIndex index child) =
      4 * parabolicDyadicTimeCode n index + child.1.val := by
  simp [parabolicDyadicTimeCode]

/-- Appending a child appends each velocity digit in base two. -/
theorem parabolicDyadicVelocityCode_childIndex
    index child (coordinate : Fin d) :
    parabolicDyadicVelocityCode (n + 1) (parabolicDyadicChildIndex index child) coordinate =
      2 * parabolicDyadicVelocityCode n index coordinate + (child.2 coordinate).val := by
  simp [parabolicDyadicVelocityCode]

/-- The half-open time interval of an addressed cell in `(0, 1]`. -/
def parabolicDyadicTimeCell (index : ParabolicDyadicIndex d n) : Set ℝ :=
  Ioc ((parabolicDyadicTimeCode n index : ℝ) / (4 : ℝ) ^ n)
    ((parabolicDyadicTimeCode n index + 1 : ℝ) / (4 : ℝ) ^ n)

/-- The half-open velocity rectangle of an addressed cell in `(-1, 1]^d`. -/
def parabolicDyadicVelocityCell (index : ParabolicDyadicIndex d n) : Set (PDE.Vec d) :=
  Set.univ.pi fun coordinate =>
    Ioc (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) / (2 : ℝ) ^ n)
      (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate + 1 : ℝ) / (2 : ℝ) ^ n)

/-- The half-open addressed cell.  These, rather than the open cells, are the
objects that later form the exact finite partition. -/
def parabolicDyadicHalfOpenCell (index : ParabolicDyadicIndex d n) :
    Set (TimeVelocity d) :=
  parabolicDyadicTimeCell index ×ˢ parabolicDyadicVelocityCell index

/-- The open interior of an addressed cell.  It is not asserted here to form
an exact partition. -/
def parabolicDyadicOpenCell (index : ParabolicDyadicIndex d n) :
    Set (TimeVelocity d) :=
  Ioo ((parabolicDyadicTimeCode n index : ℝ) / (4 : ℝ) ^ n)
    ((parabolicDyadicTimeCode n index + 1 : ℝ) / (4 : ℝ) ^ n) ×ˢ
    Set.univ.pi (fun coordinate =>
      Ioo (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) / (2 : ℝ) ^ n)
        (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate + 1 : ℝ) / (2 : ℝ) ^ n))

section
variable {index : ParabolicDyadicIndex d n}

@[simp] theorem mem_parabolicDyadicTimeCell_iff {time} :
    time ∈ parabolicDyadicTimeCell index ↔
      (parabolicDyadicTimeCode n index) / 4 ^ n < time ∧
        time ≤ (parabolicDyadicTimeCode n index + 1) / 4 ^ n :=
  Iff.rfl

@[simp] theorem mem_parabolicDyadicVelocityCell_iff {velocity} :
    velocity ∈ parabolicDyadicVelocityCell index ↔
      ∀ coordinate : Fin d,
        -1 + 2 * (parabolicDyadicVelocityCode n index coordinate) / 2 ^ n <
            velocity coordinate ∧
          velocity coordinate ≤
            -1 + 2 * (parabolicDyadicVelocityCode n index coordinate + 1) / 2 ^ n := by
  simp [parabolicDyadicVelocityCell]

@[simp] theorem mem_parabolicDyadicHalfOpenCell_iff {time} {velocity} :
    (time, velocity) ∈ parabolicDyadicHalfOpenCell index ↔
      time ∈ parabolicDyadicTimeCell index ∧ velocity ∈ parabolicDyadicVelocityCell index :=
  Iff.rfl

@[simp] theorem mem_parabolicDyadicOpenCell_iff {time} {velocity} :
    (time, velocity) ∈ parabolicDyadicOpenCell index ↔
      (parabolicDyadicTimeCode n index) / 4 ^ n < time ∧
        time < (parabolicDyadicTimeCode n index + 1) / 4 ^ n ∧
          ∀ coordinate : Fin d,
            -1 + 2 * (parabolicDyadicVelocityCode n index coordinate) / 2 ^ n <
                velocity coordinate ∧
              velocity coordinate <
                -1 + 2 * (parabolicDyadicVelocityCode n index coordinate + 1) /
                  2 ^ n := by
  constructor
  · rintro ⟨⟨htlower, htupper⟩, hvelocity⟩
    refine ⟨htlower, htupper, fun coordinate => ?_⟩
    exact hvelocity coordinate trivial
  · rintro ⟨htlower, htupper, hvelocity⟩
    exact ⟨⟨htlower, htupper⟩, fun coordinate _ => hvelocity coordinate⟩

end

section
variable (index : ParabolicDyadicIndex d n)

/-- Half-open addressed cells are measurable. -/
theorem measurableSet_parabolicDyadicHalfOpenCell : MeasurableSet (parabolicDyadicHalfOpenCell index) :=
  (measurableSet_Ioc).prod
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

end

end

open Filter
open scoped ENNReal Topology

/-!
# Finite parabolic dyadic measure geometry

This module develops the finite measure geometry of the parabolic dyadic
subdivision of `(0, 1] × (-1, 1]^d`.  A refinement quarters time and bisects
every velocity coordinate.  Half-open cells are the exact partition pieces;
their open interiors are used only modulo product Lebesgue null sets.

## Main definitions

* `parabolicDyadicReferenceCell` is the fixed half-open reference rectangle.
* `parabolicDyadicGenerationCells` is the unbundled finite family of cells at
  a fixed generation.

No filtration, generated sigma-algebra, conditional expectation, or metric
ball differentiation assertion is made here.
-/

/-- The half-open reference rectangle for the parabolic dyadic subdivision. -/
def parabolicDyadicReferenceCell (d : ℕ) : Set (TimeVelocity d) :=
  Ioc (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin d => Ioc (-1 : ℝ) 1

/-- The time width of a generation-`n` parabolic dyadic cell. -/
def parabolicDyadicTimeWidth (n : ℕ) : ℝ :=
  ((4 : ℝ) ^ n)⁻¹

/-- The width in each velocity coordinate of a generation-`n` cell. -/
def parabolicDyadicVelocityWidth (n : ℕ) : ℝ :=
  2 * ((2 : ℝ) ^ n)⁻¹

/-- The finite, unbundled family of generation-`n` half-open dyadic cells. -/
def parabolicDyadicGenerationCells (d n : ℕ) : Finset (Set (TimeVelocity d)) := by
  classical
  exact Finset.univ.image (fun index : ParabolicDyadicIndex d n =>
    parabolicDyadicHalfOpenCell index)

/-- Membership in the finite generation family is exactly representation by an
address of that generation. -/
theorem mem_parabolicDyadicGenerationCells_iff {d n} {s} :
    s ∈ parabolicDyadicGenerationCells d n ↔
      ∃ index : ParabolicDyadicIndex d n, parabolicDyadicHalfOpenCell index = s := by
  classical
  simp [parabolicDyadicGenerationCells]

/-- The reference cell is measurable for product Lebesgue measure. -/
theorem measurableSet_parabolicDyadicReferenceCell d :
    MeasurableSet (parabolicDyadicReferenceCell d) :=
  measurableSet_Ioc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

/-- Generation zero has precisely the reference half-open cell. -/
theorem parabolicDyadicHalfOpenCell_zero_eq_reference d
    (index : ParabolicDyadicIndex d 0) :
    parabolicDyadicHalfOpenCell index = parabolicDyadicReferenceCell d := by
  ext z
  rcases z with ⟨time, velocity⟩
  simp only [parabolicDyadicHalfOpenCell, parabolicDyadicTimeCell,
    parabolicDyadicVelocityCell, parabolicDyadicReferenceCell,
    parabolicDyadicTimeCode, parabolicDyadicVelocityCode, Nat.cast_zero,
    pow_zero, div_one, zero_add, Set.mem_prod, Set.mem_Ioc, Set.mem_pi,
    Set.mem_univ, forall_true_left]
  norm_num

/-- The generation-zero finite family is the singleton reference cell. -/
theorem parabolicDyadicGenerationCells_zero d :
    parabolicDyadicGenerationCells d 0 = {parabolicDyadicReferenceCell d} := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨index, hindex⟩ := mem_parabolicDyadicGenerationCells_iff.mp hs
    simp [Finset.mem_singleton]
    exact hindex.symm.trans (parabolicDyadicHalfOpenCell_zero_eq_reference d index)
  · intro hs
    have hs' := by
      simpa using hs
    subst s
    let index : ParabolicDyadicIndex d 0 := Fin.elim0
    rw [mem_parabolicDyadicGenerationCells_iff]
    exact ⟨index, parabolicDyadicHalfOpenCell_zero_eq_reference d index⟩

section
variable (a h : ℝ)

/-- The four consecutive half-open intervals of equal width partition their
parent interval. -/
private theorem iUnion_Ioc_four_eq_Ioc :
    (⋃ c : Fin 4, Ioc (a + c.1 * h) (a + (c.1 + 1) * h)) =
      Ioc a (a + 4 * h) := by
  ext x
  simp
  constructor
  · rintro ⟨c, hc⟩
    constructor
    · fin_cases c <;> norm_num at hc ⊢ <;> linarith
    · fin_cases c <;> norm_num at hc ⊢ <;> linarith
  · intro hx
    by_cases h₁ : x ≤ a + h
    · exact ⟨0, by norm_num; exact ⟨hx.1, h₁⟩⟩
    by_cases h₂ : x ≤ a + 2 * h
    · exact ⟨1, by norm_num; exact ⟨by linarith, h₂⟩⟩
    by_cases h₃ : x ≤ a + 3 * h
    · exact ⟨2, by norm_num; exact ⟨by linarith, h₃⟩⟩
    · exact ⟨3, by norm_num; exact ⟨by linarith, hx.2⟩⟩

/-- The two consecutive half-open intervals of equal width partition their
parent interval. -/
private theorem iUnion_Ioc_two_eq_Ioc :
    (⋃ c : Fin 2, Ioc (a + c.1 * h) (a + (c.1 + 1) * h)) =
      Ioc a (a + 2 * h) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc]
  constructor
  · rintro ⟨c, hc⟩
    constructor
    · fin_cases c <;> norm_num at hc ⊢ <;> linarith
    · fin_cases c <;> norm_num at hc ⊢ <;> linarith
  · intro hx
    by_cases h : x ≤ a + h
    · simp_all
    · exact ⟨1, by norm_num; exact ⟨by linarith, hx.2⟩⟩

/-- Distinct consecutive `Fin 4` half-open intervals are disjoint. -/
private theorem disjoint_Ioc_four_of_ne
    {c c' : Fin 4} (hcc' : c ≠ c') :
    Disjoint (Ioc (a + c.1 * h) (a + (c.1 + 1) * h))
      (Ioc (a + c'.1 * h) (a + (c'.1 + 1) * h)) := by
  fin_cases c <;> fin_cases c' <;> try { exact (hcc' rfl).elim }
  all_goals
    grind

/-- Distinct consecutive `Fin 2` half-open intervals are disjoint. -/
private theorem disjoint_Ioc_two_of_ne
    {c c' : Fin 2} (hcc' : c ≠ c') :
    Disjoint (Ioc (a + c.1 * h) (a + (c.1 + 1) * h))
      (Ioc (a + c'.1 * h) (a + (c'.1 + 1) * h)) := by
  fin_cases c <;> fin_cases c' <;> try { exact (hcc' rfl).elim }
  all_goals
    grind

end

section
variable {d n : ℕ} (index : ParabolicDyadicIndex d n)

section
variable (child : ParabolicDyadicChild d)

/-- The time interval of a child is one of four consecutive equal subintervals
of its parent interval. -/
private theorem parabolicDyadicTimeCell_childIndex_eq :
    parabolicDyadicTimeCell (parabolicDyadicChildIndex index child) =
      Ioc
        ((parabolicDyadicTimeCode n index : ℝ) / 4 ^ n +
          child.1.1 / 4 ^ (n + 1))
        ((parabolicDyadicTimeCode n index) / 4 ^ n +
          (child.1.1 + 1) / 4 ^ (n + 1)) := by
  rw [parabolicDyadicTimeCell, parabolicDyadicTimeCode_childIndex]
  congr 1 <;> field_simp <;> push_cast <;> ring

/-- One velocity coordinate interval of a child is one of two consecutive
equal subintervals of its parent's coordinate interval. -/
private theorem parabolicDyadicVelocityCell_childIndex_apply
    (coordinate : Fin d) :
    (fun coordinate =>
      Ioc (-1 + 2 * (parabolicDyadicVelocityCode (n + 1)
        (parabolicDyadicChildIndex index child) coordinate : ℝ) / 2 ^ (n + 1))
        (-1 + 2 * (parabolicDyadicVelocityCode (n + 1)
          (parabolicDyadicChildIndex index child) coordinate + 1) /
          2 ^ (n + 1))) coordinate =
      Ioc
        (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) / 2 ^ n +
          2 * (child.2 coordinate).1 / 2 ^ (n + 1))
        (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate) / 2 ^ n +
          2 * ((child.2 coordinate).1 + 1) / 2 ^ (n + 1)) := by
  dsimp
  rw [parabolicDyadicVelocityCode_childIndex]
  congr 1 <;> field_simp <;> push_cast <;> ring

/-- The full velocity rectangle of a child is the product of its two-way
coordinate subdivisions. -/
private theorem parabolicDyadicVelocityCell_childIndex_eq :
    parabolicDyadicVelocityCell (parabolicDyadicChildIndex index child) =
      Set.univ.pi fun coordinate =>
        Ioc
          (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) / 2 ^ n +
            2 * (child.2 coordinate).1 / 2 ^ (n + 1))
          (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate) / 2 ^ n +
            2 * ((child.2 coordinate).1 + 1) / 2 ^ (n + 1)) := by
  unfold parabolicDyadicVelocityCell
  congr 2
  funext coordinate
  exact parabolicDyadicVelocityCell_childIndex_apply index child coordinate

end

/-- The half-open children of an addressed cell have union exactly equal to
their parent cell. -/
theorem iUnion_parabolicDyadicHalfOpenCell_child_eq :
    (⋃ child : ParabolicDyadicChild d,
      parabolicDyadicHalfOpenCell (parabolicDyadicChildIndex index child)) =
      parabolicDyadicHalfOpenCell index := by
  ext z
  rcases z with ⟨time, velocity⟩
  simp only [Set.mem_iUnion, mem_parabolicDyadicHalfOpenCell_iff]
  let a := (parabolicDyadicTimeCode n index) / (4 : ℝ) ^ n
  let h := ((4 : ℝ) ^ (n + 1))⁻¹
  have htimePartition :
      (⋃ c : Fin 4, Ioc (a + c.1 * h) (a + (c.1 + 1) * h)) =
        parabolicDyadicTimeCell index := by
    rw [iUnion_Ioc_four_eq_Ioc]
    unfold a h parabolicDyadicTimeCell
    congr 1
    all_goals
      field_simp
      ring
  constructor
  · rintro ⟨child, htime, hvelocity⟩
    constructor
    · rw [parabolicDyadicTimeCell_childIndex_eq] at htime
      rw [← htimePartition]
      exact Set.mem_iUnion.mpr ⟨child.1, htime⟩
    · intro coordinate _
      let b := -1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
        (2 : ℝ) ^ n
      let k := 2 * ((2 : ℝ) ^ (n + 1))⁻¹
      have hright : b + 2 * k =
          -1 + 2 * (parabolicDyadicVelocityCode n index coordinate + 1 : ℝ) /
            (2 : ℝ) ^ n := by ring
      rw [parabolicDyadicVelocityCell_childIndex_eq] at hvelocity
      have hparent : velocity coordinate ∈ Ioc b (b + 2 * k) := by
        rw [← iUnion_Ioc_two_eq_Ioc b k]
        refine Set.mem_iUnion.mpr ⟨child.2 coordinate, ?_⟩
        rw [mem_Ioc]
        have hcoordinate := hvelocity coordinate trivial
        constructor
        · convert hcoordinate.1 using 1
          all_goals
            unfold b k
            field_simp
        · convert hcoordinate.2 using 1
          all_goals
            unfold b k
            field_simp
      simpa only [b, hright] using hparent
  · rintro ⟨htime, hvelocity⟩
    rw [mem_parabolicDyadicVelocityCell_iff] at hvelocity
    obtain ⟨timeChild, htimeChild⟩ := Set.mem_iUnion.mp (by
      rw [htimePartition]
      exact htime)
    have hvelocityChildExists : ∀ coordinate : Fin d, ∃ velocityChild : Fin 2,
        velocity coordinate ∈
          Ioc
            (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
                (2 : ℝ) ^ n + 2 * velocityChild.1 * (2 ^ (n + 1))⁻¹)
            (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
                (2 : ℝ) ^ n + 2 * (velocityChild.1 + 1) * ((2 : ℝ) ^ (n + 1))⁻¹) := by
      intro coordinate
      let b := -1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
        (2 : ℝ) ^ n
      let k := 2 * ((2 : ℝ) ^ (n + 1))⁻¹
      have hright : b + 2 * k =
          -1 + 2 * (parabolicDyadicVelocityCode n index coordinate + 1 : ℝ) /
            (2 : ℝ) ^ n := by ring
      have hparent : velocity coordinate ∈ Ioc b (b + 2 * k) := by
        rw [mem_Ioc]
        rw [hright]
        exact hvelocity coordinate
      obtain ⟨velocityChild, hvelocityChild⟩ := Set.mem_iUnion.mp (by
        rw [iUnion_Ioc_two_eq_Ioc b k]
        exact hparent)
      exact ⟨velocityChild, by
        grind⟩
    choose velocityChild hvelocityChild using hvelocityChildExists
    refine ⟨(timeChild, velocityChild), ?_, ?_⟩
    · rw [parabolicDyadicTimeCell_childIndex_eq]
      exact htimeChild
    · rw [mem_parabolicDyadicVelocityCell_iff]
      intro coordinate
      rw [parabolicDyadicVelocityCode_childIndex]
      have hcoordinate := hvelocityChild coordinate
      rw [mem_Ioc] at hcoordinate
      constructor
      · convert hcoordinate.1 using 1
        all_goals
          field_simp
          push_cast
          ring
      · convert hcoordinate.2 using 1
        all_goals
          field_simp
          push_cast
          ring

/-- Two distinct children of an addressed cell are disjoint. -/
theorem disjoint_parabolicDyadicHalfOpenCell_child_of_ne {child child'}
    (hchild : child ≠ child') :
    Disjoint (parabolicDyadicHalfOpenCell (parabolicDyadicChildIndex index child))
      (parabolicDyadicHalfOpenCell (parabolicDyadicChildIndex index child')) := by
  by_cases htime : child.1 = child'.1
  · have hvelocity : child.2 ≠ child'.2 := by
      intro hvelocity
      exact hchild (Prod.ext htime hvelocity)
    obtain ⟨coordinate, hcoordinate⟩ : ∃ coordinate, child.2 coordinate ≠ child'.2 coordinate := by
      by_contra h
      push_neg at h
      exact hvelocity (funext h)
    apply Set.disjoint_left.2
    intro z hz hz'
    rcases z with ⟨time, velocity⟩
    rw [mem_parabolicDyadicHalfOpenCell_iff] at hz hz'
    rw [parabolicDyadicVelocityCell_childIndex_eq] at hz hz'
    have hzcoordinate := hz.2 coordinate trivial
    have hzcoordinate' := hz'.2 coordinate trivial
    rw [mem_Ioc] at hzcoordinate hzcoordinate'
    let b := -1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
      (2 : ℝ) ^ n
    let k := 2 * ((2 : ℝ) ^ (n + 1))⁻¹
    have hright :
        velocity coordinate ∈
          Ioc (b + (child'.2 coordinate).1 * k)
            (b + ((child'.2 coordinate).1 + 1) * k) := by
      grind
    refine (Set.disjoint_left.1 (disjoint_Ioc_two_of_ne b k hcoordinate) ?_ hright)
    rw [mem_Ioc]
    constructor
    · convert hzcoordinate.1 using 1
      all_goals
        unfold b k
        field_simp
    · convert hzcoordinate.2 using 1
      all_goals
        unfold b k
        field_simp
  · apply Set.disjoint_left.2
    intro z hz hz'
    rcases z with ⟨time, velocity⟩
    rw [mem_parabolicDyadicHalfOpenCell_iff] at hz hz'
    rw [parabolicDyadicTimeCell_childIndex_eq] at hz hz'
    exact (Set.disjoint_left.1 (disjoint_Ioc_four_of_ne ((parabolicDyadicTimeCode n index) / (4 : ℝ) ^ n) (((4 : ℝ) ^ (n + 1))⁻¹) htime) hz.1 hz'.1)

/-- Every addressed child is contained in its parent cell. -/
theorem parabolicDyadicHalfOpenCell_child_subset child :
    parabolicDyadicHalfOpenCell (parabolicDyadicChildIndex index child) ⊆
      parabolicDyadicHalfOpenCell index := by
  rw [← iUnion_parabolicDyadicHalfOpenCell_child_eq index]
  exact Set.subset_iUnion (fun child =>
    parabolicDyadicHalfOpenCell (parabolicDyadicChildIndex index child)) child

end

/-- The finite half-open cells at every generation have union the reference
cell. -/
theorem iUnion_parabolicDyadicGenerationCells d n :
    ⋃ s ∈ parabolicDyadicGenerationCells d n, s = parabolicDyadicReferenceCell d := by
  induction n with
  | zero => rw [parabolicDyadicGenerationCells_zero]
            simp
  | succ n ih =>
    ext z
    constructor
    · intro hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨s, hs, hzs⟩ := hz
      obtain ⟨index, hindex⟩ := mem_parabolicDyadicGenerationCells_iff.mp hs
      rw [← hindex] at hzs
      let parent := parabolicDyadicParent index
      let child := index (Fin.last n)
      have hdecompose : parabolicDyadicChildIndex parent child = index := parabolicDyadicChildIndex_parent_last index
      rw [← ih]
      exact Set.mem_iUnion.mpr ⟨parabolicDyadicHalfOpenCell parent,
        Set.mem_iUnion.mpr ⟨by
          rw [mem_parabolicDyadicGenerationCells_iff]
          exact ⟨parent, rfl⟩,
          parabolicDyadicHalfOpenCell_child_subset parent child (by simpa [hdecompose] using hzs)⟩⟩
    · intro hz
      rw [← ih] at hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨s, hs, hzs⟩ := hz
      obtain ⟨parent, hparent⟩ := mem_parabolicDyadicGenerationCells_iff.mp hs
      rw [← hparent] at hzs
      rw [← iUnion_parabolicDyadicHalfOpenCell_child_eq] at hzs
      obtain ⟨child, hzchild⟩ := Set.mem_iUnion.mp hzs
      let index := parabolicDyadicChildIndex parent child
      exact Set.mem_iUnion.mpr ⟨parabolicDyadicHalfOpenCell index,
        Set.mem_iUnion.mpr ⟨by
          rw [mem_parabolicDyadicGenerationCells_iff]
          exact ⟨index, rfl⟩, hzchild⟩⟩

/-- Distinct addresses at a fixed generation define disjoint half-open cells. -/
theorem parabolicDyadicHalfOpenCell_disjoint_of_ne {d} :
    ∀ {n} {index index' : ParabolicDyadicIndex d n}, index ≠ index' →
      Disjoint (parabolicDyadicHalfOpenCell index) (parabolicDyadicHalfOpenCell index')
  | 0, index, index', hindex => by
      exfalso
      apply hindex
      funext j
      exact Fin.elim0 j
  | n + 1, index, index', hindex => by
      let child := index (Fin.last n)
      let child' := index' (Fin.last n)
      have hchildIndex :
          parabolicDyadicChildIndex (parabolicDyadicParent index) child = index :=
        parabolicDyadicChildIndex_parent_last index
      have hchildIndex' :
          parabolicDyadicChildIndex (parabolicDyadicParent index') child' = index' :=
        parabolicDyadicChildIndex_parent_last index'
      by_cases hparent : parabolicDyadicParent index = parabolicDyadicParent index'
      · have hchild : child ≠ child' := by
          intro hchild
          apply hindex
          rw [← hchildIndex, ← hchildIndex', hparent, hchild]
        have hchildIndex'' : parabolicDyadicChildIndex (parabolicDyadicParent index) child' =
            index' := by
          simpa only [hparent] using hchildIndex'
        rw [← hchildIndex, ← hchildIndex'']
        exact disjoint_parabolicDyadicHalfOpenCell_child_of_ne
          (parabolicDyadicParent index) hchild
      · have hparents : Disjoint
          (parabolicDyadicHalfOpenCell (parabolicDyadicParent index))
          (parabolicDyadicHalfOpenCell (parabolicDyadicParent index')) :=
          parabolicDyadicHalfOpenCell_disjoint_of_ne hparent
        rw [← hchildIndex, ← hchildIndex']
        exact hparents.mono
          (parabolicDyadicHalfOpenCell_child_subset _ _)
          (parabolicDyadicHalfOpenCell_child_subset _ _)

/-- Every addressed half-open cell is contained in the reference cell. -/
theorem parabolicDyadicHalfOpenCell_subset_reference {d n}
    (index : ParabolicDyadicIndex d n) :
    parabolicDyadicHalfOpenCell index ⊆ parabolicDyadicReferenceCell d := by
  intro z hz
  rw [← iUnion_parabolicDyadicGenerationCells d n]
  exact Set.mem_iUnion.mpr ⟨parabolicDyadicHalfOpenCell index,
    Set.mem_iUnion.mpr ⟨mem_parabolicDyadicGenerationCells_iff.mpr ⟨index, rfl⟩, hz⟩⟩

/-- The union of all addressed half-open cells at one generation is the
reference cell. -/
theorem iUnion_parabolicDyadicHalfOpenCell_eq_reference d n :
    (⋃ index : ParabolicDyadicIndex d n, parabolicDyadicHalfOpenCell index) =
      parabolicDyadicReferenceCell d := by
  rw [← iUnion_parabolicDyadicGenerationCells d n]
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨index, hz⟩
    exact ⟨parabolicDyadicHalfOpenCell index,
      ⟨mem_parabolicDyadicGenerationCells_iff.mpr ⟨index, rfl⟩, hz⟩⟩
  · rintro ⟨s, hs, hz⟩
    obtain ⟨index, hindex⟩ := mem_parabolicDyadicGenerationCells_iff.mp hs
    exact ⟨index, hindex ▸ hz⟩

/-- The exact width of the time interval of an addressed cell. -/
theorem parabolicDyadicTimeCell_width {d n} (index : ParabolicDyadicIndex d n) :
    ((parabolicDyadicTimeCode n index + 1) / 4 ^ n) -
        (parabolicDyadicTimeCode n index) / 4 ^ n =
      parabolicDyadicTimeWidth n := by
  unfold parabolicDyadicTimeWidth
  field_simp
  ring

/-- The exact width of one velocity coordinate interval of an addressed cell. -/
theorem parabolicDyadicVelocityCell_width {d n} index
    (coordinate : Fin d) :
    (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate + 1) /
          2 ^ n) -
        (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate) /
          2 ^ n) =
      parabolicDyadicVelocityWidth n := by
  unfold parabolicDyadicVelocityWidth
  field_simp
  ring

/-- The time widths shrink to zero. -/
theorem tendsto_parabolicDyadicTimeWidth_atTop :
    Tendsto parabolicDyadicTimeWidth atTop (𝓝 0) := by
  change Tendsto (fun n => (4 ^ n)⁻¹) atTop (𝓝 0)
  simpa using
    tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (4 : ℝ)⁻¹ by positivity)
      (show (4 : ℝ)⁻¹ < 1 by norm_num)

/-- The velocity-coordinate widths shrink to zero. -/
theorem tendsto_parabolicDyadicVelocityWidth_atTop :
    Tendsto parabolicDyadicVelocityWidth atTop (𝓝 0) := by
  change Tendsto (fun n => 2 * (2 ^ n)⁻¹) atTop (𝓝 0)
  simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by positivity)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)).const_mul 2

section
variable {d n : ℕ} (index : ParabolicDyadicIndex d n)

/-- The open addressed cell agrees almost everywhere with its half-open
counterpart under product Lebesgue measure. -/
theorem parabolicDyadicOpenCell_ae_eq_halfOpenCell :
    parabolicDyadicOpenCell index =ᵐ[volume] parabolicDyadicHalfOpenCell index := Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Measure.pi_Ioo_ae_eq_pi_Ioc

/-- The real volume of an addressed time interval is its exact dyadic width. -/
theorem volume_parabolicDyadicTimeCell_toReal :
    (volume (parabolicDyadicTimeCell index)).toReal = parabolicDyadicTimeWidth n := by
  have hnonneg : 0 ≤
      (parabolicDyadicTimeCode n index + 1) / (4 : ℝ) ^ n -
        (parabolicDyadicTimeCode n index) / (4 : ℝ) ^ n := by
    rw [parabolicDyadicTimeCell_width]
    unfold parabolicDyadicTimeWidth
    positivity
  rw [parabolicDyadicTimeCell, Real.volume_Ioc, ENNReal.toReal_ofReal hnonneg]
  rw [parabolicDyadicTimeCell_width]

/-- The real volume of an addressed velocity rectangle is the product of its
equal coordinate widths. -/
theorem volume_parabolicDyadicVelocityCell_toReal :
    (volume (parabolicDyadicVelocityCell index)).toReal =
      (parabolicDyadicVelocityWidth n) ^ d := by
  rw [parabolicDyadicVelocityCell, Real.volume_pi_Ioc_toReal]
  · simp_rw [parabolicDyadicVelocityCell_width]
    simp
  · intro coordinate
    rw [← sub_nonneg]
    bound

/-- The product-volume factorization of an addressed half-open cell. -/
theorem volume_parabolicDyadicHalfOpenCell_toReal_factor :
    (volume (parabolicDyadicHalfOpenCell index)).toReal =
      parabolicDyadicTimeWidth n * (parabolicDyadicVelocityWidth n) ^ d := by
  rw [volume_timeVelocity_eq_prod, parabolicDyadicHalfOpenCell, Measure.prod_prod,
    ENNReal.toReal_mul, volume_parabolicDyadicTimeCell_toReal,
    volume_parabolicDyadicVelocityCell_toReal]

/-- The real volume of an addressed half-open cell has the source's exact
parabolic normalization. -/
theorem volume_parabolicDyadicHalfOpenCell_toReal :
    (volume (parabolicDyadicHalfOpenCell index)).toReal =
      2 ^ d / 2 ^ ((d + 2) * n) := by
  rw [volume_parabolicDyadicHalfOpenCell_toReal_factor]
  unfold parabolicDyadicTimeWidth parabolicDyadicVelocityWidth
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [mul_pow, inv_pow, div_eq_mul_inv]
  rw [← pow_mul]
  ring

end

end HypoellipticAleksandrov.Parabolic
