module

public import HypoellipticAleksandrov.Measure.ParabolicDyadicGrid
public import HypoellipticAleksandrov.Measure.TimeVelocity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Basic.Countable.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.Parabolic
open Set

section
open Filter MeasureTheory
open scoped ENNReal Topology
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
theorem mem_parabolicDyadicGenerationCells_iff {d n : ℕ} {s : Set (TimeVelocity d)} :
    s ∈ parabolicDyadicGenerationCells d n ↔
      ∃ index : ParabolicDyadicIndex d n, parabolicDyadicHalfOpenCell index = s := by
  classical
  simp only [parabolicDyadicGenerationCells, Finset.mem_image, Finset.mem_univ, true_and]

section
variable (d : ℕ)

/-- The reference cell is measurable for product Lebesgue measure. -/
theorem measurableSet_parabolicDyadicReferenceCell :
    MeasurableSet (parabolicDyadicReferenceCell d) :=
  measurableSet_Ioc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

/-- Generation zero has precisely the reference half-open cell. -/
theorem parabolicDyadicHalfOpenCell_zero_eq_reference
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
theorem parabolicDyadicGenerationCells_zero :
    parabolicDyadicGenerationCells d 0 = {parabolicDyadicReferenceCell d} := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨index, hindex⟩ := mem_parabolicDyadicGenerationCells_iff.mp hs
    simp
    exact hindex.symm.trans (parabolicDyadicHalfOpenCell_zero_eq_reference d index)
  · intro hs
    have hs' : s = parabolicDyadicReferenceCell d := by
      simpa using hs
    subst s
    let index : ParabolicDyadicIndex d 0 := fun j => Fin.elim0 j
    rw [mem_parabolicDyadicGenerationCells_iff]
    exact ⟨index, parabolicDyadicHalfOpenCell_zero_eq_reference d index⟩

/-- The generation-zero family has union the reference cell. -/
theorem iUnion_parabolicDyadicGenerationCells_zero :
    ⋃ s ∈ parabolicDyadicGenerationCells d 0, s = parabolicDyadicReferenceCell d := by
  rw [parabolicDyadicGenerationCells_zero]
  simp

end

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
    · exact ⟨0, by norm_num; exact ⟨hx.1, h⟩⟩
    · exact ⟨1, by norm_num; exact ⟨by linarith, hx.2⟩⟩

/-- Distinct consecutive `Fin 4` half-open intervals are disjoint. -/
private theorem disjoint_Ioc_four_of_ne
    {c c' : Fin 4} (hcc' : c ≠ c') :
    Disjoint (Ioc (a + c.1 * h) (a + (c.1 + 1) * h))
      (Ioc (a + c'.1 * h) (a + (c'.1 + 1) * h)) := by
  fin_cases c <;> fin_cases c' <;> try { exact (hcc' rfl).elim }
  all_goals
    apply Set.disjoint_left.2
    intro x hx hx'
    norm_num at hx hx' ⊢
    linarith

/-- Distinct consecutive `Fin 2` half-open intervals are disjoint. -/
private theorem disjoint_Ioc_two_of_ne
    {c c' : Fin 2} (hcc' : c ≠ c') :
    Disjoint (Ioc (a + c.1 * h) (a + (c.1 + 1) * h))
      (Ioc (a + c'.1 * h) (a + (c'.1 + 1) * h)) := by
  fin_cases c <;> fin_cases c' <;> try { exact (hcc' rfl).elim }
  all_goals
    apply Set.disjoint_left.2
    intro x hx hx'
    norm_num at hx hx' ⊢
    linarith

end

section
variable {d n : ℕ} (index : ParabolicDyadicIndex d n)

/-- The time interval of a child is one of four consecutive equal subintervals
of its parent interval. -/
private theorem parabolicDyadicTimeCell_childIndex_eq (child : ParabolicDyadicChild d) :
    parabolicDyadicTimeCell (parabolicDyadicChildIndex index child) =
      Ioc
        ((parabolicDyadicTimeCode n index : ℝ) / (4 : ℝ) ^ n +
          (child.1.1 : ℝ) / (4 : ℝ) ^ (n + 1))
        ((parabolicDyadicTimeCode n index : ℝ) / (4 : ℝ) ^ n +
          (child.1.1 + 1 : ℝ) / (4 : ℝ) ^ (n + 1)) := by
  rw [parabolicDyadicTimeCell, parabolicDyadicTimeCode_childIndex]
  congr 1 <;> field_simp <;> push_cast <;> ring

/-- One velocity coordinate interval of a child is one of two consecutive
equal subintervals of its parent's coordinate interval. -/
private theorem parabolicDyadicVelocityCell_childIndex_apply (child : ParabolicDyadicChild d)
    (coordinate : Fin d) :
    (fun coordinate =>
      Ioc (-1 + 2 * (parabolicDyadicVelocityCode (n + 1)
        (parabolicDyadicChildIndex index child) coordinate : ℝ) / (2 : ℝ) ^ (n + 1))
        (-1 + 2 * (parabolicDyadicVelocityCode (n + 1)
          (parabolicDyadicChildIndex index child) coordinate + 1 : ℝ) /
          (2 : ℝ) ^ (n + 1))) coordinate =
      Ioc
        (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) / (2 : ℝ) ^ n +
          2 * ((child.2 coordinate).1 : ℝ) / (2 : ℝ) ^ (n + 1))
        (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) / (2 : ℝ) ^ n +
          2 * ((child.2 coordinate).1 + 1 : ℝ) / (2 : ℝ) ^ (n + 1)) := by
  dsimp
  rw [parabolicDyadicVelocityCode_childIndex]
  congr 1 <;> field_simp <;> push_cast <;> ring

/-- The full velocity rectangle of a child is the product of its two-way
coordinate subdivisions. -/
private theorem parabolicDyadicVelocityCell_childIndex_eq (child : ParabolicDyadicChild d) :
    parabolicDyadicVelocityCell (parabolicDyadicChildIndex index child) =
      Set.univ.pi fun coordinate =>
        Ioc
          (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) / (2 : ℝ) ^ n +
            2 * ((child.2 coordinate).1 : ℝ) / (2 : ℝ) ^ (n + 1))
          (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) / (2 : ℝ) ^ n +
            2 * ((child.2 coordinate).1 + 1 : ℝ) / (2 : ℝ) ^ (n + 1)) := by
  unfold parabolicDyadicVelocityCell
  congr 2
  funext coordinate
  exact parabolicDyadicVelocityCell_childIndex_apply index child coordinate

/-- The half-open children of an addressed cell have union exactly equal to
their parent cell. -/
theorem iUnion_parabolicDyadicHalfOpenCell_child_eq :
    (⋃ child : ParabolicDyadicChild d,
      parabolicDyadicHalfOpenCell (parabolicDyadicChildIndex index child)) =
      parabolicDyadicHalfOpenCell index := by
  ext z
  rcases z with ⟨time, velocity⟩
  simp only [Set.mem_iUnion, mem_parabolicDyadicHalfOpenCell_iff]
  let a := (parabolicDyadicTimeCode n index : ℝ) / (4 : ℝ) ^ n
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
      have htimeChild : time ∈
          Ioc (a + child.1.1 * h) (a + (child.1.1 + 1) * h) := by
        simpa only [a, h, div_eq_mul_inv] using htime
      rw [← htimePartition]
      exact Set.mem_iUnion.mpr ⟨child.1, htimeChild⟩
    · intro coordinate _
      let b : ℝ := -1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
        (2 : ℝ) ^ n
      let k : ℝ := 2 * ((2 : ℝ) ^ (n + 1))⁻¹
      have hright : b + 2 * k =
          -1 + 2 * (parabolicDyadicVelocityCode n index coordinate + 1 : ℝ) /
            (2 : ℝ) ^ n := by
        unfold b k
        field_simp
        ring
      have hpartition :=
        iUnion_Ioc_two_eq_Ioc b k
      rw [parabolicDyadicVelocityCell_childIndex_eq] at hvelocity
      have hvelocityChild : velocity coordinate ∈
          Ioc (b + (child.2 coordinate).1 * k)
            (b + ((child.2 coordinate).1 + 1) * k) := by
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
      have hparent : velocity coordinate ∈ Ioc b (b + 2 * k) := by
        rw [← hpartition]
        exact Set.mem_iUnion.mpr ⟨child.2 coordinate, hvelocityChild⟩
      rw [mem_Ioc] at hparent ⊢
      simpa only [b, hright] using hparent
  · rintro ⟨htime, hvelocity⟩
    rw [mem_parabolicDyadicVelocityCell_iff] at hvelocity
    have htime' : time ∈ ⋃ c : Fin 4, Ioc (a + c.1 * h) (a + (c.1 + 1) * h) := by
      rw [htimePartition]
      exact htime
    obtain ⟨timeChild, htimeChild⟩ := Set.mem_iUnion.mp htime'
    have hvelocityChildExists : ∀ coordinate : Fin d, ∃ velocityChild : Fin 2,
        velocity coordinate ∈
          Ioc
            (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
                (2 : ℝ) ^ n + 2 * velocityChild.1 * ((2 : ℝ) ^ (n + 1))⁻¹)
            (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
                (2 : ℝ) ^ n + 2 * (velocityChild.1 + 1) * ((2 : ℝ) ^ (n + 1))⁻¹) := by
      intro coordinate
      let b : ℝ := -1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
        (2 : ℝ) ^ n
      let k : ℝ := 2 * ((2 : ℝ) ^ (n + 1))⁻¹
      have hright : b + 2 * k =
          -1 + 2 * (parabolicDyadicVelocityCode n index coordinate + 1 : ℝ) /
            (2 : ℝ) ^ n := by
        unfold b k
        field_simp
        ring
      have hpartition :=
        iUnion_Ioc_two_eq_Ioc b k
      have hparent : velocity coordinate ∈ Ioc b (b + 2 * k) := by
        rw [mem_Ioc]
        rw [hright]
        exact hvelocity coordinate
      obtain ⟨velocityChild, hvelocityChild⟩ := Set.mem_iUnion.mp (by
        rw [hpartition]
        exact hparent)
      exact ⟨velocityChild, by
        rw [mem_Ioc] at hvelocityChild ⊢
        constructor
        · convert hvelocityChild.1 using 1
          all_goals
            unfold b k at *
            field_simp
        · convert hvelocityChild.2 using 1
          all_goals
            unfold b k at *
            field_simp⟩
    choose velocityChild hvelocityChild using hvelocityChildExists
    refine ⟨(timeChild, velocityChild), ?_, ?_⟩
    · rw [parabolicDyadicTimeCell_childIndex_eq]
      simpa only [a, h, div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using htimeChild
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
theorem disjoint_parabolicDyadicHalfOpenCell_child_of_ne {child child' : ParabolicDyadicChild d}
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
    let b : ℝ := -1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
      (2 : ℝ) ^ n
    let k : ℝ := 2 * ((2 : ℝ) ^ (n + 1))⁻¹
    have hleft :
        velocity coordinate ∈
          Ioc (b + (child.2 coordinate).1 * k)
            (b + ((child.2 coordinate).1 + 1) * k) := by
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
    have hright :
        velocity coordinate ∈
          Ioc (b + (child'.2 coordinate).1 * k)
            (b + ((child'.2 coordinate).1 + 1) * k) := by
      rw [mem_Ioc]
      constructor
      · convert hzcoordinate'.1 using 1
        all_goals
          unfold b k
          field_simp
      · convert hzcoordinate'.2 using 1
        all_goals
          unfold b k
          field_simp
    exact (Set.disjoint_left.1 (disjoint_Ioc_two_of_ne b k hcoordinate) hleft hright)
  · apply Set.disjoint_left.2
    intro z hz hz'
    rcases z with ⟨time, velocity⟩
    rw [mem_parabolicDyadicHalfOpenCell_iff] at hz hz'
    rw [parabolicDyadicTimeCell_childIndex_eq] at hz hz'
    let a := (parabolicDyadicTimeCode n index : ℝ) / (4 : ℝ) ^ n
    let h := ((4 : ℝ) ^ (n + 1))⁻¹
    have hleft : time ∈ Ioc (a + child.1.1 * h) (a + (child.1.1 + 1) * h) := by
      simpa only [a, h, div_eq_mul_inv] using hz.1
    have hright : time ∈ Ioc (a + child'.1.1 * h) (a + (child'.1.1 + 1) * h) := by
      simpa only [a, h, div_eq_mul_inv] using hz'.1
    exact (Set.disjoint_left.1 (disjoint_Ioc_four_of_ne a h htime) hleft hright)

/-- Every addressed child is contained in its parent cell. -/
theorem parabolicDyadicHalfOpenCell_child_subset (child : ParabolicDyadicChild d) :
    parabolicDyadicHalfOpenCell (parabolicDyadicChildIndex index child) ⊆
      parabolicDyadicHalfOpenCell index := by
  rw [← iUnion_parabolicDyadicHalfOpenCell_child_eq index]
  exact Set.subset_iUnion (fun child =>
    parabolicDyadicHalfOpenCell (parabolicDyadicChildIndex index child)) child

end

/-- The finite half-open cells at every generation have union the reference
cell. -/
theorem iUnion_parabolicDyadicGenerationCells (d n : ℕ) :
    ⋃ s ∈ parabolicDyadicGenerationCells d n, s = parabolicDyadicReferenceCell d := by
  induction n with
  | zero => exact iUnion_parabolicDyadicGenerationCells_zero d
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
      have hdecompose : parabolicDyadicChildIndex parent child = index :=
        parabolicDyadicChildIndex_parent_last index
      have hzparent : z ∈ parabolicDyadicHalfOpenCell parent :=
        parabolicDyadicHalfOpenCell_child_subset parent child (by simpa only [hdecompose] using hzs)
      have hparentMem : parabolicDyadicHalfOpenCell parent ∈
          parabolicDyadicGenerationCells d n := by
        rw [mem_parabolicDyadicGenerationCells_iff]
        exact ⟨parent, rfl⟩
      rw [← ih]
      exact Set.mem_iUnion.mpr ⟨parabolicDyadicHalfOpenCell parent,
        Set.mem_iUnion.mpr ⟨hparentMem, hzparent⟩⟩
    · intro hz
      rw [← ih] at hz
      simp at hz
      obtain ⟨s, hs, hzs⟩ := hz
      obtain ⟨parent, hparent⟩ := mem_parabolicDyadicGenerationCells_iff.mp hs
      rw [← hparent] at hzs
      rw [← iUnion_parabolicDyadicHalfOpenCell_child_eq parent] at hzs
      obtain ⟨child, hzchild⟩ := Set.mem_iUnion.mp hzs
      let index := parabolicDyadicChildIndex parent child
      have hindexMem : parabolicDyadicHalfOpenCell index ∈
          parabolicDyadicGenerationCells d (n + 1) := by
        rw [mem_parabolicDyadicGenerationCells_iff]
        exact ⟨index, rfl⟩
      exact Set.mem_iUnion.mpr ⟨parabolicDyadicHalfOpenCell index,
        Set.mem_iUnion.mpr ⟨hindexMem, hzchild⟩⟩

/-- Distinct addresses at a fixed generation define disjoint half-open cells. -/
private theorem disjoint_parabolicDyadicHalfOpenCell_of_ne {d : ℕ} :
    ∀ {n : ℕ} (index index' : ParabolicDyadicIndex d n), index ≠ index' →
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
      have hchildIndex' :=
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
          disjoint_parabolicDyadicHalfOpenCell_of_ne _ _ hparent
        rw [← hchildIndex, ← hchildIndex']
        exact hparents.mono
          (parabolicDyadicHalfOpenCell_child_subset _ _)
          (parabolicDyadicHalfOpenCell_child_subset _ _)

/-- Every addressed half-open cell is contained in the reference cell. -/
theorem parabolicDyadicHalfOpenCell_subset_reference {d n : ℕ}
    (index : ParabolicDyadicIndex d n) :
    parabolicDyadicHalfOpenCell index ⊆ parabolicDyadicReferenceCell d := by
  intro z hz
  rw [← iUnion_parabolicDyadicGenerationCells d n]
  exact Set.mem_iUnion.mpr ⟨parabolicDyadicHalfOpenCell index,
    Set.mem_iUnion.mpr ⟨mem_parabolicDyadicGenerationCells_iff.mpr ⟨index, rfl⟩, hz⟩⟩

/-- The union of all addressed half-open cells at one generation is the
reference cell. -/
theorem iUnion_parabolicDyadicHalfOpenCell_eq_reference (d n : ℕ) :
    (⋃ index : ParabolicDyadicIndex d n, parabolicDyadicHalfOpenCell index) =
      parabolicDyadicReferenceCell d := by
  rw [← iUnion_parabolicDyadicGenerationCells d n]
  ext z
  simp
  constructor
  · rintro ⟨index, hz⟩
    exact ⟨parabolicDyadicHalfOpenCell index,
      ⟨mem_parabolicDyadicGenerationCells_iff.mpr ⟨index, rfl⟩, hz⟩⟩
  · rintro ⟨s, hs, hz⟩
    obtain ⟨index, hindex⟩ := mem_parabolicDyadicGenerationCells_iff.mp hs
    exact ⟨index, hindex ▸ hz⟩

section
variable {d n : ℕ}

/-- Distinct addresses at one generation define disjoint half-open cells. -/
theorem parabolicDyadicHalfOpenCell_disjoint_of_ne
    {index index' : ParabolicDyadicIndex d n} (hindex : index ≠ index') :
    Disjoint (parabolicDyadicHalfOpenCell index) (parabolicDyadicHalfOpenCell index') :=
  disjoint_parabolicDyadicHalfOpenCell_of_ne index index' hindex

/-- The exact width of the time interval of an addressed cell. -/
theorem parabolicDyadicTimeCell_width (index : ParabolicDyadicIndex d n) :
    ((parabolicDyadicTimeCode n index + 1 : ℝ) / (4 : ℝ) ^ n) -
        (parabolicDyadicTimeCode n index : ℝ) / (4 : ℝ) ^ n =
      parabolicDyadicTimeWidth n := by
  unfold parabolicDyadicTimeWidth
  field_simp
  ring

/-- The exact width of one velocity coordinate interval of an addressed cell. -/
theorem parabolicDyadicVelocityCell_width (index : ParabolicDyadicIndex d n)
    (coordinate : Fin d) :
    (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate + 1 : ℝ) /
          (2 : ℝ) ^ n) -
        (-1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
          (2 : ℝ) ^ n) =
      parabolicDyadicVelocityWidth n := by
  unfold parabolicDyadicVelocityWidth
  field_simp
  ring

end

/-- The time widths shrink to zero. -/
theorem tendsto_parabolicDyadicTimeWidth_atTop :
    Tendsto parabolicDyadicTimeWidth atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((4 : ℝ) ^ n)⁻¹) atTop (𝓝 0)
  simpa only [← inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (4 : ℝ)⁻¹ by positivity)
      (show (4 : ℝ)⁻¹ < 1 by norm_num))

/-- The velocity-coordinate widths shrink to zero. -/
theorem tendsto_parabolicDyadicVelocityWidth_atTop :
    Tendsto parabolicDyadicVelocityWidth atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 2 * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0)
  simpa only [← inv_pow, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by positivity)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)).const_mul 2

section
variable {d n : ℕ} (index : ParabolicDyadicIndex d n)

/-- The open addressed cell agrees almost everywhere with its half-open
counterpart under product Lebesgue measure. -/
theorem parabolicDyadicOpenCell_ae_eq_halfOpenCell :
    parabolicDyadicOpenCell index =ᵐ[volume] parabolicDyadicHalfOpenCell index := by
  rw [volume_timeVelocity_eq_prod]
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Measure.pi_Ioo_ae_eq_pi_Ioc

/-- The real volume of an addressed time interval is its exact dyadic width. -/
theorem volume_parabolicDyadicTimeCell_toReal :
    (volume (parabolicDyadicTimeCell index)).toReal = parabolicDyadicTimeWidth n := by
  have hnonneg : 0 ≤
      ((parabolicDyadicTimeCode n index + 1 : ℝ) / (4 : ℝ) ^ n) -
        (parabolicDyadicTimeCode n index : ℝ) / (4 : ℝ) ^ n := by
    rw [parabolicDyadicTimeCell_width]
    unfold parabolicDyadicTimeWidth
    positivity
  rw [parabolicDyadicTimeCell, Real.volume_Ioc, ENNReal.toReal_ofReal hnonneg, parabolicDyadicTimeCell_width]

/-- The real volume of an addressed velocity rectangle is the product of its
equal coordinate widths. -/
theorem volume_parabolicDyadicVelocityCell_toReal :
    (volume (parabolicDyadicVelocityCell index)).toReal =
      (parabolicDyadicVelocityWidth n) ^ d := by
  rw [parabolicDyadicVelocityCell, Real.volume_pi_Ioc_toReal]
  · simp_rw [parabolicDyadicVelocityCell_width]
    simp
  · intro coordinate
    rw [← sub_nonneg, parabolicDyadicVelocityCell_width]
    exact mul_nonneg (by norm_num) (inv_nonneg.mpr (by positivity))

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
      (2 : ℝ) ^ d / (2 : ℝ) ^ ((d + 2) * n) := by
  rw [volume_parabolicDyadicHalfOpenCell_toReal_factor]
  unfold parabolicDyadicTimeWidth parabolicDyadicVelocityWidth
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_pow, inv_pow, div_eq_mul_inv, ← pow_mul]
  have hexponent := (Nat.add_mul d 2 n).symm
  calc
    ((2 : ℝ) ^ (2 * n))⁻¹ * ((2 : ℝ) ^ d * ((2 : ℝ) ^ (n * d))⁻¹) =
        (2 : ℝ) ^ d * (((2 : ℝ) ^ (2 * n))⁻¹ * ((2 : ℝ) ^ (n * d))⁻¹) := by
      ring
    _ = (2 : ℝ) ^ d * ((2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (n * d))⁻¹ := by
      rw [← mul_inv]
    _ = (2 : ℝ) ^ d * ((2 : ℝ) ^ (2 * n + n * d))⁻¹ := by
      rw [← pow_add]
    _ = (2 : ℝ) ^ d * ((2 : ℝ) ^ ((d + 2) * n))⁻¹ := by
      congr 3
      rw [Nat.mul_comm n d, Nat.add_comm, hexponent]

/-- Two times in one addressed cell differ by at most its exact time width. -/
theorem abs_sub_le_parabolicDyadicTimeWidth
    {time time' : ℝ} {velocity velocity' : PDE.Vec d}
    (h : (time, velocity) ∈ parabolicDyadicHalfOpenCell index)
    (h' : (time', velocity') ∈ parabolicDyadicHalfOpenCell index) :
    |time - time'| ≤ parabolicDyadicTimeWidth n := by
  rw [mem_parabolicDyadicHalfOpenCell_iff] at h h'
  rw [abs_sub_le_iff, ← parabolicDyadicTimeCell_width index]
  constructor <;> linarith [h.1.1, h.1.2, h'.1.1, h'.1.2]

/-- Two velocity coordinates in one addressed cell differ by at most its exact
coordinate width. -/
theorem abs_sub_le_parabolicDyadicVelocityWidth (coordinate : Fin d)
    {time time' : ℝ} {velocity velocity' : PDE.Vec d}
    (h : (time, velocity) ∈ parabolicDyadicHalfOpenCell index)
    (h' : (time', velocity') ∈ parabolicDyadicHalfOpenCell index) :
    |velocity coordinate - velocity' coordinate| ≤ parabolicDyadicVelocityWidth n := by
  rw [mem_parabolicDyadicHalfOpenCell_iff] at h h'
  rw [mem_parabolicDyadicVelocityCell_iff] at h h'
  rw [abs_sub_le_iff, ← parabolicDyadicVelocityCell_width index coordinate]
  constructor <;> linarith [h.2 coordinate |>.1, h.2 coordinate |>.2,
    h'.2 coordinate |>.1, h'.2 coordinate |>.2]

end

end

/-- An addressed parabolic dyadic cell together with its generation. -/
abbrev ParabolicDyadicAddress (d : Nat) : Type :=
  Sigma (ParabolicDyadicIndex d)

/-- Restrict a parabolic dyadic address to an earlier generation. -/
def parabolicDyadicTruncate {d m n : Nat} (hmn : m <= n)
    (index : ParabolicDyadicIndex d n) : ParabolicDyadicIndex d m :=
  fun j => index (j.castLE hmn)

/-- Address `a` is a prefix of `b` when it is the truncation of `b` to the
generation of `a`. -/
def parabolicDyadicAddressPrefix {d : Nat}
    (a b : ParabolicDyadicAddress d) : Prop :=
  exists h : a.1 <= b.1, parabolicDyadicTruncate h b.2 = a.2

/-- Truncating an address to its own generation does nothing. -/
theorem parabolicDyadicTruncate_self {d n : Nat}
    (index : ParabolicDyadicIndex d n) :
    parabolicDyadicTruncate (le_refl n) index = index := by
  funext j
  simp only [parabolicDyadicTruncate]
  apply congrArg index
  exact Fin.ext (by rfl)

section
variable {d m n : Nat} (hmn : m <= n)

private theorem parabolicDyadicTruncate_le_succ_eq_truncate_parent (index : ParabolicDyadicIndex d (n + 1)) :
    parabolicDyadicTruncate (Nat.le_succ_of_le hmn) index =
      parabolicDyadicTruncate hmn (parabolicDyadicParent index) := by
  funext j
  simp
  apply congrArg index
  exact Fin.ext (by rfl)

private theorem parabolicDyadicHalfOpenCell_subset_truncate (index : ParabolicDyadicIndex d n) :
    parabolicDyadicHalfOpenCell index ⊆
      parabolicDyadicHalfOpenCell (parabolicDyadicTruncate hmn index) := by
  induction n, hmn using Nat.le_induction with
  | base =>
      exact Subset.rfl
  | succ n hmn ih =>
      calc
        parabolicDyadicHalfOpenCell index ⊆
            parabolicDyadicHalfOpenCell (parabolicDyadicParent index) := by
          simpa using
            (parabolicDyadicHalfOpenCell_child_subset
              (parabolicDyadicParent index) (index (Fin.last n)))
        _ ⊆ parabolicDyadicHalfOpenCell
            (parabolicDyadicTruncate hmn (parabolicDyadicParent index)) :=
          ih (parabolicDyadicParent index)
        _ = parabolicDyadicHalfOpenCell
            (parabolicDyadicTruncate (Nat.le_succ_of_le hmn) index) := by
          calc
            parabolicDyadicHalfOpenCell
                (parabolicDyadicTruncate hmn (parabolicDyadicParent index)) =
                parabolicDyadicHalfOpenCell
                (parabolicDyadicTruncate (Nat.le_succ_of_le hmn) index) := by
                    rw [parabolicDyadicTruncate_le_succ_eq_truncate_parent]

end

/-- The open cell is contained in the corresponding half-open cell. -/
theorem parabolicDyadicOpenCell_subset_halfOpenCell {d n : Nat}
    (index : ParabolicDyadicIndex d n) :
    parabolicDyadicOpenCell index ⊆ parabolicDyadicHalfOpenCell index := by
  rintro ⟨time, velocity⟩ hz
  rw [mem_parabolicDyadicOpenCell_iff] at hz
  rw [mem_parabolicDyadicHalfOpenCell_iff, mem_parabolicDyadicTimeCell_iff,
    mem_parabolicDyadicVelocityCell_iff]
  refine ⟨⟨hz.1, hz.2.1.le⟩, fun coordinate => ?_⟩
  exact ⟨(hz.2.2 coordinate).1, (hz.2.2 coordinate).2.le⟩

section
variable {d : Nat}

/-- Two half-open addressed cells which meet have comparable addresses. -/
theorem parabolicDyadicAddressPrefix_or_prefix_of_not_disjoint_halfOpenCell (a b : ParabolicDyadicAddress d)
    (h : ¬ Disjoint (parabolicDyadicHalfOpenCell a.2)
      (parabolicDyadicHalfOpenCell b.2)) :
    parabolicDyadicAddressPrefix a b ∨ parabolicDyadicAddressPrefix b a := by
  classical
  rcases a with ⟨m, a⟩
  rcases b with ⟨n, b⟩
  by_cases hmn : m <= n
  · by_cases htruncate : parabolicDyadicTruncate hmn b = a
    · exact Or.inl ⟨hmn, htruncate⟩
    · exfalso
      apply h
      exact (parabolicDyadicHalfOpenCell_disjoint_of_ne htruncate).symm.mono
        Subset.rfl (parabolicDyadicHalfOpenCell_subset_truncate hmn b)
  · have hnm : n <= m := Nat.le_of_not_ge hmn
    by_cases htruncate : parabolicDyadicTruncate hnm a = b
    · exact Or.inr ⟨hnm, htruncate⟩
    · exfalso
      apply h
      exact (parabolicDyadicHalfOpenCell_disjoint_of_ne htruncate).mono
        (parabolicDyadicHalfOpenCell_subset_truncate hnm a) Subset.rfl

/-- Incomparable addresses determine disjoint half-open cells. -/
theorem disjoint_parabolicDyadicHalfOpenCell_of_incomparable
    {a b : ParabolicDyadicAddress d}
    (hab : ¬ parabolicDyadicAddressPrefix a b)
    (hba : ¬ parabolicDyadicAddressPrefix b a) :
    Disjoint (parabolicDyadicHalfOpenCell a.2) (parabolicDyadicHalfOpenCell b.2) := by
  classical
  by_contra hdisjoint
  rcases parabolicDyadicAddressPrefix_or_prefix_of_not_disjoint_halfOpenCell a b hdisjoint with
    hab' | hba'
  · exact hab hab'
  · exact hba hba'

/-- Incomparable addresses determine disjoint open cells. -/
theorem disjoint_parabolicDyadicOpenCell_of_incomparable
    {a b : ParabolicDyadicAddress d}
    (hab : ¬ parabolicDyadicAddressPrefix a b)
    (hba : ¬ parabolicDyadicAddressPrefix b a) :
    Disjoint (parabolicDyadicOpenCell a.2) (parabolicDyadicOpenCell b.2) := by
  exact (disjoint_parabolicDyadicHalfOpenCell_of_incomparable hab hba).mono
    (parabolicDyadicOpenCell_subset_halfOpenCell a.2)
    (parabolicDyadicOpenCell_subset_halfOpenCell b.2)

end

/-- Heterogeneous parabolic dyadic addresses form a countable type. -/
instance parabolicDyadicAddressCountable (d : Nat) : Countable (ParabolicDyadicAddress d) := by
  infer_instance


end HypoellipticAleksandrov.Parabolic
