module

public import HypoellipticAleksandrov.Measure.InkSpotsSelection
public import HypoellipticAleksandrov.Measure.ParabolicDensity
public import Mathlib.Basic.Countable.Basic

/-!
# Heterogeneous parabolic dyadic addresses

This module joins the finite parabolic dyadic address families across all
generations.  It records truncation, the resulting prefix order, and the cell
geometry determined solely by that order.  In particular, no density or
ink-spots data enter this API.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Set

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

private theorem parabolicDyadicHalfOpenCell_subset_truncate {d m n : ℕ} (hmn : m <= n) (index : ParabolicDyadicIndex d n) :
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
            parabolicDyadicHalfOpenCell_child_subset
              (parabolicDyadicParent index) (index (Fin.last n))
        _ ⊆ parabolicDyadicHalfOpenCell
            (parabolicDyadicTruncate hmn (parabolicDyadicParent index)) :=
          ih (parabolicDyadicParent index)
        _ = parabolicDyadicHalfOpenCell
            (parabolicDyadicTruncate (Nat.le_succ_of_le hmn) index) := by
          calc
            parabolicDyadicHalfOpenCell
                (parabolicDyadicTruncate hmn (parabolicDyadicParent index)) =
                parabolicDyadicHalfOpenCell
                (parabolicDyadicTruncate (Nat.le_succ_of_le hmn) index) := rfl

/-- The open cell is contained in the corresponding half-open cell. -/
theorem parabolicDyadicOpenCell_subset_halfOpenCell {d n}
    (index : ParabolicDyadicIndex d n) :
    parabolicDyadicOpenCell index ⊆ parabolicDyadicHalfOpenCell index := by
  rintro ⟨time, velocity⟩ hz
  rw [mem_parabolicDyadicOpenCell_iff] at hz
  rw [mem_parabolicDyadicHalfOpenCell_iff, mem_parabolicDyadicTimeCell_iff,
    mem_parabolicDyadicVelocityCell_iff]
  refine ⟨⟨hz.1, hz.2.1.le⟩, fun coordinate => ?_⟩
  grind

section
variable {d : ℕ} {a b : ParabolicDyadicAddress d} (hab : ¬ parabolicDyadicAddressPrefix a b)
  (hba : ¬ parabolicDyadicAddressPrefix b a)
include hab hba

/-- Incomparable addresses determine disjoint half-open cells. -/
theorem disjoint_parabolicDyadicHalfOpenCell_of_incomparable :
    Disjoint (parabolicDyadicHalfOpenCell a.2) (parabolicDyadicHalfOpenCell b.2) := by
  classical
  by_contra hdisjoint
  rcases (show parabolicDyadicAddressPrefix a b ∨ parabolicDyadicAddressPrefix b a from by
      classical
      rcases a with ⟨m, a⟩
      rcases b with ⟨n, b⟩
      by_cases hmn : m <= n
      · by_cases htruncate : parabolicDyadicTruncate hmn b = a
        · exact Or.inl ⟨hmn, htruncate⟩
        · exfalso
          apply hdisjoint
          exact (parabolicDyadicHalfOpenCell_disjoint_of_ne htruncate).symm.mono
            Subset.rfl (parabolicDyadicHalfOpenCell_subset_truncate hmn b)
      · have hnm := Nat.le_of_not_ge hmn
        by_cases htruncate : parabolicDyadicTruncate hnm a = b
        · exact Or.inr ⟨hnm, htruncate⟩
        · exfalso
          apply hdisjoint
          exact (parabolicDyadicHalfOpenCell_disjoint_of_ne htruncate).mono
            (parabolicDyadicHalfOpenCell_subset_truncate hnm a) Subset.rfl) with
    hab' | hba'
  · exact hab hab'
  · exact hba hba'

/-- Incomparable addresses determine disjoint open cells. -/
theorem disjoint_parabolicDyadicOpenCell_of_incomparable :
    Disjoint (parabolicDyadicOpenCell a.2) (parabolicDyadicOpenCell b.2) :=
      (disjoint_parabolicDyadicHalfOpenCell_of_incomparable hab hba).mono
        (parabolicDyadicOpenCell_subset_halfOpenCell a.2)
        (parabolicDyadicOpenCell_subset_halfOpenCell b.2)

end

/-- Heterogeneous parabolic dyadic addresses form a countable type. -/
instance parabolicDyadicAddressCountable (d : Nat) : Countable (ParabolicDyadicAddress d) := by
  infer_instance

open Filter MeasureTheory
open scoped ENNReal Function Topology

/-!
# Open covers from parabolic dyadic addresses

This file collects the countable boundary and first-entry infrastructure for
the parabolic dyadic address tree.  It contains no density, ink-spots, or
saturation data.
-/

/-- The part of a half-open addressed cell omitted by its open interior. -/
def parabolicDyadicAddressBoundary {d : Nat}
    (a : ParabolicDyadicAddress d) : Set (TimeVelocity d) :=
  parabolicDyadicHalfOpenCell a.2 \ parabolicDyadicOpenCell a.2

/-- The countable union of all addressed parabolic dyadic boundaries. -/
def parabolicDyadicAllBoundary (d : Nat) : Set (TimeVelocity d) :=
  ⋃ a : ParabolicDyadicAddress d, parabolicDyadicAddressBoundary a

/-- The non-root addressed cells that first become wholly contained in `U`. -/
def parabolicDyadicFirstEntry {d : Nat} (U : Set (TimeVelocity d)) :
    Set (ParabolicDyadicAddress d) :=
  fun a => match a with
    | ⟨0, _⟩ => False
    | ⟨_ + 1, index⟩ =>
        parabolicDyadicOpenCell index ⊆ U ∧
          ¬ parabolicDyadicOpenCell (parabolicDyadicParent index) ⊆ U

private theorem parabolicDyadicOpenCell_subset_of_firstEntry {d}
    {U} {a : ParabolicDyadicAddress d}
    (ha : a ∈ parabolicDyadicFirstEntry U) : parabolicDyadicOpenCell a.2 ⊆ U := by
  rcases a with ⟨n, index⟩
  cases n with
  | zero => exact False.elim ha
  | succ n => exact ha.1

/-- The open cell of a child is contained in the open cell of its parent. -/
theorem parabolicDyadicOpenCell_child_subset {d n}
    (index : ParabolicDyadicIndex d n) child :
    parabolicDyadicOpenCell (parabolicDyadicChildIndex index child) ⊆
      parabolicDyadicOpenCell index := by
  rintro ⟨time, velocity⟩ hz
  rw [mem_parabolicDyadicOpenCell_iff] at hz ⊢
  rw [parabolicDyadicTimeCode_childIndex] at hz
  constructor
  · have hpow : 0 < (4 : ℝ) ^ n := pow_pos (by norm_num) _
    have htime := hz.1
    norm_num [pow_succ] at htime ⊢
    field_simp [ne_of_gt hpow] at htime ⊢
    nlinarith
  constructor
  · have hpow : 0 < (4 : ℝ) ^ n := pow_pos (by norm_num) _
    have hchild : (child.1.val : ℝ) < 4 := by exact_mod_cast child.1.isLt
    have hchild_le : (child.1.val + 1 : ℝ) ≤ 4 := by
      exact_mod_cast Nat.succ_le_iff.mpr child.1.isLt
    have htime := hz.2.1
    norm_num [pow_succ] at htime ⊢
    field_simp [ne_of_gt hpow] at htime ⊢
    nlinarith
  · intro coordinate
    have hpow : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
    have hchild : 0 ≤ ((child.2 coordinate).val : ℝ) := by positivity
    have hvelocity := hz.2.2 coordinate
    rw [parabolicDyadicVelocityCode_childIndex] at hvelocity
    constructor
    · norm_num [pow_succ] at hvelocity ⊢
      field_simp [ne_of_gt hpow] at hvelocity ⊢
      nlinarith [hvelocity.1]
    · have hchild' : ((child.2 coordinate).val : ℝ) < 2 := by
        exact_mod_cast (child.2 coordinate).isLt
      have hchild_le : ((child.2 coordinate).val + 1 : ℝ) ≤ 2 := by
        exact_mod_cast Nat.succ_le_iff.mpr (child.2 coordinate).isLt
      norm_num [pow_succ] at hvelocity ⊢
      field_simp [ne_of_gt hpow] at hvelocity ⊢
      nlinarith [hvelocity.2]

private theorem parabolicDyadicOpenCell_subset_truncate {d m n}
    (hmn : m ≤ n) (index : ParabolicDyadicIndex d n) :
    parabolicDyadicOpenCell index ⊆
      parabolicDyadicOpenCell (parabolicDyadicTruncate hmn index) := by
  induction n, hmn using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n hmn ih =>
      calc
        parabolicDyadicOpenCell index ⊆
            parabolicDyadicOpenCell (parabolicDyadicParent index) := by
          simpa using
            parabolicDyadicOpenCell_child_subset
              (parabolicDyadicParent index) (index (Fin.last n))
        _ ⊆ parabolicDyadicOpenCell
            (parabolicDyadicTruncate hmn (parabolicDyadicParent index)) :=
          ih (parabolicDyadicParent index)
        _ = parabolicDyadicOpenCell
            (parabolicDyadicTruncate (Nat.le_succ_of_le hmn) index) := by
          congr 1

section
variable {d : ℕ}

/-- An open addressed cell is contained in the open cell of every ancestor. -/
theorem parabolicDyadicOpenCell_subset_of_addressPrefix
    {a b : ParabolicDyadicAddress d} (hab : parabolicDyadicAddressPrefix a b) :
    parabolicDyadicOpenCell b.2 ⊆ parabolicDyadicOpenCell a.2 := by
  rcases hab with ⟨hmn, htruncate⟩
  rw [← htruncate]
  exact parabolicDyadicOpenCell_subset_truncate hmn b.2

/-- First-entry addresses are an antichain for the address-prefix relation. -/
theorem isAntichain_parabolicDyadicFirstEntry U :
    IsAntichain (parabolicDyadicAddressPrefix (d := d))
      (parabolicDyadicFirstEntry U) := by
  rintro ⟨m, a⟩ ha ⟨n, b⟩ hb hne hab
  cases m with
  | zero =>
      exact ha
  | succ m =>
      cases n with
      | zero =>
          exact hb
      | succ n =>
          change parabolicDyadicOpenCell a ⊆ U ∧
            _ at ha
          change parabolicDyadicOpenCell b ⊆ U ∧
            _ at hb
          rcases hab with ⟨hmn, htruncate⟩
          change m + 1 ≤ n + 1 at hmn
          change parabolicDyadicTruncate hmn b = a at htruncate
          by_cases hmnEq : m + 1 = n + 1
          · have hmnEq' : m = n := by omega
            subst m
            subst a
            exact hne rfl
          · have hmn' := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn hmnEq)
            have hprefix : parabolicDyadicAddressPrefix ⟨m + 1, a⟩
                ⟨n, parabolicDyadicParent b⟩ := by
              refine ⟨hmn', ?_⟩
              calc
                parabolicDyadicTruncate hmn' (parabolicDyadicParent b) =
                    parabolicDyadicTruncate (Nat.le_succ_of_le hmn') b := rfl
                _ = a := htruncate
            exact hb.2 ((parabolicDyadicOpenCell_subset_of_addressPrefix hprefix).trans ha.1)

/-- Open cells indexed by distinct first entries are pairwise disjoint. -/
theorem pairwiseDisjoint_parabolicDyadicFirstEntry_openCell
    U :
    (parabolicDyadicFirstEntry U).Pairwise
      (Disjoint on (fun a : ParabolicDyadicAddress d => parabolicDyadicOpenCell a.2)) := by
  rintro a ha b hb hab
  apply disjoint_parabolicDyadicOpenCell_of_incomparable
  · intro habPrefix
    exact isAntichain_parabolicDyadicFirstEntry U ha hb hab habPrefix
  · intro hbaPrefix
    exact isAntichain_parabolicDyadicFirstEntry U hb ha hab.symm hbaPrefix

end

section
variable (d : ℕ) (U : Set (TimeVelocity d)) (hU : IsOpen U)
include hU

variable (hURef : U ⊆ parabolicDyadicOpenCell (fun i => Fin.elim0 i))
  (hRoot : ¬ parabolicDyadicOpenCell (fun i => Fin.elim0 i) ⊆ U)
include hURef hRoot

private theorem exists_parabolicDyadicFirstEntry_of_mem_isOpen_off_boundary
    z (hzU : z ∈ U) (hzBoundary : z ∉ parabolicDyadicAllBoundary d) :
    ∃ a,
      a ∈ parabolicDyadicFirstEntry U ∧ z ∈ parabolicDyadicOpenCell a.2 := by
  classical
  let root : ParabolicDyadicIndex d 0 := Fin.elim0
  obtain ⟨address, hzAddress, hAddressU⟩ :
    ∃ a : ParabolicDyadicAddress d,
    z ∈ parabolicDyadicOpenCell a.2 ∧ parabolicDyadicOpenCell a.2 ⊆ U := by
    have hzRef : z ∈ parabolicDyadicReferenceCell d := by
      rw [← parabolicDyadicHalfOpenCell_zero_eq_reference d root]
      exact parabolicDyadicOpenCell_subset_halfOpenCell root (hURef hzU)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzU)
    obtain ⟨n, htime, hvelocity⟩ :=
      ((tendsto_parabolicDyadicTimeWidth_atTop.eventually_lt_const hε).and
        (tendsto_parabolicDyadicVelocityWidth_atTop.eventually_lt_const hε)).exists
    rw [← iUnion_parabolicDyadicHalfOpenCell_eq_reference d n] at hzRef
    obtain ⟨index, hzHalf⟩ := Set.mem_iUnion.mp hzRef
    refine ⟨⟨n, index⟩, by
      by_contra hzNotOpen
      apply hzBoundary
      exact Set.mem_iUnion.mpr ⟨⟨n, index⟩, ⟨hzHalf, hzNotOpen⟩⟩, ?_⟩
    rintro ⟨time', velocity'⟩ hy
    apply hball
    have hyHalf :=
      parabolicDyadicOpenCell_subset_halfOpenCell index hy
    rcases z with ⟨time, velocity⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    apply max_lt
    · exact (show |time' - time| ≤ parabolicDyadicTimeWidth n from by
          rw [mem_parabolicDyadicHalfOpenCell_iff] at hyHalf hzHalf
          rw [abs_sub_le_iff]
          rw [← parabolicDyadicTimeCell_width index]
          constructor <;> linarith [hyHalf.1.1, hyHalf.1.2, hzHalf.1.1, hzHalf.1.2]).trans_lt htime
    · rw [dist_pi_lt_iff hε]
      intro coordinate
      exact (show |velocity' coordinate - velocity coordinate| ≤ parabolicDyadicVelocityWidth n from by
          rw [mem_parabolicDyadicHalfOpenCell_iff] at hyHalf hzHalf
          rw [mem_parabolicDyadicVelocityCell_iff] at hyHalf hzHalf
          rw [abs_sub_le_iff]
          rw [← parabolicDyadicVelocityCell_width index coordinate]
          constructor <;> linarith [hyHalf.2 coordinate |>.1, hyHalf.2 coordinate |>.2,
            hzHalf.2 coordinate |>.1, hzHalf.2 coordinate |>.2]).trans_lt hvelocity
  let P := fun n => ∃ index : ParabolicDyadicIndex d n,
    z ∈ parabolicDyadicOpenCell index ∧ parabolicDyadicOpenCell index ⊆ U
  have hP : ∃ n, P n := ⟨address.1, address.2, hzAddress, hAddressU⟩
  have hnZero : Nat.find hP ≠ 0 := by
    intro hn
    have hZero := by simpa [hn] using Nat.find_spec hP
    obtain ⟨index, hzIndex, hIndexU⟩ := hZero
    apply hRoot
    exact hIndexU
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnZero
  obtain ⟨index, hzIndex, hIndexU⟩ := by simpa only [hm] using Nat.find_spec hP
  refine ⟨⟨m + 1, index⟩, ?_, hzIndex⟩
  change parabolicDyadicOpenCell index ⊆ U ∧
    ¬ parabolicDyadicOpenCell (parabolicDyadicParent index) ⊆ U
  refine ⟨hIndexU, ?_⟩
  intro hParentU
  have hMin := Nat.find_min' hP (show P m from ⟨parabolicDyadicParent index,
    parabolicDyadicOpenCell_child_subset (parabolicDyadicParent index) (index (Fin.last m))
      (by
        simpa only [parabolicDyadicChildIndex_parent_last] using hzIndex), hParentU⟩)
  omega

/-- Subject to the root exclusion, an open subset of the root is a.e. the
union of its first-entry open cells. -/
theorem ae_eq_iUnion_parabolicDyadicFirstEntry_openCell :
    U =ᵐ[volume] ⋃ a ∈ parabolicDyadicFirstEntry U, parabolicDyadicOpenCell a.2 := by
  have hVsub : (⋃ a ∈ parabolicDyadicFirstEntry U, parabolicDyadicOpenCell a.2) ⊆ U := by
    intro z hz
    obtain ⟨address, hzAddress⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hEntry, hzAddress⟩ := Set.mem_iUnion.mp hzAddress
    exact parabolicDyadicOpenCell_subset_of_firstEntry hEntry hzAddress
  have hBoundaryZero : volume (parabolicDyadicAllBoundary d) = 0 := measure_iUnion_null fun a =>
      (ae_eq_set.mp (parabolicDyadicOpenCell_ae_eq_halfOpenCell a.2)).2
  apply ae_eq_set.mpr
  constructor
  · apply measure_mono_null ?_ hBoundaryZero
    intro z hz
    by_contra hzBoundary
    obtain ⟨address, hEntry, hzAddress⟩ :=
      exists_parabolicDyadicFirstEntry_of_mem_isOpen_off_boundary
        d U hU hURef hRoot z hz.1 hzBoundary
    exact hz.2 (Set.mem_iUnion.mpr ⟨address,
      Set.mem_iUnion.mpr ⟨hEntry, hzAddress⟩⟩)
  · rw [diff_eq_empty.mpr hVsub]
    exact measure_empty

end

/-!
# Dyadic source boxes for parabolic ink spots

This module identifies each open parabolic dyadic cell with a concrete
ink-spots source box.  It also records the ambient/subtype measure bridges
needed to pass the dyadic density theorem to the source family.
-/

section
variable {d n : ℕ}

/-- The source box whose open interior is an addressed parabolic dyadic cell.
Its radius is the positive real expression `2⁻¹ ^ n`, its base time is the
lower endpoint of the time cell, and its centre is the coordinate midpoint. -/
def parabolicDyadicSourceBox
    (index : ParabolicDyadicIndex d n) : InkSpotsBox d where
  radius := ((2 : ℝ) ^ n)⁻¹
  baseTime := (parabolicDyadicTimeCode n index : ℝ) / (4 : ℝ) ^ n
  center := fun coordinate =>
    -1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
      (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹

section
variable (index : ParabolicDyadicIndex d n)

private theorem parabolicDyadicSourceBox_radius_sq :
    (parabolicDyadicSourceBox index).radius ^ 2 = (4 ^ n)⁻¹ := by
  change (2 ^ n)⁻¹ ^ 2 = _
  rw [inv_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem parabolicDyadicSourceBox_time_upper :
    (parabolicDyadicSourceBox index).baseTime +
        (parabolicDyadicSourceBox index).radius ^ 2 =
      (parabolicDyadicTimeCode n index + 1) / 4 ^ n := by
  rw [parabolicDyadicSourceBox_radius_sq]
  change (parabolicDyadicTimeCode n index) / (4 : ℝ) ^ n +
      (4 ^ n)⁻¹ = _
  field_simp

section
variable (coordinate : Fin d)

private theorem parabolicDyadicSourceBox_center_sub_radius :
    (parabolicDyadicSourceBox index).center coordinate -
        (parabolicDyadicSourceBox index).radius =
      -1 + 2 * (parabolicDyadicVelocityCode n index coordinate) /
        2 ^ n := by
  change -1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
      (2 : ℝ) ^ n + (2 ^ n)⁻¹ - (2 ^ n)⁻¹ = _
  ring

private theorem parabolicDyadicSourceBox_center_add_radius :
    (parabolicDyadicSourceBox index).center coordinate +
        (parabolicDyadicSourceBox index).radius =
      -1 + 2 * (parabolicDyadicVelocityCode n index coordinate + 1) /
        2 ^ n := by
  change -1 + 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
      (2 : ℝ) ^ n + (2 ^ n)⁻¹ + (2 ^ n)⁻¹ = _
  field_simp
  ring

end

/-- The source open box is exactly the addressed open dyadic cell. -/
theorem inkSpotsSourceBox_parabolicDyadicSourceBox :
    inkSpotsSourceBox (parabolicDyadicSourceBox index) = parabolicDyadicOpenCell index := by
  ext z
  rcases z with ⟨time, velocity⟩
  rw [mem_inkSpotsSourceBox_iff, mem_parabolicDyadicOpenCell_iff,
    mem_velocityCube_iff]
  rw [parabolicDyadicSourceBox_time_upper]
  constructor
  · rintro ⟨htlower, htupper, hvelocity⟩
    refine ⟨htlower, htupper, fun coordinate => ?_⟩
    have hcoordinate := hvelocity coordinate
    rw [abs_lt] at hcoordinate
    constructor
    · nlinarith [hcoordinate.1, parabolicDyadicSourceBox_center_sub_radius index coordinate]
    · nlinarith [hcoordinate.2, parabolicDyadicSourceBox_center_add_radius index coordinate]
  · rintro ⟨htlower, htupper, hvelocity⟩
    refine ⟨htlower, htupper, fun coordinate => ?_⟩
    rw [abs_lt]
    have hcoordinate := hvelocity coordinate
    constructor
    · nlinarith [hcoordinate.1, parabolicDyadicSourceBox_center_sub_radius index coordinate]
    · nlinarith [hcoordinate.2, parabolicDyadicSourceBox_center_add_radius index coordinate]

/-- Every dyadic source box has positive radius. -/
theorem parabolicDyadicSourceBox_radius_pos :
    0 < (parabolicDyadicSourceBox index).radius := by
  change 0 < (2 ^ n)⁻¹
  positivity

private theorem parabolicDyadicOpenCell_subset_unit :
    parabolicDyadicOpenCell index ⊆ inkSpotsUnitBox d := by
  rintro ⟨time, velocity⟩ hcell
  rw [mem_parabolicDyadicOpenCell_iff] at hcell
  rw [inkSpotsUnitBox, mem_parabolicBox_iff]
  have hfour : 0 < (4 : ℝ) ^ n := pow_pos (by norm_num) _
  have htwo : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ (parabolicDyadicTimeCode n index : ℝ) := by positivity
    nlinarith [div_nonneg this hfour.le]
  · have hupper :
        (parabolicDyadicTimeCode n index + 1) / (4 : ℝ) ^ n ≤ 1 := by
      exact (div_le_one hfour).mpr
        (by exact_mod_cast Nat.succ_le_iff.mpr (parabolicDyadicTimeCode_lt_pow index))
    nlinarith
  · intro coordinate
    have hvelocityCode :
        (parabolicDyadicVelocityCode n index coordinate) < (2 : ℝ) ^ n := by
      exact_mod_cast parabolicDyadicVelocityCode_lt_pow index coordinate
    simp
    have hlower : -1 < velocity coordinate := by
      have : -1 ≤ -1 + 2 *
          (parabolicDyadicVelocityCode n index coordinate : ℝ) / (2 : ℝ) ^ n := by
        have : 0 ≤ 2 * (parabolicDyadicVelocityCode n index coordinate : ℝ) /
            (2 : ℝ) ^ n := by positivity
        linarith
      exact lt_of_le_of_lt this (hcell.2.2 coordinate).1
    have hupper : velocity coordinate < 1 := by
      have hcode : (parabolicDyadicVelocityCode n index coordinate + 1) ≤
          (2 : ℝ) ^ n := by
        exact_mod_cast Nat.succ_le_iff.mpr (parabolicDyadicVelocityCode_lt_pow index coordinate)
      refine lt_of_lt_of_le (hcell.2.2 coordinate).2 ?_
      have hfrac := (div_le_one htwo).mpr hcode
      calc
        -1 + 2 * (parabolicDyadicVelocityCode n index coordinate + 1 : ℝ) /
            (2 : ℝ) ^ n =
            -1 + 2 * ((parabolicDyadicVelocityCode n index coordinate + 1) /
              (2 : ℝ) ^ n) := by ring
        _ ≤ 1 := by linarith
    exact abs_lt.mpr (by constructor <;> linarith)

/-- The source box of an addressed cell lies in the open unit source box. -/
theorem inkSpotsSourceBox_parabolicDyadicSourceBox_subset_unit :
    inkSpotsSourceBox (parabolicDyadicSourceBox index) ⊆ inkSpotsUnitBox d := by
  rw [inkSpotsSourceBox_parabolicDyadicSourceBox]
  exact parabolicDyadicOpenCell_subset_unit index

end

/-- The first enlargement of a child source box contains the entire open
parent cell.  The time computation uses the four child digits and the
velocity computation uses the two digits in each coordinate. -/
theorem parabolicDyadicOpenCell_parent_subset_inkSpotsQ1
    (index : ParabolicDyadicIndex d (n + 1)) :
    parabolicDyadicOpenCell (parabolicDyadicParent index) ⊆
      inkSpotsQ1 (parabolicDyadicSourceBox index) := by
  rintro ⟨time, velocity⟩ hz
  rw [mem_parabolicDyadicOpenCell_iff] at hz
  rw [mem_inkSpotsQ1_iff]
  have htimeCode : parabolicDyadicTimeCode (n + 1) index =
      4 * parabolicDyadicTimeCode n (parabolicDyadicParent index) +
        (index (Fin.last n)).1.val := rfl
  have htimeBase : (parabolicDyadicSourceBox index).baseTime =
      (parabolicDyadicTimeCode n (parabolicDyadicParent index)) / (4 : ℝ) ^ n +
        (index (Fin.last n)).1.val * ((4 ^ n)⁻¹ / 4) := by
    change (parabolicDyadicTimeCode (n + 1) index) / (4 : ℝ) ^ (n + 1) = _
    rw [htimeCode]
    push_cast
    rw [pow_succ]
    field_simp
  have hradiusSq : (parabolicDyadicSourceBox index).radius ^ 2 =
      (4 ^ n)⁻¹ / 4 := by
    rw [parabolicDyadicSourceBox_radius_sq]
    rw [pow_succ]
    field_simp
  have htimeDigitLower : 0 ≤ (index (Fin.last n)).1.val := Nat.zero_le _
  have htimeDigitUpper := Nat.le_pred_of_lt (index (Fin.last n)).1.isLt
  have hinv : 0 < ((4 : ℝ) ^ n)⁻¹ := inv_pos.mpr (pow_pos (by norm_num) _)
  refine ⟨?_, ?_, ?_, (parabolicDyadicOpenCell_subset_unit (parabolicDyadicParent index)
    (mem_parabolicDyadicOpenCell_iff.mpr hz))⟩
  · refine lt_of_le_of_lt ?_ hz.1
    rw [htimeBase, hradiusSq]
    simp only [div_eq_mul_inv]
    have hdigit : ((index (Fin.last n)).1.val : ℝ) ≤ 3 := by
      exact_mod_cast htimeDigitUpper
    have hmul := mul_le_mul_of_nonneg_right hdigit hinv.le
    nlinarith
  · refine lt_of_lt_of_le hz.2.1 ?_
    rw [htimeBase]
    simp [div_eq_mul_inv]
    have hmul : 0 ≤ ((index (Fin.last n)).1.val : ℝ) * (4 ^ n)⁻¹ :=
      mul_nonneg (by positivity) hinv.le
    have hradiusSq' := hradiusSq
    nlinarith [hradiusSq']
  · rw [mem_velocityCube_iff]
    intro coordinate
    have hvelocityCode : parabolicDyadicVelocityCode (n + 1) index coordinate =
        2 * parabolicDyadicVelocityCode n (parabolicDyadicParent index) coordinate +
          ((index (Fin.last n)).2 coordinate).val := rfl
    have hcenterLower : (parabolicDyadicSourceBox index).center coordinate -
        3 * (parabolicDyadicSourceBox index).radius =
      -1 + 2 * (parabolicDyadicVelocityCode n (parabolicDyadicParent index) coordinate : ℝ) /
          (2 : ℝ) ^ n +
        (((index (Fin.last n)).2 coordinate).val - 1) / (2 : ℝ) ^ n := by
      change -1 + 2 * (parabolicDyadicVelocityCode (n + 1) index coordinate : ℝ) /
          (2 : ℝ) ^ (n + 1) + (2 ^ (n + 1))⁻¹ -
          3 * (2 ^ (n + 1))⁻¹ = _
      rw [hvelocityCode]
      push_cast
      ring
    have hcenterUpper : (parabolicDyadicSourceBox index).center coordinate +
        3 * (parabolicDyadicSourceBox index).radius =
      -1 + 2 * (parabolicDyadicVelocityCode n (parabolicDyadicParent index) coordinate : ℝ) /
          (2 : ℝ) ^ n +
        (((index (Fin.last n)).2 coordinate).val + 2) / (2 : ℝ) ^ n := by
      change -1 + 2 * (parabolicDyadicVelocityCode (n + 1) index coordinate : ℝ) /
          (2 : ℝ) ^ (n + 1) + (2 ^ (n + 1))⁻¹ +
          3 * (2 ^ (n + 1))⁻¹ = _
      rw [hvelocityCode]
      push_cast
      ring
    rw [abs_lt]
    have hvelocityDigitLower : 0 ≤ ((index (Fin.last n)).2 coordinate).val := Nat.zero_le _
    have hdenom : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
    have hinv := inv_pos.mpr hdenom
    have hparent := hz.2.2 coordinate
    have hlower :
        (parabolicDyadicSourceBox index).center coordinate -
            3 * (parabolicDyadicSourceBox index).radius ≤
          -1 + 2 *
            (parabolicDyadicVelocityCode n (parabolicDyadicParent index) coordinate : ℝ) /
              (2 : ℝ) ^ n := by
      rw [hcenterLower]
      have hdigit : (((index (Fin.last n)).2 coordinate).val : ℝ) ≤ 1 := by
        exact_mod_cast Nat.le_pred_of_lt ((index (Fin.last n)).2 coordinate).isLt
      have hdelta := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdigit) hdenom.le
      linarith
    have hupper :
        -1 + 2 *
            (parabolicDyadicVelocityCode n (parabolicDyadicParent index) coordinate + 1 : ℝ) /
              (2 : ℝ) ^ n ≤
          (parabolicDyadicSourceBox index).center coordinate +
            3 * (parabolicDyadicSourceBox index).radius := by
      have hdigit : 0 ≤ (((index (Fin.last n)).2 coordinate).val : ℝ) := by positivity
      have hfrac : 2 / (2 : ℝ) ^ n ≤
          ((((index (Fin.last n)).2 coordinate).val : ℝ) + 2) / (2 : ℝ) ^ n :=
        (div_le_div_iff_of_pos_right hdenom).mpr (by linarith)
      calc
        -1 + 2 *
            (parabolicDyadicVelocityCode n (parabolicDyadicParent index) coordinate + 1 : ℝ) /
              (2 : ℝ) ^ n =
            -1 + 2 *
                (parabolicDyadicVelocityCode n (parabolicDyadicParent index) coordinate : ℝ) /
                  (2 : ℝ) ^ n + 2 / (2 : ℝ) ^ n := by ring
        _ ≤ -1 + 2 *
                (parabolicDyadicVelocityCode n (parabolicDyadicParent index) coordinate : ℝ) /
                  (2 : ℝ) ^ n +
              ((((index (Fin.last n)).2 coordinate).val : ℝ) + 2) / (2 : ℝ) ^ n := by
            linarith
        _ = (parabolicDyadicSourceBox index).center coordinate +
              3 * (parabolicDyadicSourceBox index).radius := hcenterUpper.symm
    constructor
    · nlinarith [hparent.1, hlower]
    linarith

end

private theorem ae_not_mem_parabolicDyadicAllBoundary d :
    ∀ᵐ z ∂volume, z ∉ parabolicDyadicAllBoundary d := by
  rw [ae_iff]
  simpa using
    by
      apply measure_iUnion_null
      intro address
      apply ae_le_set.mp
      exact (parabolicDyadicOpenCell_ae_eq_halfOpenCell address.2).symm.le

/-- Almost every point of a measurable set in the unit source box belongs to
the first ink-spots enlargement union. -/
theorem ae_le_inkSpotsD1_of_parabolicDyadicDensity
    d Gamma xi
    (hGamma : MeasurableSet Gamma) (hGammaUnit : Gamma ⊆ inkSpotsUnitBox d)
    (hxi : xi ∈ Set.Ioo 0 1) :
    Gamma ≤ᵐ[volume] inkSpotsD1 Gamma xi := by
  let GammaRef : Set (ParabolicDyadicReferenceSpace d) := Subtype.val ⁻¹' Gamma
  have hsubtype :
    ∀ᵐ z ∂parabolicDyadicReferenceMeasure d,
    z ∈ GammaRef →
      ∃ n, ∃ index : ParabolicDyadicIndex d n,
        z ∈ parabolicDyadicRestrictedCell index ∧
          xi * (parabolicDyadicReferenceMeasure d).real
              (parabolicDyadicRestrictedCell index) <
            (parabolicDyadicReferenceMeasure d).real
              (parabolicDyadicRestrictedCell index ∩ GammaRef) := by
    have step :
      ∀ᵐ z ∂parabolicDyadicReferenceMeasure d,
      z ∈ GammaRef →
        ∀ᶠ n in atTop, ∀ index : ParabolicDyadicIndex d n,
          z ∈ parabolicDyadicRestrictedCell index →
            xi * (parabolicDyadicReferenceMeasure d).real
                (parabolicDyadicRestrictedCell index) <
              (parabolicDyadicReferenceMeasure d).real
                (parabolicDyadicRestrictedCell index ∩ GammaRef) := by
      filter_upwards [parabolicDyadicCheckpointAverage_tendsto_ae d
        (GammaRef.indicator (fun _ => 1))
        (by
          let : IsFiniteMeasure (parabolicDyadicReferenceMeasure d) :=
            ⟨lt_top_iff_ne_top.mpr (parabolicDyadicReferenceMeasure_univ_ne_top d)⟩
          exact IntegrableOn.integrable_indicator integrableOn_const (hGamma.preimage continuous_subtype_val.measurable))] with z hzconverges
      intro hzGamma
      have hzconvergesOne := by
        simpa only [Set.indicator_of_mem hzGamma] using hzconverges
      filter_upwards [(hzconvergesOne.eventually_const_lt hxi.2)] with n hn
      intro index hzindex
      rw [parabolicDyadicCheckpointAverage_eq_cellAverage _ index z hzindex,
        show parabolicDyadicCellAverage d n (GammaRef.indicator (fun _ => 1)) index = ((parabolicDyadicReferenceMeasure d).real (parabolicDyadicRestrictedCell index))⁻¹ * (parabolicDyadicReferenceMeasure d).real (parabolicDyadicRestrictedCell index ∩ GammaRef) from by
            unfold parabolicDyadicCellAverage
            rw [setIntegral_indicator (hGamma.preimage continuous_subtype_val.measurable), setIntegral_const, smul_eq_mul, mul_one]] at hn
      exact (lt_inv_mul_iff₀'
        (parabolicDyadicReferenceMeasure_restrictedCell_real_pos index)).mp hn
    filter_upwards [step] with z hzEventually
    intro hzGamma
    obtain ⟨n, hn⟩ := (hzEventually hzGamma).exists
    have hzcover : (z : TimeVelocity d) ∈
        ⋃ index : ParabolicDyadicIndex d n,
          parabolicDyadicHalfOpenCell index := by
      rw [iUnion_parabolicDyadicHalfOpenCell_eq_reference]
      exact z.property
    obtain ⟨index, hzindex⟩ := Set.mem_iUnion.mp hzcover
    have hzindex' := hzindex
    exact ⟨n, index, hzindex', hn index hzindex'⟩
  have hrestrict : ∀ᵐ z ∂volume.restrict (parabolicDyadicReferenceCell d),
      z ∈ Gamma → ∃ n, ∃ index : ParabolicDyadicIndex d n,
        z ∈ parabolicDyadicHalfOpenCell index ∧
          xi * (parabolicDyadicReferenceMeasure d).real
              (parabolicDyadicRestrictedCell index) <
            (parabolicDyadicReferenceMeasure d).real
              (parabolicDyadicRestrictedCell index ∩ Subtype.val ⁻¹' Gamma) := by
    rw [ae_restrict_iff_subtype (measurableSet_parabolicDyadicReferenceCell d)]
    exact hsubtype
  filter_upwards [(ae_restrict_iff' (measurableSet_parabolicDyadicReferenceCell d)).mp hrestrict, ae_not_mem_parabolicDyadicAllBoundary d] with z hz hzBoundary
  intro hzGamma
  obtain ⟨n, index, hzHalf, hdensity⟩ := hz ((hGammaUnit.trans (by
      rintro ⟨time, velocity⟩ hz
      rw [inkSpotsUnitBox, mem_parabolicBox_iff] at hz
      simp only [zero_add, one_mul, one_pow] at hz
      rw [parabolicDyadicReferenceCell]
      refine ⟨⟨hz.1, hz.2.1.le⟩, fun coordinate _ => ?_⟩
      have hcoordinate := hz.2.2 coordinate
      rw [abs_lt, Pi.zero_apply, sub_zero] at hcoordinate
      exact ⟨hcoordinate.1, hcoordinate.2.le⟩)) hzGamma) hzGamma
  have hstrict : inkSpotsStrictDense Gamma xi (parabolicDyadicSourceBox index) := by
    have hrestrictedInter :
        parabolicDyadicRestrictedCell index ∩ Subtype.val ⁻¹' Gamma =
          Subtype.val ⁻¹' (parabolicDyadicHalfOpenCell index ∩ Gamma) := rfl
    have hhalf := by
      simpa only [Measure.real, hrestrictedInter,
        parabolicDyadicReferenceMeasure_restrictedCell,
        show parabolicDyadicReferenceMeasure d (Subtype.val ⁻¹' (parabolicDyadicHalfOpenCell index ∩ Gamma)) = volume (parabolicDyadicHalfOpenCell index ∩ Gamma) from by
            rw [show parabolicDyadicReferenceMeasure d (Subtype.val ⁻¹' (parabolicDyadicHalfOpenCell index ∩ Gamma)) = volume ((parabolicDyadicHalfOpenCell index ∩ Gamma) ∩ parabolicDyadicReferenceCell d) from by
                rw [parabolicDyadicReferenceMeasure, comap_subtype_coe_apply
                  (measurableSet_parabolicDyadicReferenceCell d)]
                rw [Subtype.image_preimage_coe, inter_comm],
              inter_eq_left.mpr (inter_subset_left.trans (parabolicDyadicHalfOpenCell_subset_reference index))]] using hdensity
    have hcellAE :=
      parabolicDyadicOpenCell_ae_eq_halfOpenCell index
    refine ⟨parabolicDyadicSourceBox_radius_pos index,
      inkSpotsSourceBox_parabolicDyadicSourceBox_subset_unit index, ?_⟩
    rw [inkSpotsSourceBox_parabolicDyadicSourceBox]
    calc
      xi * (volume (parabolicDyadicOpenCell index)).toReal =
          xi * (volume (parabolicDyadicHalfOpenCell index)).toReal := by rw [measure_congr hcellAE]
      _ < (volume (parabolicDyadicHalfOpenCell index ∩ Gamma)).toReal := hhalf
      _ = (volume (parabolicDyadicOpenCell index ∩ Gamma)).toReal := by rw [measure_congr
        (ae_eq_set_inter hcellAE EventuallyEq.rfl)]
  exact Set.mem_iUnion.mpr ⟨parabolicDyadicSourceBox index,
    Set.mem_iUnion.mpr ⟨hstrict, inkSpotsSourceBox_subset_Q1_of_strictDense hstrict (by
      rw [inkSpotsSourceBox_parabolicDyadicSourceBox]
      by_contra hzOpen
      apply hzBoundary
      refine Set.mem_iUnion.mpr ⟨⟨n, index⟩, ?_⟩
      exact ⟨hzHalf, hzOpen⟩)⟩⟩

/-!
# Parabolic dyadic saturation of the first ink-spots union

This file proves the measure part of the crawling-of-ink-spots lemma for the
actual clipped first enlargement union.  The proof separates the root cell
from the first-entry cover and performs the resulting countable sum in
extended nonnegative reals.
-/

/-- The non-root dyadic cells which first enter the actual source D1 union. -/
def parabolicDyadicD1Entry {d : Nat} (Gamma : Set (TimeVelocity d)) (xi : Real) :
    Set (ParabolicDyadicAddress d) :=
  parabolicDyadicFirstEntry (inkSpotsD1 Gamma xi)

section
variable {d : ℕ} (Gamma : Set (TimeVelocity d)) (xi : Real)
  (a : {a : ParabolicDyadicAddress d // a ∈ parabolicDyadicD1Entry Gamma xi})

private theorem parabolicDyadicD1Entry_openCell_subset :
    parabolicDyadicOpenCell a.1.2 ⊆ inkSpotsD1 Gamma xi := by
  rcases a with ⟨⟨n, index⟩, ha⟩
  cases n with
  | zero => exact False.elim ha
  | succ n => exact ha.1

end

theorem volume_Gamma_le_xi_volume_inkSpotsD1
    d Gamma xi
    (hGamma : MeasurableSet Gamma) (hGammaUnit : Gamma ⊆ inkSpotsUnitBox d)
    (hxi : xi ∈ Set.Ioo 0 1)
    (hsubcritical : (volume Gamma).toReal <
      xi * (volume (inkSpotsUnitBox d)).toReal) :
    Gamma ≤ᵐ[volume] inkSpotsD1 Gamma xi ∧
      (volume Gamma).toReal ≤ xi * (volume (inkSpotsD1 Gamma xi)).toReal := by
  let U := inkSpotsD1 Gamma xi
  let root : ParabolicDyadicIndex d 0 := Fin.elim0
  have hGammaAE := ae_le_inkSpotsD1_of_parabolicDyadicDensity d Gamma xi hGamma hGammaUnit hxi
  have hUUnit : inkSpotsD1 Gamma xi ⊆ inkSpotsUnitBox d := by
    intro z hz
    simp only [inkSpotsD1, Set.mem_iUnion] at hz
    obtain ⟨q, hqDense, hzq⟩ := hz
    exact hzq.2
  have hrootEq : parabolicDyadicOpenCell Fin.elim0 = inkSpotsUnitBox d := by
    ext z
    rcases z with ⟨time, velocity⟩
    rw [mem_parabolicDyadicOpenCell_iff, inkSpotsUnitBox, mem_parabolicBox_iff,
      mem_velocityCube_iff]
    simp [parabolicDyadicTimeCode, parabolicDyadicVelocityCode, abs_lt]
    intro _ _
    constructor <;> intro hvelocity <;> intro coordinate
    · grind
    · grind
  refine ⟨hGammaAE, ?_⟩
  by_cases hroot : parabolicDyadicOpenCell root ⊆ U
  · grind
  · let E := {a : ParabolicDyadicAddress d | a ∈ parabolicDyadicD1Entry Gamma xi}
    let C : E → Set (TimeVelocity d) := fun a => parabolicDyadicOpenCell a.1.2
    let V := ⋃ a : E, C a
    have hV : V = ⋃ a ∈ parabolicDyadicD1Entry Gamma xi,
        parabolicDyadicOpenCell a.2 := by
      aesop
    have hcover : U =ᵐ[volume] V := by
      rw [hV]
      exact ae_eq_iUnion_parabolicDyadicFirstEntry_openCell d U
          (isOpen_inkSpotsD1 Gamma xi) (by
            rw [hrootEq]
            exact hUUnit) hroot
    have hdisjointC : Pairwise (Function.onFun Disjoint C) := by
      intro a b hab
      simp [C]
      apply pairwiseDisjoint_parabolicDyadicFirstEntry_openCell U
      · exact a.2
      · exact b.2
      · exact Subtype.coe_ne_coe.mpr hab
    have hmeasC : ∀ a, MeasurableSet (C a) := by
      intro a
      exact measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
    have hdisjointGammaC : Pairwise (Function.onFun Disjoint fun a => Gamma ∩ C a) := by
      intro a b hab
      exact (hdisjointC hab).mono inter_subset_right inter_subset_right
    have hmeasGammaC : ∀ a, MeasurableSet (Gamma ∩ C a) := by
      intro a
      exact hGamma.inter (hmeasC a)
    have hunit_ne_top : volume (inkSpotsUnitBox d) ≠ ∞ := by
      intro htop
      have hformula : (volume (inkSpotsUnitBox d)).toReal =
          (1 : Real) * 1 ^ 2 * (2 * 1) ^ d :=
            volume_parabolicBox_toReal (by norm_num) (by norm_num)
      rw [htop] at hformula
      norm_num at hformula
      exact (ne_of_gt (pow_pos (by norm_num : (0 : Real) < 2) d)) hformula.symm
    have hC_ne_top : ∀ a, volume (C a) ≠ ∞ := by
      intro a
      apply measure_ne_top_of_subset
      exact (parabolicDyadicD1Entry_openCell_subset Gamma xi a).trans hUUnit
      exact hunit_ne_top
    have hGammaC_ne_top : ∀ a, volume (Gamma ∩ C a) ≠ ∞ := by
      intro a
      exact measure_ne_top_of_subset inter_subset_right (hC_ne_top a)
    let xie := ENNReal.ofReal xi
    have hlocal : ∀ a : E, volume (Gamma ∩ C a) ≤ xie * volume (C a) := by
      intro a
      apply (ENNReal.toReal_le_toReal (hGammaC_ne_top a)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hC_ne_top a))).mp
      simpa [xie, ENNReal.toReal_mul, ENNReal.toReal_ofReal hxi.1.le] using
        by
          rcases a with ⟨⟨n, index⟩, ha⟩
          cases n with
          | zero => exact False.elim ha
          | succ n =>
              by_contra hle
              exact ha.2
                (by
                  intro z hz
                  refine Set.mem_iUnion.mpr ⟨parabolicDyadicSourceBox index, ?_⟩
                  refine Set.mem_iUnion.mpr ⟨by
                    refine ⟨parabolicDyadicSourceBox_radius_pos index,
                      inkSpotsSourceBox_parabolicDyadicSourceBox_subset_unit index, ?_⟩
                    rw [inkSpotsSourceBox_parabolicDyadicSourceBox]
                    simpa [inter_comm] using lt_of_not_ge hle, ?_⟩
                  exact parabolicDyadicOpenCell_parent_subset_inkSpotsQ1 index hz)
    have hGammaAEInter : Gamma =ᵐ[volume] (Gamma ∩ U) := by
      filter_upwards [hGammaAE] with z hz
      apply propext
      constructor
      · intro hzGamma
        exact ⟨hzGamma, hz hzGamma⟩
      · exact fun hzGamma => hzGamma.1
    have hGammaInterCover : (Gamma ∩ U) =ᵐ[volume]
        (Gamma ∩ V) :=
      ae_eq_set_inter EventuallyEq.rfl hcover
    have hGammaV : Gamma ∩ V = ⋃ a : E, Gamma ∩ C a := by
      simp [V, inter_iUnion]
    have hmeasure : volume Gamma ≤ xie * volume U := by
      calc
        volume Gamma = volume (Gamma ∩ U) := measure_congr hGammaAEInter
        _ = volume (Gamma ∩ V) := measure_congr hGammaInterCover
        _ = volume (⋃ a : E, Gamma ∩ C a) := by rw [hGammaV]
        _ = ∑' a : E, volume (Gamma ∩ C a) :=
          measure_iUnion hdisjointGammaC hmeasGammaC
        _ ≤ ∑' a : E, xie * volume (C a) := ENNReal.tsum_le_tsum hlocal
        _ = xie * ∑' a : E, volume (C a) := ENNReal.tsum_mul_left
        _ = xie * volume V := by rw [← measure_iUnion hdisjointC hmeasC]
        _ = xie * volume U := by rw [measure_congr hcover]
    simpa [U, xie, ENNReal.toReal_mul, ENNReal.toReal_ofReal hxi.1.le] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top_of_subset hUUnit hunit_ne_top)) hmeasure

end HypoellipticAleksandrov.Parabolic
