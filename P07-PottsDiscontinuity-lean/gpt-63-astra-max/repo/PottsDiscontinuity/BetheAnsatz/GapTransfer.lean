module

public import PottsDiscontinuity.BetheAnsatz.GapRestricted
public import PottsDiscontinuity.SixVertex.BlockPerronFrobenius

@[expose] public section

namespace PottsDiscontinuity.BetheAnsatz

open Finset Classical SixVertex Complex Matrix

/-!
# Finite ordered integer coordinates for row states

This is the finite reindexing between an actual n-particle row state and its unique
strictly increasing coordinates in `[0,N)`. Its inverse uses the coordinates themselves,
with no arbitrary choice of enumeration.
-/

/-- All increasing n-tuples of integer positions in the zero-based row. -/
def orderedTuples (N n : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset (fun _ : Fin n => Ico (0 : ℤ) N)).filter StrictMono

@[simp] theorem mem_orderedTuples {N n : ℕ} {y : Fin n → ℤ} :
    y ∈ orderedTuples N n ↔ (∀ k, 0 ≤ y k ∧ y k < N) ∧ StrictMono y := by
  simp [orderedTuples, mem_filter, Fintype.mem_piFinset, mem_Ico]

theorem positions_mem_orderedTuples {N n : ℕ} (x : State N n) :
    positions x ∈ orderedTuples N n := by
  refine mem_orderedTuples.mpr ⟨?_, positions_strictMono x⟩
  simp [positions]

/-- A coordinate viewed in `Fin N`, using the proved bounds of the ordered tuple. -/
def tuplePosition {N n : ℕ} (y : Fin n → ℤ) (hy : y ∈ orderedTuples N n) (k : Fin n) : Fin N :=
  ⟨(y k).toNat, by have h := (mem_orderedTuples.mp hy).1 k; omega⟩

@[simp] theorem tuplePosition_val_int {N n : ℕ} (y : Fin n → ℤ)
    (hy : y ∈ orderedTuples N n) (k : Fin n) : (tuplePosition y hy k).val = y k := 
  Int.toNat_of_nonneg ((mem_orderedTuples.mp hy).1 k).1

theorem tuplePosition_strictMono {N n : ℕ} (y : Fin n → ℤ)
    (hy : y ∈ orderedTuples N n) : StrictMono (tuplePosition y hy) := by
  intro i j hij
  have h := (mem_orderedTuples.mp hy).2 hij
  grind [tuplePosition_val_int]

/-- The row state represented by a bounded increasing integer tuple. -/
def stateOfTuple {N n : ℕ} (y : Fin n → ℤ) (hy : y ∈ orderedTuples N n) : State N n :=
  ⟨univ.image (tuplePosition y hy), by
    rw [card_image_of_injective _ (tuplePosition_strictMono y hy).injective, card_univ, Fintype.card_fin]⟩

@[simp] theorem positions_stateOfTuple {N n : ℕ} (y : Fin n → ℤ)
    (hy : y ∈ orderedTuples N n) : positions (stateOfTuple y hy) = y := by
  have hsort : tuplePosition y hy =
      (stateOfTuple y hy).1.orderEmbOfFin (stateOfTuple y hy).2 :=
    Finset.orderEmbOfFin_unique _ (fun k => mem_image.mpr ⟨k, mem_univ k, rfl⟩)
      (tuplePosition_strictMono y hy)
  funext k
  change ((stateOfTuple y hy).1.orderEmbOfFin (stateOfTuple y hy).2 k).val = y k
  rw [← hsort]
  exact tuplePosition_val_int y hy k

theorem positions_injective {N n : ℕ} : Function.Injective (positions (N := N) (n := n)) := by
  intro x y he
  have hemb : (x.1.orderEmbOfFin x.2 : Fin n → Fin N) = y.1.orderEmbOfFin y.2 := by
    funext k
    apply Fin.ext
    have h := congrFun he k
    unfold positions at h
    exact_mod_cast h
  apply Subtype.ext
  rw [← image_orderEmbOfFin_univ x.1 x.2, ← image_orderEmbOfFin_univ y.1 y.2, hemb]

/-- Reindex a sum over the actual sector by its unique increasing coordinate tuples. -/
theorem sum_states_eq_sum_orderedTuples {N n : ℕ} (F : (Fin n → ℤ) → ℂ) :
    ∑ x : State N n, F (positions x) = ∑ y ∈ orderedTuples N n, F y := by
  apply Finset.sum_bij
  · intro x _
    exact positions_mem_orderedTuples x
  · intro x _ y _ he
    exact positions_injective he
  · intro y hy
    exact ⟨stateOfTuple y hy, mem_univ _, positions_stateOfTuple y hy⟩
  · intro x _
    rfl

/-!
# Coordinate conditions for the two transfer-action orientations

The inequalities here use the unique increasing integer coordinates of the actual states.
They supply the ordinary-coordinate side of the cyclic gap reindexing.
-/

theorem interlacedLE_positions_iff {N n : ℕ} (x y : State N n) :
    InterlacedLE x.1 y.1 ↔
      (∀ k, positions x k ≤ positions y k) ∧
      ∀ k l : Fin n, k.val + 1 = l.val → positions y k ≤ positions x l := by
  rcases x with ⟨s, hs⟩
  rcases y with ⟨t, ht⟩
  subst n
  change (∃ h : s.card = t.card,
    (∀ k : Fin s.card, s.orderEmbOfFin rfl k ≤ t.orderEmbOfFin h.symm k) ∧
    ∀ k l : Fin s.card, k.val + 1 = l.val → t.orderEmbOfFin h.symm k ≤ s.orderEmbOfFin rfl l) ↔ _
  simp [*, positions]

theorem interlacedLE_positions_succ_iff {N n : ℕ} (x y : State N (n + 1)) :
    InterlacedLE x.1 y.1 ↔
      (∀ k, positions x k ≤ positions y k) ∧
      ∀ k : Fin n, positions y k.castSucc ≤ positions x k.succ := by
  rw [interlacedLE_positions_iff]
  constructor
  · simp_all
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i j hij => ?_⟩
    have hi : i.val < n := by omega
    let k : Fin n := ⟨i.val, hi⟩
    have hik : k.castSucc = i := Fin.ext rfl
    grind

/-- In the ordinary row, the lower interlacing orientation is exactly the gap inequalities. -/
theorem ordered_mem_gapTuples_iff {N n : ℕ} {x y : Fin (n + 1) → ℤ}
    (hx : x ∈ orderedTuples N (n + 1)) (hy : y ∈ orderedTuples N (n + 1)) :
    y ∈ gapTuples N x ↔ (∀ k, y k ≤ x k) ∧ ∀ k : Fin n, x k.castSucc ≤ y k.succ := by
  constructor
  · intro hg
    refine ⟨fun k => ((mem_gapTuples.mp hg) k).2, fun k => ?_⟩
    have h := ((mem_gapTuples.mp hg) k.succ).1
    simp_all
  · rintro ⟨hu, hl⟩
    apply mem_gapTuples.mpr
    intro k
    refine ⟨?_, hu k⟩
    induction k using Fin.cases with
    | zero =>
      rw [cyclicPredecessorPositions_zero]
      have hxlast := ((mem_orderedTuples.mp hx).1 (Fin.last n)).2
      have hyzero := ((mem_orderedTuples.mp hy).1 0).1
      omega
    | succ k =>
      simpa using hl k

theorem interlacedLE_iff_positions_mem_gapTuples {N n : ℕ} (x y : State N (n + 1)) :
    InterlacedLE y.1 x.1 ↔ positions y ∈ gapTuples N (positions x) := by
  rw [interlacedLE_positions_succ_iff,
    ordered_mem_gapTuples_iff (positions_mem_orderedTuples x) (positions_mem_orderedTuples y)]

/-- Applying the same predecessor shift to both tuples preserves pointwise order. -/
theorem cyclicPredecessorPositions_le_iff {N n : ℕ} (x y : Fin (n + 1) → ℤ) :
    (∀ k, cyclicPredecessorPositions N x k ≤ cyclicPredecessorPositions N y k) ↔
      ∀ k, x k ≤ y k := by
  constructor
  · intro h k
    have h' := h (finRotate (n + 1) k)
    simp [cyclicPredecessorPositions, Equiv.symm_apply_apply] at h'
    omega
  · simp_all [cyclicPredecessorPositions]

/-- The upper interlacing orientation becomes a gap tuple after moving the last point back N. -/
theorem ordered_shift_mem_gapTuples_iff {N n : ℕ} {x y : Fin (n + 1) → ℤ}
    (hx : x ∈ orderedTuples N (n + 1)) (hy : y ∈ orderedTuples N (n + 1)) :
    cyclicPredecessorPositions N y ∈ gapTuples N x ↔
      (∀ k, x k ≤ y k) ∧ ∀ k : Fin n, y k.castSucc ≤ x k.succ := by
  rw [mem_gapTuples]
  constructor
  · intro h
    refine ⟨cyclicPredecessorPositions_le_iff x y |>.mp (fun k => (h k).1), fun k => ?_⟩
    grind [cyclicPredecessorPositions_succ]
  · rintro ⟨hl, hu⟩ k
    refine ⟨((cyclicPredecessorPositions_le_iff x y).mpr hl) k, ?_⟩
    induction k using Fin.cases with
    | zero =>
      rw [cyclicPredecessorPositions_zero]
      have hylast := ((mem_orderedTuples.mp hy).1 (Fin.last n)).2
      have hxzero := ((mem_orderedTuples.mp hx).1 0).1
      omega
    | succ k =>
      simpa using hu k

theorem interlacedLE_iff_shift_positions_mem_gapTuples {N n : ℕ} (x y : State N (n + 1)) :
    InterlacedLE x.1 y.1 ↔
      cyclicPredecessorPositions N (positions y) ∈ gapTuples N (positions x) := by
  rw [interlacedLE_positions_succ_iff,
    ordered_shift_mem_gapTuples_iff (positions_mem_orderedTuples x) (positions_mem_orderedTuples y)]

/-!
# Reindexing cyclic gap tuples into the two ordinary orientations

The sign of the first coordinate separates the two copies of the diagonal as well.
The inverse shift is explicit; all residues remain distinct throughout the reindexing.
-/

/-- Inverse of the predecessor shift, on the integer cover. -/
def cyclicSuccessorPositions {n : ℕ} (N : ℕ) (y : Fin (n + 1) → ℤ) :
    Fin (n + 1) → ℤ :=
  fun k => y (finRotate (n + 1) k) + if finRotate (n + 1) k = 0 then (N : ℤ) else 0

@[simp] theorem cyclicPredecessor_successor {n : ℕ} (N : ℕ) (y : Fin (n + 1) → ℤ) :
    cyclicPredecessorPositions N (cyclicSuccessorPositions N y) = y := by
  funext k
  simp [cyclicPredecessorPositions, cyclicSuccessorPositions, Equiv.apply_symm_apply,
    add_sub_cancel_right]

@[simp] theorem cyclicSuccessor_predecessor {n : ℕ} (N : ℕ) (y : Fin (n + 1) → ℤ) :
    cyclicSuccessorPositions N (cyclicPredecessorPositions N y) = y := by
  funext k
  simp [cyclicPredecessorPositions, cyclicSuccessorPositions, Equiv.symm_apply_apply,
    sub_add_cancel]

theorem cyclicPredecessorPositions_injective {n N : ℕ} :
    Function.Injective (cyclicPredecessorPositions (n := n) N) :=
  Function.LeftInverse.injective (cyclicSuccessor_predecessor N)

@[simp] theorem cyclicSuccessorPositions_castSucc {n : ℕ} (N : ℕ)
    (y : Fin (n + 1) → ℤ) (k : Fin n) :
    cyclicSuccessorPositions N y k.castSucc = y k.succ := by
  have hr : finRotate (n + 1) k.castSucc = k.succ := finRotate_of_lt k.isLt
  simp [cyclicSuccessorPositions, hr, Fin.succ_ne_zero, ↓reduceIte, add_zero]

@[simp] theorem cyclicSuccessorPositions_last {n : ℕ} (N : ℕ) (y : Fin (n + 1) → ℤ) :
    cyclicSuccessorPositions N y (Fin.last n) = y 0 + N := by
  simp [cyclicSuccessorPositions, finRotate_last, ↓reduceIte]

theorem cyclicPredecessor_residue {n : ℕ} (N : ℕ) (y : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    cyclicPredecessorPositions N y k % N = y ((finRotate (n + 1)).symm k) % N := by
  unfold cyclicPredecessorPositions
  split_ifs <;> simp

theorem cyclicSuccessor_residue {n : ℕ} (N : ℕ) (y : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    cyclicSuccessorPositions N y k % N = y (finRotate (n + 1) k) % N := by
  unfold cyclicSuccessorPositions
  split_ifs <;> simp

theorem cyclicPredecessor_residue_injective_iff {n : ℕ} (N : ℕ) (y : Fin (n + 1) → ℤ) :
    Function.Injective (fun k => cyclicPredecessorPositions N y k % N) ↔
      Function.Injective (fun k => y k % N) := by
  simp_rw [cyclicPredecessor_residue]
  constructor
  · intro h i j he
    apply (finRotate (n + 1)).injective
    apply h
    simpa
  · intro h
    exact h.comp (finRotate (n + 1)).symm.injective

theorem cyclicSuccessor_residue_injective_iff {n : ℕ} (N : ℕ) (y : Fin (n + 1) → ℤ) :
    Function.Injective (fun k => cyclicSuccessorPositions N y k % N) ↔
      Function.Injective (fun k => y k % N) := by
  simp_rw [cyclicSuccessor_residue]
  constructor
  · intro h i j he
    apply (finRotate (n + 1)).symm.injective
    apply h
    simpa
  · intro h
    exact h.comp (finRotate (n + 1)).injective

theorem orderedTuples_residue_injective {N n : ℕ} {y : Fin n → ℤ}
    (hy : y ∈ orderedTuples N n) : Function.Injective (fun k => y k % N) := by
  intro i j he
  change y i % N = y j % N at he
  have hi := (mem_orderedTuples.mp hy).1 i
  have hj := (mem_orderedTuples.mp hy).1 j
  rw [Int.emod_eq_of_lt hi.1 hi.2, Int.emod_eq_of_lt hj.1 hj.2] at he
  exact (mem_orderedTuples.mp hy).2.injective he

/-- Weak monotonicity plus distinct residues implies strict monotonicity. -/
theorem strictMono_of_monotone_residues {m N : ℕ} {y : Fin m → ℤ}
    (hy : Monotone y) (hi : Function.Injective (fun k => y k % N)) : StrictMono y := by
  intro i j hij
  refine lt_of_le_of_ne (hy hij.le) ?_
  intro he
  solve_by_elim [hij.ne]

/-- Rotating the first point to the end preserves order when the tuple spans at most N. -/
theorem cyclicSuccessor_monotone {N n : ℕ} {y : Fin (n + 1) → ℤ}
    (hy : Monotone y) (hspan : y (Fin.last n) - y 0 ≤ N) :
    Monotone (cyclicSuccessorPositions N y) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro k
  rw [cyclicSuccessorPositions_castSucc]
  by_cases hk : k.succ = Fin.last n
  · rw [hk, cyclicSuccessorPositions_last]
    omega
  · obtain ⟨l, hl⟩ := Fin.exists_castSucc_eq.mpr hk
    rw [← hl, cyclicSuccessorPositions_castSucc]
    exact hy (by change l.val ≤ l.val + 1; omega)

theorem nonnegative_gapTuple_ordered {N n : ℕ} {x y : Fin (n + 1) → ℤ}
    (hx : x ∈ orderedTuples N (n + 1)) (hy : y ∈ distinctGapTuples N x) (h0 : 0 ≤ y 0) :
    y ∈ orderedTuples N (n + 1) := by
  obtain ⟨hg, hi⟩ := mem_filter.mp hy
  have hm := gapTuples_monotone hg
  refine mem_orderedTuples.mpr ⟨fun k => ⟨h0.trans (hm (Fin.zero_le k)), ?_⟩,
    strictMono_of_monotone_residues hm hi⟩
  exact ((mem_gapTuples.mp hg) k).2.trans_lt ((mem_orderedTuples.mp hx).1 k).2

theorem negative_gapTuple_successor_ordered {N n : ℕ} {x y : Fin (n + 1) → ℤ}
    (hx : x ∈ orderedTuples N (n + 1)) (hy : y ∈ distinctGapTuples N x) (h0 : y 0 < 0) :
    cyclicSuccessorPositions N y ∈ orderedTuples N (n + 1) := by
  obtain ⟨hg, hi⟩ := mem_filter.mp hy
  have hxm := (mem_orderedTuples.mp hx).2
  have hb0 := gapTuples_global_bounds hxm hg 0
  have hbl := gapTuples_global_bounds hxm hg (Fin.last n)
  refine mem_orderedTuples.mpr ⟨?_, strictMono_of_monotone_residues
    (cyclicSuccessor_monotone (gapTuples_monotone hg) (by omega))
    ((cyclicSuccessor_residue_injective_iff N y).mpr hi)⟩
  intro k
  by_cases hk : k = Fin.last n
  · rw [hk, cyclicSuccessorPositions_last]
    have hxlast := ((mem_orderedTuples.mp hx).1 (Fin.last n)).1
    omega
  · obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
    rw [cyclicSuccessorPositions_castSucc]
    have hyb := (mem_gapTuples.mp hg) l.succ
    rw [cyclicPredecessorPositions_succ] at hyb
    have hxlo := ((mem_orderedTuples.mp hx).1 l.castSucc).1
    have hxhi := ((mem_orderedTuples.mp hx).1 l.succ).2
    omega

/-- The nonnegative-first gap tuples are exactly the ordinary lower orientation. -/
theorem nonnegative_distinctGapTuples {N n : ℕ} {x : Fin (n + 1) → ℤ}
    (hx : x ∈ orderedTuples N (n + 1)) :
    (distinctGapTuples N x).filter (fun y => 0 ≤ y 0) =
      (orderedTuples N (n + 1)).filter (fun y => y ∈ gapTuples N x) := by
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨hy, h0⟩
    exact ⟨nonnegative_gapTuple_ordered hx hy h0, (mem_filter.mp hy).1⟩
  · rintro ⟨hy, hg⟩
    exact ⟨mem_filter.mpr ⟨hg, orderedTuples_residue_injective hy⟩,
      ((mem_orderedTuples.mp hy).1 0).1⟩

/-- The negative-first gap tuples are precisely the shifted ordinary upper orientation. -/
theorem negative_distinctGapTuples {N n : ℕ} {x : Fin (n + 1) → ℤ}
    (hx : x ∈ orderedTuples N (n + 1)) :
    (distinctGapTuples N x).filter (fun y => ¬ 0 ≤ y 0) =
      ((orderedTuples N (n + 1)).filter
        (fun y => cyclicPredecessorPositions N y ∈ gapTuples N x)).image
          (cyclicPredecessorPositions N) := by
  ext y
  constructor
  · intro hy
    obtain ⟨hg, h0⟩ := mem_filter.mp hy
    refine mem_image.mpr ⟨cyclicSuccessorPositions N y, ?_, cyclicPredecessor_successor N y⟩
    exact mem_filter.mpr ⟨negative_gapTuple_successor_ordered hx hg (lt_of_not_ge h0),
      by simpa using (mem_filter.mp hg).1⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨ho, hg⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hg, ?_⟩, ?_⟩
    · exact (cyclicPredecessor_residue_injective_iff N z).mpr (orderedTuples_residue_injective ho)
    · rw [cyclicPredecessorPositions_zero]
      have hb := ((mem_orderedTuples.mp ho).1 (Fin.last n)).2
      omega

/-- The exact finite cyclic-gap reindexing, for an arbitrary complex summand.
The diagonal has one representative in each of these disjoint sign classes. -/
theorem sum_distinctGapTuples_reindex {N n : ℕ} {x : Fin (n + 1) → ℤ}
    (hx : x ∈ orderedTuples N (n + 1)) (F : (Fin (n + 1) → ℤ) → ℂ) :
    ∑ y ∈ distinctGapTuples N x, F y =
      (∑ y ∈ (orderedTuples N (n + 1)).filter (fun y => y ∈ gapTuples N x), F y) +
      ∑ y ∈ (orderedTuples N (n + 1)).filter
        (fun y => cyclicPredecessorPositions N y ∈ gapTuples N x),
          F (cyclicPredecessorPositions N y) := by
  rw [← Finset.sum_filter_add_sum_filter_not (distinctGapTuples N x) (fun y => 0 ≤ y 0) F,
    nonnegative_distinctGapTuples hx, negative_distinctGapTuples hx,
    Finset.sum_image cyclicPredecessorPositions_injective.injOn]

/-!
# Splitting the transfer action into the two interlacing orientations

Companion paper, equation `eq:V_on_phi`. The diagonal is counted once in each orientation.
This finite identity precedes the cyclic gap reindexing and uses the actual entries of (1.5).
-/

/-- The two weak interlacing orientations coincide only on the diagonal. -/
theorem interlacedLE_antisymm {N : ℕ} {x y : Finset (Fin N)}
    (hxy : InterlacedLE x y) (hyx : InterlacedLE y x) : x = y := by
  cases N with
  | zero => exact Subsingleton.elim ..
  | succ m =>
    apply (eq_iff_Dd_zero x y).mpr
    intro i
    have h1 := ((interlacedLE_iff x y).mp hxy).2 i
    have h2 := ((interlacedLE_iff y x).mp hyx).2 i
    unfold Dd
    omega

/-- The entry (1.5) is the sum of its two oriented interlacing contributions. -/
theorem transferMatrix_eq_two_orientations {N : ℕ} (c : ℝ) (x y : Finset (Fin N)) :
    transferMatrix N c x y =
      (if InterlacedLE y x then c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card else 0) +
      (if InterlacedLE x y then c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card else 0) := by
  by_cases he : x = y
  · subst y
    norm_num [transferMatrix_apply_self, (interlacedLE_iff x x).mpr]
  · have hn : ¬ (InterlacedLE x y ∧ InterlacedLE y x) :=
      fun h => he (interlacedLE_antisymm h.1 h.2)
    rw [transferMatrix_apply]
    by_cases hxy : InterlacedLE x y <;> by_cases hyx : InterlacedLE y x
    · simp_all
    · simp [he, Interlaced, hxy, hyx]
    · simp [he, Interlaced, hxy, hyx]
    · simp [he, Interlaced, hxy, hyx]

/-!
# The gap weight equals the actual transfer weight

Each gap coordinate agrees with a row particle modulo N exactly at a gap endpoint.
This proves the extended-weight formula, including the endpoint across the seam.
-/

/-- Within a gap, the only residues occupied by the base row are its endpoints. -/
theorem gap_coordinate_occupied_iff {N n : ℕ} {x y : Fin (n + 1) → ℤ}
    (hx : StrictMono x) (hspan : x (Fin.last n) - x 0 < N)
    (hy : y ∈ gapTuples N x) (k : Fin (n + 1)) :
    (∃ j, y k % N = x j % N) ↔
      y k = cyclicPredecessorPositions N x k ∨ y k = x k := by
  have hbase : ∀ j, x (Fin.last n) - N < x j ∧ x j ≤ x (Fin.last n) := by
    intro j
    have h0 := hx.monotone (Fin.zero_le j)
    exact ⟨by omega, hx.monotone (Fin.le_last j)⟩
  have hb := gapTuples_global_bounds hx hy k
  have hu := ((mem_gapTuples.mp hy) k).2
  constructor
  · rintro ⟨j, he⟩
    have hxj := hbase j
    have heq : x j = y k ∨ x j - y k = N := by
      by_cases hp : x j - y k = N
      · exact Or.inr hp
      · left
        have hz := Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp he) (abs_lt.mpr ⟨by omega, by omega⟩)
        omega
    rcases heq with heq | hp
    · induction k using Fin.cases with
      | zero =>
        have hx0 := hx.monotone (Fin.zero_le j)
        omega
      | succ k =>
        have hl := ((mem_gapTuples.mp hy) k.succ).1
        rw [cyclicPredecessorPositions_succ] at hl
        by_cases hj : j ≤ k.castSucc
        · have hjx := hx.monotone hj
          exact Or.inl (by rw [cyclicPredecessorPositions_succ]; omega)
        · have hj' : k.succ ≤ j := by
            change k.val + 1 ≤ j.val
            have hnj : ¬ j.val ≤ k.val := hj
            omega
          have hjx := hx.monotone hj'
          omega
    · have hyk : y k = x (Fin.last n) - N := by omega
      have hk : k = 0 := by
        by_contra hk
        obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hk
        have hl := ((mem_gapTuples.mp hy) l.succ).1
        rw [cyclicPredecessorPositions_succ] at hl
        have hxl := hbase l.castSucc
        omega
      simp_all
  · rintro (hl | hu)
    · induction k using Fin.cases with
      | zero =>
        refine ⟨Fin.last n, ?_⟩
        simp [*]
      | succ k =>
        refine ⟨k.castSucc, ?_⟩
        simp_all
    · solve_by_elim

/-- Rewrite the extended weight as a product testing occupied residues. -/
theorem gapWeight_eq_residue_product {N n : ℕ} (c : ℝ) {x y : Fin (n + 1) → ℤ}
    (hx : StrictMono x) (hspan : x (Fin.last n) - x 0 < N)
    (hy : y ∈ gapTuples N x) :
    gapWeight c N x y =
      ∏ k, if (∃ j, y k % N = x j % N) then 1 else (c : ℂ) ^ 2 := by
  simp_all [gapWeight, gap_coordinate_occupied_iff]

/-- The exponent in (1.5) is twice the number of particles of y outside x. -/
theorem transfer_exponent_eq_twice_sdiff {N : ℕ} {x y : Finset (Fin N)} (hcard : x.card = y.card) :
    (univ.filter fun i => Psi x i ≠ Psi y i).card = 2 * (y \ x).card := by
  have he : univ.filter fun i => Psi x i ≠ Psi y i = (x \ y) ∪ (y \ x) := by
    grind [mem_filter, mem_sdiff, Psi]
  rw [he, card_union_of_disjoint (disjoint_left.mpr fun i hi hj =>
    (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1), Finset.card_sdiff_comm hcard]
  omega

/-- Enumerating occupied residues of an actual state recovers its membership test. -/
theorem positions_occupied_iff {N n : ℕ} (x : State N n) (i : Fin N) :
    (∃ j, i.val % N = positions x j % N) ↔ i ∈ x.1 := by
  have hi : (i.val : ℤ) % N = i.val := Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)
  simp [hi]
  constructor
  · rintro ⟨j, hj⟩
    have hpos := (mem_orderedTuples.mp (positions_mem_orderedTuples x)).1 j
    rw [Int.emod_eq_of_lt hpos.1 hpos.2] at hj
    have he : x.1.orderEmbOfFin x.2 j = i := by
      apply Fin.ext
      unfold positions at hj
      exact_mod_cast hj.symm
    aesop
  · intro hi
    have hr : i ∈ Set.range (x.1.orderEmbOfFin x.2) := by
      simp_all
    obtain ⟨j, rfl⟩ := hr
    refine ⟨j, ?_⟩
    have hpos := (mem_orderedTuples.mp (positions_mem_orderedTuples x)).1 j
    exact (Int.emod_eq_of_lt hpos.1 hpos.2).symm

/-- Product of the outside-particle weights, in the actual increasing enumeration. -/
theorem positions_outside_product {N m : ℕ} (c : ℝ) (x y : State N m) :
    (∏ k, if y.1.orderEmbOfFin y.2 k ∈ x.1 then (1 : ℂ) else c ^ 2) =
      c ^ (univ.filter fun i => Psi x.1 i ≠ Psi y.1 i).card := by
  calc
    _ = ∏ i ∈ y.1, if i ∈ x.1 then (1 : ℂ) else c ^ 2 := by
      calc
        _ = ∏ i ∈ univ.image (y.1.orderEmbOfFin y.2),
            if i ∈ x.1 then (1 : ℂ) else c ^ 2 :=
          (Finset.prod_image (y.1.orderEmbOfFin y.2).injective.injOn).symm
        _ = _ := by rw [image_orderEmbOfFin_univ]
    _ = (c ^ 2) ^ (y.1 \ x.1).card := by
      simp [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, Finset.filter_notMem_eq_sdiff]
    _ = _ := by
      simp [← pow_mul, transfer_exponent_eq_twice_sdiff (x.2.trans y.2.symm)]

/-- The lower orientation's gap weight is the exact complexified entry weight. -/
theorem gapWeight_positions {N n : ℕ} (c : ℝ) (x y : State N (n + 1))
    (hy : positions y ∈ gapTuples N (positions x)) :
    gapWeight c N (positions x) (positions y) =
      c ^ (univ.filter fun i => Psi x.1 i ≠ Psi y.1 i).card := by
  rw [gapWeight_eq_residue_product c (positions_strictMono x) (positions_span_lt x) hy]
  have he : ∀ k, (∃ j, positions y k % N = positions x j % N) ↔
      y.1.orderEmbOfFin y.2 k ∈ x.1 := fun k => positions_occupied_iff x _
  simp_rw [he]
  exact positions_outside_product ..

/-- The shifted upper orientation has the same actual entry weight, including the seam. -/
theorem gapWeight_shift_positions {N n : ℕ} (c : ℝ) (x y : State N (n + 1))
    (hy : cyclicPredecessorPositions N (positions y) ∈ gapTuples N (positions x)) :
    gapWeight c N (positions x) (cyclicPredecessorPositions N (positions y)) =
      c ^ (univ.filter fun i => Psi x.1 i ≠ Psi y.1 i).card := by
  rw [gapWeight_eq_residue_product c (positions_strictMono x) (positions_span_lt x) hy]
  simp_rw [cyclicPredecessor_residue]
  rw [Equiv.prod_comp (finRotate (n + 1)).symm (fun k =>
    if (∃ j, positions y k % N = positions x j % N) then (1 : ℂ) else c ^ 2)]
  have he : ∀ k, (∃ j, positions y k % N = positions x j % N) ↔
      y.1.orderEmbOfFin y.2 k ∈ x.1 := fun k => positions_occupied_iff x _
  simp_rw [he]
  exact positions_outside_product ..

/-!
# The actual transfer action as the cyclic gap sum

Companion paper, Corollary `cor:expressionRsi`. Both ordinary orientations are
reindexed with their actual weights; modulo-N distinctness is part of the finite sum.
-/

/-- The finite gap reindexing, directly over the actual row states. -/
theorem sum_distinctGapTuples_eq_sum_states {N n : ℕ} (x : State N (n + 1))
    (F : (Fin (n + 1) → ℤ) → ℂ) :
    ∑ y ∈ distinctGapTuples N (positions x), F y =
      (∑ y : State N (n + 1), if InterlacedLE y.1 x.1 then F (positions y) else 0) +
      ∑ y : State N (n + 1), if InterlacedLE x.1 y.1 then
        F (cyclicPredecessorPositions N (positions y)) else 0 := by
  rw [sum_distinctGapTuples_reindex (positions_mem_orderedTuples x)]
  congr 1
  · rw [Finset.sum_filter, ← sum_states_eq_sum_orderedTuples]
    simp only [← interlacedLE_iff_positions_mem_gapTuples]
  · rw [Finset.sum_filter, ← sum_states_eq_sum_orderedTuples]
    simp only [← interlacedLE_iff_shift_positions_mem_gapTuples]

/-- The coordinate wave is invariant under the lifted cyclic predecessor shift. -/
theorem coordinateWave_cyclicPredecessor {N n : ℕ} {Δ : ℝ} (hΔ : Δ < -1)
    (p : Fin (n + 1) → ℝ) (hBE : BetheEquations N Δ p) (y : Fin (n + 1) → ℤ) :
    coordinateWave Δ p y = coordinateWave Δ p (cyclicPredecessorPositions N y) := by
  simpa [coordinateWave] using toroidal_change_of_variables hΔ p hBE y (fun _ => 1)

/-- Expanding the amplitude-weighted finite gap sums gives the coordinate wave summand. -/
theorem sum_amplitude_cyclicGapSum {N n : ℕ} (c Δ : ℝ) (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) :
    ∑ σ, amplitude Δ p σ * cyclicGapSum c N x p σ =
      ∑ y ∈ distinctGapTuples N x, gapWeight c N x y * coordinateWave Δ p y := by
  simp [cyclicGapSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [coordinateWave, Finset.mul_sum]
  grind

/-- Corollary `cor:expressionRsi`: the gap sum is the action of the actual transfer matrix.
No relation between c and Δ is needed for this combinatorial/toroidal step. -/
theorem block_gap_sum {N n : ℕ} (c : ℝ) {Δ : ℝ} (hΔ : Δ < -1)
    (p : Fin (n + 1) → ℝ) (hBE : BetheEquations N Δ p) (x : State N (n + 1)) :
    ((transferBlock N c (n+1)).map (algebraMap ℝ ℂ) *ᵥ blockWave Δ p) x =
      ∑ σ, amplitude Δ p σ * cyclicGapSum c N (positions x) p σ := by
  rw [sum_amplitude_cyclicGapSum,
    sum_distinctGapTuples_eq_sum_states,
    Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  change transferMatrix N c x.1 y.1 * coordinateWave Δ p (positions y) = _
  rw [transferMatrix_eq_two_orientations]
  have hl := (interlacedLE_iff_positions_mem_gapTuples x y).mp
  have hu := (interlacedLE_iff_shift_positions_mem_gapTuples x y).mp
  simp [← coordinateWave_cyclicPredecessor hΔ p hBE (positions y)]
  split_ifs <;> simp [*, gapWeight_positions, gapWeight_shift_positions, add_mul]

end PottsDiscontinuity.BetheAnsatz
