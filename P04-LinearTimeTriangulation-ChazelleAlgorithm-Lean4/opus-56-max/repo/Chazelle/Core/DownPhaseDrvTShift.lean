module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseTransMain

/-!
# Down-phase transition (D2), part 1: the inner-side shift, explicitly

For the top chain `C` of a simple polygon `Q` with distinct heights, the interior walk of `Q`
(`interiorWalk Q`) runs along one side of the double boundary of `C`: chain walk vertex
`j + c₀` is interior walk vertex `j` for `j ≤ m` (`Trans.exists_shift`).  Here the shift is
given explicitly (`c0 C li = i0 C li + 6`, `i0` the side-`A` tour index of chain edge `0` if
`LeftInside Q`, else of chain edge `m`), so that the RAM can compute it from the top index, the
orientation bit `sideBeta` and the `LeftInside` bit:

* `shift_c0`: `Trans.Shift Q C (c0 C li)`;
* `uturn_zero`, `uturn_last`: when the interior walk vertex `0` (resp. `m`) is not the top
  vertex, the chain walk turns around there (the walk vertices before and after it agree);
* `sideLeft_uturn`: at such a turn every horizontal direction is in the left sector;
* `idxI`: the input index of an interior walk vertex.
-/

namespace Chazelle.Core.DrvT

@[expose] public section

open Set
open Chazelle.Chain (sideLeft sideLeftOf sideE sideCcw sideCross sideDot)
open TourA (sA tourA)

variable {j n p : ℕ} {a x : Point}

variable {Q : Polygon} {C : Chain}

/-- The input index of interior walk vertex `j` (`n` vertices). -/
def idxI (li : Bool) (n j : ℕ) : ℕ := if li then j else n - 1 - j

/-- **The tour index** of interior walk vertex `0`: the side-`A` tour index of chain edge `0`
(if `LeftInside`) or of chain edge `m`. -/
noncomputable def i0 (C : Chain) (li : Bool) : ℕ := tourA C C.sideBeta (if li then 0 else C.m)

/-- **The inner-side shift** of the top chain. -/
noncomputable def c0 (C : Chain) (li : Bool) : ℕ := i0 C li + 6

theorem iw_vtx_idx {li : Bool} (hli : li = true ↔ Q.LeftInside) (hj : j < Q.n) :
    Q.interiorWalk.vtx j = Q.vtx (idxI li Q.n j) := by
  grind [Polygon.n, idxI, Polygon.vtx, Polygon.interiorWalk]

theorem idxI_lt {li : Bool} (hj : j < n) : idxI li n j < n := by
  grind [idxI]

/-- The tour start residue at `i0`. -/
theorem mod_i0 (li : Bool) :
    (C.sideS C.sideBeta + i0 C li) % (2 * C.m) = if li then 0 else C.m := by
  have hm := C.one_le
  unfold i0
  split_ifs with h
  · exact auto TourA.mod_tourA
  · exact auto TourA.mod_tourA

/-- `sA` is the reduced tour start. -/
theorem sA_eq : sA C C.sideBeta = C.sideS C.sideBeta % (2 * C.m) := rfl

/-- The value of `i0` in terms of `sA`. -/
theorem i0_eq (li : Bool) :
    i0 C li = if li then (2 * C.m - sA C C.sideBeta) % (2 * C.m)
      else (3 * C.m - sA C C.sideBeta) % (2 * C.m) := by
  grind [tourA, i0]

/-- **`sA` and the top index.** -/
theorem sA_top : (sA C C.sideBeta = C.topIdx ∧ C.topIdx < 2 * C.m) ∨
    (sA C C.sideBeta = 2 * C.m - C.topIdx ∧ 0 < C.topIdx) := by
  have hT := C.topIdx_le
  have hm := C.one_le
  rcases C.sideS_mod C.sideBeta with ⟨h, -⟩ | ⟨h, h0, -⟩
  all_goals grind [sA]

theorem sA_lt' : sA C C.sideBeta < 2 * C.m := TourA.sA_lt

/-- `sA = 0` exactly when the top is the first vertex. -/
theorem sA_zero_iff : sA C C.sideBeta = 0 ↔ C.topIdx = 0 := by
  grind [sA_top, Chain.topIdx]

/-- `sA = m` exactly when the top is the last vertex. -/
theorem sA_m_iff : sA C C.sideBeta = C.m ↔ C.topIdx = C.m := by
  grind [sA_top, Chain.topIdx]

variable (hQ : Q.Simple) (T : Trans.Top Q C) (hD : Trans.DistinctH Q) {li : Bool}
  (hli : li = true ↔ Q.LeftInside)
include hQ T hD hli

/-- `i0 ≤ m`. -/
theorem i0_le : i0 C li ≤ C.m := by
  have hm := C.one_le
  obtain ⟨hL1, hL2⟩ := auto Trans.sA_inner
  rw [i0_eq]
  by_cases h : li = true
  · rw [ite_eq_left h]
    rcases hL1 (hli.1 h) with h0 | h0
    · rw [h0, Nat.sub_zero, Nat.mod_self]; omega
    · rw [auto Nat.mod_eq_of_lt]; omega
  · rw [ite_eq_right h, show 3 * C.m - sA C C.sideBeta = (C.m - sA C C.sideBeta) + 2 * C.m by grind,
      Nat.add_mod_right, auto Nat.mod_eq_of_lt]
    omega

set_option hygiene false

local macro "have_hv_6" : tactic => `(tactic| (
    have hv : ∀ k, k ≤ C.m → C.vertex k = Q.vtx k := fun k hk => auto T.vertex_eq))

/-- **Chain walk vertex `j + c₀` is interior walk vertex `j`.** -/
theorem vtx_c0 (hj : j ≤ C.m) :
    (C.sideWalk C.sideBeta).vtx (j + c0 C li) = Q.interiorWalk.vtx j := by
  have hm := C.one_le
  have hmn := T.hm
  have hle := auto i0_le
  unfold c0
  rwd [show j + (i0 C li + 6) = (j + i0 C li) + 6 by ring,
    C.sideWalk_vtx_tour, iw_vtx_idx]
  unfold Chain.sideTour
  rw [Chain.sideIdx_eq, show C.sideS C.sideBeta + (j + i0 C li) =
      (C.sideS C.sideBeta + i0 C li) + j by ring, Nat.add_mod, mod_i0 li]
  have_hv_6
  unfold idxI
  by_cases h : li = true
  · simp only [h, ite_true, zero_add, Nat.mod_mod]
    rwd [Nat.mod_eq_of_lt]
    grind
  · simp only [h, Bool.false_eq_true, ite_false]
    rw [Nat.mod_eq_of_lt (show j < 2 * C.m by omega)]
    rcases hj.lt_or_eq with hj' | rfl
    · rwd [Nat.mod_eq_of_lt]
      unfold sideE
      grind
    · rwd [show C.m + C.m = 2 * C.m by ring,
        Nat.mod_self, Chazelle.Chain.sideE_zero, hv]
      grind

/-- **The explicit shift.** -/
theorem shift_c0 : Trans.Shift Q C (c0 C li) := by
  have hle := auto i0_le
  exact ⟨by unfold c0; omega, by unfold c0; omega, fun j hj => auto vtx_c0⟩

/-- **The turn at interior walk vertex `0`**: unless it is the top vertex, the chain walk comes
back from interior walk vertex `1` and goes on to it. -/
theorem uturn_zero (hne : Q.interiorWalk.vtx 0 ≠ C.top) :
    1 ≤ i0 C li ∧ (C.sideWalk C.sideBeta).vtx (c0 C li - 1) = Q.interiorWalk.vtx 1 := by
  have hm := C.one_le
  have hmn := T.hm
  have hle := auto i0_le
  have hr := mod_i0 (C := C) li
  have_hv_6
  have h1 : 1 ≤ i0 C li := by
    by_contra h0
    apply hne
    rwd [show C.top = Q.vtx C.topIdx from hv _ C.topIdx_le, iw_vtx_idx]
    grind [idxI, sA_m_iff, sA_zero_iff, sA]
  refine ⟨h1, ?_⟩
  unfold c0
  rwd [show i0 C li + 6 - 1 = (i0 C li - 1) + 6 by omega, C.sideWalk_vtx_tour,
    iw_vtx_idx]
  unfold Chain.sideTour
  rw [Chain.sideIdx_eq]
  -- the residue before `i0`
  set q := (C.sideS C.sideBeta + (i0 C li - 1)) % (2 * C.m) with hq
  have hqlt : q < 2 * C.m := auto Nat.mod_lt
  have hsucc : (q + 1) % (2 * C.m) = if li then 0 else C.m := by
    grind
  unfold idxI
  by_cases h : li = true
  · rw [ite_eq_left h] at hsucc ⊢
    rw [show q = 2 * C.m - 1 by
        rcases (show q + 1 < 2 * C.m ∨ q + 1 = 2 * C.m by omega) with h2 | h2
        · rw [Nat.mod_eq_of_lt h2] at hsucc; omega
        omega, auto hv]
    congr 1; grind
  · rw [ite_eq_right h] at hsucc ⊢
    rw [show q = C.m - 1 by
        rcases (show q + 1 < 2 * C.m ∨ q + 1 = 2 * C.m by omega) with h2 | h2
        · rw [Nat.mod_eq_of_lt h2] at hsucc; omega
        · rw [h2, Nat.mod_self] at hsucc; omega, auto hv]
    grind

/-- **The turn at interior walk vertex `m`**: unless it is the top vertex, the chain walk goes
back to interior walk vertex `m - 1`. -/
theorem uturn_last (hne : Q.interiorWalk.vtx C.m ≠ C.top) :
    i0 C li < C.m ∧
      (C.sideWalk C.sideBeta).vtx (c0 C li + C.m + 1) = Q.interiorWalk.vtx (C.m - 1) := by
  have hm := C.one_le
  have hmn := T.hm
  have hle := auto i0_le
  have hs := sA_lt' (C := C)
  obtain ⟨hL1, hL2⟩ := auto Trans.sA_inner
  have_hv_6
  have h1 : i0 C li < C.m := by
    by_contra h0
    push Not at h0
    have hi0 : i0 C li = C.m := by omega
    apply hne
    rwd [show C.top = Q.vtx C.topIdx from hv _ C.topIdx_le, iw_vtx_idx]
    unfold idxI
    rw [i0_eq] at hi0
    by_cases h : li = true
    · rw [ite_eq_left h] at hi0 ⊢
      rw [sA_m_iff.1 (by
          by_cases h00 : sA C C.sideBeta = 0
          · rw [h00, Nat.sub_zero, Nat.mod_self] at hi0; omega
          · rw [auto Nat.mod_eq_of_lt] at hi0; omega)]
    · rw [ite_eq_right h] at hi0 ⊢
      have h2 := hL2 fun h' => h (hli.2 h')
      rwd [show 3 * C.m - sA C C.sideBeta = (C.m - sA C C.sideBeta) + 2 * C.m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt] at hi0
      rwd [sA_zero_iff.1]
      grind
  refine ⟨h1, ?_⟩
  unfold c0
  rwd [show i0 C li + 6 + C.m + 1 = (i0 C li + C.m + 1) + 6 by ring,
    C.sideWalk_vtx_tour, iw_vtx_idx]
  unfold Chain.sideTour
  rw [Chain.sideIdx_eq, show C.sideS C.sideBeta + (i0 C li + C.m + 1) =
      (C.sideS C.sideBeta + i0 C li) + (C.m + 1) by ring, Nat.add_mod, mod_i0 li]
  unfold idxI
  by_cases h : li = true
  · simp only [h, ite_true, zero_add, Nat.mod_mod]
    rcases (show C.m + 1 < 2 * C.m ∨ C.m + 1 = 2 * C.m by omega) with h2 | h2
    · rw [Nat.mod_eq_of_lt h2, auto hv]
      congr 1; grind
    · grind
  · simp only [h, Bool.false_eq_true, ite_false]
    rcases (show C.m + 1 < 2 * C.m ∨ C.m + 1 = 2 * C.m by omega) with h2 | h2
    · rw [Nat.mod_eq_of_lt h2, show C.m + (C.m + 1) = 1 + 2 * C.m by ring, Nat.add_mod_right,
        auto Nat.mod_eq_of_lt, auto hv]
      congr 1; grind
    · grind

omit hQ T hD hli in
/-- **At a turn every horizontal direction is in the left sector.** -/
theorem sideLeft_uturn {W : Polygon}
    (hprev : W.vtx ((p + W.n - 1) % W.n) = a) (hnext : W.vtx ((p + 1) % W.n) = a)
    (ha : a.2 ≠ (W.vtx p).2) (hx : x.2 = (W.vtx p).2) (hxv : x ≠ W.vtx p) :
    sideLeft W p 0 x := by
  rw [Chazelle.Chain.sideLeft_zero, hprev, hnext]
  right; right; right
  refine ⟨Chazelle.Chain.sideCross_self _, auto Chazelle.Chain.sideDot_self_pos, Or.inl ?_⟩
  unfold_sideCross
