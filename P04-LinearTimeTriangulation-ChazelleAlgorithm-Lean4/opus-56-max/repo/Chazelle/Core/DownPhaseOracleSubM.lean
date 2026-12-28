module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseOracleTop
public import Chazelle.Core.BruteCorner

/-!
# WP-M (E7-B, part 8): the mathematics of one sub-query

A sub-query of the interior oracles serves a subarc of `L ≤ n - 1` walk edges of the interior
walk of `Q` from the walk vertex `u` through the chain `C = ch Q u L` of `Q` (start
`cs = cStart Q u L`, `L` edges).  This file collects the facts the RAM needs about `C`:

* `ch_vertex`: the chain vertices are `Q.vtx ((cs + k) mod n)`;
* `rng_of`, `of_rng`: the vertex set of `C` is the union of the index ranges
  `[cs, y₁] ∪ [x₂, y₂]` (`y₁ = min (cs + L) (n - 1)`; the second range is `[0, cs + L - n]` when the
  chain passes the last edge, `[cs, cs]` otherwise);
* `topIdx_ch`: the top index is `(v + n - cs) mod n` for the highest chain vertex `v`;
* `sideBeta_ch`: the orientation bit from six sign tests at the top (indices modulo `n`);
* `cVtx_ch`, `hitSym_ch`: the boundary symbolic point of a chain-model hit, in closed form;
* `firstHit_union`, `noHit_union`: first hits on a union of two point sets.
-/

namespace Chazelle.Core.IOrc

@[expose] public section

open Set
open Chazelle.Chain (sideE sideInArc)
open Chazelle.Visibility (rayPt)

variable {n cs L k v u s T j i e h : ℕ} {C : Chain}

variable {Q : Polygon}

/-! ## The chain of a stretch -/

/-! ## The vertex ranges of a chain -/

/-- The end of the first index range. -/
def rY1 (n cs L : ℕ) : ℕ := if cs + L < n then cs + L else n - 1

/-- The start of the second index range. -/
def rX2 (n cs L : ℕ) : ℕ := if cs + L < n then cs else 0

/-- The end of the second index range. -/
def rY2 (n cs L : ℕ) : ℕ := if cs + L < n then cs else cs + L - n

/-- The vertex indices of a chain of `L ≤ n - 1` edges from `cs`. -/
def InCh (n cs L v : ℕ) : Prop := ∃ k, k ≤ L ∧ v = (cs + k) % n

attribute [grind =] rY1 rX2 rY2 InCh

section
variable (hcs : cs < n)
include hcs

theorem rng_of (hL : L < n) (hk : k ≤ L) :
    (cs ≤ (cs + k) % n ∧ (cs + k) % n ≤ rY1 n cs L) ∨
      (rX2 n cs L ≤ (cs + k) % n ∧ (cs + k) % n ≤ rY2 n cs L) := by
  unfold rY1 rX2 rY2
  by_cases h : cs + k < n
  · left; rw [Nat.mod_eq_of_lt h]; grind
  · right
    rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
    grind

theorem of_rng1 (h1 : cs ≤ v) (h2 : v ≤ rY1 n cs L) :
    InCh n cs L v := by
  refine ⟨v - cs, by grind, ?_⟩
  rw [show cs + (v - cs) = v by omega, auto Nat.mod_eq_of_lt]

theorem of_rng2 (hL : L < n) (h1 : rX2 n cs L ≤ v)
    (h2 : v ≤ rY2 n cs L) : InCh n cs L v := by
  unfold rX2 rY2 at *
  by_cases h : cs + L < n
  · rw [ite_eq_left h] at h1 h2
    exact ⟨0, by omega, by rw [Nat.add_zero, Nat.mod_eq_of_lt hcs]; omega⟩
  · rw [ite_eq_right h] at h1 h2
    refine ⟨v + n - cs, by omega, ?_⟩
    rwd [show cs + (v + n - cs) = v + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]

end

theorem rX2_le (_hcs : cs < n) (_hL : L < n) : rX2 n cs L ≤ rY2 n cs L := by
  grind

theorem cs_le_rY1 (hcs : cs < n) : cs ≤ rY1 n cs L := by
  grind

theorem rY1_sub : rY1 n cs L - cs ≤ L := by
  grind

theorem rY2_sub (hcs : cs < n) : rY2 n cs L - rX2 n cs L ≤ L := by
  grind

/-! ## The top of the chain -/

/-- **The top index of the chain of a stretch** from its highest vertex `v` (distinct heights). -/
theorem topIdx_ch (hD : Q.DistinctHeights) {h1 : 1 ≤ L} {h2 : L + 1 ≤ Q.n}
 (hv : InCh Q.n (cStart Q u L) L v)
    (hmax : ∀ k, k ≤ L → (Q.vtx ((cStart Q u L + k) % Q.n)).2 ≤ (Q.vtx v).2)
    (hu : cStart Q u L < Q.n) :
    (ch Q u L h1 h2).topIdx = (v + Q.n - cStart Q u L) % Q.n ∧
      (cStart Q u L + (ch Q u L h1 h2).topIdx) % Q.n = v := by
  obtain ⟨j, hj, rfl⟩ := hv
  have hT :=
    topIdx_of_max (C := ch Q u L h1 h2) hD hj fun k hk => by
      exact hmax k hk
  refine ⟨?_, by grind⟩
  rw [hT]
  by_cases h : cStart Q u L + j < Q.n
  · rw [(Nat.mod_eq_of_lt h), show cStart Q u L + j + Q.n - cStart Q u L = j + Q.n by omega,
      Nat.add_mod_right, auto Nat.mod_eq_of_lt]
  · rw [show (cStart Q u L + j) % Q.n = cStart Q u L + j - Q.n by
        rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt], show cStart Q u L + j - Q.n + Q.n - cStart Q u L = j by omega, auto Nat.mod_eq_of_lt]

/-! ## The orientation bit -/

/-- The combination of the six sign tests giving the orientation bit (`BruteCorner.sideBeta_iff`)
for the vertices `A`, `T`, `B` before, at and after the top. -/
def BetaF (A T B : Point) : Prop :=
  (0 < det A T B ∧ T.1 < B.1 ∧ A.1 < T.1) ∨
    (¬ 0 < det A T B ∧ ¬ det A T B = 0 ∧ (T.1 < B.1 ∨ A.1 < T.1)) ∨
    (det A T B = 0 ∧ T.2 < B.2 ∧ T.1 < B.1) ∨ (det A T B = 0 ∧ B.2 < T.2)

theorem prev_idx (hn : 1 < n) (hT : 1 ≤ T) :
    (s + (T - 1)) % n = ((s + T) % n + n - 1) % n := auto sub_idx

/-- **The orientation bit of a chain of `Q`** (top not the first vertex), with the vertex indices
of `Q` taken modulo `n`. -/
theorem sideBeta_ch (hC : C.P = Q) (hD : Q.DistinctHeights) (hT0 : 0 < C.topIdx)
 (hv : v = (C.s + C.topIdx) % Q.n) :
    C.sideBeta = true ↔ BetaF (Q.vtx ((v + Q.n - 1) % Q.n)) (Q.vtx v) (Q.vtx ((v + 1) % Q.n)) := by
  have hn : 1 < Q.n := by have := C.add_one_le; grind [Chain.topIdx]
  have eA : C.vertex (C.topIdx - 1) = Q.vtx ((v + Q.n - 1) % Q.n) := by
    show C.P.vtx ((C.s + (C.topIdx - 1)) % C.P.n) = _
    grind [prev_idx]
  rw [auto Brute.sideBeta_iff, eA, show C.top = Q.vtx v by
      show C.P.vtx ((C.s + C.topIdx) % C.P.n) = _
      grind, show C.vertex (C.topIdx + 1) = Q.vtx ((v + 1) % Q.n) by
      show C.P.vtx ((C.s + (C.topIdx + 1)) % C.P.n) = _
      rw [hC, hv, Nat.mod_add_mod, Nat.add_assoc]]
  grind [BetaF]

/-! ## The boundary symbolic point of a hit, in closed form -/

/-- The tour start: `sideS`. -/
def sSV (β : Bool) (T L : ℕ) : ℕ := if β then T else 2 * L - T

/-- `j mod 2L` for `j < 6L`, by two conditional subtractions. -/
def mod2 (L j : ℕ) : ℕ :=
  if 2 * L ≤ (if 2 * L ≤ j then j - 2 * L else j) then (if 2 * L ≤ j then j - 2 * L else j) - 2 * L
  else (if 2 * L ≤ j then j - 2 * L else j)

attribute [grind =] mod2

theorem mod2_eq (_hL : 1 ≤ L) (hj : j < 6 * L) : mod2 L j = j % (2 * L) := by
  unfold mod2
  by_cases h1 : 2 * L ≤ j
  · rw [ite_eq_left h1]
    by_cases h2 : 2 * L ≤ j - 2 * L
    · rwd [ite_eq_left h2, Nat.mod_eq_sub_mod h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt]
    · rwd [ite_eq_right h2, Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt]
  · rwd [ite_eq_right h1, ite_eq_right h1, Nat.mod_eq_of_lt]

/-- The vertex index of `Q` at the walk vertex `6 + i` (`i ≤ 2L`) of the chain model. -/
def cVtxV (n cs L S i : ℕ) : ℕ :=
  (cs + sideE L (mod2 L (S + i))) % n

attribute [grind =] cVtxV

theorem cVtx_ch (hi : i ≤ 2 * C.m) :
    cVtx C (i + 6) = cVtxV C.P.n C.s C.m (sSV C.sideBeta C.topIdx C.m) i := by
  unfold cVtx cVtxV Chain.sideIdx
  have hT := C.topIdx_le
  have hm := C.one_le
  rw [show i + 6 - 6 = i by omega, show C.sideS C.sideBeta = sSV C.sideBeta C.topIdx C.m by
      rfl, mod2_eq hm (by grind [sSV])]

/-- **The boundary symbolic point of a chain-model position**, in closed form (`v` the top vertex
of `Q`, `S` the tour start). -/
noncomputable def hitSymV (n cs L S v e h : ℕ) : SymPt := by
  classical
  exact if e < 6 ∨ 2 * L + 6 ≤ e then .vtx v
    else if h = 0 ∨ h - 1 = cVtxV n cs L S (e - 6) then .vtx (cVtxV n cs L S (e - 6))
    else .onEdge (ShootCut.edgeOf n (.vtx (cVtxV n cs L S (e - 6)))
      (.vtx (cVtxV n cs L S (e - 6 + 1)))) (h - 1)

theorem hitSym_ch (hv : v = (C.s + C.topIdx) % C.P.n)
    (_he : e < 2 * C.m + 7) :
    hitSym C e h = hitSymV C.P.n C.s C.m (sSV C.sideBeta C.topIdx C.m) v e h := by
  unfold hitSym hitSymV
  by_cases h6 : e < 6 ∨ 2 * C.m + 6 ≤ e
  · grind
  · rw [ite_eq_right h6, ite_eq_right h6]
    have e1 : cVtx C e = cVtxV C.P.n C.s C.m (sSV C.sideBeta C.topIdx C.m) (e - 6) := by
      rwd [← cVtx_ch, show e - 6 + 6 = e by omega]
    have e2 : cVtx C (e + 1) = cVtxV C.P.n C.s C.m (sSV C.sideBeta C.topIdx C.m) (e - 6 + 1) := by
      rwd [← cVtx_ch, show e - 6 + 1 + 6 = e + 1 by omega]
    grind

/-! ## First hits on a union -/

theorem noHit_union {A B : Set Point} {z : Point} {σ : ℝ} (hA : NoHit A z σ) (hB : NoHit B z σ) :
    NoHit (A ∪ B) z σ := fun t h0 hm => hm.elim (hA t h0) (hB t h0)
