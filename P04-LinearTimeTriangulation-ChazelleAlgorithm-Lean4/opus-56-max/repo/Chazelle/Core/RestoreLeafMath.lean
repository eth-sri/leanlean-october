module

public import Chazelle.Auto
public import Chazelle.Core.RestoreNodeDec

/-!
# WP-E, the search: the leaf of the descent (mathematics)

At a leaf `2r + 1` above the target `T`, `r = T` (`leaf_target`); the good vertex (`Cα` walk
vertex `g' + dX`) is on the closed key interval of an arc of `T` (`arc_of_target`), so it is one of
the walk vertices the leaf visits on that arc: from the start edge, `arcCnt` steps
(`arc_int`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideLeft sideInArc)

variable {N se ee w x d r T dX : ℕ} {a b ai bi aj bj : ℝ} {reg regα : ℕ → Set Point}

/-- The number of walk vertices the leaf visits on an arc from the start edge `se` to the end
edge `ee` (walk of length `N`); `w = 0` iff the start key is not below the end key. -/
def arcCnt (N se ee w : ℕ) : ℕ := (ee + N - se) % N + 1 + (if se = ee ∧ w = 0 then N else 0)

attribute [grind =] arcCnt

/-- **Every integer key on the closed arc is visited.** -/
theorem arc_int (hse : se < N) (hee : ee < N) (ha0 : se ≤ a)
    (ha1 : a < se + 1) (hb0 : ee ≤ b) (hb1 : b < ee + 1) (hw : w = 0 ∨ a < b)
 (hx : x < N) (hc : ClosedArc a b x) :
    ∃ i, i < arcCnt N se ee w ∧ (se + i) % N = x := by
  refine ⟨(x + N - se) % N, ?_, ?_⟩
  swap
  · rw [show se + (x + N - se) % N ≡ x [MOD N] by
        rw [Nat.ModEq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show se + (x + N - se) = x + N by
          omega, Nat.add_mod_right], Nat.mod_eq_of_lt hx]
  unfold arcCnt
  by_cases hsp : se = ee ∧ w = 0
  · rw [ite_eq_left hsp]
    have := Nat.mod_lt (x + N - se) (by omega : 0 < N)
    omega
  rw [ite_eq_right hsp]
  have hxa : ∀ y : ℕ, y = a → y = se := fun y h => by
    have h1' : se ≤ y := by exact_mod_cast (h ▸ ha0)
    have h2' : y < se + 1 := by exact_mod_cast (h ▸ ha1)
    omega
  have hxb : ∀ y : ℕ, y = b → y = ee := fun y h => by
    have h1' : ee ≤ y := by exact_mod_cast (h ▸ hb0)
    have h2' : y < ee + 1 := by exact_mod_cast (h ▸ hb1)
    omega
  rcases hc with hc | hc | hc
  · unfold sideInArc at hc
    split_ifs at hc with hab
    · -- a < x < b
      have h1 : se < x + 1 := by
        have : (se : ℝ) < x + 1 := by grind
        exact_mod_cast this
      have h2 : x < ee + 1 := by
        have : (x : ℝ) < ee + 1 := by grind
        exact_mod_cast this
      rw [show x + N - se = (x - se) + N by omega, Nat.add_mod_right,
        show ee + N - se = (ee - se) + N by omega, Nat.add_mod_right,
        auto Nat.mod_eq_of_lt, auto Nat.mod_eq_of_lt]
      omega
    · -- b ≤ a
      have hab' : ee ≤ se := by
        have : (ee : ℝ) < se + 1 := by linarith
        have : ee < se + 1 := by exact_mod_cast this
        omega
      rw [Nat.mod_eq_of_lt (by grind : ee + N - se < N)]
      rcases hc with hc | hc
      · have h1 : se ≤ x := by
          have : (se : ℝ) < x + 1 := by linarith
          have : se < x + 1 := by exact_mod_cast this
          omega
        rw [show x + N - se = (x - se) + N by omega, Nat.add_mod_right,
          auto Nat.mod_eq_of_lt]
        omega
      · have h2 : x ≤ ee := by
          have : (x : ℝ) < ee + 1 := by linarith
          have : x < ee + 1 := by exact_mod_cast this
          omega
        rw [auto Nat.mod_eq_of_lt]
        omega
  · have := hxa x hc
    subst this
    simp
  grind

/-- **The leaf above the target is the target.** -/
theorem leaf_target {N : NF} (hD : IsDecomp N d) (hr : r < N.nRegions)
    (hT : T < N.nRegions) (hb : N.Below (2 * r + 1) T) : r = T :=
  (hD.2.2.2.2.2.2.2.1 r T hr hT hb).symm

variable {E : FEnv} {c₀ : Config} {Cα : Chain} {g g' L : ℕ}

/-- **The good vertex is on the closed arc of an arc record of the target.** -/
theorem arc_of_target (hGα : Cα.model.GoodModel) {Nα : NF}
    (hNα : Cα.model.IsNF E.P.sheared Nα)
    (hD : DescGood E c₀ Cα Nα g g' L reg ai bi aj bj dX regα T)
    (hXn : g' + dX < Cα.model.W.n) :
    ∃ t, t < (Nα.region T).arcs.length ∧
      (Nα.region T).arcs.getD t 0 < Nα.arcs.length ∧
      ClosedArc (Cα.model.key E.P.sheared (Nα.arc ((Nα.region T).arcs.getD t 0)).s)
        (Cα.model.key E.P.sheared (Nα.arc ((Nα.region T).arcs.getD t 0)).e)
        ((g' + dX : ℕ)) := by
  obtain ⟨hcorr, -, harcs, -⟩ := hD.hregsα
  obtain ⟨U, hU, a, b, harc, hcl, hev⟩ := arc_after hGα hNα.1 hXn
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((hD.hfT.and hev).and (Ioo_mem_nhdsGT one_pos)).exists
  have hUT := WalkAx.faces_unique hU (hcorr.1 T hD.hT) (harc.2.2.2.2.2.2 _ ε hXn h3.1 h3.2 h2) h1
  subst hUT
  obtain ⟨j, hj⟩ := harcs.2.2.1 T hD.hT a b harc
  obtain ⟨t, ht⟩ := List.mem_iff_getElem.1 (auto (harcs.2.2.2 T hD.hT j).2)
  have hget : (Nα.region T).arcs.getD t 0 = j := by
    grind
  grind
