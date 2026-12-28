module

public import Chazelle.Auto
public import Chazelle.Core.RestoreFArcs

/-!
# WP-E, the search: the geometry of a kind-1 piece

A kind-1 piece runs over the walk vertices `s, s + 1, …, s + m` (modulo `n`), and its weight is
`m`: so every one of its `m` walk edges is counted (`counted_of_wt`).  In a chain model the
counted edges are tour edges, so the piece's chain lies on the model's chain (`piece_set_sub`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Chazelle.Chain (sideInArc)

set_option hygiene false

variable {s m n p : ℕ}

local macro "have_b" : tactic => `(tactic| (
    have b' : s < p + 1 := by exact_mod_cast b
    exact ⟨p - s, by omega, by rw [auto Nat.mod_eq_of_lt]; omega⟩))

/-- **The walk edges met by the open key interval of a piece** `(s, s + m)`. -/
theorem piece_edges (hs : s < n) (hm : 0 < m) (hmn : m < n) (hp : p < n) :
    (∃ t, 0 < t ∧ t < 1 ∧ sideInArc s (((s + m) % n : ℕ)) (p + t)) ↔
      ∃ d, d < m ∧ (s + d) % n = p := by
  rw [Model.mem_arcEdges_iff]
  by_cases hw : s + m < n
  · rw [Nat.mod_eq_of_lt hw, ite_eq_left (by exact_mod_cast (by omega : s < s + m))]
    constructor
    · rintro ⟨a, b⟩
      have a' : p < s + m := by exact_mod_cast a
      have_b
    · rintro ⟨d, hd, e⟩
      rwd [Nat.mod_eq_of_lt] at e
      exact ⟨by exact_mod_cast (by omega : p < s + m), by exact_mod_cast (by omega : s < p + 1)⟩
  · rw [show (s + m) % n = s + m - n by
        rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt], ite_eq_right (by exact_mod_cast (by omega))]
    constructor
    · rintro (a | b)
      · have a' : p < s + m - n := by exact_mod_cast a
        exact ⟨p + n - s, by omega, by
          rw [show s + (p + n - s) = p + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]⟩
      · have_b
    · rintro ⟨d, hd, e⟩
      by_cases h : s + d < n
      · rw [Nat.mod_eq_of_lt h] at e
        right; exact_mod_cast (by omega : s < p + 1)
      · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] at e
        left; exact_mod_cast (by omega : p < s + m - n)

/-- **A piece of weight `m` over `m` walk edges has all its edges counted.** -/
theorem counted_of_wt {M : Model} (hs : s < M.W.n) (hm : 0 < m) (hmn : m < M.W.n)
    (hwt : M.arcWt s (((s + m) % M.W.n : ℕ)) = m) :
    ∀ d, d < m → M.counted ((s + d) % M.W.n) := by
  classical
  set n := M.W.n
  set S := {p | p < n ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    sideInArc s (((s + m) % n : ℕ)) (p + t)} with hS
  set T := {p | p < n ∧ M.counted p ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    sideInArc s (((s + m) % n : ℕ)) (p + t)} with hT
  have hSe : S = (fun d => (s + d) % n) '' Set.Iio m := by
    ext p
    simp only [hS, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨hp, h⟩
      obtain ⟨d, hd, e⟩ := (piece_edges hs hm hmn hp).1 h
      exact ⟨d, hd, e⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨auto Nat.mod_lt, auto (piece_edges hs hm hmn (auto Nat.mod_lt)).2⟩
  have hcS : S.ncard = m := by
    rw [hSe, (show Set.InjOn (fun d => (s + d) % n) (Set.Iio m) by
        intro x hx y hy hxy
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have := Nat.ModEq.add_left_cancel' s hxy
          have h2 := (Nat.modEq_iff_dvd' h.le).1 this
          obtain ⟨k, hk⟩ := h2
          rcases k with _ | k
          all_goals grind
        · have := Nat.ModEq.add_left_cancel' s hxy
          have h2 := (Nat.modEq_iff_dvd' h.le).1 this.symm
          obtain ⟨k, hk⟩ := h2
          rcases k with _ | k
          all_goals grind).ncard_image, Set.ncard_eq_toFinset_card' , Set.toFinset_Iio]
    simp
  have hcT : T.ncard = m := hwt
  have hTeq : T = S := auto Set.eq_of_subset_of_ncard_le _ _ (by rw [hSe]; exact (Set.finite_Iio m).image _)
  intro d hd
  have hmem : (s + d) % n ∈ S := by grind
  grind

/-- A point of a counted walk edge of a chain model lies on the chain. -/
theorem counted_pt_mem (C : Chain) (hp : C.model.counted p) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) :
    Geometry.lerp (C.model.W.vtx p)
      (C.model.W.vtx ((p + 1) % C.model.W.n)) t ∈ C.set := by
  obtain ⟨h6⟩ := hp
  rwd [chainModel_n C, Nat.mod_eq_of_lt]
  rcases h1.lt_or_eq with h1 | rfl
  · have := auto C.sideWalk_tour_pt_mem C.sideBeta (i := p - 6)
    rw [show p - 6 + 6 = p by omega] at this
    unfold Polygon.sidePt at this
    rwa [C.sideWalk_n, auto Nat.mod_eq_of_lt] at this
  · have := auto C.sideWalk_tour_pt_mem C.sideBeta (i := p + 1 - 6) _
      fun _ => rfl
    grind [Polygon.sidePt, Chain.model]

/-- **The chain of a piece over counted edges of a chain model lies on the model's chain.** -/
theorem piece_set_sub {C Cα : Chain}
    (hdir : (∀ d, d ≤ Cα.m → C.model.W.vtx ((s + d) % C.model.W.n) = Cα.vertex d) ∨
      (∀ d, d ≤ Cα.m →
        C.model.W.vtx ((s + d) % C.model.W.n) = Cα.vertex (Cα.m - d)))
    (hc : ∀ d, d < Cα.m → C.model.counted ((s + d) % C.model.W.n)) :
    Cα.set ⊆ C.set := by
  set n := C.model.W.n
  intro x hx
  obtain ⟨k, hk, hx⟩ := hx
  rw [Cα.chainEdge_eq] at hx
  obtain ⟨t, t0, t1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hx
  rcases hdir with hu | hd
  · have := counted_pt_mem C (hc k hk) t0 t1
    grind
  · have := counted_pt_mem C (auto hc (Cα.m - k - 1)) (t := 1 - t) (by linarith)
      (by linarith)
    rwd [show ∀ d, ((s + d) % n + 1) % n = (s + (d + 1)) % n by grind, hd, hd, show Cα.m - (Cα.m - k - 1) = k + 1 by omega,
      show Cα.m - (Cα.m - k - 1 + 1) = k by omega] at this
    grind
