module

public import Chazelle.Auto
public import Chazelle.Core.WalkEmbedChain
public import Chazelle.Core.NFBuildWt

/-!
# WP-G, part 1: the kind-1 pieces of the arc-cutter

A kind-1 piece of the arc-cutter (`CutterOK`, p. 501 (ii)) is a stretch of `w` consecutive walk
edges `p₀, …, p₀ + w - 1` of a model `M` whose walk vertices are, in order, the vertices of a
chain `Cα` read from some tour position of `Cα` (`M.W.vtx (p₀ + d) = tourV Cα J d`).  For the
cutter, `Cα` is a grade chain of `Q` traversed upward (`J = 0`) or downward (`J = m`).

* `arcSet_nat`: the point set of the key interval `[p₀, p₀ + w]` is the union of the `w` walk
  edge segments;
* `arcSet_tour`: for a stretch agreeing with the tour of `Cα` from `J = 0` or `J = Cα.m`, it is
  `Cα.set`;
* `pieceWalk_tour`: the stretch satisfies `PieceWalk` (review finding E5), for any tour position
  `J`: one stretch of the walk of `chainModel Cα`, or two meeting at its top;
* `arcWt_chain_nat`: in a chain model, a stretch of `w` counted edges has weight `w`.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Chain (sideE sideInArc)
open Chazelle.Geometry (lerp)

namespace ShootCut

/-! ## The point set of a key interval between two walk vertices -/

variable {a b x : Point} {M : Model} {p₀ w d k J : ℕ} {Cα : Chain}

/-- The parameter of a walk vertex position is `0`. -/
@[simp] theorem param_hgt0 (M : Model) (Q : Polygon) (p : ℕ) : M.param Q ⟨p, 0⟩ = 0 := rfl

@[simp] theorem key_hgt0 (M : Model) (Q : Polygon) (p : ℕ) : M.key Q ⟨p, 0⟩ = p := by
  simp [Model.key]

theorem lerp_mem_segment {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    lerp a b t ∈ Chazelle.segment a b := ⟨t, h0, h1, rfl⟩

/-- **The point set of the key interval `[p₀, p₀ + w]`** (walk vertices, `w ≥ 1`): the union of
the segments of the walk edges `p₀, …, p₀ + w - 1`. -/
theorem arcSet_nat (hw : 1 ≤ w) (hn : p₀ + w < M.W.n) (x : Point) :
    x ∈ M.arcSet p₀ ((p₀ + w : ℕ)) ↔
      ∃ d, d < w ∧ x ∈ Chazelle.segment (M.W.vtx (p₀ + d)) (M.W.vtx (p₀ + d + 1)) := by
  have hab : p₀ < ((p₀ + w : ℕ) : ℝ) := by exact_mod_cast (by omega : p₀ < p₀ + w)
  have hwb : ∀ p, p + 1 < M.W.n → M.wb p = M.W.vtx (p + 1) := fun p hp => by
    unfold Model.wb; rw [Nat.mod_eq_of_lt hp]
  constructor
  · rintro ⟨p, t, hp, ht0, ht1, hc, rfl⟩
    have hrange : p₀ ≤ p + t ∧ p + t ≤ ((p₀ + w : ℕ)) := by
      grind [sideInArc]
    push_cast at hrange
    by_cases hlo : p < p₀
    · -- `p = p₀ - 1`, `t = 1`: the vertex `p₀`
      have h1 : (p : ℝ) + 1 ≤ p₀ := by exact_mod_cast hlo
      have ht : t = 1 := by linarith
      have hpp : p + 1 = p₀ := by
        have : (p₀ : ℝ) ≤ p + 1 := by linarith
        have : p₀ ≤ p + 1 := by exact_mod_cast this
        omega
      refine ⟨0, by omega, 0, le_rfl, zero_le_one, ?_⟩
      grind
    by_cases hhi : p₀ + w ≤ p
    · -- `p = p₀ + w`, `t = 0`: the vertex `p₀ + w`
      have h1 : ((p₀ + w : ℕ) : ℝ) ≤ p := by exact_mod_cast hhi
      push_cast at h1
      have ht : t = 0 := by linarith
      have hpp : p = p₀ + w := by
        have : (p : ℝ) ≤ p₀ + w := by linarith
        have : p ≤ p₀ + w := by exact_mod_cast this
        omega
      refine ⟨w - 1, by omega, 1, zero_le_one, le_rfl, ?_⟩
      grind [Model.wa]
    · refine ⟨p - p₀, by omega, t, ht0, ht1, ?_⟩
      grind [Model.wa]
  · rintro ⟨d, hd, t, ht0, ht1, rfl⟩
    refine ⟨p₀ + d, t, by omega, ht0, ht1, ?_, ?_⟩
    · have hk1 : ((p₀ + d : ℕ)) + t ≤ ((p₀ + w : ℕ)) := by
        have : ((d : ℕ) : ℝ) + 1 ≤ w := by exact_mod_cast hd
        grind
      grind [sideInArc]
    grind [Model.wa]

/-! ## Stretches along the tour of a chain -/

theorem tourV_up (Cα : Chain) (hd : d ≤ Cα.m) : Cα.tourV 0 d = Cα.vertex d := by
  unfold Chain.tourV
  have := Cα.one_le
  rwd [zero_add, Nat.mod_eq_of_lt]
  grind

theorem tourV_down (Cα : Chain) (hd : d ≤ Cα.m) :
    Cα.tourV Cα.m d = Cα.vertex (Cα.m - d) := by
  unfold Chain.tourV
  rcases hd.lt_or_eq with hd | rfl
  · rwd [Nat.mod_eq_of_lt]
    grind
  · rw [show Cα.m + Cα.m = 2 * Cα.m by ring, Nat.mod_self]
    grind

theorem segment_mem_set (Cα : Chain) (hk : k < Cα.m)
    (hx : x ∈ Chazelle.segment (Cα.vertex k) (Cα.vertex (k + 1))) : x ∈ Cα.set :=
  ⟨k, hk, by rw [Cα.chainEdge_eq]; omega⟩

/-- **The point set of a kind-1 piece**: a stretch of `Cα.m` walk edges whose vertices are those
of the tour of `Cα` read upward (`J = 0`) or downward (`J = Cα.m`) has the point set `Cα.set`. -/
theorem arcSet_tour (hJ : J = 0 ∨ J = Cα.m)
    (hn : p₀ + Cα.m < M.W.n)
    (hV : ∀ d, d ≤ Cα.m → M.W.vtx (p₀ + d) = Cα.tourV J d) :
    M.arcSet p₀ ((p₀ + Cα.m : ℕ)) = Cα.set := by
  ext x
  rw [arcSet_nat Cα.one_le hn]
  rcases hJ with rfl | rfl
  · constructor
    · grind [segment_mem_set, tourV_up]
    · rintro ⟨k, hk, hx⟩
      rw [Cα.chainEdge_eq] at hx
      grind [tourV_up]
  · have hV' : ∀ d, d ≤ Cα.m → M.W.vtx (p₀ + d) = Cα.vertex (Cα.m - d) := fun d hd => by
      grind [tourV_down]
    constructor
    · rintro ⟨d, hd, hx⟩
      rw [hV' d hd.le, show p₀ + d + 1 = p₀ + (d + 1) by ring, hV' (d + 1) hd,
        Chazelle.Geometry.segment_comm] at hx
      refine segment_mem_set Cα (k := Cα.m - (d + 1)) (by omega) ?_
      rwa [show Cα.m - (d + 1) + 1 = Cα.m - d by omega]
    · rintro ⟨k, hk, hx⟩
      rw [Cα.chainEdge_eq] at hx
      refine ⟨Cα.m - (k + 1), by omega, ?_⟩
      rw [auto hV', show p₀ + (Cα.m - (k + 1)) + 1 = p₀ + (Cα.m - k) by omega,
        auto hV', show Cα.m - (Cα.m - (k + 1)) = k + 1 by omega,
        show Cα.m - (Cα.m - k) = k by omega, Chazelle.Geometry.segment_comm]
      omega

/-- **The walk of a kind-1 piece** (`PieceWalk`, finding E5): a stretch of `Cα.m` walk edges of
`M` agreeing with the tour of `Cα` read from any tour position `J`. -/
theorem pieceWalk_tour (hp₀ : p₀ < M.W.n)
    (hV : ∀ d, d ≤ Cα.m → M.W.vtx ((p₀ + d) % M.W.n) = Cα.tourV J d) :
    PieceWalk M Cα ⟨p₀, 0⟩ ⟨(p₀ + Cα.m) % M.W.n, 0⟩ := by
  have ht := WalkEmbed.tpos_lt Cα J
  have hn' := WalkEmbed.cm_n Cα
  refine ⟨rfl, rfl, hp₀, rfl, ?_⟩
  by_cases hs : Cα.tpos J + Cα.m ≤ 2 * Cα.m
  · refine ⟨6 + Cα.tpos J, by omega, Or.inl ?_⟩
    intro d hd
    rwd [hV d hd, WalkEmbed.walk_tour]
  · set L₁ := 2 * Cα.m - Cα.tpos J with hL₁
    refine ⟨6 + Cα.tpos J, by omega, Or.inr ⟨L₁, by omega, by omega, by omega, ?_, ?_⟩⟩
    · intro d hd
      rwd [hV, WalkEmbed.walk_tour]
    · intro d hd
      rwd [show ((p₀ + L₁) % M.W.n + d) % M.W.n = (p₀ + (L₁ + d)) % M.W.n by
          grind, hV, show (6 + d) % Cα.model.W.n =
          (6 + Cα.tpos J + (2 * Cα.m - Cα.tpos J) + 7 + d) %
            Cα.model.W.n by
          rw [hn', show 6 + Cα.tpos J + (2 * Cα.m - Cα.tpos J) + 7 + d =
            (6 + d) + (2 * Cα.m + 7) by omega, Nat.add_mod_right], WalkEmbed.walk_after]

/-! ## Weights in a chain model -/

/-- **The weight of a stretch of counted edges** in a chain model: `w`. -/
theorem arcWt_chain_nat (C : Chain) (hw : 1 ≤ w) (h6 : 6 ≤ p₀)
    (hn : p₀ + w ≤ 2 * C.m + 6) :
    C.model.arcWt p₀ ((p₀ + w : ℕ)) = w := by
  have h := auto C.model.arcWt_closed
    (chainModel_counted_iff C) (by rw [chainModel_n]; omega)
    (ea := p₀) (eb := p₀ + w) (fa := 0) (fb := 0)
  simp only [add_zero] at h
  rw [h]
  unfold arcWtNat keyCeil
  rw [ite_eq_left (by exact_mod_cast (by omega : p₀ < p₀ + w)), ite_eq_left rfl]
  omega
