module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseTransDeg
public import Chazelle.Core.BruteCorner

/-!
# WP-M (T, part 5): the inner side of the top chain

The interior walk of `Q` (`interiorWalk Q`: `Q` itself when `LeftInside Q`, else `Q` reversed)
runs along one side of the double boundary of the top chain `C`: side `A` when `LeftInside Q`,
side `B` otherwise.  With distinct vertex heights that side is not split at the top vertex (the
up direction is not in the interior corner there, `up_not_corner`), so it is one contiguous run of
the chain walk: **chain walk vertex `j + c₀` is interior walk vertex `j` for `j ≤ m`**
(`exists_shift`), and the chain walk edges `j + c₀` (`j < m`) are counted.
-/

namespace Chazelle.Core.Trans

@[expose] public section

open Set Metric
open Chazelle.Chain (sideLeft sideLeftOf sideCcw)
open TourA (sA tourA)
open TourB (tourB)

variable {p j k : ℕ}

variable {Q : Polygon} {C : Chain}

/-- Distinct vertex heights. -/
def DistinctH (Q : Polygon) : Prop :=
  ∀ i j, i < Q.n → j < Q.n → i ≠ j → (Q.vtx i).2 ≠ (Q.vtx j).2

/-- **The up direction lies in one of the two corners** at a vertex above both neighbours. -/
theorem up_in_one_corner {a v b : Point} {h : ℝ} (hh : 0 < h) (ha : a.2 < v.2) (hb : b.2 < v.2) :
    sideCcw (b - v) (0, h) (a - v) ∨ sideCcw (a - v) (0, h) (b - v) := by
  rw [Brute.sideCcw_up hh ha hb.ne, Brute.sideCcw_up hh hb ha.ne, show Chazelle.det b v a = -Chazelle.det a v b by grind]
  have hD : Chazelle.det a v b = (v.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (v.2 - a.2) := rfl
  rcases lt_trichotomy (Chazelle.det a v b) 0 with hd | hd | hd
  · by_cases h1 : v.1 < b.1 ∨ a.1 < v.1
    · grind
    · push Not at h1
      right; left
      refine ⟨by linarith, ?_, ?_⟩
      · rcases h1.2.lt_or_eq with h2 | h2
        · omega
        · exfalso; nlinarith
      · rcases h1.1.lt_or_eq with h2 | h2
        · omega
        · exfalso; nlinarith
  · grind
  · by_cases h1 : v.1 < b.1 ∧ a.1 < v.1
    · grind
    · right; right; left
      refine ⟨by linarith, ?_⟩
      by_contra h2; push Not at h1 h2
      rcases lt_or_ge v.1 b.1 with h3 | h3
      · nlinarith
      · nlinarith

/-- **The up direction is not in the corner of the interior walk at the top vertex.** -/
theorem up_not_corner (hQ : Q.Simple) (T : Top Q C) (hp : p < Q.interiorWalk.n)
    (hpv : Q.interiorWalk.vtx p = C.top) :
    ¬ sideCcw (Q.interiorWalk.vtx ((p + 1) % Q.interiorWalk.n) - C.top)
      (C.slitTop - C.top)
      (Q.interiorWalk.vtx ((p + Q.interiorWalk.n - 1) % Q.interiorWalk.n) - C.top) := by
  intro hc
  obtain_hWs
  set W := Q.interiorWalk with hW
  have hup : ∀ ε : ℝ, 0 < ε → sideLeft W p 0 (C.top + ε • (C.slitTop - C.top)) := by
    intro ε hε
    rw [Chazelle.Chain.sideLeft_zero]
    unfold sideLeftOf
    rw [hpv, add_sub_cancel_left]
    have := BoxT.sideCcw_smul one_pos hε one_pos
      (W.vtx ((p + 1) % W.n) - C.top) (C.slitTop - C.top)
      (W.vtx ((p + W.n - 1) % W.n) - C.top)
    rw [one_smul, one_smul] at this
    grind
  obtain ⟨rC, hrC, hclean⟩ := FactsInterior.clean hWs hWo hp le_rfl zero_lt_one
  have hrad := C.top_snd_lt_radius
  set ε := rC / (2 * (C.radius - C.top.2)) with hε
  have hε0 : 0 < ε := div_pos hrC (by linarith)
  set y := C.top + ε • (C.slitTop - C.top) with hy
  have hy2 : y.2 = C.top.2 + ε * (C.radius - C.top.2) := by
    show (C.top + ε • (C.slitTop - C.top)).2 = _
    rfl
  have hpos : 0 < ε * (C.radius - C.top.2) := mul_pos hε0 (by linarith)
  have hyb : y ∈ ball (W.sidePt p 0) rC := by rw [show W.sidePt p 0 = C.top by grind [Polygon.sidePt], mem_ball, show dist y C.top = rC / 2 by
                                                  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, show y.1 = C.top.1 by
                                                      show (C.top + ε • (C.slitTop - C.top)).1 = _
                                                      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
                                                      grind [Chain.slitTop], hy2, sub_self, abs_zero,
                                                    show C.top.2 + ε * (C.radius - C.top.2) - C.top.2 = ε * (C.radius - C.top.2) by ring,
                                                    abs_of_pos hpos, max_eq_right hpos.le, hε]
                                                  grind]; linarith
  have := T.filled_below_top hQ (show y ∈ Q.filled \ Q.boundary by
      grind).1
  grind

theorem iw_n : Q.interiorWalk.n = Q.n := by
  grind [Polygon.n, Polygon.interiorWalk]

theorem iw_vtx_left (h : Q.LeftInside) (j : ℕ) : Q.interiorWalk.vtx j = Q.vtx j := by
  grind [Polygon.interiorWalk]

theorem iw_vtx_right (h : ¬ Q.LeftInside) (hj : j < Q.n) :
    Q.interiorWalk.vtx j = Q.vtx (Q.n - 1 - j) := by
  grind [Polygon.n, Polygon.vtx, Polygon.interiorWalk]

/-- The neighbours of the top vertex are strictly lower. -/
theorem Top.nbr_lt (T : Top Q C) (hD : DistinctH Q) (hk : k < Q.n) (hkT : k ≠ C.topIdx) :
    (Q.vtx k).2 < C.top.2 := by
  have hT : C.topIdx < Q.n := by have := C.topIdx_le; have := T.hm; omega
  have h1 := T.vtx_le_top hk
  rw [show C.top = Q.vtx C.topIdx from T.vertex_eq hT] at h1 ⊢
  exact lt_of_le_of_ne h1 (hD k C.topIdx hk hT hkT)

section
variable (hQ : Q.Simple) (T : Top Q C) (hD : DistinctH Q)
include hQ T hD

/-- **The tour start is not inside the inner side.** -/
theorem sA_inner :
    (Q.LeftInside → sA C C.sideBeta = 0 ∨ C.m ≤ sA C C.sideBeta) ∧
      (¬ Q.LeftInside → sA C C.sideBeta ≤ C.m) := by
  have hTm := C.topIdx_le
  have hmn := T.hm
  have hvT : ∀ k, k ≤ C.m → C.vertex k = Q.vtx k := fun k hk => auto T.vertex_eq
  -- the corner of the top vertex in `Q`'s own order, and reversed
  unfold sA
  constructor
  · intro hL
    rcases C.sideS_mod C.sideBeta with ⟨hs, hc⟩ | ⟨hs, hT0, -⟩
    · rw [hs]
      rcases hc with hb | hT | hT
      · -- `β = true` with the top strictly inside: impossible
        by_contra hcon
        have hc := C.sideBeta_eq_true_iff.1 hb
        apply up_not_corner hQ T (p := C.topIdx) (by rw [iw_n]; omega)
          (by grind [Chain.top, Polygon.interiorWalk])
        rw [iw_n, iw_vtx_left hL, iw_vtx_left hL,
          auto Nat.mod_eq_of_lt,
          show (C.topIdx + Q.n - 1) % Q.n = C.topIdx - 1 by
            rwd [show C.topIdx + Q.n - 1 = (C.topIdx - 1) + Q.n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt],
          ← auto hvT, ← auto hvT]
        omega
      all_goals omega
    omega
  · intro hL
    rcases C.sideS_mod C.sideBeta with ⟨hs, -⟩ | ⟨hs, hT0⟩
    · omega
    · rw [hs]
      by_contra hcon
      have hor := up_in_one_corner (show 0 < C.radius - C.top.2 by have := C.top_snd_lt_radius; linarith) (show (C.vertex (C.topIdx - 1)).2 < C.top.2 by
          grind [Top.nbr_lt]) (show (C.vertex (C.topIdx + 1)).2 < C.top.2 by
          grind [Top.nbr_lt])
      rw [← show (C.slitTop - C.top) = (0, C.radius - C.top.2) by
          apply Prod.ext
          · show C.slitTop.1 - C.top.1 = 0; grind [Chain.slitTop]
          · rfl] at hor
      have hrev := auto hor.resolve_left
      apply up_not_corner hQ T (p := C.m - C.topIdx) (by rw [iw_n]; omega)
        (by rwd [iw_vtx_right, show Q.n - 1 - (C.m - C.topIdx) = C.topIdx by omega];
            exact (hvT _ hTm).symm)
      rw [iw_n, iw_vtx_right hL (auto Nat.mod_lt),
        iw_vtx_right hL (auto Nat.mod_lt),
        auto Nat.mod_eq_of_lt,
        show (C.m - C.topIdx + Q.n - 1) % Q.n = C.m - C.topIdx - 1 by
          rwd [show C.m - C.topIdx + Q.n - 1 = (C.m - C.topIdx - 1) + Q.n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt],
        show Q.n - 1 - (C.m - C.topIdx + 1) = C.topIdx - 1 by omega,
        show Q.n - 1 - (C.m - C.topIdx - 1) = C.topIdx + 1 by omega,
        ← auto hvT, ← auto hvT]
      omega

/-- **The inner side is one run of the chain walk.** -/
theorem exists_shift :
    ∃ c₀, 6 ≤ c₀ ∧ c₀ + C.m ≤ 2 * C.m + 6 ∧
      ∀ j, j ≤ C.m → (C.sideWalk C.sideBeta).vtx (j + c₀) = Q.interiorWalk.vtx j := by
  have_hmn_2
  have hvT : ∀ k, k ≤ C.m → C.vertex k = Q.vtx k := fun k hk => auto T.vertex_eq
  obtain ⟨hL1, hL2⟩ := auto sA_inner
  by_cases hL : Q.LeftInside
  · have hlin : ∀ j, j < C.m → tourA C C.sideBeta j = tourA C C.sideBeta 0 + j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [auto TourA.tourA_succ, auto ih]; ring
    refine ⟨tourA C C.sideBeta 0 + 6, by omega, ?_, fun j hj => ?_⟩
    · have := TourA.tourA_lt (C := C) (β := C.sideBeta) (C.m - 1)
      grind
    · rw [iw_vtx_left hL]
      rcases hj.lt_or_eq with hj | rfl
      · rw [show j + (tourA C C.sideBeta 0 + 6) = tourA C C.sideBeta j + 6 by
          grind, TourA.vtx_tourA hj, hvT j hj.le]
      · have e := auto TourA.vtx_tourA_succ (C := C) (β := C.sideBeta) (k := C.m - 1)
        rwd [Nat.sub_add_cancel hm1, C.sideWalk_next_tour _ (TourA.tourA_lt _),
          hlin] at e
        grind
  · have hs := hL2 hL
    have hlin : ∀ j, j < C.m → tourB C C.sideBeta (C.m - 1 - j) = tourB C C.sideBeta (C.m - 1) + j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have := auto TourB.tourB_succ (C := C) (β := C.sideBeta) (k := C.m - 1 - (j + 1))
        grind
    refine ⟨tourB C C.sideBeta (C.m - 1) + 6, by omega, ?_, fun j hj => ?_⟩
    · have := TourB.tourB_lt (C := C) (β := C.sideBeta) (C.m - 1 - (C.m - 1))
      rw [auto hlin] at this; omega
    · rwd [iw_vtx_right]
      rcases hj.lt_or_eq with hj | rfl
      · rwd [show j + (tourB C C.sideBeta (C.m - 1) + 6) = tourB C C.sideBeta (C.m - 1 - j) + 6 by
          grind, TourB.vtx_tourB,
          show C.m - 1 - j + 1 = Q.n - 1 - j by omega, hvT]
      · have e := auto TourB.vtx_tourB_succ (C := C) (β := C.sideBeta) (k := 0)
        rw [C.sideWalk_next_tour _ (TourB.tourB_lt _)] at e
        have h0 := auto hlin (C.m - 1)
        grind
