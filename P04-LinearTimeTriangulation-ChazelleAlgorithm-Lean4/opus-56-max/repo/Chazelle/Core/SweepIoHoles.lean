module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoHoleChain
public import Chazelle.Core.RestoreTNear

/-!
# The sweep RAM (WP-D), answers: the holes of a walk position (copied from WP-E, renumbered)

`chainH_exec`: the holes computed by `chainH` (registers `241309 … 241315`, the hole registers of
the shot block `R = 241300`) are pairs of distinct walk vertices that cover the point of the
position (`Restore.Cover`) and are near it (`Restore.Near`).
-/

namespace Chazelle.Core.SweepIo

@[expose] public section

open Machine Programs SweepPrim
open Chazelle.Chain (sideE)
open Restore (Cover Near eHole vHole prevV cover_chain_vertex cover_chain_edge near_eHole
  near_vHole key_hole eHole_mem vHole_mem)

variable {C : Chain} {n j b : ℕ} {c : Config}

variable {P : Polygon} {W : ℕ}

/-- **Where the candidate of a chain model lies**: at a tour vertex, or inside a tour edge. -/
theorem chain_x_cases {Q : Polygon} {x : WPos}
    (hx : C.model.ProperPos Q n x) (he : x.edge < C.model.W.n)
    (hxc : x.hgt = 0 ∨ 0 < C.model.param Q x) (hz : C.model.pos Q x ∈ C.set) :
    6 ≤ x.edge ∧
      (x.hgt = 0 → x.edge - 6 ≤ 2 * C.m ∧
        C.model.pos Q x = C.vertex (C.sideIdx C.sideBeta (x.edge - 6))) ∧
      (0 < x.hgt → x.edge - 6 < 2 * C.m ∧ 0 < C.model.param Q x ∧
        C.model.param Q x < 1) := by
  have_hW_4
  have_hpos
  rw [hpos] at hz
  rw [hW] at he
  rcases C.sideWalk_pos_cases C.sideBeta he hx.1 with hbox | ⟨i, hi, hie, hit⟩
  · exact absurd hz (C.sideWalk_box_pt C.sideBeta hbox hx.1 hx.2.1).1
  refine ⟨by omega, fun h0 => ⟨by omega, ?_⟩, fun hh => ⟨?_, ?_, hx.2.1⟩⟩
  · rw [hpos, show C.model.param Q x = 0 by
        grind [Model.param], Chazelle.Chain.sidePt_zero, hie, C.sideWalk_vtx_tour _ hi]
    grind [Chain.sideTour]
  all_goals grind

/-! ## The holes as a list -/

/-! ## The contract -/

/-- **The holes in the registers** `241309 … 241315` are proper and cover the point `z`. -/
def HoleOut (M : Model) (Q : Polygon) (c : Config) (z : Point) : Prop :=
  c.nreg 241309 ≤ 3 ∧
    (∀ j < c.nreg 241309, c.nreg (241300 + 10 + 2 * j) < M.W.n ∧
      c.nreg (241300 + 11 + 2 * j) < M.W.n ∧ c.nreg (241300 + 10 + 2 * j) ≠ c.nreg (241300 + 11 + 2 * j)) ∧
    Cover M Q (ShotList.holeList c 241300) z ∧ Near M Q (ShotList.holeList c 241300) z

/-- The scratch registers of `holeS`. -/
def holeL : List ℕ := chainHL ++ [243092, 243093]

theorem holeAt_eq (c : Config) (j : ℕ) :
    ShotList.holeAt c 241300 j = (⟨c.nreg (241300 + 10 + 2 * j), 0⟩, ⟨c.nreg (241300 + 11 + 2 * j), 0⟩) :=
  rfl

/-! ## Hole arithmetic -/

theorem hole_mem (hj : j < c.nreg 241309) (h3 : c.nreg 241309 ≤ 3) :
    ShotList.holeAt c 241300 j ∈ ShotList.holeList c 241300 :=
  auto List.mem_map.2

theorem vHole_six {c : ℕ} (h : c + 6 < n) : vHole n (c + 6) = (⟨c + 5, 0⟩, ⟨(c + 7) % n, 0⟩) := by
  unfold vHole prevV
  rwd [show c + 6 + n - 1 = (c + 5) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]

theorem vtx_hole_ne {m c : ℕ} (hc : c ≤ 2 * m) : c + 5 ≠ (c + 7) % (2 * m + 7) := by
  rcases Nat.lt_or_ge (c + 7) (2 * m + 7) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show c + 7 = 2 * m + 7 by omega, Nat.mod_self]; omega

theorem sOf_sideS (hb : b = 1 ↔ C.sideBeta = true) :
    sOf C.m C.topIdx b = C.sideS C.sideBeta := by
  grind [Chain.sideS]

set_option hygiene false

local macro "have_hv_6" : tactic => `(tactic| (
    have hv := (hvtx hh).2
    rw [show C.sideIdx C.sideBeta (x.edge - 6) = k by rw [C.sideIdx_eq]] at hv
    rw [hv]))

set_option maxHeartbeats 1600000 in
/-- **The holes of a position in a chain model** (`chainH`): pairs of distinct walk vertices
covering its point, near it; only the scratch registers `holeL` change.  The position
`x = (243005, 243006)` is normalised (height code `0` exactly at a walk vertex) and its point lies
on the chain; `243020` holds the address of the chain descriptor, `243022 = 0`, `243023 = 1`. -/
theorem chainH_exec (hw : WordsBounded W c) {H : Host}
    (hC : ChainDescAt c.nmem (c.nreg 243020) P.sheared H C)
    (hwf : c.nreg 243020 + 5 ≤ c.nreg ALLOC) (hsimp : C.P.Simple) (hWm : 2 * C.m + 7 ≤ W)
    (h22 : c.nreg 243022 = 0) (h23 : c.nreg 243023 = 1)
    (hxp : C.model.ProperPos P.sheared P.n ⟨c.nreg 243005, c.nreg 243006⟩)
    (hxe : c.nreg 243005 < C.model.W.n)
    (hxc : c.nreg 243006 = 0 ∨ 0 < C.model.param P.sheared ⟨c.nreg 243005, c.nreg 243006⟩)
    (hxC : C.model.pos P.sheared ⟨c.nreg 243005, c.nreg 243006⟩ ∈ C.set) :
    runs P W chainH c 100 c', HoleOut C.model P.sheared c'
      (C.model.pos P.sheared ⟨c.nreg 243005, c.nreg 243006⟩) ∧ Out c c' holeL := by
  set c₀ := c with hc₀
  have h05 : c.nreg 243005 = c₀.nreg 243005 := rfl
  have hm1 := C.one_le
  have_hn_2
  -- the candidate
  set x : WPos := ⟨c₀.nreg 243005, c₀.nreg 243006⟩ with hxdef
  obtain ⟨he6, hvtx, hedge⟩ := auto chain_x_cases
  have hxe' : c₀.nreg 243005 < 2 * C.m + 7 := by omega
  -- the descriptor words
  set B := c.nreg 243020 with hBdef
  obtain ⟨-, -, hs1, hs2, hs3, hs4⟩ := hC
  obtain ⟨c₁, k₁, hk₁, e₁, v97, v98, v99, v100, v101, v90, v96, v103, v104, o₁⟩ :=
    chainPre_exec (P := P) hw (B := B) rfl h23 hs2 hs3 rfl (by
      have := hw.1 ALLOC; omega) hWm
  obtain ⟨c₂, k₂, hk₂, e₂, v102, o₂⟩ := sS_exec (P := P) e₁.wb_right v99 v100 v98
    (by rw [auto o₁.1]; omega)
  rw [sOf_sideS hs4] at v102
  have hSle := C.sideS_lt C.sideBeta
  set S := C.sideS C.sideBeta with hSdef
  obtain ⟨c₃, k₃, hk₃, e₃, v106, o₃⟩ := auto jS_exec (P := P) e₂.wb_right _ v102
    (by rwd [o₂.1, v104, h05]) (by rwd [o₂.1, v100])
  set j := (S + (c₀.nreg 243005 - 6)) % (2 * C.m) with hjdef
  have hj : j < 2 * C.m := auto Nat.mod_lt
  -- registers carried to the branch
  have o₁₃ := (o₁.trans o₂).trans o₃
  have r05 : c₃.nreg 243005 = c₀.nreg 243005 := by rwd [o₁₃.1, h05]
  have r06 : c₃.nreg 243006 = c₀.nreg 243006 := by rwd [o₁₃.1, show c.nreg 243006 = c₀.nreg 243006 from rfl]
  have r22 : c₃.nreg 243022 = 0 := by rwd [o₁₃.1, h22]
  have r23 : c₃.nreg 243023 = 1 := by rwd [o₁₃.1, h23]
  have r100 : c₃.nreg 243100 = 2 * C.m := by rwd [o₃.1, o₂.1, v100]
  have r102 : c₃.nreg 243102 = S := by rwd [o₃.1, v102]
  have r103 : c₃.nreg 243103 = 6 := by rwd [o₃.1, o₂.1, v103]
  have r97 : c₃.nreg 243097 = C.m := by rwd [o₃.1, o₂.1, v97]
  have hL₁₃ : ∀ r ∈ chainHL ++ [243102] ++ [243105, 243106], r ∈ holeL := by
    intro_r
  have hpos : C.model.pos P.sheared x =
      C.model.W.sidePt x.edge (C.model.param P.sheared x) := rfl
  by_cases hh : c₀.nreg 243006 = 0
  · -- a tour vertex
    obtain ⟨c₄, k₄, hk₄, e₄, w9, w10, w11, w12, w13, wtop, o₄⟩ := vtxH_exec (P := P)
      e₃.wb_right r97 (by rwd [o₃.1, o₂.1, v98]) r100 (by rwd [o₃.1, o₂.1, v101]) (by rwd [o₃.1, o₂.1, v96]) (by rwd [o₃.1, o₂.1, v90]) r103 r102 (by omega) r23 hSle hj hWm
    refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; .ifLtN_false (by omega) e₄, by omega, ?_, (o₁₃.trans o₄).mono (by grind)⟩
    set k := Chazelle.Chain.sideE C.m j with hkdef
    have hk : k ≤ C.m := Chazelle.Chain.sideE_le hj.le
    have ha := candIdx_le (j := k) hSle (by omega)
    have hb := candIdx_le (j := 2 * C.m - k) hSle (by omega)
    have h9 : c₄.nreg 241309 = 2 ∨ c₄.nreg 241309 = 3 := by grind
    have m0 : (⟨c₄.nreg 241310, 0⟩, ⟨c₄.nreg 241311, 0⟩) ∈ ShotList.holeList c₄ 241300 :=
      hole_mem (j := 0) (by omega) (by omega)
    have m1 : (⟨c₄.nreg 241312, 0⟩, ⟨c₄.nreg 241313, 0⟩) ∈ ShotList.holeList c₄ 241300 :=
      hole_mem (j := 1) (by omega) (by omega)
    have va : vHole C.model.W.n (candIdx C.m S k + 6) =
        (⟨c₄.nreg 241310, 0⟩, ⟨c₄.nreg 241311, 0⟩) := by
      grind [vHole_six]
    have vb : vHole C.model.W.n (candIdx C.m S (2 * C.m - k) + 6) =
        (⟨c₄.nreg 241312, 0⟩, ⟨c₄.nreg 241313, 0⟩) := by
      rwd [hn, vHole_six, w12, w13]
    refine_q_2
    · rcases_q
      · rw [hn, w10, w11]
        exact ⟨by omega, Nat.mod_lt _ (by omega), vtx_hole_ne ha⟩
      · rw [hn, w12, w13]
        exact ⟨by omega, Nat.mod_lt _ (by omega), vtx_hole_ne hb⟩
      grind
    · have_hv_6
      refine cover_chain_vertex hsimp hk (by grind) (by grind)
        (fun ht => ?_) P.sheared
      obtain ⟨t14, t15⟩ := wtop ht
      have h93 : c₄.nreg 241309 = 3 := by grind
      have m2 : (⟨c₄.nreg 241314, 0⟩, ⟨c₄.nreg 241315, 0⟩) ∈ ShotList.holeList c₄ 241300 :=
        hole_mem (j := 2) (by omega) (by omega)
      rw_hn
    · intro g hg p' τ hp' h0 h1 hkk
      have_hv_6
      have_hW_4
      have cv := cand_vertex C C.sideBeta hk
      simp_holeList
      have hq' : q < min (c₄.nreg 241309) 3 := hq
      rcases_q
      · rw [show ShotList.holeAt c₄ 241300 0 =
            vHole C.model.W.n (candIdx C.m S k + 6) by rw [va]; rfl] at hkk
        exact auto near_vHole _ _ _ _ (by rw [hW, C.sideWalk_vtx_tour _ cv.1.1, Chain.sideTour, cv.1.2])
      · rw [show ShotList.holeAt c₄ 241300 1 =
            vHole C.model.W.n (candIdx C.m S (2 * C.m - k) + 6) by rw [vb]; rfl] at hkk
        exact auto near_vHole _ _ _ _ (by rw [hW, C.sideWalk_vtx_tour _ cv.2.1, Chain.sideTour, cv.2.2])
      · have_ht_3
        rw [show ShotList.holeAt c₄ 241300 2 = vHole C.model.W.n (2 * C.m + 6) by
            rwd [hn, vHole_six, Nat.mod_self]
            show ((⟨c₄.nreg 241314, 0⟩, ⟨c₄.nreg 241315, 0⟩) : WPos × WPos) = _
            grind] at hkk
        have h6 : (C.sideWalk C.sideBeta).vtx (0 + 6) = C.top := C.sideWalk_vtx_six _
        rw [C.sideWalk_vtx_tour _ (Nat.zero_le _), Chain.sideTour] at h6
        exact auto near_vHole _ _ _ _ (by
            rw [hW, C.sideWalk_vtx_tour _ le_rfl, Chain.sideTour, show C.sideIdx C.sideBeta (2 * C.m) = C.sideIdx C.sideBeta 0 by
                rw [C.sideIdx_eq, C.sideIdx_eq, Nat.add_mod_right, Nat.add_zero], h6, ht]; rfl)
  · -- inside a tour edge
    have hh0 := Nat.pos_of_ne_zero hh
    obtain ⟨hi2, hτ, hτ1⟩ := hedge hh0
    have hi2' : c₀.nreg 243005 - 6 < 2 * C.m := hi2
    have he6' : 6 ≤ c₀.nreg 243005 := he6
    obtain ⟨c₄, k₄, hk₄, e₄, w9, w10, w11, w12, w13, o₄⟩ := auto edgeH_exec (P := P)
      e₃.wb_right
    have_ho
    refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; auto .ifLtN_true, by omega, ?_, ho⟩
    have htw := (tour_twin C hi2).1
    have htt : tourTwin C (c₀.nreg 243005 - 6) = candIdx C.m S (2 * C.m - 1 - j) := rfl
    rw [htt] at htw
    have m0 : (⟨c₄.nreg 241310, 0⟩, ⟨c₄.nreg 241311, 0⟩) ∈ ShotList.holeList c₄ 241300 :=
      auto hole_mem (j := 0)
    have m1 : (⟨c₄.nreg 241312, 0⟩, ⟨c₄.nreg 241313, 0⟩) ∈ ShotList.holeList c₄ 241300 :=
      auto hole_mem (j := 1)
    refine_q_2
    · grind
    · have e2 : eHole C.model.W.n (tourTwin C (c₀.nreg 243005 - 6) + 6) =
          (⟨c₄.nreg 241312, 0⟩, ⟨c₄.nreg 241313, 0⟩) := by
        unfold eHole
        rwd [htt, hn, w12, w13, Nat.mod_eq_of_lt]
      have hcov := cover_chain_edge hsimp hi2 hτ hτ1 (by rw [show eHole C.model.W.n (c₀.nreg 243005 - 6 + 6) =
          (⟨c₄.nreg 241310, 0⟩, ⟨c₄.nreg 241311, 0⟩) by
                                                             unfold eHole
                                                             rwd [hn, w10, w11, Nat.mod_eq_of_lt, show c₀.nreg 243005 - 6 + 6 =
                                                               c₀.nreg 243005 by omega]]; omega)
        (by grind) P.sheared
      grind
    · intro g hg p' τ' hp' h0 h1 hkk
      simp_holeList
      have hq' : q < min (c₄.nreg 241309) 3 := hq
      have htw2 : tourTwin C (c₀.nreg 243005 - 6) < 2 * C.m := by omega
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · rw [show ShotList.holeAt c₄ 241300 0 = eHole C.model.W.n (c₀.nreg 243005) by
            rw [holeAt_eq]; unfold eHole
            rwd [hn, w10, w11, Nat.mod_eq_of_lt]] at hkk
        exact auto near_eHole _ _ _ _ hp' h0 h1 hkk
      · rw [show ShotList.holeAt c₄ 241300 1 =
            eHole C.model.W.n (tourTwin C (c₀.nreg 243005 - 6) + 6) by
            rw [holeAt_eq, show eHole C.model.W.n (tourTwin C (c₀.nreg 243005 - 6) + 6) =
            (⟨c₄.nreg 241312, 0⟩, ⟨c₄.nreg 241313, 0⟩) by
                unfold eHole
                rwd [htt, hn, w12, w13, Nat.mod_eq_of_lt]]] at hkk
        obtain ⟨-, a1, a2⟩ := tour_twin C hi2'
        exact auto near_eHole _ _ _ ⟨_, by linarith, by linarith, (show C.model.W.sidePt (tourTwin C (c₀.nreg 243005 - 6) + 6)
            (1 - C.model.param P.sheared x) = C.model.pos P.sheared x by
            grind [Model.wa, Polygon.sidePt, Model.wb])⟩
