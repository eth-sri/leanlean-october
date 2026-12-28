module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTHoleChain
public import Chazelle.Core.RestoreTNear

/-!
# WP-E, the candidate test on the RAM: the holes of the candidate

`holeS` writes the holes of the candidate `x` into the registers `84009 … 84015` of the shot
block `RS0 = 84000` (the wrapper's hole registers `R + 9 … R + 15`): `intH` in the interior model,
`chainH` in a chain model.  `holeS_rs`: the holes are pairs of distinct walk vertices and cover
the candidate point (`Cover`), and every walk point with a key in a closed hole lies on a walk
edge through the candidate point (`Near`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim
open Chazelle.Chain (sideE)

variable {C C₀ : Chain} {n j q b : ℕ}

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-- **The holes of the candidate.** -/
def holeS : Stmt := .ifLtN 83021 83023 chainH intH

/-! ## The candidate on the chain -/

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

/-! ## The descriptor chain of a run -/

/-- **The chain of the descriptor of a run**, with its host regular and its polygon simple. -/
theorem TInv.chainS (hE : TGood P W M N c₀) (hI : TInv W c₀ c)
    (hM : M = C.model) :
    ∃ H C', ChainDescAt c.nmem (c.nreg 83020) P.sheared H C' ∧ M = C'.model ∧
      ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 83020) ∧ C'.P.Simple ∧
      HostRegular P.sheared.n H := by
  obtain ⟨h0, H₀, C₀, hC₀, hM₀⟩ := chainDesc_of hE.hMD hM
  obtain_H
  have hcw := hE.hwfMD.2 h0
  obtain ⟨-, -, hEb, -⟩ := hcw.2 H₀ C₀ hC₀
  have hC₀' : ChainDescAt c.nmem (c.nreg 83020) P.sheared H₀ C₀ := by
    rw [hI.h20]; exact chainDesc_agree hC₀ hcw.1 hEb (hI.hm)
  have e1 := NFLoc.chain_eq_of_desc hC₀' hC
  have e2 := NFLoc.hostAt_unique hC₀'.1 hC.1
  subst e1 e2
  exact ⟨H₀, C₀, hC, hM', hwf, hE.hsimp h0 H₀ C₀ hC₀, hE.hreg h0 H₀ C₀ hC₀⟩

/-! ## The contract -/

/-- **The holes in the registers** `84009 … 84015` are proper and cover the point `z`. -/
def HoleOut (M : Model) (Q : Polygon) (c : Config) (z : Point) : Prop :=
  c.nreg 84009 ≤ 3 ∧
    (∀ j < c.nreg 84009, c.nreg (84000 + 10 + 2 * j) < M.W.n ∧
      c.nreg (84000 + 11 + 2 * j) < M.W.n ∧ c.nreg (84000 + 10 + 2 * j) ≠ c.nreg (84000 + 11 + 2 * j)) ∧
    Cover M Q (ShotList.holeList c 84000) z ∧ Near M Q (ShotList.holeList c 84000) z

/-- The scratch registers of `holeS`. -/
def holeL : List ℕ := chainHL ++ [83092, 83093]

theorem holeAt_eq (c : Config) (j : ℕ) :
    ShotList.holeAt c 84000 j = (⟨c.nreg (84000 + 10 + 2 * j), 0⟩, ⟨c.nreg (84000 + 11 + 2 * j), 0⟩) :=
  rfl

/-! ## Hole arithmetic -/

theorem hole_mem {c : Config} (hj : j < c.nreg 84009) (h3 : c.nreg 84009 ≤ 3) :
    ShotList.holeAt c 84000 j ∈ ShotList.holeList c 84000 :=
  auto List.mem_map.2

theorem prevV_lt (hn : 0 < n) : prevV n q < n := Nat.mod_lt _ hn

theorem prevV_ne (hn : 3 ≤ n) (hq : q < n) : prevV n q ≠ (q + 1) % n := by
  unfold prevV
  rcases Nat.eq_zero_or_pos q with rfl | h0
  · rw [show 0 + n - 1 = n - 1 by omega, auto Nat.mod_eq_of_lt, auto Nat.mod_eq_of_lt]
    omega
  · rwd [show q + n - 1 = (q - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]
    rcases Nat.lt_or_ge (q + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show q + 1 = n by omega, Nat.mod_self]; omega

theorem succ_ne (hn : 2 ≤ n) (hq : q < n) : q ≠ (q + 1) % n := by
  rcases Nat.lt_or_ge (q + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show q + 1 = n by omega, Nat.mod_self]; omega

theorem vHole_six {c : ℕ} (h : c + 6 < n) : vHole n (c + 6) = (⟨c + 5, 0⟩, ⟨(c + 7) % n, 0⟩) := by
  unfold vHole prevV
  rwd [show c + 6 + n - 1 = (c + 5) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]

theorem vtx_hole_ne {m c : ℕ} (hc : c ≤ 2 * m) : c + 5 ≠ (c + 7) % (2 * m + 7) := by
  rcases Nat.lt_or_ge (c + 7) (2 * m + 7) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show c + 7 = 2 * m + 7 by omega, Nat.mod_self]; omega

/-! ## The holes on the RAM -/

theorem holeS_int (hE : TGood P W P.sheared.interiorModel N c₀) (hI : TInv W c₀ c)
    (h1 : c₀.nmem (c₀.nreg 83000) = 1) :
    RS P W c₀ holeS c 40 (fun c' => HoleOut P.sheared.interiorModel P.sheared c'
      (P.sheared.interiorModel.pos P.sheared ⟨c₀.nreg 83005, c₀.nreg 83006⟩) ∧ Out c c' holeL) := by
  have h05 : c.nreg 83005 = c₀.nreg 83005 := auto hI.hin
  have hn : P.sheared.interiorModel.W.n = P.n := interior_n
  have hn3 := hE.hG.1.1
  have he : c.nreg 83005 < P.n := by rw [h05, ← hn]; exact hE.hxe
  obtain ⟨c', k, hk, ex, v9, v10, v11, ho⟩ := intH_exec hI.hw
    (by have := hE.hW; grind) hI.h22 hI.h23 he
  have hL : ∀ r ∈ [83090, 83092, 83093, 84009, 84010, 84011], r ∈ holeL := by
    intro_r
  refine RS.out hI (fun r hr => ?_) (.ifLtN_false (by rw [hI.h21, hI.h23, h1]; omega) ex) (by omega) (ho.mono hL) ⟨?_, ho.mono hL⟩
  · simp_holeL
    unfold Scr; omega
  rwd [h05, hI.hin] at v10
  rw [h05] at v11
  rw [h05] at he
  set e := c₀.nreg 83005
  have a0 : ShotList.holeAt c' 84000 0 = (⟨c'.nreg 84010, 0⟩, ⟨c'.nreg 84011, 0⟩) := holeAt_eq c' 0
  have hp := hE.hxp
  refine ⟨by omega, fun j hj => ?_, ?_, ?_⟩
  · obtain rfl : j = 0 := by omega
    rw [hn, v10, v11]
    refine ⟨?_, auto Nat.mod_lt, ?_⟩
    · split_ifs
      · exact auto prevV_lt
      omega
    · split_ifs
      · exact prevV_ne hn3 he
      · exact succ_ne (by omega) he
  · have hmem := auto hole_mem (c := c') (j := 0)
    exact cover_unique ((FactsInterior.interiorWalk_spec ((shearInvariance P.epsOf P).1 hE.hG.1)).1) (by grind) hp.1 hp.2.1 (by omega)
      (fun h0 => by
        have hg : c₀.nreg 83006 = 0 := by
          rcases hE.hxc with h | h
          all_goals grind
        grind [vHole])
      (by grind [Model.param, eHole]) P.sheared
  · intro g hg p' τ hp' h0 h1 hkk
    simp_holeList
    obtain rfl : q = 0 := by grind
    rw [a0, v10, v11] at hkk
    by_cases hg0 : c₀.nreg 83006 = 0
    · rw [ite_eq_left hg0] at hkk
      refine near_vHole _ P.sheared (by omega) (by rwa [hn]) ?_ hp' h0 h1
        (by rwa [show vHole P.sheared.interiorModel.W.n e = (⟨prevV P.n e, 0⟩, ⟨(e + 1) % P.n, 0⟩) by
                grind [vHole]])
      rw [hg0, ← Chazelle.Chain.sidePt_zero]; rfl
    · rw [ite_eq_right hg0] at hkk
      have hv : eHole P.sheared.interiorModel.W.n e = (⟨e, 0⟩, ⟨(e + 1) % P.n, 0⟩) := by
        rw [hn]; rfl
      exact auto near_eHole _ P.sheared _ ⟨_, hp.1, hp.2.1.le, rfl⟩

theorem sOf_sideS (hb : b = 1 ↔ C.sideBeta = true) :
    sOf C.m C.topIdx b = C.sideS C.sideBeta := by
  grind [Chain.sideS]

theorem holeL_scr : ∀ r ∈ holeL, Scr r := by
  intro r hr
  simp_holeL
  unfold Scr; omega

set_option hygiene false

local macro "have_hv_6" : tactic => `(tactic| (
    have hv := (hvtx hh).2
    rw [show C.sideIdx C.sideBeta (x.edge - 6) = k by rw [C.sideIdx_eq]] at hv
    rw [hv]))

section
variable (hE : TGood P W M N c₀) (hI : TInv W c₀ c)
include hE hI

set_option maxHeartbeats 1600000 in
/-- **The holes of the candidate in a chain model** (`chainH`): pairs of distinct walk vertices
covering the candidate point. -/
theorem holeS_chain
    (hM₀ : M = C₀.model) :
    RS P W c₀ holeS c 100 (fun c' => HoleOut M P.sheared c'
      (M.pos P.sheared ⟨c₀.nreg 83005, c₀.nreg 83006⟩) ∧ Out c c' holeL) := by
  obtain ⟨H, C, hC, hM, hwf, hsimp, -⟩ := hI.chainS hE hM₀
  subst hM
  have h05 : c.nreg 83005 = c₀.nreg 83005 := auto hI.hin
  have hm1 := C.one_le
  have_hn_2
  have hWm := hE.hWm C rfl
  have g21 : c.nreg 83021 < c.nreg 83023 := by rw [hI.h21, hI.h23, (chainDesc_of hE.hMD rfl).1]; omega
  -- the candidate
  set x : WPos := ⟨c₀.nreg 83005, c₀.nreg 83006⟩ with hxdef
  obtain ⟨he6, hvtx, hedge⟩ := chain_x_cases hE.hxp hE.hxe hE.hxc (hE.hxC C rfl)
  have hxe : c₀.nreg 83005 < 2 * C.m + 7 := by grind
  -- the descriptor words
  set B := c.nreg 83020 with hBdef
  obtain ⟨-, -, hs1, hs2, hs3, hs4⟩ := hC
  obtain ⟨c₁, k₁, hk₁, e₁, v97, v98, v99, v100, v101, v90, v96, v103, v104, o₁⟩ :=
    chainPre_exec (P := P) hI.hw (B := B) rfl hI.h23 hs2 hs3 rfl (by
      have := hwf.1; have := hI.hw.1 ALLOC; omega) hWm
  obtain ⟨c₂, k₂, hk₂, e₂, v102, o₂⟩ := sS_exec (P := P) e₁.wb_right v99 v100 v98
    (by rwd [o₁.1]; exact hI.h23)
  rw [sOf_sideS hs4] at v102
  have hSle := C.sideS_lt C.sideBeta
  set S := C.sideS C.sideBeta with hSdef
  obtain ⟨c₃, k₃, hk₃, e₃, v106, o₃⟩ := auto jS_exec (P := P) e₂.wb_right _ v102
    (by rwd [o₂.1, v104, h05]) (by rwd [o₂.1, v100])
  set j := (S + (c₀.nreg 83005 - 6)) % (2 * C.m) with hjdef
  have hj : j < 2 * C.m := auto Nat.mod_lt
  -- registers carried to the branch
  have o₁₃ := (o₁.trans o₂).trans o₃
  have r05 : c₃.nreg 83005 = c₀.nreg 83005 := by rwd [o₁₃.1, h05]
  have r06 : c₃.nreg 83006 = c₀.nreg 83006 := by rwd [o₁₃.1, hI.hin]
  have r22 : c₃.nreg 83022 = 0 := by rwd [o₁₃.1, hI.h22]
  have r23 : c₃.nreg 83023 = 1 := by rwd [o₁₃.1, hI.h23]
  have r100 : c₃.nreg 83100 = 2 * C.m := by rwd [o₃.1, o₂.1, v100]
  have r102 : c₃.nreg 83102 = S := by rwd [o₃.1, v102]
  have r103 : c₃.nreg 83103 = 6 := by rwd [o₃.1, o₂.1, v103]
  have r97 : c₃.nreg 83097 = C.m := by rwd [o₃.1, o₂.1, v97]
  have hL₁₃ : ∀ r ∈ chainHL ++ [83102] ++ [83105, 83106], r ∈ holeL := by
    intro_r
  have hpos : C.model.pos P.sheared x =
      C.model.W.sidePt x.edge (C.model.param P.sheared x) := rfl
  by_cases hh : c₀.nreg 83006 = 0
  · -- a tour vertex
    obtain ⟨c₄, k₄, hk₄, e₄, w9, w10, w11, w12, w13, wtop, o₄⟩ := vtxH_exec (P := P)
      e₃.wb_right r97 (by rwd [o₃.1, o₂.1, v98]) r100 (by rwd [o₃.1, o₂.1, v101]) (by rwd [o₃.1, o₂.1, v96]) (by rwd [o₃.1, o₂.1, v90]) r103 r102 (by omega) r23 hSle hj hWm
    have ho : Out c c₄ holeL := (o₁₃.trans o₄).mono (by grind)
    refine RS.out hI holeL_scr (.ifLtN_true g21 (e₁ ;; e₂ ;; e₃ ;; .ifLtN_false (by omega) e₄)) (by omega) ho ⟨?_, ho⟩
    set k := Chazelle.Chain.sideE C.m j with hkdef
    have hk : k ≤ C.m := Chazelle.Chain.sideE_le hj.le
    have ha := candIdx_le (j := k) hSle (by omega)
    have hb := candIdx_le (j := 2 * C.m - k) hSle (by omega)
    have h9 : c₄.nreg 84009 = 2 ∨ c₄.nreg 84009 = 3 := by grind
    have m0 : (⟨c₄.nreg 84010, 0⟩, ⟨c₄.nreg 84011, 0⟩) ∈ ShotList.holeList c₄ 84000 :=
      hole_mem (j := 0) (by omega) (by omega)
    have m1 : (⟨c₄.nreg 84012, 0⟩, ⟨c₄.nreg 84013, 0⟩) ∈ ShotList.holeList c₄ 84000 :=
      hole_mem (j := 1) (by omega) (by omega)
    have va : vHole C.model.W.n (candIdx C.m S k + 6) =
        (⟨c₄.nreg 84010, 0⟩, ⟨c₄.nreg 84011, 0⟩) := by
      rwd [hn, vHole_six, w10, w11]
    have vb : vHole C.model.W.n (candIdx C.m S (2 * C.m - k) + 6) =
        (⟨c₄.nreg 84012, 0⟩, ⟨c₄.nreg 84013, 0⟩) := by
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
      have h93 : c₄.nreg 84009 = 3 := by grind
      have m2 : (⟨c₄.nreg 84014, 0⟩, ⟨c₄.nreg 84015, 0⟩) ∈ ShotList.holeList c₄ 84000 :=
        hole_mem (j := 2) (by omega) (by omega)
      rw_hn
    · intro g hg p' τ hp' h0 h1 hkk
      have_hv_6
      have_hW_4
      have cv := cand_vertex C C.sideBeta hk
      simp_holeList
      have hq' : q < min (c₄.nreg 84009) 3 := hq
      rcases_q
      · rw [show ShotList.holeAt c₄ 84000 0 =
            vHole C.model.W.n (candIdx C.m S k + 6) by rw [va]; rfl] at hkk
        exact auto near_vHole _ _ _ _ (by rw [hW, C.sideWalk_vtx_tour _ cv.1.1, Chain.sideTour, cv.1.2])
      · rw [show ShotList.holeAt c₄ 84000 1 =
            vHole C.model.W.n (candIdx C.m S (2 * C.m - k) + 6) by rw [vb]; rfl] at hkk
        exact auto near_vHole _ _ _ _ (by rw [hW, C.sideWalk_vtx_tour _ cv.2.1, Chain.sideTour, cv.2.2])
      · have_ht_3
        rw [show ShotList.holeAt c₄ 84000 2 = vHole C.model.W.n (2 * C.m + 6) by
            rwd [hn, vHole_six, Nat.mod_self]
            show ((⟨c₄.nreg 84014, 0⟩, ⟨c₄.nreg 84015, 0⟩) : WPos × WPos) = _
            grind] at hkk
        have h6 : (C.sideWalk C.sideBeta).vtx (0 + 6) = C.top := C.sideWalk_vtx_six _
        rw [C.sideWalk_vtx_tour _ (Nat.zero_le _), Chain.sideTour] at h6
        exact auto near_vHole _ _ _ _ (by
            rw [hW, C.sideWalk_vtx_tour _ le_rfl, Chain.sideTour, show C.sideIdx C.sideBeta (2 * C.m) = C.sideIdx C.sideBeta 0 by
                rw [C.sideIdx_eq, C.sideIdx_eq, Nat.add_mod_right, Nat.add_zero], h6, ht]; rfl)
  · -- inside a tour edge
    have hh0 := Nat.pos_of_ne_zero hh
    obtain ⟨hi2, hτ, hτ1⟩ := hedge hh0
    have hi2' : c₀.nreg 83005 - 6 < 2 * C.m := hi2
    have he6' : 6 ≤ c₀.nreg 83005 := he6
    obtain ⟨c₄, k₄, hk₄, e₄, w9, w10, w11, w12, w13, o₄⟩ := auto edgeH_exec (P := P)
      e₃.wb_right
    have_ho
    refine RS.out hI holeL_scr (.ifLtN_true g21 (e₁ ;; e₂ ;; e₃ ;; auto .ifLtN_true)) (by omega) ho ⟨?_, ho⟩
    have htw := (tour_twin C hi2).1
    have htt : tourTwin C (c₀.nreg 83005 - 6) = candIdx C.m S (2 * C.m - 1 - j) := rfl
    rw [htt] at htw
    have m0 : (⟨c₄.nreg 84010, 0⟩, ⟨c₄.nreg 84011, 0⟩) ∈ ShotList.holeList c₄ 84000 :=
      auto hole_mem (j := 0)
    have m1 : (⟨c₄.nreg 84012, 0⟩, ⟨c₄.nreg 84013, 0⟩) ∈ ShotList.holeList c₄ 84000 :=
      auto hole_mem (j := 1)
    refine_q_2
    · grind
    · have e2 : eHole C.model.W.n (tourTwin C (c₀.nreg 83005 - 6) + 6) =
          (⟨c₄.nreg 84012, 0⟩, ⟨c₄.nreg 84013, 0⟩) := by
        unfold eHole
        rwd [htt, hn, w12, w13, Nat.mod_eq_of_lt]
      have hcov := cover_chain_edge hsimp hi2 hτ hτ1 (by rw [show eHole C.model.W.n (c₀.nreg 83005 - 6 + 6) =
          (⟨c₄.nreg 84010, 0⟩, ⟨c₄.nreg 84011, 0⟩) by
                                                             unfold eHole
                                                             rwd [hn, w10, w11, Nat.mod_eq_of_lt, show c₀.nreg 83005 - 6 + 6 =
                                                               c₀.nreg 83005 by omega]]; omega)
        (by grind) P.sheared
      grind
    · intro g hg p' τ' hp' h0 h1 hkk
      simp_holeList
      have hq' : q < min (c₄.nreg 84009) 3 := hq
      have htw2 : tourTwin C (c₀.nreg 83005 - 6) < 2 * C.m := by omega
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · rw [show ShotList.holeAt c₄ 84000 0 = eHole C.model.W.n (c₀.nreg 83005) by
            rw [holeAt_eq]; unfold eHole
            rwd [hn, w10, w11, Nat.mod_eq_of_lt]] at hkk
        exact auto near_eHole _ _ _ _ hp' h0 h1 hkk
      · rw [show ShotList.holeAt c₄ 84000 1 =
            eHole C.model.W.n (tourTwin C (c₀.nreg 83005 - 6) + 6) by
            rw [holeAt_eq, show eHole C.model.W.n (tourTwin C (c₀.nreg 83005 - 6) + 6) =
            (⟨c₄.nreg 84012, 0⟩, ⟨c₄.nreg 84013, 0⟩) by
                unfold eHole
                rwd [htt, hn, w12, w13, Nat.mod_eq_of_lt]]] at hkk
        obtain ⟨-, a1, a2⟩ := tour_twin C hi2'
        exact auto near_eHole _ _ _ ⟨_, by linarith, by linarith, (show C.model.W.sidePt (tourTwin C (c₀.nreg 83005 - 6) + 6)
            (1 - C.model.param P.sheared x) = C.model.pos P.sheared x by
            grind [Model.wa, Polygon.sidePt, Model.wb])⟩

/-- **The holes of the candidate** (both models): pairs of distinct walk vertices covering the
candidate point; only the scratch registers `holeL` change. -/
theorem holeS_rs :
    RS P W c₀ holeS c 100 (fun c' => HoleOut M P.sheared c'
      (M.pos P.sheared ⟨c₀.nreg 83005, c₀.nreg 83006⟩) ∧ Out c c' holeL) := by
  rcases hE.kind with ⟨-, C, hM⟩ | ⟨h1, hM, -⟩
  · exact auto holeS_chain
  · subst hM
    exact auto (auto holeS_int).mono
