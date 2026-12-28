module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopFace3

/-!
# The sweep (WP-D), stage 2: the regions faced at a position of the walk of `C₂` (task F)

`frProg`: side A (`frA`, the region faced just after `(fpE, fpH)`) and side B (`frB`, the region
faced just before `(fqE, fqH)`), each `frLoc` + `frTail`.  **`faceRTask : FaceRTask`**, cost
`60000 (TLR + 1)`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepRam Sweep
open Chazelle.Chain (sideInArc)
open OracleQ (sj sk ek succP predP)

@[expose] public section

variable {r q a : ℕ}

/-- One side. -/
def frSide (pe ph dst ye yh src : ℕ) : Stmt := frLoc pe ph ;; frTail pe ph dst ye yh src

/-- **The procedure of task F.** -/
def frProg : Stmt :=
  frSide fpE fpH frA fEE fEH lR2 ;; frSide fqE fqH frB fSE fSH lR0

variable {P : Polygon} {W : ℕ} {c₀ c : Config}
variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

/-- The frame of one side. -/
def FrSideFr (dst : ℕ) (c c' : Config) : Prop :=
  (sameBelow (c.nreg ALLOC) c'.nmem c.nmem) ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧
    (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ dst → (r < sw 1100 ∨ sw 1207 < r) → r ≠ ALLOC)

theorem fr_rB (h : r < sw 1100 ∨ sw 1207 < r) : r < sw 1102 ∨ sw 1203 < r := by
  grind

theorem fr_rC (h : sw 4110 ≤ q ∧ q ≤ sw 4113) :
    bandOf q ∉ oracleBands ∧ q ≠ frA ∧ (q < sw 1100 ∨ sw 1207 < q) ∧ q ≠ ALLOC := by
  unfold sw at h
  exact ⟨not_oracle_sw (by omega) (by omega), by grind⟩

theorem fr_le1 {K W : ℕ} (h : a + (K + 22100) ≤ W) : a + K ≤ W :=
  by omega

/-- The key of a position is its edge plus its parameter. -/
theorem fr_key (M : Model) (Q : Polygon) (x : WPos) : M.key Q x = x.edge + M.param Q x :=
  rfl

/-- **Non-cut**: a position that is a vertex on the box, or not a vertex, is not a cut. -/
theorem fr_noncut {C : Chain} {N : NF} (hP : C.P.Simple)
    (hN : C.model.IsNF P.sheared N) {x : WPos}
    (hpre : C.model.param P.sheared x = 0 ∨
      ¬ C.model.IsCut (N.F C.model P.sheared) (C.model.key P.sheared x))
    (hv : ¬ (6 ≤ x.edge ∧ nhgt C.model P.sheared x = 0)) :
    ¬ C.model.IsCut (N.F C.model P.sheared) (C.model.key P.sheared x) := by
  rcases hpre with h0 | h
  · have hn := (nhgt_zero_iff x).2 h0
    rw [fr_key, h0, add_zero]
    exact frc_box_noncut hP hN (by omega)
  omega

set_option hygiene false

local macro "have_hP₂" : tactic => `(tactic| (
    have hP₂ : J.right.P.Simple := E.hP
    have hNF := E.hNF₂
    refine IRS.seq (auto frLoc_irs E hI
      _ hfe hpp
      (fr_le1 hroom)) ?_
    rintro c₁ hI₁ hA₁ hA₁' ⟨j, hj, hl1, hl2, r0, r1, r2, vSE, vSH, vEE, vEH, hm1, hAl1, hk1⟩))

local macro "have_hR" : tactic => `(tactic| (
    have hR : ∀ p, p < N₂.arcs.length → (N₂.arc (sj N₂ p)).reg < N₂.nRegions := fun p hp =>
      (arc_regOf hNF hp).1
    refine ⟨?_, ?_, by grind, hAl1 ▸ hA2, fun r h1 h2 h3 h4 => ?_⟩))

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
include E hI

set_option maxRecDepth 20000 in
/-- **Side A**: the region faced just after `(fpE, fpH)`. -/
theorem frSideA_irs
    (hfe : c.nreg fpE < J.right.model.W.n)
    (hpp : J.right.model.ProperPos P.sheared P.n ⟨c.nreg fpE, c.nreg fpH⟩)
    (hpre : J.right.model.param P.sheared ⟨c.nreg fpE, c.nreg fpH⟩ = 0 ∨
      ¬ J.right.model.IsCut (N₂.F J.right.model P.sheared)
        (J.right.model.key P.sheared ⟨c.nreg fpE, c.nreg fpH⟩))
    (hroom : c.nreg ALLOC + (faceLocK (c₀.nreg TLR) + 22100) ≤ W) :
    IRS P W c₀ (frSide fpE fpH frA fEE fEH lR2) c (faceLocK (c₀.nreg TLR) + 22100) (fun c' =>
      c'.nreg frA < N₂.nRegions ∧
      AfterFaces J.right.model (c.nreg fpE)
        (J.right.model.param P.sheared ⟨c.nreg fpE, c.nreg fpH⟩)
        (regOf J.right.model P.sheared N₂ (c'.nreg frA)) ∧ FrSideFr frA c c') := by
  have_hP₂
  obtain ⟨-, ⟨ppe, hee, hey⟩⟩ := arc_end_facts hP₂ hNF (NFLoc.seq_lt hNF hj)
  have k1e : c₁.nreg fpE = c.nreg fpE := auto hk1 _ (not_oracle_sw (by grind)
    (by grind))
  have k1h : c₁.nreg fpH = c.nreg fpH := auto hk1 _ (not_oracle_sw (by grind)
    (by grind))
  refine (frTail_irs E hI₁ (dst := frA)
    (by grind) (by grind)
    (Or.inl rfl) (by grind)
    (by grind) (by grind) (Or.inr rfl)
    vEE vEH ppe hee hey (by omega) (by grind)
    (by grind)).mono le_rfl ?_
  rintro c₂ ⟨vd, fr2, hA2, hm2⟩
  rw [k1e, k1h, r1, r2] at vd
  set x : WPos := ⟨c.nreg fpE, c.nreg fpH⟩ with hx
  have_hR
  · rw [vd]; split_ifs
    · exact hR _ (OracleQ.succP_lt hj)
    grind
  · by_cases hv : 6 ≤ x.edge ∧ nhgt J.right.model P.sheared x = 0
    · have ht := (nhgt_zero_iff x).1 hv.2
      rw [show J.right.model.key P.sheared x = (c.nreg fpE) by
          grind [Model.key]] at hl1 hl2
      rw [ht]
      by_cases hY : (N₂.arc (sj N₂ j)).e.edge = c.nreg fpE ∧
          nhgt J.right.model P.sheared (N₂.arc (sj N₂ j)).e = 0
      · rw [vd, auto ite_eq_left]
        exact face_after_eq hP₂ hNF hfe hj ((key_eq_nat_iff ppe _).2 hY)
      · rwd [vd, ite_eq_right]
        exact face_after_ne hNF hfe hj hl1 hl2 fun h => hY ((key_eq_nat_iff ppe _).1 h)
    · rw [vd, auto ite_eq_right]
      exact frc_after hNF hj hfe hpp.1 (hl1 (fr_noncut hP₂ hNF hpre hv))
  all_goals grind [fr_rB]

set_option maxRecDepth 20000 in
/-- **Side B**: the region faced just before `(fqE, fqH)`. -/
theorem frSideB_irs
    (hfe : c.nreg fqE < J.right.model.W.n)
    (hpp : J.right.model.ProperPos P.sheared P.n ⟨c.nreg fqE, c.nreg fqH⟩)
    (hpre : J.right.model.param P.sheared ⟨c.nreg fqE, c.nreg fqH⟩ = 0 ∨
      ¬ J.right.model.IsCut (N₂.F J.right.model P.sheared)
        (J.right.model.key P.sheared ⟨c.nreg fqE, c.nreg fqH⟩))
    (hroom : c.nreg ALLOC + (faceLocK (c₀.nreg TLR) + 22100) ≤ W) :
    IRS P W c₀ (frSide fqE fqH frB fSE fSH lR0) c (faceLocK (c₀.nreg TLR) + 22100) (fun c' =>
      c'.nreg frB < N₂.nRegions ∧
      BeforeFaces J.right.model (c.nreg fqE)
        (J.right.model.param P.sheared ⟨c.nreg fqE, c.nreg fqH⟩)
        (regOf J.right.model P.sheared N₂ (c'.nreg frB)) ∧ FrSideFr frB c c') := by
  have_hP₂
  obtain ⟨⟨pps, hse, hsy⟩, -⟩ := arc_end_facts hP₂ hNF (NFLoc.seq_lt hNF hj)
  have k1e : c₁.nreg fqE = c.nreg fqE := auto hk1 _ (not_oracle_sw (by grind)
    (by grind))
  have k1h : c₁.nreg fqH = c.nreg fqH := auto hk1 _ (not_oracle_sw (by grind)
    (by grind))
  refine (frTail_irs E hI₁ (dst := frB)
    (by grind) (by grind)
    (Or.inr rfl) (by grind)
    (by grind) (by grind) (Or.inl rfl)
    vSE vSH pps hse hsy (by omega) (by grind)
    (by grind)).mono le_rfl ?_
  rintro c₂ ⟨vd, fr2, hA2, hm2⟩
  rw [k1e, k1h, r1, r0] at vd
  set x : WPos := ⟨c.nreg fqE, c.nreg fqH⟩ with hx
  have_hR
  · rw [vd]; split_ifs
    · exact hR _ (OracleQ.predP_lt hj)
    grind
  · by_cases hv : 6 ≤ x.edge ∧ nhgt J.right.model P.sheared x = 0
    · have ht := (nhgt_zero_iff x).1 hv.2
      rw [show J.right.model.key P.sheared x = (c.nreg fqE) by
          grind [Model.key]] at hl1 hl2
      rw [ht]
      by_cases hY : (N₂.arc (sj N₂ j)).s.edge = c.nreg fqE ∧
          nhgt J.right.model P.sheared (N₂.arc (sj N₂ j)).s = 0
      · rw [vd, auto ite_eq_left]
        exact face_before_eq hP₂ hNF hfe hj ((key_eq_nat_iff pps _).2 hY)
      · rwd [vd, ite_eq_right]
        exact face_before_ne hP₂ hNF hfe hj hl1 hl2 fun h => hY ((key_eq_nat_iff pps _).1 h)
    · rw [vd, auto ite_eq_right]
      exact frc_before hNF hj hfe hpp.1 hpp.2.1 (hl1 (fr_noncut hP₂ hNF hpre hv))
  all_goals grind [fr_rB]

end

set_option maxRecDepth 20000 in
theorem fr_cost (L : ℕ) : (faceLocK L + 22100) + (faceLocK L + 22100) ≤ 60000 * (L + 1) := by
  grind

set_option maxRecDepth 20000 in
theorem fr_room {L W : ℕ} (h : a + 60000 * (L + 1) ≤ W) :
    a + (faceLocK L + 22100) + (faceLocK L + 22100) ≤ W := by
  grind

set_option maxRecDepth 20000 in
/-- **Task F: the regions of `N₂` faced at two positions of the walk of `C₂`.** -/
theorem faceRTask : FaceRTask := by
  refine ⟨frProg, fun _ => 60000, ?_⟩
  intro sh Bs F X Ok P W c₀ c J N₁ N₂ E hI hpe hppp hprep hqe hppq hpreq hroom
  replace hroom : c.nreg ALLOC + 60000 * (c₀.nreg TLR + 1) ≤ W := hroom
  have hr := fr_room hroom
  show IRS P W c₀ frProg c (60000 * (c₀.nreg TLR + 1)) (FaceROut P J N₂ c)
  refine IRS.mono (IRS.seq (frSideA_irs E hI hpe hppp hprep
      (by grind)) ?_) (fr_cost _)
    fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨vA, hAf, hm1, hAl1, hk1⟩
  have keep : agreesOn q c₁ c, (sw 4110 ≤ q ∧ q ≤ sw 4113) := by grind [fr_rC]
  have e1 := keep fqE ⟨by simp [fqE, sw], by simp [fqE, sw]⟩
  refine (frSideB_irs E hI₁ (by rwa [e1]) (by grind)
    (by grind) (by grind)).mono
    le_rfl ?_
  rintro c₂ ⟨vB, hBf, hm2, hAl2, hk2⟩
  rw [e1, keep fqH ⟨by simp [fqH, sw], by simp [fqH, sw]⟩] at hBf
  have hAA : c₂.nreg frA = c₁.nreg frA := auto hk2 _ (not_oracle_sw (by grind)
    (by grind))
  refine ⟨by omega, vB, by grind, hBf, by grind,
    le_trans hAl1 hAl2, fun r h1 h2 h3 => ?_⟩
  all_goals grind
