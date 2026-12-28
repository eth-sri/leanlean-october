module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShK1

/-!
# WP-G, part 52: shooting at a kind-1 piece (`pieceK1`)

With a query origin (`140237 = 1`, origin in `140238 …`): the Lemma 3.6 query of the piece's
structure (the third word of its grade-table entry `140255`), then the candidate from its answer
(`k1OutR`, abscissa record `onEdge e' h`) merged into the best answer.  Without one
(`140237 = 0`), the piece has no hit and nothing is done.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK WalkKey NFLoc SweepPrim
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

variable {c c' : Config} {r r' en p₀ x0 w dir e' h Kq : ℕ} {o : QOrigin} {S S₀ : Set Point}

/-- The query inputs. -/
def qSet : Stmt :=
  block [.addN 140350 140255 K1, .addN 140350 140350 K1, .loadN 120000 140350,
    .copyN 120001 140238, .copyN 120002 140239, .copyN 120003 140240, .copyN 120004 140008]

/-- The candidate of a hit. -/
def qHit : Stmt :=
  k1OutR ;; block [.constN 140220 1, .constN 140221 1, .constN 140222 1, .copyN 140223 120006,
    .copyN 140224 140236]

/-- **A kind-1 piece.** -/
def pieceK1 (query : Stmt) : Stmt :=
  .ifLtN 140237 K1 .skip
    (qSet ;; query ;; .ifLtN 120005 K1 cand0 (.ifLtN K1 120005 cand0 qHit) ;; mrg)

theorem qOriginIn_of_eq (h : QOriginIn c r o)
    (he : agreesOn j c' c, r ≤ j → j < r + 3) : QOriginIn c' r o := by
  cases o with
  | sym s => exact symPtIn_of_eq h he
  | box h' =>
    grind [QOriginIn]

theorem qOriginIn_copy (h : QOriginIn c r o)
    (h0 : c'.nreg r' = c.nreg r) (h1 : c'.nreg (r' + 1) = c.nreg (r + 1))
    (h2 : c'.nreg (r' + 2) = c.nreg (r + 2)) : QOriginIn c' r' o := by
  cases o with
  | sym s => exact auto NFLoc.symPtIn_copy
  | box h' =>
    grind [QOriginIn]

/-- The band-`14` registers written by `pieceK1`. -/
def Wk1 (r : ℕ) : Bool :=
  decide (140210 ≤ r ∧ r < 140227) || r == 140310 || decide (140350 ≤ r ∧ r < 140355)

attribute [grind =] Wk1

theorem oracleBands_mem (r : ℕ) (h : bandOf r = 1 ∨ bandOf r = 3 ∨ bandOf r = 4 ∨ bandOf r = 5 ∨
    bandOf r = 6 ∨ bandOf r = 12 ∨ bandOf r = 13 ∨ bandOf r = 14 ∨ bandOf r = 15) :
    bandOf r ∈ oracleBands := by
  grind

variable {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {z : Point} {σ : ℝ}

theorem wr_qSet : wr (fun r => r == 140350 || decide (120000 ≤ r ∧ r < 120005)) qSet = true := by
  decide

theorem qSet_exec (c : Config) (hw : WordsBounded W c) (h1 : c.nreg K1 = 1)
    (h55 : c.nreg 140255 = en) (hW : en + 2 ≤ W) :
    runsEq P W qSet c 7 c', c'.nreg 120000 = c.nmem (en + 2) ∧
      c'.nreg 120001 = c.nreg 140238 ∧ c'.nreg 120002 = c.nreg 140239 ∧
      c'.nreg 120003 = c.nreg 140240 ∧ c'.nreg 120004 = c.nreg 140008 ∧
      FrameB (fun r => r == 140350 || decide (120000 ≤ r ∧ r < 120005)) c c' := by
  obtain ⟨c', k, ex, hk, v0, v1, v2, v3, v4⟩ : runsEq P W qSet c 7 c',
    c'.nreg 120000 = c.nmem (en + 2) ∧ c'.nreg 120001 = c.nreg 140238 ∧
      c'.nreg 120002 = c.nreg 140239 ∧ c'.nreg 120003 = c.nreg 140240 ∧
      c'.nreg 120004 = c.nreg 140008 := by
    unfold qSet
    simp only [K1]
    exec_block
    all_goals grind
  exact ⟨c', k, ex, hk, v0, v1, v2, v3, v4, exec_frameB ex wr_qSet⟩

/-- The registers written by `qHit`. -/
def Bqh (r : ℕ) : Bool := Bko r || decide (140220 ≤ r ∧ r < 140225)

attribute [grind =] Bqh

theorem wr_qHit : wr Bqh qHit = true := by decide

theorem qHit_exec (c : Config) (hw : WordsBounded W c) (h1 : c.nreg K1 = 1)
 (h50 : c.nreg 140250 = p₀) (h56 : c.nreg 140256 = x0)
    (h57 : c.nreg 140257 = dir) (h58 : c.nreg 140258 = w) (h06 : c.nreg 120006 = e')
    (h36 : c.nreg 140236 = h) (hdir : dir = 1 ∨ dir = 0) (hW1 : p₀ + w + 1 ≤ W)
    (hW2 : x0 + w ≤ W) (hW3 : e' + 1 ≤ W) (hW4 : h + 1 ≤ W) {X : Point}
    (he' : e' < P.n) (hh : h < P.n) (hF : FirstHit S z σ (σ * (X.1 - z.1))) (hXz : X.2 = z.2)
    (hout : (k1Out p₀ x0 w dir e' h).edge < 2 * C.m + 7 ∧
      C.model.ProperPos P.sheared P.n (k1Out p₀ x0 w dir e' h) ∧
      C.model.pos P.sheared (k1Out p₀ x0 w dir e' h) = X ∧
      X.1 = ((SymPt.onEdge e' h).eval P.sheared).1 ∧ |X.1| < C.radius) :
    runs P W qHit c 40 c', CandAt P C c' 140220 S z σ ∧ FrameB Bqh c c' := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ := auto k1OutR_exec (P := P) c
  obtain ⟨c₂, k₂, e₂, hk₂⟩ : runsEq P W (block
      [.constN 140220 1, .constN 140221 1, .constN 140222 1, .copyN 140223 120006,
        .copyN 140224 140236]) c₁ 5 c₂,
    c₂.nreg 140220 = 1 ∧ c₂.nreg 140221 = 1 ∧
      c₂.nreg 140222 = 1 ∧ c₂.nreg 140223 = e' ∧ c₂.nreg 140224 = h ∧
      agreesOn r c₂ c₁, (r < 140220 ∨ 140225 ≤ r) := by
    have w₁ := e₁.wb_right
    exec_block
    all_goals grind
  obtain ⟨ho1⟩ := hout
  have hnW := chainModel_n C
  refine ⟨c₂, _, e₁ ;; e₂, by omega, ⟨by omega, by omega, fun _ => ⟨X.1, ⟨C.radius_pos,
    by grind [SymPt.Lt, Config.SymPtIn]⟩, hF,
    by grind [k1Out],
    by grind,
    by grind [k1Out]⟩⟩,
    exec_frameB (e₁ ;; e₂) wr_qHit⟩

/-- A frame of a statement writing only registers of `B` and bands of `oracleBands`. -/
theorem frame_ob {B : ℕ → Bool} (h : FrameB B c c')
    (hB : ∀ r, B r = true → (bandOf r = 1 ∨ bandOf r = 5 ∨ bandOf r = 12 ∨ bandOf r = 14) ∧
      r ≠ ALLOC) (k : ℕ) : Frame oracleBands c c' k :=
  by grind [oracleBands_mem]

set_option hygiene false

local macro "obtain_c₃_3" : tactic => `(tactic| (
    obtain ⟨c₃, k, ex, hk, ca, -⟩ := cand0_exec (P := P) (C := C) c₂ e₂.wb_right (htr.2 (hpost.2 (by show c₂.nreg 120005 ≠ 1; omega)))))

theorem pieceK1_exec {O : OracleIface} (hV : O.Valid) (c : Config) (hw : WordsBounded W c)
    (E : ShEnv P W H C z σ c) (h08 : dirOf (c.nreg 140008) = σ)
    (hB : CandAt P C c 140210 S₀ z σ) (h50 : c.nreg 140250 = p₀)
    (h55 : c.nreg 140255 = en) (h56 : c.nreg 140256 = x0) (h57 : c.nreg 140257 = dir)
    (h58 : c.nreg 140258 = w) (hblk : BlockWalk C.model.W P.sheared p₀ x0 w dir)
    (hw1 : 1 ≤ w) (hxw : x0 + w < P.n) (hp6 : 6 ≤ p₀) (hp : p₀ + w ≤ 2 * C.m + 6)
    (hdir : dir = 1 ∨ dir = 0)
    (hAt : O.At P c.nmem (c.nmem (en + 2)))
    (hCα : ∃ Hs Cα, ChainDescAt c.nmem (c.nmem (c.nmem (en + 2))) P.sheared Hs Cα ∧
      Cα.set = C.model.arcSet p₀ ((p₀ + w : ℕ)))
    (hqk : c.nreg 140237 ≤ 1)
    (hq0 : c.nreg 140237 = 0 → NoHit (C.model.arcSet p₀ ((p₀ + w : ℕ))) z σ)
    (hq1 : c.nreg 140237 = 1 → c.nreg 140234 = 1 ∧
      ∃ o, QOriginIn c 140238 o ∧ o.Lt P.n ∧ QRel P C σ z o)
    (hQs : P.sheared.Simple)
    (hcost : ⌈O.κ * ((c.nmem (c.nmem (en + 2) + 2)) ^ ((1 : ℝ) / 3) *
      ((c.nmem (c.nmem (c.nmem (en + 2)) + 2) : ℝ) + 1) ^ ((2 : ℝ) / 3) + 1)⌉₊ ≤ Kq)
    (hroom : c.nreg ALLOC + Kq + 400 ≤ W) (hWen : en + 2 ≤ W) (hW1 : p₀ + w + 1 ≤ W)
    (hW2 : x0 + w ≤ W) :
    ∃ c' k, Exec P W (pieceK1 O.query) c c' k ∧ k ≤ Kq + 400 ∧
      CandAt P C c' 140210 (S₀ ∪ C.model.arcSet p₀ ((p₀ + w : ℕ))) z σ ∧
      Frame oracleBands c c' k ∧
      (agreesOn r c' c, 140000 ≤ r → r < 160000 → Wk1 r = false) ∧
      ShEnv P W H C z σ c' := by
  set S := C.model.arcSet p₀ ((p₀ + w : ℕ)) with hSdef
  have hW' : P.n + 3 ≤ W := by have := E.hW; grind
  have_hQn
  have k1 := E.k1
  unfold pieceK1
  by_cases t0 : c.nreg 140237 < c.nreg K1
  · -- no query: no hit
    obtain ⟨x₁, c₁', r₁⟩ := hB.cand
    have hu := cand_union c₁' (show Cand S z σ 0 0 from ⟨fun h => auto absurd,
      fun _ => (hq0 (by omega))⟩)
    exact ⟨c, _, .ifLtN_true t0 (.skip hw), by omega, CandAt.of_cand hB.1 hu r₁,
      by grind,
      by omega, E⟩
  obtain ⟨hyk, o, hoIn, hoLt, hrel⟩ := auto hq1
  -- the origin is at the height of a vertex of `Q`
  obtain ⟨-, hzR, -, hhi, hzh⟩ : c.nreg 140234 = 1 ∧ |z.2| < C.radius ∧
      c.nreg (140234 + 1) = 0 ∧ c.nreg (140234 + 2) < P.n ∧
      z.2 = (P.sheared.vtx (c.nreg (140234 + 2))).2 := by
    rcases E.oy with ⟨h', _⟩ | ⟨h', _⟩ | h' <;> [omega; omega; exact h']
  set h := c.nreg (140234 + 2) with hhdef
  -- the query inputs
  obtain ⟨c₁, k₁, e₁, hk₁, v0, v1, v2, v3, v4, f₁⟩ := auto qSet_exec (P := P) c
  have kq₁ : agreesOn r c₁ c, r ≠ 140350 → ¬ (120000 ≤ r ∧ r < 120005) :=
    by grind
  have_hA₁
  have hq0' : rd c₁ bOQuery 0 = c.nmem (en + 2) := v0
  -- the query
  obtain ⟨c₂, k₂, e₂, hk₂, post₂, F₂⟩ := auto hV.2.2 P W c₁ e₁.wb_right
    ⟨E.hG, E.hW, by grind, o, hoLt, auto qOriginIn_copy⟩
  replace hk₂ : k₂ ≤ Kq := by
    grind
  obtain ⟨Hs, Cα, hCd, hCs⟩ := hCα
  have hpost := post₂ Hs Cα o (by rwa [f₁.2.2.1, hq0']) (auto qOriginIn_copy)
  rw [show dirOf (rd c₁ bOQuery 4) = σ by show dirOf (c₁.nreg 120004) = σ; grind] at hpost
  -- the frame of the query
  obtain ⟨Fr, Frr, Fm, Frm, Fo, Fa1, Fa2⟩ := F₂
  have kq₂ := Fr
  have band14 : ∀ r, 140000 ≤ r → r < 160000 → bandOf r ∉ kernelBands ∪ {bOQuery} := fun r h1 h2 => by
    simp only [kernelBands, bSign, bSort, bBuild, bLocate, bDecomp, bOQuery, bandOf,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have k₂' : agreesOn r c₂ c₁, 140000 ≤ r → r < 160000 := by grind
  have hE₂ : ShEnv P W H C z σ c₂ := by
    refine ShEnv.of_agree E (fun r hr hra => ?_) (fun a ha => ?_) (by omega)
    · have h14 : 140000 ≤ r ∧ r < 160000 := by unfold envR K1 ALLOC at hr; unfold ALLOC at hra; omega
      rw [k₂' r h14.1 h14.2, auto kq₁ r (by unfold envR K1 ALLOC at hr; omega)]
    · rw [Fm a (by rw [hA₁]; exact ha), f₁.2.2.1]
  have htr := query_transfer (S := S) (z := z) E.hσ hrel (by rw [hCs]) fun x hx => auto block_inC
  rw [hCs] at hpost
  have k1₂ : c₂.nreg K1 = 1 := hE₂.k1
  -- the candidate
  obtain ⟨c₃, k₃, e₃, hk₃, ca, fc⟩ : runs P W (.ifLtN 120005 K1 cand0
      (.ifLtN K1 120005 cand0 qHit)) c₂ 50 c₃,
    CandAt P C c₃ 140220 S z σ ∧
      FrameB (fun r => Bqh r || r == 140220) c₂ c₃ := by
    by_cases t1 : c₂.nreg 120005 < c₂.nreg K1
    · obtain_c₃_3
      exact ⟨c₃, _, .ifLtN_true t1 ex, by omega, ca, auto exec_frameB⟩
    by_cases t2 : c₂.nreg K1 < c₂.nreg 120005
    · obtain_c₃_3
      exact ⟨c₃, _, .ifLtN_false t1 (.ifLtN_true t2 ex), by omega, ca, auto exec_frameB⟩
    obtain ⟨t', hF', he'n, hXe⟩ := hpost.1 (show c₂.nreg 120005 = 1 by omega)
    obtain ⟨hFz, hXz⟩ := htr.1 t' hF'
    set X := rayPt (o.eval P.sheared Cα σ) σ t' with hX
    have hXy : X.2 = z.2 := by grind
    set e' := rd c₂ bOQuery 6 with he'def
    have hout := auto k1_hit (C := C) (distinct_Qof E.hG) hQs hblk hw1 _ hp6 hp hdir (by rw [← hXz]; exact hFz.2.1) hXe
      _ (by rw [hQn]; exact hhi) (by rw [hXy, hzh])
    rw [hQn] at hout
    obtain ⟨c₃, k, ex, hk, ca, f⟩ := auto qHit_exec (P := P) (C := C) (S := S) (X := X) c₂ e₂.wb_right k1₂ _ _
      _ _ rfl _ hdir _ hW2
      (by have : rd c₂ bOQuery 6 = c₂.nreg 120006 := rfl; omega) _ he'n hhi hFz hXy hout
    exact ⟨c₃, _, .ifLtN_false t1 (.ifLtN_false t2 ex), by omega, ca,
      auto FrameB.wk⟩
  have hE₃ : ShEnv P W H C z σ c₃ := hE₂.frame fc fun r hr => by
    unfold envR at hr
    simp only [Bqh, Bko, K1, ALLOC, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at hr ⊢
    omega
  obtain ⟨c₄, k₄, e₄, hk₄, cb, fm⟩ := mrg_exec c₃ e₃.wb_right hE₃ (hB.keep fun j hj => by
      rw [fc.1 _ (by simp [Bqh, Bko]; omega), auto k₂',
        auto kq₁]) ca
  refine ⟨c₄, _, .ifLtN_false t0 (e₁ ;; e₂ ;; e₃ ;; e₄), by omega, cb, ?_, ?_, hE₃.frame fm Bmrg_env⟩
  · -- the frame
    have F2 : Frame oracleBands c₁ c₂ k₂ :=
      Frame.mono ⟨Fr, Frr, Fm, Frm, Fo, Fa1, Fa2⟩ (by
        intro b hb
        simp only [oracleBands, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hb ⊢
        grind) le_rfl
    have := (((frame_ob f₁ (fun r hr => by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
        unfold bandOf ALLOC; omega) k₁).trans F2).trans (frame_ob fc (fun r hr => by
        simp only [Bqh, Bko, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
        unfold bandOf ALLOC; omega) k₃)).trans (frame_ob fm (fun r hr => by
        simp only [Bmrg, Bk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
        unfold bandOf ALLOC; omega) k₄)
    simp only [Finset.union_self] at this
    grind
  · intro r h1 h2 hr
    simp only [Wk1, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hr
    rw [auto fm.1 r, fc.1 r (by simp [Bqh, Bko]; omega),
      k₂' r h1 h2, auto kq₁ r]
