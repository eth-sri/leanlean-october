module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleFree

/-!
# Lemma 3.6 (WP-H), part 22: the answer of the main phase

`main_answer`: in the main phase of the query (the origin below the top and not on the chord at
its height next to it), the best edge found by the scans of `D*` and of the clusters of the
candidates of the stopping point answers the query: its parameter is the first hit of the chain,
on that edge; no edge means no hit.  The proof applies `OracleQ.query_main` to the ray from the
effective origin (the entry point into the box) up to the stopping point.
-/

namespace Chazelle.Core.OracleR

open OracleQ OracleBook
open Chazelle.Chain (sideInArc)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)

@[expose] public section

variable {z : Point} {bD best : Option ℕ}

/-- **The context of the main phase**: the structure in memory, as the proof reads it. -/
structure MainCtx (P : Polygon) (C : Chain) (V : QV) (N : NF) (B : BookData) (m : ℕ → ℕ) :
    Prop where
  ch : ChordRecOK P C V m N
  hP : C.P.Simple
  mem : NodeMemOK m V N
  gOK : GraphOK C P.sheared N B
  μ : B.N = V.μ
  hlab : ∀ u v (w : (bookGraph B).Walk u v), (∀ x ∈ w.support, m (V.FL + x) ≠ 1) →
    m (V.LAB + u) = m (V.LAB + v)
  dl : ∀ i, i < V.nD → m (V.DL + i) < V.μ ∧ m (V.FL + m (V.DL + i)) = 1
  dl_all : ∀ v, v < V.μ → m (V.FL + v) = 1 → ∃ i, i < V.nD ∧ m (V.DL + i) = v

variable {P : Polygon} {C : Chain} {V : QV} {N : NF} {B : BookData} {m : ℕ → ℕ}

section
variable (X : MainCtx P C V N B m)
include X

theorem nodePts_sub (u : ℕ) : nodePts m V C u ⊆ C.set := by
  rw [nodePts_eq X.ch.hN X.hP X.mem X.ch.hT.hv.m]; exact nodeScan_subset u

theorem dstarPts_sub (k : ℕ) : dstarPts m V C k ⊆ C.set := by
  grind [nodePts_sub, dstarPts]

theorem clusPts_sub (l : ℕ) : clusPts m V C l ⊆ C.set := by
  grind [clusPts, nodePts_sub]

theorem clusPts3_sub (p : ℕ) : clusPts3 m V C p ⊆ C.set := by
  grind [clusPts3, clusPts_sub]

end

/-- **The entry point**: the ray from the origin reaches the effective origin `(ζ, y)` after
`d ≥ 0`, outside the box before. -/
theorem entry_facts (_hs : SemOK P C V z) (hnp : NotPast C V z) :
    0 ≤ sgnOf V.σb * (ζOf C V z - z.1) ∧
    rayPt z (sgnOf V.σb) (sgnOf V.σb * (ζOf C V z - z.1)) = ((ζOf C V z, z.2)) ∧
    (∀ s, 0 < s → s ≤ sgnOf V.σb * (ζOf C V z - z.1) →
      rayPt z (sgnOf V.σb) s ∉ Chain.box C.radius) ∧
    |ζOf C V z| ≤ C.radius := by
  have hR := C.radius_pos
  unfold ζOf
  by_cases hσ : V.σb = 1
  · rw [ite_eq_left hσ, sgnOf_one hσ]
    have hzR := hnp.1 hσ
    grind [Chain.box]
  · rw [ite_eq_right hσ, sgnOf_ne hσ]
    have hzR := hnp.2 hσ
    grind [Chain.box]

/-- **The answer of the main phase.** -/
theorem main_answer (X : MainCtx P C V N B m) (hs : SemOK P C V z)
    (hab : ¬ (P.sheared.vtx V.tv).2 < (P.sheared.vtx V.hz).2) {t : ℕ} (hpart : PartC P C V m t)
    (hnd : ¬ (FoundC V m t ∧ DegC P C V m t))
    (hD : Sweep.FirstHitOpt (dstarPts m V C V.nD) z (sgnOf V.σb)
      (bestVal P.sheared V.s V.hz (sgnOf V.σb) z bD))
    (hbD : ∀ cb, bD = some cb → cb < V.m) {pk : ℕ → ℕ}
    (hloc : ∀ k, k < 4 → pk k < V.A ∧
      LocFacts P C.model N V.hz (posK (mainPos P C V m t bD) k) (pk k))
    (hbest : Sweep.FirstHitOpt (dstarPts m V C V.nD ∪ clusPts3 m V C (pk 0) ∪
        clusPts3 m V C (pk 1) ∪ clusPts3 m V C (pk 2) ∪ clusPts3 m V C (pk 3))
      z (sgnOf V.σb) (bestVal P.sheared V.s V.hz (sgnOf V.σb) z best)) :
    (∀ ci, best = some ci → FirstHit C.set z (sgnOf V.σb) (vOf P.sheared V.s V.hz (sgnOf V.σb) z ci)) ∧
      (best = none → NoHit C.set z (sgnOf V.σb)) := by
  have hv := X.ch.hT.hv
  have hN := X.ch.hN
  have hσ := hs.σ
  set σ := sgnOf V.σb with hσdef
  set y := (P.sheared.vtx V.hz).2 with hydef
  set S := dstarPts m V C V.nD ∪ clusPts3 m V C (pk 0) ∪ clusPts3 m V C (pk 1) ∪
    clusPts3 m V C (pk 2) ∪ clusPts3 m V C (pk 3) with hSdef
  have hSC : S ⊆ C.set := by
    grind [clusPts3_sub, dstarPts_sub]
  have hSB : S ⊆ Chain.box C.radius := hSC.trans C.set_subset_box
  by_cases hnp : NotPast C V z
  swap
  · have hnh := noHit_past (C.set_subset_box) hσ (by
        unfold NotPast at hnp
        rw [hσdef]
        by_cases h1 : V.σb = 1
        · rw [sgnOf_one h1, one_mul]
          grind
        · rw [sgnOf_ne h1]
          grind) (z := z)
    grind [bestVal, NoHit, FirstHit, Sweep.FirstHitOpt]
  -- the effective origin
  obtain ⟨hd0, hzd, hout, hζ⟩ := entry_facts hs hnp
  set d := σ * (ζOf C V z - z.1) with hddef
  set ζ := ζOf C V z with hζdef
  set z' : Point := (ζ, y) with hz'def
  have hz'e : rayPt z σ d = z' := by rw [hzd, hs.zy]
  -- the stopping point
  obtain ⟨Xp, hSel⟩ := sel_facts X.ch hs X.hP hpart hnd hD hbD
  set T := σ * (Xp.1 - ζ) with hTdef
  have hT0 : 0 < T := hSel.ahead hnp
  have_hσ2
  have hXpt : rayPt z' σ T = Xp := by
    simp only [rayPt, hz'def, hTdef]
    ext
    · grind
    · rw [hSel.y]
  have hyR := vtx_snd_lt_radius hv.CQ hv.hz_lt
  have hyt : z'.2 ≤ C.top.2 := by
    rw [hz'def]; simp only; rw [← X.ch.hT.top]; grind
  -- the shifted scans
  have hD' := auto firstHitOpt_shift _ hd0 hout hD
  have hbest' := auto firstHitOpt_shift
  rw [hz'e] at hD' hbest'
  obtain ⟨reg, hRc, hAc, -⟩ := NFLoc.isNF_arcs hN
  have hArc := X.mem.A
  -- the query
  have hQ := query_main (Q := P.sheared) (B := B) X.hP (by rw [hv.CQ]; exact hs.hD) hN hRc hAc X.gOK
    (fun i => m (V.FL + i) = 1) (fun i => m (V.LAB + i)) (fun u v w hw => X.hlab u v w hw)
    (z := z') hyt hσ hT0
    (fun s hs0 hsT => by
      refine rayPt_mem_box C (by omega) (by omega) hσ hs0 ?_
      rw [hz'def]; simp only
      have := hSel.le
      have : σ * Xp.1 ≤ C.radius := by
        rcases hσ with h | h <;> rw [h] <;> [linarith [le_abs_self Xp.1]; linarith [neg_abs_le Xp.1]]
      linarith)
    (fun s hs0 hsT => by
      rw [show rayPt z' σ s = ((ζ + σ * s, y) : Point) by
          grind]
      refine chord_free X.ch hs hnp hpart ?_ ?_
      · grind
      · intro hf
        have hn := hSel.near hf
        rw [← hσdef] at hn ⊢
        nlinarith)
    (fun i hi s hs0 hsT hmem => by
      -- `D*` is not hit before the stopping point
      obtain ⟨k, hk, hki⟩ := X.dl_all i.1 (by grind [MainCtx.μ]) hi
      refine avoid_of_firstHitOpt hD' ?_ s hs0 hsT (by
          refine_k_2
          rw [hki, nodePts_eq hN X.hP X.mem hv.m]; omega)
      intro v hv'
      cases bD with
      | none => grind [bestVal]
      | some cD =>
        simp only [bestVal, Option.map_some, Option.some.injEq] at hv'
        rw [← hv']
        have hdh := hSel.dhit cD rfl
        rw [vOf_of_spans (spans_of_vOf_pos ((show FirstHit _ _ _ _ from hD).1)), show P.sheared.n = P.n from shear_n _ _]
        grind)
    (by
      rw [hXpt]
      rcases hSel.on with h | h
      all_goals grind [Chain.dom, Chain.box, Chain.obstacle])
    (fun v => ∃ k, k < 4 ∧ (v.1 = pk k ∨ v.1 = succP V.A (pk k) ∨ v.1 = predP V.A (pk k)))
    (fun v hv hmem => by
      rw [hXpt] at hmem
      rw [hArc]
      exact auto cand_of_stop hN X.hP hSel.stop)
    (fun i => m (V.FL + i) = 1 ∨ ∃ c : Fin B.N, (∃ k, k < 4 ∧ (c.1 = pk k ∨
      c.1 = succP V.A (pk k) ∨ c.1 = predP V.A (pk k))) ∧ m (V.LAB + i) = m (V.LAB + c))
    (fun i h => h)
    (S := S)
    (fun i hi => by
      rw [← nodePts_eq hN X.hP X.mem hv.m]
      intro x hx
      rcases hi with hd | ⟨c, ⟨k, hk⟩, hl⟩
      · obtain ⟨j⟩ := X.dl_all i.1 (by grind [MainCtx.μ]) hd
        grind [dstarPts]
      · have hcl : x ∈ clusPts m V C (lab m V c) := ⟨i.1, by grind [MainCtx.μ], hl, hx⟩
        have h3 : x ∈ clusPts3 m V C (pk k) := by
          unfold clusPts3
          grind
        rcases_k
        all_goals grind)
    hSC hbest'
  obtain ⟨q1, q2⟩ := hQ
  refine ⟨fun ci hci => ?_, fun hbn => ?_⟩
  · subst hci
    have := q1 _ rfl
    have h' := firstHit_unshift (C.set_subset_box) hd0 hout (by rw [hz'e]; omega)
    grind
  · subst hbn
    exact noHit_unshift (C.set_subset_box) hout (by grind [bestVal])
