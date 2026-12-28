module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvXKept

/-!
# Down phase, extraction (D6): X-R2, the interior positions of the kept ends

An end of a kept chord is at a host point (`t = 0`) or strictly inside an arc piece of the host
polygon (`t > 0`, inner side).  In both cases its interior walk position is
`xPos … = ⟨⌊hk ι⌋, h + 1⟩` with `ι` the host key of the start point of its walk edge
(`pEdge_rep`: the edge computed from the symbolic host point is `⌊hk ι⌋`), and its key lies in
the closure of an arc of the region (`end_xpos`).

* `cyc_end`: a key outside an arc whose previous gap lies in the arc is the end of the arc;
* `pEdge_rep`: the walk edge of a representing symbolic point;
* `iparam`: the parameter of an interior position from its point;
* `end_xpos`: the interior position of an end of a kept chord.
-/

namespace Chazelle.Core.DrvX

@[expose] public section

open Set DownHost DownMath
open Chazelle.Chain (sideLeft sideLeftOf sideCcw sideInArc IsHChordIn)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (lerp)
open BuildNF (buildNF)
open DrvR (regHost ivB qE)

variable {n a b x y τ t : ℝ} {ι q h : ℕ}

/-- **The end of a cyclic interval**: if `y` is not in `(a, b)` but the gap `(x, y)` is, then
`y = b`. -/
theorem cyc_end (hxy : x ≠ y) (hx0 : 0 ≤ x) (hxn : x < n) (hy0 : 0 ≤ y)
    (hyn : y < n) (hb0 : 0 ≤ b) (hbn : b < n)
    (hsub : ∀ z, 0 ≤ z → z < n → sideInArc x y z → sideInArc a b z)
    (hnot : ¬ sideInArc a b y) : y = b := by
  by_contra hyb
  rcases hy0.lt_or_eq with hy | hy
  · -- points just before `y` are in the gap
    have hpt : ∀ u, u < y → ∃ z, u < z ∧ z < y ∧ sideInArc a b z := by
      intro u hu
      rcases lt_or_gt_of_ne hxy with h | h
      · refine ⟨(max u x + y) / 2, ?_, ?_, hsub _ ?_ ?_ ?_⟩
        all_goals grind [sideInArc]
      grind [sideInArc]
    unfold sideInArc at hnot hpt
    by_cases hab : a < b
    · simp only [ite_eq_left hab] at hnot hpt
      obtain ⟨z, -, hz2, hz3, -⟩ := hpt (y - 1) (by linarith)
      have hay : a < y := lt_trans hz3 hz2
      have hby : b < y := by
        grind
      grind
    · have hby : b < y := by grind
      grind
  · subst hy
    unfold sideInArc at hnot
    by_cases hab : a < b
    · have hz := auto hsub ((max x b + n) / 2) _
        _
        (by unfold sideInArc; rw [ite_eq_right (not_lt.2 (show 0 < x by grind).le)]; left
            grind)
      unfold sideInArc at hz
      grind
    grind

/-- A horizontal direction is not strictly inside an arc of horizontal directions that is not a
spike. -/
theorem not_sideCcw_flat {B X A : Point} (hB : B.2 = 0) (hX : X.2 = 0) (hA : A.2 = 0)
    (hns : Chazelle.Chain.sideNonSpike B A) : ¬ sideCcw B X A := by
  have e1 : Chazelle.Chain.sideCross B A = 0 := by
    grind [Chain.sideCross]
  rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3⟩ | ⟨-, h4, -⟩)
  · grind
  · grind
  · grind [Chain.sideCross]
  · exact auto hns

section

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

/-- **The walk edge of a representing symbolic point** is the walk edge of its host key. -/
theorem pEdge_rep (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S) {li : Bool}
    (hli : li = true ↔ Q.LeftInside) (hdh : Q.DistinctHeights)
    (hι : ι < nk Q.interiorModel S R) {s : SymPt} (hs : RepPt li Q S R ι s) :
    pEdge li Q.n s = ⌊hk Q.interiorModel S R ι⌋₊ := by
  have hn3 := Chazelle.Jordan.simple_three_le hQ
  have hb := hostKeys_bounds (hk_mem (walkAx_interiorModel hQ) hFam.2.1 hFam.1 hι)
  have hW : Q.interiorModel.W = Q.interiorWalk := rfl
  rw [hW, walk_n] at hb
  unfold RepPt at hs
  generalize hk Q.interiorModel S R ι = κ at hs hb ⊢
  have hp : ⌊κ⌋₊ < Q.n := by
    exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hb.1) hb.2)
  have hp1 : (⌊κ⌋₊ + 1) % Q.n < Q.n := Nat.mod_lt _ (by omega)
  -- consecutive walk vertices have distinct heights
  have hd : (Q.vtx (ivB li Q.n ⌊κ⌋₊)).2 ≠ (Q.vtx (ivB li Q.n ((⌊κ⌋₊ + 1) % Q.n))).2 := by
    refine hdh _ _ (ivB_lt li hp) (ivB_lt li hp1) fun h' => ?_
    have := ivB_inj li hp hp1 h'
    by_cases h1 : ⌊κ⌋₊ + 1 < Q.n
    · rw_mod_eq_of_lt
    · rw [show ⌊κ⌋₊ + 1 = Q.n by omega, Nat.mod_self] at this; omega
  rcases hs with ⟨-, rfl⟩ | ⟨-, h, hhn, hy, (⟨hint, -, rfl⟩ | ⟨hnot, rfl⟩)⟩
  · exact ivB_ivB li hp
  · -- an arc end at a vertex, written with the previous edge
    simp only [pEdge]
    rw [qE_qE li (auto Nat.mod_lt), show ((⌊κ⌋₊ + Q.n - 1) % Q.n + 1) % Q.n = ⌊κ⌋₊ by
        have := succ_prevIdx hp; grind]
    rw [show hostPt Q.interiorModel.W κ = Q.vtx (ivB li Q.n ⌊κ⌋₊) by
        unfold hostPt; rw [← hint, sub_self, Chazelle.Chain.sidePt_zero, hW, DownMath.walk_vtx hli hp]] at hy
    have hh : h = ivB li Q.n ⌊κ⌋₊ := by
      by_contra hne; exact hdh _ _ hhn (ivB_lt li hp) hne hy
    grind
  · simp only [pEdge]
    rw [qE_qE li hp, ite_eq_right]
    intro hh
    rw [hh] at hy
    have_hf0
    unfold hostPt Polygon.sidePt at hy
    rw [hW, walk_n, DownMath.walk_vtx hli hp, DownMath.walk_vtx hli hp1, Chazelle.Geometry.lerp_snd] at hy
    have : (1 - (κ - ⌊κ⌋₊)) * ((Q.vtx (ivB li Q.n ⌊κ⌋₊)).2 -
        (Q.vtx (ivB li Q.n ((⌊κ⌋₊ + 1) % Q.n))).2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    all_goals grind

/-- **The parameter of an interior walk position** from its point. -/
theorem iparam {li : Bool} (hli : li = true ↔ Q.LeftInside) (hdh : Q.DistinctHeights)
    (hn : 2 ≤ Q.n) (hq : q < Q.n)
    (hz : (Q.interiorWalk.sidePt q τ).2 = (Q.vtx h).2) :
    Q.interiorModel.param Q ⟨q, h + 1⟩ = τ := by
  have hq1 : (q + 1) % Q.n < Q.n := Nat.mod_lt _ (by omega)
  have hd : (Q.vtx (ivB li Q.n q)).2 ≠ (Q.vtx (ivB li Q.n ((q + 1) % Q.n))).2 := by
    refine hdh _ _ (ivB_lt li hq) (ivB_lt li hq1) fun h' => ?_
    have := ivB_inj li hq hq1 h'
    by_cases h1 : q + 1 < Q.n
    · rw_mod_eq_of_lt
    · rw [show q + 1 = Q.n by omega, Nat.mod_self] at this; omega
  have hW : Q.interiorModel.W = Q.interiorWalk := rfl
  have ha : Q.interiorModel.wa q = Q.vtx (ivB li Q.n q) := by
    unfold Model.wa; rw [hW, DownMath.walk_vtx hli hq]
  unfold Polygon.sidePt at hz
  grind [Polygon.n, ivB, Polygon.vtx, Model.param, Polygon.interiorWalk, Model.wb]

end

section

variable {P : Polygon} {li : Bool} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point}
  {r : ℕ} {C : Chain} {NR : NF} {i0 g : ℕ}

set_option quotPrecheck false in
local notation "xS" => (buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel
  P.sheared
set_option quotPrecheck false in
local notation "xK" => nk P.sheared.interiorModel xS (reg r)
set_option quotPrecheck false in
local notation "xG" => P.sheared.hostPoly xS (reg r)
set_option quotPrecheck false in
local notation "xH" => regHost li P.sheared.n (buildNF P.sheared.interiorModel P.sheared L E) r

namespace XCtx

variable (Y : XCtx P li L E reg r C NR i0 g)
include Y

set_option hygiene false

local macro "obtain_hmem" : tactic => `(tactic| (
    obtain ⟨-, -, -, hmem, rA, hrA, hsec⟩ := hA
    obtain ⟨x, hxc, hxne, hxd⟩ := Extract.exists_near_mem hab hmem hrA))

/-- No horizontal chord is attached inside a horizontal edge of `G`. -/
theorem not_attach_flat (hab : a < b) (hq : q < xK)
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hflat : ((xG).vtx q).2 = ((xG).vtx ((q + 1) % xK)).2)
    (hA : Polygon.SideAttach xG (hseg y a b) q t) : False := by
  obtain_hmem
  have hx := (Chazelle.Chain.sideLeft_edge (Chazelle.Jordan.simple_vtx_succ_ne Y.gSimple (by rw [Y.gn]; omega)) ht x).1 (auto hsec x)
  rw [Y.gn] at hx
  have hzy := hmem.1
  have hxy := hxc.1
  unfold Polygon.sidePt at hzy
  rw [Y.gn, Chazelle.Geometry.lerp_snd, ← hflat] at hzy
  have hy : ((xG).vtx q).2 = y := by linarith
  unfold det at hx
  rw [hxy, ← hflat, hy] at hx
  grind

/-- A chord gap of the region is a horizontal edge of `G`. -/
theorem chordGap_flat (hι : ι < xK)
    (hC : ChordGap P.sheared.interiorModel xS (reg r) ι) :
    ((xG).vtx ι).2 = ((xG).vtx ((ι + 1) % xK)).2 := by
  obtain ⟨c', hc', p₁, p₂, t₁, t₂, hA₁, hA₂, e₁, e₂, -⟩ := hC
  obtain ⟨h', -, a, b, rfl⟩ := Y.X.hFam.2.2 c' hc'
  rw [hostPoly_vtx hι, hostPoly_vtx (auto Nat.mod_lt), e₁, e₂,
    hostPt_eq _ hA₁.2.1 hA₁.2.2.1, hostPt_eq _ hA₂.2.1 hA₂.2.2.1, hA₁.2.2.2.1.1, hA₂.2.2.2.1.1]

/-- At a vertex of `G` between two chord gaps no horizontal chord is attached. -/
theorem not_attach_junction (hab : a < b) (hι : ι < xK)
    (h1 : ((xG).vtx ι).2 = ((xG).vtx ((ι + 1) % xK)).2)
    (h2 : ((xG).vtx (prevIdx xK ι)).2 = ((xG).vtx ι).2)
    (hA : Polygon.SideAttach xG (hseg y a b) ι 0) : False := by
  obtain_hmem
  have hx := auto hsec x
  rw [Chazelle.Chain.sideLeft_zero] at hx
  have hns := FactsInterior.corner_nonSpike Y.gSimple (by rw [Y.gn]; omega)
  unfold Chazelle.Jordan.prevIdx at hns
  rw [Chazelle.Chain.sidePt_zero] at hmem
  have hzy := hmem.1
  have hxy := hxc.1
  rw [Y.gn] at hns hx
  refine not_sideCcw_flat ?_ ?_ ?_ hns hx
  · simp only [Prod.snd_sub]; grind
  · simp only [Prod.snd_sub]; grind
  · simp only [Prod.snd_sub]; grind
