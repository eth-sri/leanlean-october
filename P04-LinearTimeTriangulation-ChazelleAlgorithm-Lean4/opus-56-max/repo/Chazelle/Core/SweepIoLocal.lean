module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoAns
public import Chazelle.Core.OracleCand
public import Chazelle.Core.RestoreTNear
public import Chazelle.Core.RestoreHoles
public import Chazelle.Core.ShotListTop

/-!
# The sweep (WP-D), answers: the local hit in one chain model

A query of the sweep (or a point with a position in the model of one chain) is answered in that
model by **local shooting**: the ray leaves its walk position `x` into the left sector, and its
first hit on the chain is found among

* the arcs of the regions of the three arcs at the spine positions `j - 1`, `j`, `j + 1`, where `j`
  is an answer of double identification for the key of `x` (`LocateSpec`'s postcondition), with
  holes cut around the positions of the origin (`Restore.Near`);
* the far ends of the exit chords of these regions attached at `x` along the ray (`ChordAt`).

`local_hit_mem`: the direction is free for the chain, and its exit point lies in the arcs outside
the closed holes or is the far end of such a chord (completeness).  Soundness is free: all walk
points and chord ends are off the domain.  The proof follows `leave_cases`: along a chord (its
region on some side is faced just after or before `x`, `faced_or_middle`, so the chord is an exit
chord of one of the three regions), at a non-cut key (the region of the arc around it), at a cut
walk vertex (the region faced just after or before, whose arc starts or ends at the key).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft sideInArc sideCross TouchesIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
open OracleQ (sj sk ek succP predP)

namespace Sweep

/-! ## Chord records -/

section Records

variable {y L R y' a b : ℝ}

variable {M : Model} {Q : Polygon} {N : NF}

/-- A chord of the family of a normal form is the chord of a record. -/
theorem nf_chord_of_mem {e : Set Point} (he : e ∈ N.F M Q) :
    ∃ k, k < N.nChords ∧ (N.chord k).toSet M Q = e := by
  obtain ⟨r, hr, rfl⟩ := he
  obtain_k_3
  refine_k_2
  grind [NF.chord]

/-- Two horizontal segments with a nondegenerate second one are equal only with equal ends. -/
theorem hseg_eq_ends (h : hseg y L R = hseg y' a b) (hab : a < b) :
    L = a ∧ R = b ∧ y = y' := by
  have ha : ((a, y') : Point) ∈ hseg y L R := by grind [hseg]
  have hb : ((b, y') : Point) ∈ hseg y L R := by grind [hseg]
  have hL : ((L, y) : Point) ∈ hseg y' a b := by grind [hseg]
  have hR : ((R, y) : Point) ∈ hseg y' a b := by grind [hseg]
  grind [hseg]

/-- **The ends of an attached record** of a nondegenerate horizontal chord. -/
theorem rec_pos_ends {c : CRec} (hA : c.Attached M Q)
    (hc : c.toSet M Q = hseg y a b) (hab : a < b) :
    M.pos Q c.lpos = (a, y) ∧ M.pos Q c.rpos = (b, y) ∧ (Q.vtx c.h).2 = y := by
  have hl : M.pos Q c.lpos ∈ c.toSet M Q := hA.1.2.2.2.1
  have hr : M.pos Q c.rpos ∈ c.toSet M Q := hA.2.2.2.2.1
  grind [hseg, CRec.toSet, hseg_eq_ends]

end Records

/-! ## Regions touching a chord -/

/-- A region on a side of an attached admissible chord touches it. -/
theorem touchesIn_of_sideOf {M : Model} (hM : WalkAx M) {c : Set Point} (hc : c ∈ M.Adm)
    {p : ℕ} {t : ℝ} (hA : M.W.SideAttach c p t) {ρ : ℝ} {U : Set Point}
    (hS : M.SideOf ρ c U) : TouchesIn M.D c U := by
  obtain ⟨z, hz, hzD⟩ := auto exists_mem_dom
  refine ⟨z, by grind, ?_⟩
  exact mem_closure_of_tendsto (by
      have_show
      simp only [mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds) (hS z hz hzD)

/-! ## The spine around a key -/

section Spine

variable {M : Model} {Q : Polygon} {N : NF} (hN : M.IsNF Q N) (hGM : M.GoodModel)
  (hne : (N.F M Q).Nonempty)
include hN hGM hne

/-- The arc starting at a located cut is at spine position `j` or `j + 1`. -/
theorem spine_start {κ : ℝ} {j : ℕ} (hj : j < N.arcs.length)
    (hloc : sk M Q N j = κ ∨ ek M Q N j = κ) {p : ℕ} (hp : p < N.arcs.length)
    (hs : sk M Q N p = κ) : p = j ∨ p = succP N.arcs.length j := by
  rcases hloc with h | h
  · exact Or.inl (OracleQ.start_unique hN hGM hne hp hj (hs.trans h.symm))
  · exact Or.inr (OracleQ.end_start_adj hN hGM hne hj hp (h.trans hs.symm))

/-- The arc ending at a located cut is at spine position `j - 1` or `j`. -/
theorem spine_end {κ : ℝ} {j : ℕ} (hj : j < N.arcs.length)
    (hloc : sk M Q N j = κ ∨ ek M Q N j = κ) {p : ℕ} (hp : p < N.arcs.length)
    (he : ek M Q N p = κ) : p = predP N.arcs.length j ∨ p = j := by
  rcases hloc with h | h
  · left
    have := OracleQ.end_start_adj hN hGM hne hp hj (he.trans h.symm)
    grind
  · exact Or.inr (OracleQ.end_unique hN hGM hne hp hj (he.trans h.symm))

end Spine

/-! ## Arcs of the regions around a key -/

section Around

variable {M : Model} {Q : Polygon} {N : NF}

/-- The region indices of the arcs at the spine positions `j - 1`, `j`, `j + 1`. -/
def nbrRegs (N : NF) (j : ℕ) : List ℕ :=
  [(N.arc (sj N (predP N.arcs.length j))).reg, (N.arc (sj N j)).reg,
    (N.arc (sj N (succP N.arcs.length j))).reg]

/-- **A region with an arc starting or ending at a located cut** is one of the three. -/
theorem region_of_arc_at (hN : M.IsNF Q N) (hGM : M.GoodModel) (hne : (N.F M Q).Nonempty)
    {κ : ℝ} {j : ℕ} (hj : j < N.arcs.length) (hloc : sk M Q N j = κ ∨ ek M Q N j = κ)
    {r : ℕ} (hr : r < N.nRegions) {a b : ℝ}
    (harc : M.IsArc (N.F M Q) (regOf M Q N r) a b) (hab : a = κ ∨ b = κ) : r ∈ nbrRegs N j := by
  obtain_hRC
  obtain ⟨i, hi, hir⟩ := hArcs.2.2.1 r hr a b harc
  obtain ⟨p, hp, hpi⟩ := NFLoc.seq_surj hN hi
  have hsj : sj N p = i := hpi
  rcases hab with rfl | rfl
  · rcases spine_start hN hGM hne hj hloc hp (by grind [sk]) with rfl | rfl
    all_goals grind [nbrRegs]
  · rcases spine_end hN hGM hne hj hloc hp (by grind [ek]) with rfl | rfl
    all_goals grind [nbrRegs]

/-- A region of the family is `regOf` of an index. -/
theorem regOf_surj (hN : M.IsNF Q N) {U : Set Point} (hU : U ∈ M.regions (N.F M Q)) :
    ∃ r, r < N.nRegions ∧ regOf M Q N r = U :=
  (regOf_spec hN).1.2.2 U hU

end Around

/-! ## Facing just after and just before a cut -/

section Facing

variable {M : Model}

/-- An arc faces its region just before its end inside a walk edge. -/
theorem beforeFaces_of_arc_end' {F : Set (Set Point)} {U : Set Point} {l : ℝ} {p : ℕ}
    (hp : p < M.W.n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (harc : M.IsArc F U l (p + t))
    (hlr : l ≠ p + t) : BeforeFaces M p t U := by
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (sideInArc_before_end hlr)
  refine ⟨δ, hδ, fun _ s hs0 hs1 hst => ?_, by grind⟩
  have := hsub ⟨hs0, hs1⟩
  refine harc.2.2.2.2.2.2 p (t - s) hp (by linarith) (by linarith) ?_
  rwa [show p + (t - s) = p + t - s by ring]

/-- **The regions faced just after and just before a cut** have arcs starting and ending at the
cut. -/
theorem faced_arcs (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
    {p : ℕ} (hp : p < M.W.n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hp1 : t = 0 → 1 ≤ p)
    (hcut : M.IsCut F (p + t)) {U : Set Point} (hU : U ∈ M.regions F) :
    (AfterFaces M p t U → ∃ r, M.IsArc F U (p + t) r) ∧
      (BeforeFaces M p t U → ∃ l, M.IsArc F U l (p + t)) := by
  obtain ⟨c, hc, p', t', hAc, hkey⟩ := hcut
  obtain ⟨rfl, rfl⟩ := Chazelle.Chain.sideKey_inj hAc.2.1 hAc.2.2.1 ht0 ht1 hkey.symm
  obtain ⟨U', V', l, r, hU', hV', -, harcU, harcV, -⟩ := auto hM.attach_face
  refine ⟨fun hW => ⟨r, ?_⟩, fun hW => ⟨l, ?_⟩⟩
  · rw [after_unique ht1 hU hU' hW (afterFaces_of_arc harcU hp ht0
        (WalkAx.eventually_after_start (WalkAx.arc_cuts ⟨c, hc⟩ harcU).2.2))]
    omega
  · have hlr := (WalkAx.arc_cuts ⟨c, hc⟩ harcV).2.2
    rw [before_unique ht0 hU hV' hW (by
        rcases ht0.lt_or_eq with htp | ht00
        · grind [beforeFaces_of_arc_end']
        · subst ht00
          exact beforeFaces_of_arc_end hp (hp1 rfl) harcV hlr)]
    omega

end Facing

/-! ## The local hit -/

section LocalHit

/-- A chord record **matches** the position `x` in the direction of code `d`: its end at `x` (the
left end for `d = 1`, the right end otherwise) has the edge and the height code of `x`. -/
def ChordAt (c : CRec) (x : WPos) (d : ℕ) : Prop :=
  (d = 1 ∧ c.lp = x.edge ∧ c.h + 1 = x.hgt) ∨ (d ≠ 1 ∧ c.rp = x.edge ∧ c.h + 1 = x.hgt)

/-- The far end of a chord record for the direction of code `d`. -/
def farPos (c : CRec) (d : ℕ) : WPos := if d = 1 then c.rpos else c.lpos

variable (C : Chain)

/-- The position `(0, 0)` of a chain model is the top of the slit, outside the box band. -/
theorem key_pos_of_band {Q : Polygon} {x : WPos}
    (hzR : |(C.model.pos Q x).2| < C.radius) (h0 : C.model.param Q x = 0) :
    1 ≤ x.edge := by
  by_contra hc
  have e : C.model.pos Q x = C.slitTop := by
    show C.model.W.sidePt x.edge (C.model.param Q x) = C.slitTop
    rw [show x.edge = 0 by omega, h0, Chazelle.Chain.sidePt_zero]; rfl
  grind [Chain.slitTop]

set_option hygiene false

local macro "have_hg_2" : tactic => `(tactic| (
    have hg : Genuine C z σ (b - a) := auto genuine_along_chord C he' (by grind [hseg])
      hzD hσ (by linarith) (by grind [hseg])
    grind [Genuine]))

/-- **The local hit** (completeness).  For a walk position `x` of the chain model whose height code
names the height of its point `z`, with the ray in direction `dirOf d` in its left sector, and an
answer `j` of double identification for its key: the direction is free for the chain, and its
exit point lies on the listed arcs of the regions `nbrRegs N j` outside the closed holes (which are
near `z`), or is the far end of an exit chord of one of these regions matching `x`. -/
theorem local_hit_mem (hP : C.P.Simple) {Q : Polygon} (hD : Q.DistinctHeights) {N : NF}
    (hN : C.model.IsNF Q N) {x : WPos} {h : ℕ} (hxh : x.hgt = h + 1) (hhn : h < Q.n)
    (hx : x.edge < C.model.W.n) (hx0 : 0 ≤ C.model.param Q x)
    (hx1 : C.model.param Q x < 1) (hyz : (Q.vtx h).2 = (C.model.pos Q x).2)
    {d : ℕ} (hsec : sideLeft C.model.W x.edge (C.model.param Q x)
      (rayPt (C.model.pos Q x) (dirOf d) 1))
    (hzR : |(C.model.pos Q x).2| < C.radius) (hzt : (C.model.pos Q x).2 ≤ C.top.2)
    {j : ℕ} (hj : j < N.arcs.length)
    (hloc1 : ¬ C.model.IsCut (N.F C.model Q) (C.model.key Q x) →
      N.F C.model Q = ∅ ∨
        sideInArc (sk C.model Q N j) (ek C.model Q N j) (C.model.key Q x))
    (hloc2 : C.model.IsCut (N.F C.model Q) (C.model.key Q x) →
      sk C.model Q N j = C.model.key Q x ∨
        ek C.model Q N j = C.model.key Q x)
    {m : ℕ → ℕ} {AB K : ℕ}
    (hlist : ∀ r ∈ nbrRegs N j, ∀ a ∈ (N.region r).arcs, ∃ i < K,
      C.model.key Q (ShotList.arcAt m AB i).1 = C.model.key Q (N.arc a).s ∧
      C.model.key Q (ShotList.arcAt m AB i).2 = C.model.key Q (N.arc a).e)
    {hs : List (WPos × WPos)} (hnear : Restore.Near C.model Q hs (C.model.pos Q x)) :
    C.FreeAt (C.model.pos Q x) (dirOf d) ∧
      (rayPt (C.model.pos Q x) (dirOf d) (C.hitParam (C.model.pos Q x) (dirOf d)) ∈
          ShotList.loSet C.model Q m AB K hs ∨
        ∃ r ∈ nbrRegs N j, ∃ k ∈ (N.region r).chords, ChordAt (N.chord k) x d ∧
          C.model.pos Q (farPos (N.chord k) d) =
            rayPt (C.model.pos Q x) (dirOf d)
              (C.hitParam (C.model.pos Q x) (dirOf d))) := by
  set M := C.model with hMdef
  set F := N.F M Q with hFdef
  set p := x.edge with hpdef
  set t := M.param Q x with htdef
  set z := M.pos Q x with hzdef
  set σ := dirOf d with hσdef
  have hσ : σ = 1 ∨ σ = -1 := dirOf_cases d
  have hGM : M.GoodModel := auto Or.inl
  have hM := walkAx_of_goodModel hGM
  have hFam : M.ChordFamily Q F := hN.1
  have_hF
  have hpt : M.W.sidePt p t = z := rfl
  have hsec' : sideLeft M.W p t (rayPt (M.W.sidePt p t) σ 1) := hsec
  have hfree := auto freeAt_of_leave C
  obtain ⟨hT, hwD, hdom⟩ := auto Merge.hit_of_freeAt C
  set T := C.hitParam z σ with hTdef
  refine ⟨hfree, ?_⟩
  have hkey : M.key Q x = p + t := rfl
  have hp1 : t = 0 → 1 ≤ p := (key_pos_of_band C hzR)
  obtain ⟨hRC, hCS, hArcs, hRegs, -, hhlt, -⟩ := regOf_spec hN
  -- a region of `nbrRegs` containing the start of the ray gives the exit point on the arcs
  have via_region : ∀ r, r < N.nRegions → r ∈ nbrRegs N j →
      (∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ regOf M Q N r) →
      rayPt z σ T ∈ ShotList.loSet M Q m AB K hs := by
    intro r hr hrn hray
    set L := (List.range K).map (fun i => (M.key Q (ShotList.arcAt m AB i).1,
      M.key Q (ShotList.arcAt m AB i).2)) with hLdef
    have hw := (firstHit_arcs C hP hFam (hRC.1 r hr) hzt hσ hray L (by
          intro a b harc
          obtain ⟨i₀, hi₀⟩ := hArcs.2.2.1 r hr a b harc
          have hmem := auto (hArcs.2.2.2 r hr i₀).2
          grind)).2.1
    simp_mem_iUnion
    refine ⟨p', t', hp', ht0', ht1', by grind, fun g hg hin => ?_, hpt'⟩
    obtain ⟨p'', hp'', ⟨t₁, h₁0, h₁1, h₁⟩, t₂, h₂0, h₂1, h₂⟩ := auto hnear g hg p' t'
    exact Restore.no_common_edge hM hT (hdom) hp'' h₁0 h₁1 h₂0 h₂1 h₁
      (h₂.trans hpt'.symm)
  -- the region of the arc at spine `j` when the key is not a cut
  have noncut : ¬ M.IsCut F (p + t) → rayPt z σ T ∈ ShotList.loSet M Q m AB K hs := by
    intro hnc
    obtain ⟨hr0, harc0⟩ := hArcs.1 (sj N j) (NFLoc.seq_lt hN hj)
    exact via_region _ hr0 (by simp [nbrRegs]) (ray_mem_region_of_arc hGM hFam (hRC.1 _ hr0) hx hx0 hx1 harc0 (show sideInArc (sk M Q N j) (ek M Q N j) (p + t) by
          rcases hloc1 hnc with hF0 | hin
          · rcases harc0.2.2.2.2.1 with ⟨⟨c, hc, -⟩, -⟩ | ⟨-, ha⟩
            · grind
            · have hk0 : 0 < p + t := by
                rcases hx0.lt_or_eq with ht | ht
                · grind
                · have := hp1 ht.symm
                  have : (1 : ℝ) ≤ p := by exact_mod_cast this
                  linarith
              grind [sideInArc, sk, ek]
          grind) hσ hsec')
  rcases auto leave_cases C with ⟨e, he, hAe, hev⟩ | hnc |
      ⟨ht0, -, hnot, hcr⟩
  · -- along a chord of the family attached at `x`
    right
    have he' : e ∈ C.augChords := hF he
    have hcut : M.IsCut F (p + t) := ⟨e, he, p, t, hAe, rfl⟩
    obtain ⟨k, hk, hke⟩ := nf_chord_of_mem he
    obtain ⟨y, a, b, hH, -, hey, -⟩ := Merge.augChords_spec he'
    have hab := hH.lt
    have hAk := hN.2.2.1 k hk
    obtain ⟨hla⟩ := rec_pos_ends hAk (hke.trans hey) hab
    have hze : z ∈ hseg y a b := by rw [← hey, ← hpt]; exact hAe.2.2.2.1
    have hzD : z ∉ C.dom := by exact hM.trace p hx t hx0 hx1.le
    obtain ⟨hzy⟩ := hze
    have hopen : ∀ u : ℝ, a < u → u < b → ((u, y) : Point) ∈ C.dom := hH.open_mem
    obtain ⟨hzend, hfar⟩ : (σ = 1 ∧ z.1 = a ∨ σ = -1 ∧ z.1 = b) ∧
        ((b, y) : Point) ∉ C.dom ∧ ((a, y) : Point) ∉ C.dom ∧ True := by
      refine ⟨?_, hH.right_not, hH.left_not, trivial⟩
      obtain ⟨s₁, hs₁, hs₁0⟩ := (hev.and self_mem_nhdsWithin).exists
      have hs₁0' : 0 < s₁ := hs₁0
      rw [hey] at hs₁
      obtain ⟨-, hs₁a, hs₁b⟩ := hs₁
      rcases hσ with hσ1 | hσ1
      · left; refine ⟨hσ1, ?_⟩
        rw [hσ1] at hs₁b
        grind
      · right; refine ⟨hσ1, ?_⟩
        rw [hσ1] at hs₁a
        grind
    have hd1 : σ = 1 ↔ d = 1 := by
      grind [dirOf]
    -- the genuine hit at the far end
    have hT' : T = b - a := by
      rcases hzend with ⟨hσ1⟩ | ⟨hσ1⟩
      · have_hg_2
      · have_hg_2
    -- the region on a faced side
    obtain ⟨ρ, U, hρ, hU, hS, hfac⟩ : ∃ ρ U, (ρ = 1 ∨ ρ = -1) ∧ U ∈ M.regions F ∧ M.SideOf ρ e U ∧
        FacedSide M p t ρ σ U := by
      have hdir' : (σ = 1 ∧ ∀ z' ∈ e, (M.W.sidePt p t).1 ≤ z'.1) ∨
          (σ = -1 ∧ ∀ z' ∈ e, z'.1 ≤ (M.W.sidePt p t).1) := by
        grind [hseg]
      by_cases huniq : ∀ e' ∈ F, M.W.SideAttach e' p t → e' = e
      · obtain ⟨U, hU, hS⟩ := side_region_exists hM hF hfin he (Or.inl rfl)
        exact ⟨1, U, Or.inl rfl, hU, hS,
          (auto faced_or_middle hGM hFam he hAe (Or.inl rfl)).1 huniq⟩
      · push Not at huniq
        obtain ⟨e', he'F, hAe', hne'⟩ := huniq
        obtain ⟨U₁, hU₁, hS₁⟩ := side_region_exists hM hF hfin he (Or.inl rfl)
        obtain ⟨U₂, hU₂, hS₂⟩ := side_region_exists hM hF hfin he (Or.inr rfl)
        have f1 := auto (faced_or_middle hGM hFam he hAe (Or.inl rfl) hU₁ hS₁ hdir').2 e'
        have f2 := auto (auto faced_or_middle hGM hFam he hAe (Or.inr rfl)).2 e'
        grind
    -- its arc at the key, its index, and the chord in its exit list
    obtain ⟨hfa, hfb⟩ := auto faced_arcs
    obtain ⟨rU, hrU, hrUe⟩ := regOf_surj hN hU
    have htouch := touchesIn_of_sideOf hM (hF he) hAe hS
    have hkh : (N.chord k).h = h := by
      by_contra hne'
      exact auto hD _ _ (hhlt k hk)
    have hAk1 := hAk.1
    rw [hke] at hAk1
    have hAk2 := hAk.2
    rw [hke] at hAk2
    refine ⟨rU, by
        have hρσ : ρ * σ = -1 ∨ ρ * σ = 1 := by
          grind
        rcases hρσ with h | h
        · obtain ⟨r', harc⟩ := hfa (hfac.1 h)
          rw [← hrUe] at harc
          exact region_of_arc_at hN hGM ⟨e, he⟩ hj (hloc2 hcut) hrU harc (Or.inl rfl)
        · obtain ⟨l', harc⟩ := hfb (hfac.2 h)
          rw [← hrUe] at harc
          exact region_of_arc_at hN hGM ⟨e, he⟩ hj (hloc2 hcut) hrU harc (Or.inr rfl), k, by
        refine ((hRegs rU hrU).1 k).2 ⟨hk, ?_⟩
        rwa [hke, hrUe], ?_⟩
    rcases hzend with ⟨hσ1⟩ | ⟨hσ1⟩
    · have hlp := (hM.attach_unique (hF he) hAk1 hAe (by
        show M.pos Q (N.chord k).lpos = M.W.sidePt p t
        grind)).1
      grind [farPos, ChordAt]
    · have hrp := (hM.attach_unique (hF he) hAk2 hAe (by
        show M.pos Q (N.chord k).rpos = M.W.sidePt p t
        grind)).1
      grind [farPos, ChordAt]
  · grind
  · -- a cut walk vertex: the region faced just after or just before
    left
    by_cases hcut : M.IsCut F (p + t)
    · have hcut' := hcut
      obtain ⟨c, hc, p', t', hAc, hk'⟩ := hcut'
      obtain ⟨rfl, rfl⟩ := Chazelle.Chain.sideKey_inj hAc.2.1 hAc.2.2.1 hx0 hx1 hk'.symm
      have hne : F.Nonempty := ⟨c, hc⟩
      obtain ⟨U, V, l, r, hU, hV, -, harcU, harcV, -⟩ := hM.attach_face hF hfin hc hAc
      have hp1' := hp1 ht0
      rw [ht0] at hAc harcU harcV
      have hpt0 : M.W.sidePt p 0 = z := by grind
      have hsec0 : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) σ 1) := by grind
      have hnot' : ∀ c ∈ F, M.W.SideAttach c p 0 →
          ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) σ s ∉ c := by
        grind
      have hloc := hloc2 hcut
      rw [hkey, ht0] at hloc
      rcases hcr with hcr | hcr
      · have hray := ray_mem_region_after hGM hFam hU hx harcU hc hAc hσ hsec0 hnot' hcr
        rw [hpt0] at hray
        obtain ⟨rU, hrU, rfl⟩ := regOf_surj hN hU
        exact via_region rU hrU (region_of_arc_at hN hGM hne hj hloc hrU harcU (Or.inl rfl)) hray
      · have hray := auto ray_mem_region_before
        rw [hpt0] at hray
        obtain ⟨rV, hrV, rfl⟩ := regOf_surj hN hV
        exact via_region rV hrV (region_of_arc_at hN hGM hne hj hloc hrV harcV (Or.inr rfl)) hray
    grind
