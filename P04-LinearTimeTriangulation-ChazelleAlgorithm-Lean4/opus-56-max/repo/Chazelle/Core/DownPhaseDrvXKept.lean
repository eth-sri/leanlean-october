module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvXSide

/-!
# Down phase, extraction (D6): X-R1, the kept test

For a chord record `ch` of the normal form `NR` of the region chain model, its chord `c` meets the
region `R` iff one of its two ends is at a regular position on the inner side of the chain walk
(`kept_iff`, the test `KeptT` of the RAM):

* an end at a regular inner position is a position of the host polygon `G` with a smaller sector,
  so the chord is attached to `G` and meets `R` (`meet_of_regIn`);
* conversely a kept chord is an interior chord of `G` (`adm_G`, from `ExtractOK`), attached to `G`
  at both ends; an end is then not on the box or the slit and not at a regular outer position
  (`end_ok`); and not both ends are at the chain ends `0`, `m` (the chord would be the chord gap
  edge of `G`, `not_both_irr`).
-/

namespace Chazelle.Core.DrvX

@[expose] public section

open Set DownHost DownMath
open Chazelle.Chain (sideLeft sideLeftOf sideCcw IsHChordIn)
open Chazelle.Visibility (hseg)
open BuildNF (buildNF)
open DrvR (regHost)

variable {y a b t t' A B s : ℝ} {p p' k i h q kL kR : ℕ}

/-- The height of a symbolic point. -/
theorem eval_snd (Q : Polygon) (s : SymPt) : (s.eval Q).2 = (Q.vtx (hidx s)).2 := by
  cases s <;> rfl

section
variable (hab : a < b)
include hab

/-- Two attachments at the same point with disjoint sectors are impossible. -/
theorem attach_disj {W W' : Polygon}
    (h1 : W.SideAttach (hseg y a b) p t) (h2 : W'.SideAttach (hseg y a b) p' t')
    (hpt : W.sidePt p t = W'.sidePt p' t')
    (hdisj : ∀ x, sideLeft W p t x → ¬ sideLeft W' p' t' x) : False := by
  obtain ⟨-, -, -, hmem, r1, hr1, hs1⟩ := h1
  obtain ⟨-, -, -, -, r2, hr2, hs2⟩ := h2
  obtain ⟨x⟩ := Extract.exists_near_mem hab hmem (lt_min hr1 hr2)
  grind

/-- The right endpoint of a horizontal segment written as a segment of two points is one of
them. -/
theorem right_end_of_segment {a' b' : Point} (hy : a'.2 = b'.2)
    (h : hseg y a b = Chazelle.segment a' b') : ((b, y)) = a' ∨ ((b, y)) = b' := by
  rw [Visibility.segment_horizontal_eq_hseg hy] at h
  obtain ⟨h1, -, h2⟩ := Merge.hseg_inj hab.le h
  grind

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

/-- Host point `k` is the point of the host description. -/
theorem hpt_eval (hk : k < xK) : C.P.vtx k = (hpt P.sheared.n xH k).eval P.sheared := by
  rw [Y.vtx_sig hk, hostPoly_vtx (auto sig_lt li),
    rep_eval Y.X.hQ Y.X.hFam Y.X.hli Y.X.hdh (auto sig_lt li)
      (Y.hrep k hk)]

theorem hidx_lt (hkK : k < xK) : hidx (hpt P.sheared.n xH k) < P.sheared.n := by
  have hσ : sig li xK i0 k < xK := auto sig_lt li _ i0 k
  rcases Y.hrep k hkK with ⟨-, h⟩ | ⟨-, h', hh', -, (⟨-, -, h⟩ | ⟨-, h⟩)⟩ <;> rw [h]
  · exact ivB_lt li (by
      have hb := hostKeys_bounds (hk_mem (walkAx_interiorModel Y.X.hQ) Y.X.hFam.2.1 Y.X.hFam.1
        hσ)
      have : (⌊hk P.sheared.interiorModel xS (reg r) (sig li xK i0 k)⌋₊ : ℝ) <
          P.sheared.interiorModel.W.n := lt_of_le_of_lt (Nat.floor_le hb.1) hb.2
      rw [show P.sheared.interiorModel.W.n = P.sheared.n from walk_n _] at this
      exact_mod_cast this)
  · exact hh'
  · exact hh'

/-- **The data of a chord record** of `NR`: a horizontal chord `hseg y A B` (`A < B`) at the height
of its vertex, attached at its two walk positions, whose points are its ends. -/
theorem chord_data (hi : i < NR.nChords) :
    ∃ A B, A < B ∧
      (NR.chord i).toSet C.model P.sheared = hseg (P.sheared.vtx (NR.chord i).h).2 A B ∧
      (NR.chord i).h < P.sheared.n ∧
      (NR.chord i).toSet C.model P.sheared ∈ C.model.Adm ∧
      (C.sideWalk C.sideBeta).SideAttach (hseg (P.sheared.vtx (NR.chord i).h).2 A B) (NR.chord i).lp
        (C.model.param P.sheared (NR.chord i).lpos) ∧
      (C.sideWalk C.sideBeta).SideAttach (hseg (P.sheared.vtx (NR.chord i).h).2 A B) (NR.chord i).rp
        (C.model.param P.sheared (NR.chord i).rpos) ∧
      (C.sideWalk C.sideBeta).sidePt (NR.chord i).lp
        (C.model.param P.sheared (NR.chord i).lpos) = ((A, (P.sheared.vtx (NR.chord i).h).2)) ∧
      (C.sideWalk C.sideBeta).sidePt (NR.chord i).rp
        (C.model.param P.sheared (NR.chord i).rpos) = ((B, (P.sheared.vtx (NR.chord i).h).2)) := by
  obtain ⟨hFam, -, hatt, -, -, -, -, -, -, hh, -⟩ := Y.X.hNR
  have hmemF : (NR.chord i).toSet C.model P.sheared ∈ NR.F C.model P.sheared :=
    ⟨NR.chord i, by unfold NF.chord; rw [auto List.getD_eq_getElem]; grind,
      rfl⟩
  obtain ⟨y, a, b, hIC, -, hceq⟩ := hFam.2.1 hmemF
  set A := (C.model.pos P.sheared (NR.chord i).lpos).1 with hAdef
  set B := (C.model.pos P.sheared (NR.chord i).rpos).1 with hBdef
  have hc : (NR.chord i).toSet C.model P.sheared = hseg (P.sheared.vtx (NR.chord i).h).2 A B := rfl
  obtain ⟨e1, e2, e3⟩ := Merge.hseg_inj hIC.lt.le (hceq.symm.trans hc)
  obtain ⟨hl, hr⟩ := hatt i hi
  rw [hc] at hl hr
  refine ⟨A, B, by rw [← e2, ← e3]; exact hIC.lt, hc, hh i hi, hFam.2.1 hmemF, hl, hr, ?_, ?_⟩
  · exact Prod.ext rfl hl.2.2.2.1.1
  · exact Prod.ext rfl hr.2.2.2.1.1

section
variable (hh : h < P.sheared.n) (hAB : A < B)
  (hat : (C.sideWalk C.sideBeta).SideAttach (hseg (P.sheared.vtx h).2 A B) p t)
include hh hAB hat

/-- **The start-vertex test**: for an end attached at walk edge `p` of the tour (or up the slit),
`tZ` holds iff the parameter is `0`. -/
theorem tZ_iff
    (h6 : 6 ≤ p)
    (hp : p ≤ 2 * C.m + 6) :
    tZ P.sheared.n xH C.m C.topIdx C.sideBeta h p ↔ t = 0 := by
  have_hm_2
  have_hkc_le
  have hv0 := walk_vtx Y.X.hCs Y.X.hCm C.sideBeta h6 hp
  obtain ⟨-, ht0, ht1, hmem, rA, hrA, hsec⟩ := hat
  have hz := hmem.1
  have hheight : (P.sheared.vtx (hidx (hpt P.sheared.n xH (tK C.m C.topIdx C.sideBeta p)))).2 =
      (C.P.vtx (tK C.m C.topIdx C.sideBeta p)).2 := by
    rwd [Y.hpt_eval, eval_snd]
  constructor
  · intro htz
    unfold tZ at htz
    rw [← htz] at hheight
    by_contra htne
    have ht0' : 0 < t := by grind
    rcases lt_or_eq_of_le hp with hp' | hp'
    · -- inside a tour edge: the edge would be horizontal
      have hse := walk_sector_edge Y.cpSimple Y.X.hCs Y.X.hCm C.sideBeta h6 hp' ⟨ht0', ht1⟩
      have hv1 := walk_next Y.X.hCs Y.X.hCm C.sideBeta h6 hp'
      rw [show (C.sideWalk C.sideBeta).sidePt p t = Chazelle.Geometry.lerp
          (C.P.vtx (tK C.m C.topIdx C.sideBeta p))
          (C.P.vtx (kNext (decide (tU C.m C.topIdx C.sideBeta p < C.m))
            (tK C.m C.topIdx C.sideBeta p))) t by
          grind [Polygon.sidePt], Chazelle.Geometry.lerp_snd, ← hheight] at hz
      have hflat : (C.P.vtx (kNext (decide (tU C.m C.topIdx C.sideBeta p < C.m))
          (tK C.m C.topIdx C.sideBeta p))).2 = (C.P.vtx (tK C.m C.topIdx C.sideBeta p)).2 := by
        grind
      obtain ⟨x, hxc, hne, hxd⟩ := Extract.exists_near_mem hAB hmem hrA
      have hx := (hse x).1 (auto hsec x)
      have hxy := hxc.1
      grind
    · -- up the slit: above the top vertex
      subst hp'
      have hb := (C.sidePt_box C.sideBeta t).2.2.2.2.2.2
      rw [hb] at hz
      have hT : tK C.m C.topIdx C.sideBeta (2 * C.m + 6) = C.topIdx := by
        exact C.sideIdx_two_m C.sideBeta
      rw [hT] at hheight
      have htop : C.top = C.P.vtx C.topIdx := by
        have := Y.X.hCm
        exact auto chain_vertex_eq Y.X.hCs
      rw [← htop] at hheight
      have := C.top_snd_lt_radius
      nlinarith
  · intro ht
    subst ht
    rw [Chazelle.Chain.sidePt_zero, hv0] at hz
    unfold tZ
    by_contra hne
    exact auto Y.X.hdh _ _ hh (auto Y.hidx_lt) hne

/-- **An end at a regular inner position: the chord meets `R`.** -/
theorem meet_of_regIn
    (hreg : RegIn P.sheared.n xH li C.m C.topIdx C.sideBeta h p) :
    (hseg (P.sheared.vtx h).2 A B ∩ reg r).Nonempty := by
  have h3 := Y.three
  obtain ⟨h6, hp, hlast, hirr, hside⟩ := hreg
  have hA : decide (tU C.m C.topIdx C.sideBeta p < C.m) = li := by
    grind
  have htz := auto Y.tZ_iff
  rcases hat.2.1.lt_or_eq with ht0' | ht0'
  · obtain ⟨hpt, hsec⟩ := auto Y.inner_edge h6 _ ⟨ht0', hat.2.2.1⟩
    exact auto meet_of_attach Y _ (auto ExtG.attach_of_sector hpt.symm _
      (by rw [Y.gn]; exact auto sig_lt li) hat.2.1 hat.2.2.1)
  · subst ht0'
    obtain ⟨hpt, hsec⟩ := Y.inner_vtx h6 hp (fun h0 =>
        hirr ⟨htz.2 rfl, Or.inl ((tK_eq_zero_iff _ C.one_le p).2 h0)⟩) (fun h0 =>
        hirr ⟨htz.2 rfl, Or.inr ((tK_eq_m_iff _ C.one_le p).2 h0)⟩) hA
    exact auto meet_of_attach Y _ (auto ExtG.attach_of_sector hpt.symm hsec
      (by rw [Y.gn]; exact auto sig_lt li))

end

/-- **A kept chord is an interior chord of the host polygon.** -/
theorem adm_G {c : Set Point} (hc : c ∈ C.model.Adm) (hk : (c ∩ reg r).Nonempty) :
    c ∈ (Polygon.interiorModel xG).Adm := by
  obtain ⟨hI, hsub⟩ := auto Y.hext.loc (F₁ := {c}) _ c ⟨rfl, hk⟩
  obtain ⟨y, a, b, hIC, rfl⟩ := hI
  have hReq := DownDrv.region_eq_intHost Y.X.hQ Y.X.hFam Y.X.hne Y.X.hR
  have hRD : reg r ⊆ P.sheared.interiorModel.D := fun z hz =>
    (Chazelle.Chain.regionsIn_subset Y.X.hR hz).1
  refine ⟨y, a, b, ⟨hIC.lt, fun h => hIC.left_not (hRD (hReq ▸ h)),
    fun h => hIC.right_not (hRD (hReq ▸ h)), fun x hxa hxb => ?_⟩, rfl⟩
  rw [← hReq]
  exact hsub ⟨⟨rfl, hxa.le, hxb.le⟩, hIC.open_mem x hxa hxb⟩

section
variable (hAB : A < B)
include hAB

/-- The ends of a kept chord are attached to the host polygon. -/
theorem kept_ends
    (hc : hseg (P.sheared.vtx h).2 A B ∈ C.model.Adm)
    (hk : (hseg (P.sheared.vtx h).2 A B ∩ reg r).Nonempty) :
    (∃ q s, Polygon.SideAttach xG (hseg (P.sheared.vtx h).2 A B) q s ∧
        Polygon.sidePt xG q s = ((A, (P.sheared.vtx h).2) : Point)) ∧
      ∃ q s, Polygon.SideAttach xG (hseg (P.sheared.vtx h).2 A B) q s ∧
        Polygon.sidePt xG q s = ((B, (P.sheared.vtx h).2) : Point) := by
  have hW : (Polygon.interiorModel xG).W = xG :=
    DownDrv.interiorWalk_hostPoly Y.X.hQ Y.X.hFam Y.X.hne Y.X.hR
  obtain ⟨a', b', -, hseg', hy, -, hEa, hEb⟩ := (walkAx_interiorModel Y.gSimple).ends _ (Y.adm_G hc hk)
  rw [hW] at hEa hEb
  refine ⟨?_, ?_⟩
  · rcases auto DownDrv.left_end_of_segment with e | e
    · obtain ⟨q⟩ := hEa.1; grind
    · obtain ⟨q⟩ := hEb.1; grind
  · rcases auto right_end_of_segment with e | e
    · obtain ⟨q⟩ := hEa.1; grind
    · obtain ⟨q⟩ := hEb.1; grind

/-- **An end of a kept chord** is on the tour (not on the box or the slit above the top vertex),
and if it is at a regular position, that position is on the inner side. -/
theorem end_ok
    (hat : (C.sideWalk C.sideBeta).SideAttach (hseg (P.sheared.vtx h).2 A B) p t)
    (hG : Polygon.SideAttach xG (hseg (P.sheared.vtx h).2 A B) q s)
    (hpt : Polygon.sidePt xG q s = (C.sideWalk C.sideBeta).sidePt p t) :
    6 ≤ p ∧ p ≤ 2 * C.m + 6 ∧ (p = 2 * C.m + 6 → t = 0) ∧
      (¬ (t = 0 ∧ (tU C.m C.topIdx C.sideBeta p = 0 ∨ tU C.m C.topIdx C.sideBeta p = C.m)) →
        decide (tU C.m C.topIdx C.sideBeta p < C.m) = li) := by
  have h3 := Y.three
  have ⟨hpW, ht0, ht1, _⟩ := hat
  have ⟨hqG, hs0, hs1, _⟩ := hG
  rw [Y.gn] at hqG
  rw [C.sideWalk_n] at hpW
  have hbox : ¬ (p ≤ 5 ∨ (p = 2 * C.m + 6 ∧ 0 < t)) := fun hb =>
    Y.box_ne ht0 ht1 hb hqG hs0 hs1 hpt
  refine ⟨by omega, by omega, by grind, fun hreg => ?_⟩
  by_contra hside
  have hA : decide (tU C.m C.topIdx C.sideBeta p < C.m) = !li := by
    grind
  have hGn := Y.gn
  rcases ht0.lt_or_eq with ht0' | ht0'
  · obtain ⟨hpt', hsec⟩ := auto Y.outer_edge _ _ ⟨ht0', ht1⟩ hA
    obtain ⟨hq, hs⟩ := auto FactsInterior.pos_unique Y.gSimple _
      (by rw [hGn]; exact auto sig_lt li) hs0 hs1 (by linarith) (by linarith)
      (hpt.trans hpt')
    subst hq hs
    exact attach_disj hAB hat hG hpt' hsec
  · subst ht0'
    obtain ⟨hpt', hsec⟩ := auto Y.outer_vtx _ _ _ _ hA
    obtain ⟨hq, hs⟩ := auto FactsInterior.pos_unique Y.gSimple _
      (by rw [hGn]; exact auto sig_lt li) hs0 hs1 le_rfl one_pos (hpt.trans hpt')
    subst hq hs
    exact attach_disj hAB hat hG hpt' hsec

end

/-- The chain ends are the ends of the chord gap edge of `G`. -/
theorem sig_ends : (sig li xK i0 0 = g ∧ sig li xK i0 C.m = (g + 1) % xK) ∨
    (sig li xK i0 0 = (g + 1) % xK ∧ sig li xK i0 C.m = g) := by
  have hm := Y.hm
  have hgi := Y.hgi
  have hg := Y.hg
  have e1 : (i0 + (xK - 1)) % xK = g := by
    rw [← Nat.mod_add_mod, ← hgi, Nat.mod_add_mod, show g + 1 + (xK - 1) = g + xK by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hg]
  unfold sig rho
  grind

/-- **Not both ends of a kept chord are at the chain ends.** -/
theorem not_both_irr (hAB : A < B)
    (hc : hseg (P.sheared.vtx h).2 A B ∈ C.model.Adm)
    (hk : (hseg (P.sheared.vtx h).2 A B ∩ reg r).Nonempty)
 (hL : kL = 0 ∨ kL = C.m) (hR : kR = 0 ∨ kR = C.m)
    (hzL : C.P.vtx kL = ((A, (P.sheared.vtx h).2)))
    (hzR : C.P.vtx kR = ((B, (P.sheared.vtx h).2))) : False := by
  have hm := Y.hm
  have hadm := Y.adm_G hc hk
  obtain ⟨y', a', b', hIC, heq⟩ := hadm
  obtain ⟨rfl, rfl, rfl⟩ := Merge.hseg_inj hAB.le heq
  -- the two ends are the two ends of the chord gap edge
  have hends : (C.P.vtx kL = (xG).vtx g ∧ C.P.vtx kR = (xG).vtx ((g + 1) % xK)) ∨
      (C.P.vtx kL = (xG).vtx ((g + 1) % xK) ∧ C.P.vtx kR = (xG).vtx g) := by
    rw [auto Y.vtx_sig, auto Y.vtx_sig]
    grind [sig_ends]
  have hedge : ∀ x : ℝ, A < x → x < B →
      ((x, (P.sheared.vtx h).2) : Point) ∈ (xG).boundary := by
    intro x hxa hxb
    refine ⟨g, by rw [Y.gn]; exact Y.hg, ?_⟩
    unfold Polygon.edge
    rw [Y.gn]
    have hmem : ((x, (P.sheared.vtx h).2) : Point) ∈ Chazelle.segment (C.P.vtx kL) (C.P.vtx kR) := by
      rw [hzL, hzR, Visibility.segment_horizontal_eq_hseg
        (a := ((A, (P.sheared.vtx h).2) : Point)) (b := ((B, (P.sheared.vtx h).2) : Point)) rfl]
      grind [hseg]
    rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · grind
    · rw [e1, e2] at hmem; rwa [Chazelle.Geometry.segment_comm]
  have hmid := hIC.open_mem ((A + B) / 2) (by linarith) (by linarith)
  grind

/-- **X-R1: the kept test.**  The chord of record `i` of `NR` meets the region iff one of its ends
is at a regular position on the inner side. -/
theorem kept_iff (hi : i < NR.nChords) :
    KeptT P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h (NR.chord i).lp (NR.chord i).rp ↔
      ((NR.chord i).toSet C.model P.sheared ∩ reg r).Nonempty := by
  obtain ⟨A, B, hAB, hc, hh, hadm, hl, hr, hzl, hzr⟩ := Y.chord_data hi
  rw [hc]
  constructor
  · rintro (hreg | hreg)
    · exact Y.meet_of_regIn hh hAB hl hreg
    · exact auto Y.meet_of_regIn
  · intro hk
    obtain ⟨⟨qL, sL, hGL, hzGL⟩, ⟨qR, sR, hGR, hzGR⟩⟩ := Y.kept_ends hAB (hc ▸ hadm) hk
    obtain ⟨h6L, hpL, hlastL, hsideL⟩ := Y.end_ok hAB hl hGL (hzGL.trans hzl.symm)
    obtain ⟨h6R, hpR, hlastR, hsideR⟩ := Y.end_ok hAB hr hGR (hzGR.trans hzr.symm)
    have hreg : ∀ {p : ℕ} {t : ℝ}, 6 ≤ p → p ≤ 2 * C.m + 6 → (p = 2 * C.m + 6 → t = 0) →
        (tZ P.sheared.n xH C.m C.topIdx C.sideBeta (NR.chord i).h p ↔ t = 0) →
        ¬ (t = 0 ∧ (tU C.m C.topIdx C.sideBeta p = 0 ∨ tU C.m C.topIdx C.sideBeta p = C.m)) →
        decide (tU C.m C.topIdx C.sideBeta p < C.m) = li →
        RegIn P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h p := by
      intro p t h6 hp hlast htz hirr hside
      refine ⟨h6, hp, by grind, fun ⟨hz, hk0⟩ => hirr ⟨htz.1 hz, ?_⟩, ?_⟩
      · rcases hk0 with h0 | h0
        · exact Or.inl ((tK_eq_zero_iff _ C.one_le p).1 h0)
        · exact Or.inr ((tK_eq_m_iff _ C.one_le p).1 h0)
      grind
    by_cases hirrL : C.model.param P.sheared (NR.chord i).lpos = 0 ∧
        (tU C.m C.topIdx C.sideBeta (NR.chord i).lp = 0 ∨
          tU C.m C.topIdx C.sideBeta (NR.chord i).lp = C.m)
    · by_cases hirrR : C.model.param P.sheared (NR.chord i).rpos = 0 ∧
          (tU C.m C.topIdx C.sideBeta (NR.chord i).rp = 0 ∨
            tU C.m C.topIdx C.sideBeta (NR.chord i).rp = C.m)
      · exfalso
        refine Y.not_both_irr hAB (hc ▸ hadm) hk (show tK C.m C.topIdx C.sideBeta (NR.chord i).lp = 0 ∨
            tK C.m C.topIdx C.sideBeta (NR.chord i).lp = C.m by
            grind [tK]) (show tK C.m C.topIdx C.sideBeta (NR.chord i).rp = 0 ∨
            tK C.m C.topIdx C.sideBeta (NR.chord i).rp = C.m by
            grind [tK]) ?_ ?_
        · rw [← walk_vtx Y.X.hCs Y.X.hCm C.sideBeta h6L hpL, ← hzl, hirrL.1,
            Chazelle.Chain.sidePt_zero]
        · rw [← walk_vtx Y.X.hCs Y.X.hCm C.sideBeta h6R hpR, ← hzr, hirrR.1,
            Chazelle.Chain.sidePt_zero]
      · exact Or.inr (hreg h6R hpR hlastR (auto Y.tZ_iff) hirrR (hsideR hirrR))
    · exact Or.inl (hreg h6L hpL hlastL (auto Y.tZ_iff) hirrL (hsideL hirrL))
