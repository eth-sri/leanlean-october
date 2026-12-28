module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvXPos

/-!
# Down phase, extraction (D6): X-R2, the interior triple of a kept chord

* `end_xpos`: an end of a kept chord is the point of the interior walk position
  `⟨(xPos …).edge, τ⟩`, `τ ∈ [0, 1)`, and its key lies on the closure of an arc of the region;
* `kept_pos`: the interior triple `xTriple …` of a kept chord record describes the same chord,
  attached in the interior model, with proper end positions on arcs of the region `r` of `N`.
-/

namespace Chazelle.Core.DrvX

@[expose] public section

open Set DownHost DownMath
open Chazelle.Chain (sideLeft sideLeftOf sideCcw sideInArc IsHChordIn)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (lerp)
open BuildNF (buildNF)
open DrvR (regHost ivB qE OnArcKey)

section

variable {h p q i : ℕ} {A B t s a b : ℝ}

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

/-- **The interior position of an end of a kept chord.** -/
theorem end_xpos (hAB : A < B)
    (hat : (C.sideWalk C.sideBeta).SideAttach (hseg (P.sheared.vtx h).2 A B) p t)
    (hG : Polygon.SideAttach xG (hseg (P.sheared.vtx h).2 A B) q s)
    (hpt : Polygon.sidePt xG q s = (C.sideWalk C.sideBeta).sidePt p t) :
    (xPos P.sheared.n xH li C.m C.topIdx C.sideBeta h p).edge < P.sheared.n ∧
    ∃ τ : ℝ, 0 ≤ τ ∧ τ < 1 ∧
      P.sheared.interiorWalk.sidePt (xPos P.sheared.n xH li C.m C.topIdx C.sideBeta h p).edge τ =
        (C.sideWalk C.sideBeta).sidePt p t ∧
      ∃ a b : ℝ, P.sheared.interiorModel.IsArc xS (reg r) a b ∧
        ((xPos P.sheared.n xH li C.m C.topIdx C.sideBeta h p).edge + τ = a ∨
          (xPos P.sheared.n xH li C.m C.topIdx C.sideBeta h p).edge + τ = b ∨
          sideInArc a b ((xPos P.sheared.n xH li C.m C.topIdx C.sideBeta h p).edge + τ)) := by
  have_hm_2
  have hQ := Y.X.hQ
  have hFam := Y.X.hFam
  have hM := walkAx_interiorModel hQ
  have hWn : P.sheared.interiorWalk.n = P.sheared.n := walk_n _
  have hW : P.sheared.interiorModel.W = P.sheared.interiorWalk := rfl
  obtain ⟨h6, hp, hlast⟩ := auto Y.end_ok
  have hkc : tK C.m C.topIdx C.sideBeta p < xK := by
    grind [tK]
  have hι : sig li xK i0 (tK C.m C.topIdx C.sideBeta p) < xK := auto sig_lt li
  have hrep := Y.hrep _ hkc
  have hedge : (xPos P.sheared.n xH li C.m C.topIdx C.sideBeta h p).edge =
      ⌊hk P.sheared.interiorModel xS (reg r) (sig li xK i0 (tK C.m C.topIdx C.sideBeta p))⌋₊ :=
    pEdge_rep hQ hFam Y.X.hli Y.X.hdh hι hrep
  have hWv := Y.vtx_sig hkc
  have hGn := Y.gn
  rw [hedge]
  set ι := sig li xK i0 (tK C.m C.topIdx C.sideBeta p) with hιdef
  have hGv :=
    hostPoly_vtx hι
  have hb := hostKeys_bounds (hk_mem hM hFam.2.1 hFam.1 hι)
  rw [hW, hWn] at hb
  set κ := hk P.sheared.interiorModel xS (reg r) ι with hκ
  have hq0 : ⌊κ⌋₊ < P.sheared.n := by
    exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hb.1) hb.2)
  have_hf0
  refine ⟨hq0, ?_⟩
  have ht1 := hat.2.2.1
  rcases hat.2.1.lt_or_eq with ht0' | ht0'
  · -- inside an arc piece
    obtain ⟨hz, hsec⟩ := auto Y.inner_edge h6 _ ⟨ht0', ht1⟩
    rw [← hιdef] at hz hsec
    have hAg : ArcGap P.sheared.interiorModel xS (reg r) ι := by
      rcases auto gap_cases hM hFam.2.1 hFam.1 Y.X.hne Y.X.hR with hAg | hCg
      · omega
      · exact (auto Y.not_attach_flat hAB hι _ (Y.chordGap_flat hι hCg) (auto ExtG.attach_of_sector hz.symm _ _ hat.2.1)).elim
    have hι1 : (ι + 1) % xK < xK := auto Nat.mod_lt
    have hb' := hostKeys_bounds (hk_mem hM hFam.2.1 hFam.1 hι1)
    rw [hW, hWn] at hb'
    set κ' := hk P.sheared.interiorModel xS (reg r) ((ι + 1) % xK) with hκ'
    obtain ⟨f', hff', hf'1, hnext, hin⟩ : ∃ f' : ℝ, κ - ⌊κ⌋₊ < f' ∧ f' ≤ 1 ∧
        hostPt P.sheared.interiorWalk κ' = P.sheared.interiorWalk.sidePt ⌊κ⌋₊ f' ∧
        ∀ x : ℝ, κ < ⌊κ⌋₊ + x → x < f' →
          0 ≤ (⌊κ⌋₊) + x ∧ (⌊κ⌋₊) + x < P.sheared.n ∧ sideInArc κ κ' (⌊κ⌋₊ + x) := by
      rcases noInt_cases hb.1 hb.2 hb'.1 hb'.2 (hk_succ_ne hM hFam.2.1 hFam.1 (by omega) hι) (fun k hk' =>
          arcGap_noInt hQ hFam Y.X.hne Y.X.hR hι hAg k (by grind)) with ⟨hlt, hfl⟩ | hyv
      · refine ⟨κ' - ⌊κ⌋₊, by linarith, ?_, ?_, fun x hx1 hx2 => ⟨by grind, by grind, ?_⟩⟩
        · have := Nat.lt_floor_add_one κ'; grind
        all_goals grind [sideInArc, hostPt]
      · have hq1 : ((⌊κ⌋₊ : ℝ) + 1) ≤ P.sheared.n := by exact_mod_cast hq0
        refine ⟨1, by linarith, le_rfl, ?_, fun x hx1 hx2 => ⟨by grind, by linarith, ?_⟩⟩
        · rw [hyv]; unfold hostPt
          rw [Nat.floor_natCast, sub_self, Chazelle.Chain.sidePt_zero, sidePt_one, hWn]
        · by_cases hq1' : ⌊κ⌋₊ + 1 < P.sheared.n
          · rw [hyv, Nat.mod_eq_of_lt hq1']
            grind [sideInArc]
          · rw [hyv, show ⌊κ⌋₊ + 1 = P.sheared.n by omega, Nat.mod_self]
            grind [sideInArc]
    -- the end
    have hτ0 : 0 < t * (f' - (κ - ⌊κ⌋₊)) := mul_pos ht0' (by linarith)
    have hτ1 : t * (f' - (κ - ⌊κ⌋₊)) < f' - (κ - ⌊κ⌋₊) := by nlinarith
    refine ⟨(κ - ⌊κ⌋₊) + t * (f' - (κ - ⌊κ⌋₊)), by linarith, by linarith, ?_, ?_⟩
    · rw [hz]
      have e1 : (xG).vtx ι = P.sheared.interiorWalk.sidePt ⌊κ⌋₊ (κ - ⌊κ⌋₊) := by rw [hGv]; rfl
      have e2 : (xG).vtx ((ι + 1) % (xG).n) = P.sheared.interiorWalk.sidePt ⌊κ⌋₊ f' := by
        rw [hGn, hostPoly_vtx hι1]; grind
      symm
      show lerp ((xG).vtx ι) ((xG).vtx ((ι + 1) % (xG).n)) t = _
      rw [e1, e2]
      unfold Polygon.sidePt
      rw [DownHost.lerp_lerp]
    grind [ArcGap]
  · -- at a host point
    subst ht0'
    have hz0 : (C.sideWalk C.sideBeta).sidePt p 0 = (xG).vtx ι := by
      rw [Chazelle.Chain.sidePt_zero, walk_vtx Y.X.hCs Y.X.hCm C.sideBeta h6 hp, hWv]
    refine ⟨κ - ⌊κ⌋₊, hf0, hf1, ?_, ?_⟩
    · rw [hz0, hGv]; rfl
    · rw [show (⌊κ⌋₊) + (κ - ⌊κ⌋₊) = κ by ring]
      rcases hk_mem hM hFam.2.1 hFam.1 hι with hex | hvx
      · have hcut := exitKeys_subset_cuts hex
        rcases auto gap_cases hM hFam.2.1 hFam.1 Y.X.hne Y.X.hR with hAg | hCg
        · obtain ⟨b⟩ := auto start_of_arcGap hQ hFam Y.X.hne Y.X.hR
          grind
        · have hpv : prevIdx xK ι < xK := auto prevIdx_lt
          have hsp := succ_prevIdx hι
          rcases auto gap_cases hM hFam.2.1 hFam.1 Y.X.hne Y.X.hR with hAg' | hCg'
          · obtain ⟨a', b', harc, hsub⟩ := hAg'
            rw [hsp] at hsub
            have hbp := hostKeys_bounds (hk_mem hM hFam.2.1 hFam.1 hpv)
            rw [hW, hWn] at hbp
            have e := auto cyc_end (by
                have := hk_succ_ne hM hFam.2.1 hFam.1 (by omega) hpv; grind) hbp.1 hbp.2 hb.1 hb.2 harc.2.2.1 (by have := harc.2.2.2.1; grind)
              _
              fun hin => auto harc.2.2.2.2.2.1
            grind
          · exfalso
            have hGpos : Polygon.sidePt xG q s = Polygon.sidePt xG ι 0 := by
              rw [hpt, hz0, Chazelle.Chain.sidePt_zero]
            obtain ⟨hqι, hs0⟩ := auto FactsInterior.pos_unique Y.gSimple
              hG.1 _ hG.2.1 hG.2.2.1 le_rfl one_pos hGpos
            have h1 := Y.chordGap_flat hι hCg
            have h2 := Y.chordGap_flat hpv hCg'
            rw [hsp] at h2
            rw [hqι, hs0] at hG
            exact Y.not_attach_junction hAB hι h1 h2 hG
      grind [vtxKeys]

/-- An arc of the region gives an arc record of region `r` of `N`. -/
theorem onArc_of {x : WPos}
    (harc : P.sheared.interiorModel.IsArc xS (reg r) a b)
    (hx : P.sheared.interiorModel.key P.sheared x = a ∨ P.sheared.interiorModel.key P.sheared x = b ∨
      sideInArc a b (P.sheared.interiorModel.key P.sheared x)) :
    ∃ j ∈ ((buildNF P.sheared.interiorModel P.sheared L E).region r).arcs,
      OnArcKey P.sheared (buildNF P.sheared.interiorModel P.sheared L E) j x := by
  obtain ⟨-, -, hcomp⟩ := regArcs_facts Y.X.hQ Y.X.hL Y.X.hperm Y.X.hsort Y.X.hK Y.X.hregs Y.X.hr
  obtain ⟨t, ht⟩ := hcomp a b harc
  refine ⟨((buildNF P.sheared.interiorModel P.sheared L E).region r).arcs.getD t 0, ?_, ?_⟩
  all_goals grind [OnArcKey]

/-- **X-R2: the interior triple of a kept chord record.** -/
theorem kept_pos (hi : i < NR.nChords)
    (hk : ((NR.chord i).toSet C.model P.sheared ∩ reg r).Nonempty) :
    (recOf (xTriple P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h (NR.chord i).lp
        (NR.chord i).rp)).toSet P.sheared.interiorModel P.sheared =
      (NR.chord i).toSet C.model P.sheared ∧
    (recOf (xTriple P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h (NR.chord i).lp
        (NR.chord i).rp)).Attached P.sheared.interiorModel P.sheared ∧
    (NR.chord i).h < P.sheared.n ∧
    P.sheared.interiorModel.ProperPos P.sheared P.sheared.n
      (xPos P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h (NR.chord i).lp) ∧
    P.sheared.interiorModel.ProperPos P.sheared P.sheared.n
      (xPos P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h (NR.chord i).rp) ∧
    (∃ j ∈ ((buildNF P.sheared.interiorModel P.sheared L E).region r).arcs,
      OnArcKey P.sheared (buildNF P.sheared.interiorModel P.sheared L E) j
        (xPos P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h (NR.chord i).lp)) ∧
    (∃ j ∈ ((buildNF P.sheared.interiorModel P.sheared L E).region r).arcs,
      OnArcKey P.sheared (buildNF P.sheared.interiorModel P.sheared L E) j
        (xPos P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h (NR.chord i).rp)) := by
  have hQ := Y.X.hQ
  have hn3 : 3 ≤ P.sheared.n := Chazelle.Jordan.simple_three_le hQ
  obtain ⟨A, B, hAB, hc, hh, hadm, hl, hr, hzl, hzr⟩ := Y.chord_data hi
  rw [hc] at hk hadm ⊢
  obtain ⟨⟨qL, sL, hGL, hzGL⟩, ⟨qR, sR, hGR, hzGR⟩⟩ := Y.kept_ends hAB hadm hk
  obtain ⟨heL, τL, hτL0, hτL1, hpL, aL, bL, harcL, hxL⟩ :=
    Y.end_xpos hAB hl hGL (hzGL.trans hzl.symm)
  obtain ⟨heR, τR, hτR0, hτR1, hpR, aR, bR, harcR, hxR⟩ :=
    Y.end_xpos hAB hr hGR (hzGR.trans hzr.symm)
  rw [hzl] at hpL
  rw [hzr] at hpR
  set y := (P.sheared.vtx (NR.chord i).h).2 with hydef
  set xL := xPos P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h (NR.chord i).lp with hxLdef
  set xR := xPos P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h (NR.chord i).rp with hxRdef
  -- parameters and points
  have hparL : P.sheared.interiorModel.param P.sheared xL = τL :=
    iparam Y.X.hli Y.X.hdh (by omega) heL (congrArg Prod.snd hpL :)
  have hparR : P.sheared.interiorModel.param P.sheared xR = τR :=
    iparam Y.X.hli Y.X.hdh (by omega) heR (congrArg Prod.snd hpR :)
  have hposL : P.sheared.interiorModel.pos P.sheared xL = ((A, y) : Point) := by
    show P.sheared.interiorWalk.sidePt xL.edge (P.sheared.interiorModel.param P.sheared xL) = _
    grind
  have hposR : P.sheared.interiorModel.pos P.sheared xR = ((B, y) : Point) := by
    show P.sheared.interiorWalk.sidePt xR.edge (P.sheared.interiorModel.param P.sheared xR) = _
    grind
  have hlpos : (recOf (xTriple P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h
      (NR.chord i).lp (NR.chord i).rp)).lpos = xL := rfl
  have hrpos : (recOf (xTriple P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h
      (NR.chord i).lp (NR.chord i).rp)).rpos = xR := rfl
  have hset : (recOf (xTriple P.sheared.n xH li C.m C.topIdx C.sideBeta (NR.chord i).h
      (NR.chord i).lp (NR.chord i).rp)).toSet P.sheared.interiorModel P.sheared = hseg y A B := by
    unfold CRec.toSet
    rw [hlpos, hrpos, hposL, hposR]
    rfl
  -- the chord is an interior chord of `Q`, attached at its ends
  obtain ⟨hIadm, -⟩ := Y.hext.loc (F₁ := {hseg y A B}) (by grind) _ ⟨rfl, hk⟩
  have hMQ : WalkAx P.sheared.interiorModel := walkAx_interiorModel hQ
  obtain ⟨a', b', -, hseg', hy', -, hEa, hEb⟩ := hMQ.ends _ hIadm
  have hWs := (FactsInterior.interiorWalk_spec hQ).1
  have hWn : P.sheared.interiorWalk.n = P.sheared.n := walk_n _
  have hattach : ∀ (z : Point) (e : ℕ) (τ : ℝ), e < P.sheared.n → 0 ≤ τ → τ < 1 →
      P.sheared.interiorWalk.sidePt e τ = z → (z = a' ∨ z = b') →
      P.sheared.interiorWalk.SideAttach (hseg y A B) e τ := by
    intro z e τ he hτ0 hτ1 hpt hz
    obtain ⟨q₁, s₁, hA₁, hp₁⟩ : ∃ q₁ s₁, P.sheared.interiorWalk.SideAttach (hseg y A B) q₁ s₁ ∧
        P.sheared.interiorWalk.sidePt q₁ s₁ = z := by
      rcases hz with rfl | rfl
      · exact hEa.1
      · exact hEb.1
    obtain ⟨rfl, rfl⟩ := FactsInterior.pos_unique hWs (by omega) hA₁.1 hτ0 hτ1
      hA₁.2.1 hA₁.2.2.1 (hpt.trans hp₁.symm)
    omega
  refine ⟨hset, ?_, hh, ⟨by grind, by grind, by
      show (NR.chord i).h + 1 ≤ P.sheared.n; omega⟩,
    ⟨by grind, by grind, by
      show (NR.chord i).h + 1 ≤ P.sheared.n; omega⟩, ?_, ?_⟩
  · unfold CRec.Attached
    rw [hset, hlpos, hrpos, hparL, hparR]
    exact ⟨hattach _ _ _ heL hτL0 hτL1 hpL (DownDrv.left_end_of_segment hAB hy' hseg'),
      hattach _ _ _ heR hτR0 hτR1 hpR (right_end_of_segment hAB hy' hseg')⟩
  · have hkey : P.sheared.interiorModel.key P.sheared xL = xL.edge + τL := by
      grind [Model.key]
    grind [onArc_of]
  · have hkey : P.sheared.interiorModel.key P.sheared xR = xR.edge + τR := by
      grind [Model.key]
    grind [onArc_of]
