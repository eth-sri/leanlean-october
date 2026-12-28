module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoLHit3

/-!
# The sweep RAM (WP-D), answers: the local hit, part 4 (the scan loops)

The test of one chord, the loop over the exit chords of one region, and the scan of the three
regions of the local hit.
-/

namespace Chazelle.Core.SweepIo

open Machine Programs SweepRam
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc)
open OracleQ (sj sk ek succP predP)

@[expose] public section

variable {E b a o t v q d k r B rr r0 r1 r2 : ℕ} {m : ℕ → ℕ} {X Y : ℕ → Prop} {C : Chain} {N : NF}
  {Mod : ℕ → Chain} {R₀ : ℝ} {x : WPos} {L : Set ℝ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## Two list and memory facts -/

/-- A word reached through a doubly indirect pointer that robustly holds a value lies below the
bound. -/
theorem robust_addr3
    (h : Robust E m fun m' => m' (m' b + m' (m' a + o) + t) = v) (ha : a < E)
    (hao : m a + o < E) : b < E ∧ m b + m (m a + o) + t < E := by
  have hb : b < E := by
    by_contra hge
    have := auto h (Function.update (Function.update m b (b + 1)) (b + 1 + m (m a + o) + t) (v + 1))
    grind
  refine ⟨hb, ?_⟩
  by_contra hge
  have := auto h (Function.update m (m b + m (m a + o) + t) (v + 1))
  grind

theorem take_succ_getD {l : List ℕ} (h : t < l.length) :
    l.take (t + 1) = l.take t ++ [l.getD t 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, auto List.getD_eq_getElem]
  rfl

/-! ## Register sets and frames -/

/-- The registers written by the read of a chord. -/
def RSet (q : ℕ) : Prop :=
  q = sX ∨ q = sY ∨ q = sK ∨ q = sCh ∨ q = sLp ∨ q = sRp ∨ q = sH1

/-- The registers written by one test (read and offer). -/
def WSet (q : ℕ) : Prop := RSet q ∨ q = sFe ∨ q = sFh

attribute [grind =] RSet WSet

theorem scanReadL_other' (m f : ℕ → ℕ) (h : ¬ RSet q) : regB m scanReadL f q = f q :=
  regB_other m scanReadL f fun i hi => by
    simp only [scanReadL, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dstI] <;> intro he <;> subst he <;> apply h <;> simp [RSet]

/-- **The frame of a scan step**: registers outside the oracle bands, the set `X`, the
accumulator block, `lO, lO + 1` and the allocator are unchanged; the allocator grows; memory
below it is kept. -/
def XFr (X : ℕ → Prop) (c c' : Config) : Prop :=
  (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ X r → (r < accA ∨ accA + 12 < r) → r ≠ lO → r ≠ lO + 1 →
    r ≠ ALLOC) ∧
  c.nreg ALLOC ≤ c'.nreg ALLOC ∧ (sameBelow (c.nreg ALLOC) c'.nmem c.nmem)

theorem XFr.refl (X : ℕ → Prop) (c : Config) : XFr X c c :=
  ⟨by omega, le_rfl, by omega⟩

theorem XFr.trans {X : ℕ → Prop} {c₁ c₂ c₃ : Config} (h₁ : XFr X c₁ c₂) (h₂ : XFr X c₂ c₃) :
    XFr X c₁ c₃ :=
  ⟨fun r a b d e f g => (h₂.1 r a b d e f g).trans (h₁.1 r a b d e f g), h₁.2.1.trans h₂.2.1,
    fun a ha => (h₂.2.2 a (lt_of_lt_of_le ha h₁.2.1)).trans (h₁.2.2 a ha)⟩

theorem XFr.mono {c c' : Config} (h : XFr X c c') (hXY : ∀ r, X r → Y r) :
    XFr Y c c' :=
  ⟨fun r a b d e f g => auto h.1 r, h.2.1, h.2.2⟩

/-! ## The environment of the scan -/

/-- **The environment of the scan**: the chain and its normal form, the tag, the position `x`
(registers `lE, lH`) and the direction code `d` (register `lD`). -/
structure SEnv (P : Polygon) (W : ℕ) (C : Chain) (N : NF) (Mod : ℕ → Chain) (R₀ : ℝ) (x : WPos)
    (d : ℕ) (c : Config) : Prop where
  hG : P.GoodEnv
  hW3 : P.n + 3 ≤ W
  hctx : ChainCtx P W c lCD C
  hNF : C.model.IsNF P.sheared N
  htag : c.nreg lT ≤ 2
  hMod : Mod (c.nreg lT) = C
  hR : C.radius = R₀
  hn : c.nreg lN = 2 * C.m + 7
  hE : c.nreg lE = x.edge
  hH : c.nreg lH = x.hgt
  hD : c.nreg lD = d
  hy : |(C.model.pos P.sheared x).2| < R₀

theorem SEnv.transport {C : Chain} {N : NF} {Mod : ℕ → Chain} {R₀ : ℝ} {x : WPos} {d : ℕ}
    {c c' : Config} (h : SEnv P W C N Mod R₀ x d c)
    (hr : agreesOn r c' c, r = lCD ∨ r = lT ∨ r = lN ∨ r = lE ∨ r = lH ∨ r = lD)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (hA : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    SEnv P W C N Mod R₀ x d c' := by
  obtain ⟨hG, hW3, hctx, hNF, htag, hMod, hR, hn, hE, hH, hD, hy⟩ := h
  exact ⟨hG, hW3, hctx.transport (hr lCD (Or.inl rfl)) hm hA, hNF, by rw [hr lT (Or.inr (Or.inl rfl))]; exact htag, by grind, hR,
    by rw [hr lN (Or.inr (Or.inr (Or.inl rfl)))]; exact hn, by rw [hr lE (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact hE, by rw [hr lH (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact hH, by rw [(hr lD (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))]; exact hD, hy⟩

/-- The registers of the environment lie outside the scan's writes. -/
theorem SEnv.keep
    {c c' : Config} (h : SEnv P W C N Mod R₀ x d c) (fr : XFr SSet c c') :
    SEnv P W C N Mod R₀ x d c' :=
  h.transport (fun r hr => by
    refine fr.1 r (not_oracle_sw ?_ ?_) ?_ ?_ ?_ ?_ ?_ <;>
      grind <;>
      simp only [SSet, accA, lO, ALLOC, lCD, lT, lN, lE, lH, lD, sw] <;> omega) fr.2.2 fr.2.1

/-! ## Growth of the accumulator -/

/-- **A step of the accumulator**: from `L`, only good candidates are added, and (below the top)
the far ends of the matching chords of `ks` are offered. -/
def AccStep (P : Polygon) (C : Chain) (N : NF) (Mod : ℕ → Chain) (R₀ : ℝ) (x : WPos) (d : ℕ)
    (ks : List ℕ) (L : Set ℝ) (c : Config) : Prop :=
  ∃ L', AccOK P accA Mod R₀ (C.model.pos P.sheared x) (dirOf d) L' c ∧ L ⊆ L' ∧
    (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ C.OnCB (rayPt (C.model.pos P.sheared x) (dirOf d) τ))) ∧
    ((C.model.pos P.sheared x).2 ≤ C.top.2 → ChordsDone P C N x d ks L')

theorem AccStep.transport {C : Chain} {N : NF} {Mod : ℕ → Chain} {R₀ : ℝ} {x : WPos} {d : ℕ}
    {ks : List ℕ} {L : Set ℝ} {c c' : Config} (h : AccStep P C N Mod R₀ x d ks L c)
    (hr : ∀ j, j ≤ 12 → c'.nreg (accA + j) = c.nreg (accA + j)) :
    AccStep P C N Mod R₀ x d ks L c' := by
  obtain ⟨L', a, s, g, dn⟩ := h
  exact ⟨L', a.transport hr, s, g, dn⟩

theorem AccStep.init
    {c : Config}
    (h : AccOK P accA Mod R₀ (C.model.pos P.sheared x) (dirOf d) L c) :
    AccStep P C N Mod R₀ x d [] L c :=
  ⟨L, h, le_rfl, by grind, fun _ _k hk => absurd hk List.not_mem_nil⟩

theorem AccStep.trans {C : Chain} {N : NF} {Mod : ℕ → Chain} {R₀ : ℝ} {x : WPos} {d : ℕ}
    {ks₁ ks₂ : List ℕ} {L L' : Set ℝ} {c : Config} (h₁ : L ⊆ L')
    (g₁ : ∀ τ ∈ L', τ ∈ L ∨
      (0 < τ ∧ C.OnCB (rayPt (C.model.pos P.sheared x) (dirOf d) τ)))
    (d₁ : (C.model.pos P.sheared x).2 ≤ C.top.2 → ChordsDone P C N x d ks₁ L')
    (h₂ : AccStep P C N Mod R₀ x d ks₂ L' c) : AccStep P C N Mod R₀ x d (ks₁ ++ ks₂) L c := by
  obtain ⟨L'', a, s, g, dn⟩ := h₂
  refine ⟨L'', a, h₁.trans s, fun τ hτ => ?_, fun ht k hk hca => ?_⟩
  · rcases g τ hτ with h | h
    · exact g₁ τ h
    · exact Or.inr h
  · rcases List.mem_append.1 hk with hk | hk
    · exact chordsDone_mono (d₁ ht) s k hk hca
    · exact dn ht k hk hca

/-! ## The test of a chord -/

set_option maxRecDepth 20000 in
/-- **The test of a chord** read into `sLp, sRp, sH1`. -/
theorem scanTest_irs
    (hI : IInv W c₀ c) (hK : Consts c₀) (hS : SEnv P W C N Mod R₀ x d c)
    (hk : k < N.nChords)
    (hacc : AccOK P accA Mod R₀ (C.model.pos P.sheared x) (dirOf d) L c)
    (hlp : c.nreg sLp = (N.chord k).lp) (hrp : c.nreg sRp = (N.chord k).rp)
    (hh1 : c.nreg sH1 = (N.chord k).h + 1) (hroom : c.nreg ALLOC + scanTestK ≤ W) :
    IRS P W c₀ scanTest c scanTestK (fun c' =>
      AccStep P C N Mod R₀ x d [k] L c' ∧ XFr (fun r => r = sFe ∨ r = sFh) c c') := by
  obtain ⟨xe⟩ := x
  obtain ⟨hG, hW3, hctx, hNF, htag, hMod, hR, hn, hE, hH, hD, hy⟩ := hS
  subst hE hH hD
  have hk1 := (hK.fix hI).2.1
  have hiffR : c.nreg lD ≠ 1 → ((c.nreg sRp = c.nreg lE ∧ c.nreg sH1 = c.nreg lH) ↔
      Sweep.ChordAt (N.chord k) ⟨c.nreg lE, c.nreg lH⟩ (c.nreg lD)) := by
    grind [Sweep.ChordAt]
  have hiffL : c.nreg lD = 1 → ((c.nreg sLp = c.nreg lE ∧ c.nreg sH1 = c.nreg lH) ↔
      Sweep.ChordAt (N.chord k) ⟨c.nreg lE, c.nreg lH⟩ (c.nreg lD)) := by
    grind [Sweep.ChordAt]
  have hfarR : c.nreg lD ≠ 1 → Sweep.farPos (N.chord k) (c.nreg lD) = ⟨c.nreg sLp, c.nreg sH1⟩ := by
    grind [Sweep.farPos, CRec.lpos]
  have hfarL : c.nreg lD = 1 → Sweep.farPos (N.chord k) (c.nreg lD) = ⟨c.nreg sRp, c.nreg sH1⟩ := by
    grind [CRec.rpos, Sweep.farPos]
  have conv : ∀ c', ((∃ L', AccOK P accA Mod R₀ (C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩)
        (dirOf (c.nreg lD)) L' c' ∧ L ⊆ L' ∧
        (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ C.OnCB (rayPt (C.model.pos P.sheared
          ⟨c.nreg lE, c.nreg lH⟩) (dirOf (c.nreg lD)) τ))) ∧
        ((C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩).2 ≤ C.top.2 →
          ChordsDone P C N ⟨c.nreg lE, c.nreg lH⟩ (c.nreg lD) [k] L')) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ sFe → r ≠ sFh → (r < accA ∨ accA + 12 < r) → r ≠ lO →
        r ≠ lO + 1 → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) →
      AccStep P C N Mod R₀ ⟨c.nreg lE, c.nreg lH⟩ (c.nreg lD) [k] L c' ∧
        XFr (fun r => r = sFe ∨ r = sFh) c c' := by
    rintro c' ⟨hst⟩
    grind [XFr, AccStep]
  unfold scanTest
  by_cases h1 : c.nreg lD < c.nreg K1
  · exact auto (IRS.ifT h1 (auto eqOffer_irs (Or.inr rfl) (Or.inl rfl) hk hI hK hG hW3 hctx hNF hacc htag
      hMod hR hn rfl)).mono
  refine IRS.mono (K := (12 + offerFK) + 2) (IRS.ifF h1 ?_) (by grind)
    fun _ h => h
  by_cases h2 : c.nreg K1 < c.nreg lD
  · exact auto (IRS.ifT h2 (auto eqOffer_irs (Or.inr rfl) (Or.inl rfl) hk hI hK hG hW3 hctx hNF hacc htag
      hMod hR hn rfl)).mono
  · exact auto (IRS.ifF h2 (auto eqOffer_irs (Or.inl rfl) (Or.inr rfl) hk hI hK hG hW3 hctx hNF hacc htag
      hMod hR hn rfl)).mono

/-! ## The body of the loop over the chords of a region -/

/-- The cost of the body. -/
def scanBodyK : ℕ := 13 + scanTestK

attribute [grind =] scanBodyK

set_option hygiene false

local macro "have_b1" : tactic => `(tactic| (
    have b1 := NFLoc.robust_addr2 fun m' hm' => by
      simpa only [Nat.add_assoc] using ((hNW m' hm').2.2.2.2.2.2.2.1 r hr).2.2.1))

local macro "have_b2" : tactic => `(tactic| (
    have b2 := auto robust_addr3 (o := 5 * r + 3)
      (fun m' hm' => by
        have := auto ((hNW m' hm').2.2.2.2.2.2.2.1 r hr).2.2.2.2 0
        omega) b1.1))

set_option maxRecDepth 20000 in
/-- **One chord of the region `r`**: read the chord at place `sT` of its list, test, offer. -/
theorem scanBody_irs
    (hI : IInv W c₀ c) (hK : Consts c₀) (hS : SEnv P W C N Mod R₀ x d c)
    (hr : r < N.nRegions) (hNW : NFWithin c.nmem B E N) (hEA : E ≤ c.nreg ALLOC)
    (hC3 : c.nreg sC3 = c.nmem (B + 3))
    (hCl : c.nreg sCl = c.nmem (B + 7) + c.nmem (c.nmem (B + 5) + 5 * r + 3))
    (hT : c.nreg sT < (N.region r).chords.length)
    (hacc : AccOK P accA Mod R₀ (C.model.pos P.sheared x) (dirOf d) L c)
    (hroom : c.nreg ALLOC + scanBodyK ≤ W) :
    IRS P W c₀ scanBody c scanBodyK (fun c' =>
      AccStep P C N Mod R₀ x d [(N.region r).chords.getD (c.nreg sT) 0] L c' ∧
      c'.nreg sT = c.nreg sT + 1 ∧ XFr (fun q => WSet q ∨ q = sT) c c') := by
  have hk1 := (hK.fix hI).2.1
  obtain ⟨k, hkdef⟩ : ∃ k, k = (N.region r).chords.getD (c.nreg sT) 0 := by grind
  rw [← hkdef]
  have hNF := hS.hNF
  obtain ⟨-, -, -, reg, -, -, -, hRegs, -, hhlt, -⟩ := hNF
  have hk := (auto ((hRegs r hr).1 k).1).1
  have rk : c.nmem (c.nreg sCl + c.nreg sT) = k := by
    rw [hCl, hkdef]; exact (hNW.holds.2.2.2.2.2.2.2.1 r hr).2.2.2.2 _ hT
  obtain ⟨wh, wl, wr, -⟩ := hNW.holds.2.2.2.2.2.1 k hk
  have_b1
  have b2 := auto robust_addr3 (b := B + 7) (o := 5 * r + 3) (t := c.nreg sT) (v := k)
    (fun m' hm' => by
      have := ((hNW m' hm').2.2.2.2.2.2.2.1 r hr).2.2.2.2 _ hT
      grind) b1.1
  have b3 := NFLoc.robust_addr2 fun m' hm' => by
    simpa only [Nat.add_assoc] using ((hNW m' hm').2.2.2.2.2.1 k hk).2.2.1
  have_hQn
  have hW3 := hS.hW3
  have hAW : c.nreg ALLOC ≤ W := by omega
  refine IRS.seq (K₂ := scanTestK + 1) (IRS.block _ hI (auto scanReadL_ok c.nmem c.nreg)) ?_ |>.mono
    (by simp only [scanReadL, List.length_cons, List.length_nil, scanBodyK]; omega) fun _ h => h
  rintro c₁ hI₁ - - hc1
  have_hm1
  have kk : agreesOn q c₁ c, ¬ RSet q := fun q hq => by
    rw [hc1]; exact auto scanReadL_other'
  have_hA1
  obtain ⟨v1⟩ := scanReadL_val c.nmem c.nreg hk1
  refine IRS.seq (auto scanTest_irs hI₁ hK (auto hS.transport (fun q hq => kk q (by
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
          grind <;> omega))
      _ hA1.ge) hk (hacc.transport (c' := c₁) ((by grind))) (by rw [hc1]; grind) (by rw [hc1]; grind) (by
      rw [hc1]; grind)) ?_
  rintro c₂ hI₂ - - ⟨hst, fr2⟩
  have t2 : c₂.nreg sT = c.nreg sT := by
    rw [auto fr2.1 sT (not_oracle_sw (by grind) (by grind))]
    grind
  have k12 := (hK.fix hI₂).2.1
  have hok3 : okB W c₂.nmem [.addN sT sT K1] c₂.nreg :=
    ⟨⟨by grind, by
      omega⟩, trivial⟩
  refine (IRS.block _ hI₂ hok3).mono le_rfl ?_
  intro c₃ hc3
  have r3 : keeps c₃ c₂ [sT] := by
    intro q hq; rw [hc3]; simp only [regB, regI]; grind
  have t3 : c₃.nreg sT = c₂.nreg sT + 1 := by
    rw [hc3]; simp only [regB, regI, upd_same]; omega
  refine ⟨auto hst.transport, by omega, ?_,
    ?_, ?_⟩
  · intro q hq hX hqa hqo hqo1 hqA
    rw [auto r3 q, auto fr2.1 q]
    grind
  · rwd [r3, ← hA1]; exact fr2.2.1
  · intro a ha
    rwd [show c₃.nmem = c₂.nmem by grind, fr2.2.2, hm1]

/-! ## The head of the loop over the chords of a region -/

/-- The registers written by the head. -/
def HdSet (q : ℕ) : Prop := q = sX ∨ q = sY ∨ q = sNc ∨ q = sCl ∨ q = sT

/-- The registers written by the scan of one region. -/
def ScanW (q : ℕ) : Prop := WSet q ∨ HdSet q

attribute [grind =] HdSet ScanW

theorem scanW_sset (h : ScanW q) : SSet q := by
  grind

theorem scanHeadL_other (m f : ℕ → ℕ) (rr : ℕ) (h : ¬ HdSet q) :
    regB m (scanHeadL rr) f q = f q :=
  regB_other m (scanHeadL rr) f fun i hi => by
    simp only [scanHeadL, List.mem_cons, List.not_mem_nil, or_false] at hi
    grind [dstI]

theorem scanHeadL_val (m f : ℕ → ℕ) (hrr : ¬ SSet rr) (hk2 : f K2 = 2)
    (hk3 : f K3 = 3) :
    regB m (scanHeadL rr) f sNc = m (f sR5 + 5 * f rr + 2) ∧
    regB m (scanHeadL rr) f sCl = m (f sR5 + 5 * f rr + 3) ∧
    regB m (scanHeadL rr) f sT = 0 := by
  simp only [scanHeadL, regB, regI, upd, sX, sY, sR5, sNc, sCl, sT, K2, K3, sw]
  grind

theorem scanHeadL_ok (m f : ℕ → ℕ) (hrr : ¬ SSet rr) (hk2 : f K2 = 2)
    (hk3 : f K3 = 3) (hb : f sR5 + 5 * f rr + 3 ≤ W) : okB W m (scanHeadL rr) f := by
  simp only [scanHeadL, okB, okI, regI, upd, sX, sY, sR5, sNc, sCl, sT, K2, K3, sw]
  grind

set_option maxRecDepth 20000 in
/-- **The head of the scan of region `r`**: its number of chords, the start of its chord list
(when there is one) and the place `0`. -/
theorem scanHead_irs (hrr : ¬ SSet rr) (hI : IInv W c₀ c) (hK : Consts c₀)
 (hNW : NFWithin c.nmem B E N) (hEA : E ≤ c.nreg ALLOC) (hAW : c.nreg ALLOC ≤ W)
    (hr : r < N.nRegions) (hrv : c.nreg rr = r) (hR5 : c.nreg sR5 = c.nmem (B + 5))
    (hL7 : c.nreg sL7 = c.nmem (B + 7)) :
    IRS P W c₀ (scanHead rr) c 12 (fun c' =>
      c'.nreg sNc = (N.region r).chords.length ∧
      (0 < (N.region r).chords.length →
        c'.nreg sCl = c.nmem (B + 7) + c.nmem (c.nmem (B + 5) + 5 * r + 3)) ∧
      c'.nreg sT = 0 ∧ (agreesOn q c' c, ¬ HdSet q) ∧ c'.nmem = c.nmem) := by
  have hKc := hK.fix hI
  have_b1
  obtain ⟨v1, v2, v3⟩ := scanHeadL_val c.nmem c.nreg hrr hKc.2.2.2.2.2.1 hKc.2.2.2.2.2.2
  refine IRS.seq (K₂ := 3) (IRS.block _ hI (auto scanHeadL_ok (W := W) c.nmem c.nreg hrr hKc.2.2.2.2.2.1 hKc.2.2.2.2.2.2)) ?_ |>.mono
    (by simp only [scanHeadL, List.length_cons, List.length_nil]; omega) fun _ h => h
  rintro c₁ hI₁ - - hc1
  have_hm1
  have kk : agreesOn q c₁ c, ¬ HdSet q := fun q hq => by
    rw [hc1]; grind [scanHeadL_other]
  have w1 : c₁.nreg sNc = (N.region r).chords.length := by
    rw [hc1]; show regB c.nmem (scanHeadL rr) c.nreg sNc = _
    rw [v1, hR5, hrv]; exact (hNW.holds.2.2.2.2.2.2.2.1 r hr).2.1
  have w2 : c₁.nreg sCl = c.nmem (c.nmem (B + 5) + 5 * r + 3) := by
    rw [hc1]; grind
  have w3 : c₁.nreg sT = 0 := by
    rw [hc1]; omega
  have k0 := (hK.fix hI₁).1
  by_cases hpos : c₁.nreg K0 < c₁.nreg sNc
  · have_b2
    have l7 : c₁.nreg sL7 = c.nmem (B + 7) := by
      rw [auto kk sL7, hL7]
    have hok2 : okI W c₁.nreg (.addN sCl sCl sL7) :=
      ⟨by grind, by
        grind⟩
    refine (IRS.ifT hpos (IRS.instr1 hI₁ hok2)).mono le_rfl ?_
    intro c' hc'
    have r' : keeps c' c₁ [sCl] := by
      intro q hq; rw [hc']; simp only [regI]; grind
    refine ⟨by grind, fun _ => ?_,
      by grind, fun q hq => ?_, by grind⟩
    · rw [hc']; simp only [regI, upd_same]; omega
    · rw [r' q fun h => hq (Or.inr (Or.inr (Or.inr (Or.inl h)))), kk q hq]
  · refine (IRS.ifF hpos (IRS.skip hI₁ ?_)).mono le_rfl fun _ h => h
    grind

/-! ## The loop over the chords of a region -/

/-- The cost of the scan of a region with `n` chords. -/
def scanRK (n : ℕ) : ℕ := 12 + ((scanBodyK + 2) * n + 2)

attribute [grind =] scanRK

theorem XFr.of_regs {c c' : Config} (hr : agreesOn q c' c, ¬ X q)
    (hX : ¬ X ALLOC) (hm : c'.nmem = c.nmem) : XFr X c c' :=
  ⟨by grind, by grind, by grind⟩

set_option maxRecDepth 20000 in
/-- **The scan of the exit chords of the region `r`** (register `rr`). -/
theorem scanR_irs (hrr : ¬ SSet rr)
 (hI : IInv W c₀ c) (hK : Consts c₀) (hS : SEnv P W C N Mod R₀ x d c)
 (hr : r < N.nRegions) (hNW : NFWithin c.nmem B E N) (hEA : E ≤ c.nreg ALLOC)
    (hrv : c.nreg rr = r) (hR5 : c.nreg sR5 = c.nmem (B + 5)) (hL7 : c.nreg sL7 = c.nmem (B + 7))
    (hC3 : c.nreg sC3 = c.nmem (B + 3))
    (hacc : AccOK P accA Mod R₀ (C.model.pos P.sheared x) (dirOf d) L c)
    (hroom : c.nreg ALLOC + scanRK (N.region r).chords.length ≤ W) :
    IRS P W c₀ (scanR rr) c (scanRK (N.region r).chords.length) (fun c' =>
      AccStep P C N Mod R₀ x d (N.region r).chords L c' ∧ XFr ScanW c c') := by
  obtain ⟨n, hn⟩ : ∃ n, n = (N.region r).chords.length := by grind
  rw [← hn] at hroom ⊢
  have_b1
  refine IRS.seq
    (auto scanHead_irs) ?_
  rintro c₁ hI₁ - - ⟨w1, w2, w3, kk, hm1⟩
  rw [← hn] at w1 w2
  have fr1 : XFr ScanW c c₁ := auto XFr.of_regs _
    (by simp only [ScanW, WSet, RSet, HdSet, sX, sY, sK, sCh, sLp, sRp, sH1, sFe, sFh, sNc, sCl, sT,
      ALLOC, sw]; omega)
  have hA1 : c₁.nreg ALLOC = c.nreg ALLOC :=
    by grind
  have c31 : c₁.nreg sC3 = c.nreg sC3 :=
    by grind
  have hacc₁ := hacc.transport (c' := c₁) ((by grind))
  have hreg : ∀ c', XFr (fun q => WSet q ∨ q = sT) c₁ c' → agreesOn q c' c₁, q = sNc ∨ q = sCl ∨ q = sC3 := by
    intro c' fr q hq
    refine fr.1 q (not_oracle_sw ?_ ?_) ?_ ?_ ?_ ?_ ?_ <;> rcases hq with rfl | rfl | rfl <;>
      simp only [WSet, RSet, sX, sY, sK, sCh, sLp, sRp, sH1, sFe, sFh, sNc, sCl, sC3, sT, accA, lO,
        ALLOC, sw] <;> omega
  have hmem : ∀ c', XFr (fun q => WSet q ∨ q = sT) c₁ c' → sameBelow (c.nreg ALLOC) c'.nmem c.nmem := by
    grind [XFr]
  let I : Config → Prop := fun c' => XFr (fun q => WSet q ∨ q = sT) c₁ c' ∧ c'.nreg sT ≤ n ∧
    AccStep P C N Mod R₀ x d ((N.region r).chords.take (c'.nreg sT)) L c'
  have hW := auto IRS.while (a := sT) (b := sNc) I
    (fun c' => n - c'.nreg sT) scanBodyK
    _
    (fun c' hI' hc ht hroom' => by
      obtain ⟨fr, hle, hst⟩ := hc
      rw [hreg c' fr sNc (Or.inl rfl), w1] at ht
      have_b2
      obtain ⟨L', a', s', g', d'⟩ := hst
      refine (auto scanBody_irs hI' hK ((hS.keep (fr1.mono fun q h => scanW_sset h)).keep (fr.mono fun q h => scanW_sset ((show ∀ q, (WSet q ∨ q = sT) → ScanW q by grind) q h))) hr (hNW.transport (by grind)) (by have := fr.2.1; omega)).mono le_rfl ?_
      rintro c'' ⟨hst2, t2, fr2⟩
      refine ⟨⟨fr.trans fr2, by omega, ?_⟩, by omega⟩
      rw [t2, auto take_succ_getD]
      exact auto AccStep.trans)
    hI₁ ⟨XFr.refl _ _, by omega, by grind [AccStep.init]⟩
  rw [w3, Nat.sub_zero] at hW
  refine hW.mono le_rfl ?_
  grind [XFr.trans, XFr.mono]

/-! ## The scan of the three regions -/

theorem robust_addr1 (h : Robust E m fun m' => m' b = v) :
    b < E := by
  by_contra hge
  have := auto h (Function.update m b (v + 1))
  grind

/-- The registers written by the initialisation of the scan. -/
def ISet (q : ℕ) : Prop := q = sX ∨ q = sR5 ∨ q = sL7 ∨ q = sC3

attribute [grind =] ISet

theorem scanInitL_other (m f : ℕ → ℕ) (h : ¬ ISet q) : regB m scanInitL f q = f q :=
  regB_other m scanInitL f (by grind [scanInitL, dstI])

theorem scanInitL_val (m f : ℕ → ℕ) (hk2 : f K2 = 2) (hk3 : f K3 = 3) (hk5 : f K5 = 5) :
    regB m scanInitL f sR5 = m (f lNF + 5) ∧ regB m scanInitL f sL7 = m (f lNF + 7) ∧
    regB m scanInitL f sC3 = m (f lNF + 3) := by
  simp only [scanInitL, regB, regI, upd, sX, sR5, sL7, sC3, lNF, K2, K3, K5, sw]
  grind

theorem scanInitL_ok (m f : ℕ → ℕ) (hk2 : f K2 = 2) (hk3 : f K3 = 3) (hk5 : f K5 = 5)
    (hb : f lNF + 7 ≤ W) : okB W m scanInitL f := by
  simp only [scanInitL, okB, okI, regI, upd, sX, sR5, sL7, sC3, lNF, K2, K3, K5, sw]
  grind

theorem XFr.scanKeep {c c' : Config} (fr : XFr ScanW c c')
    (hq : q = sR5 ∨ q = sL7 ∨ q = sC3 ∨ q = lR0 ∨ q = lR1 ∨ q = lR2) : c'.nreg q = c.nreg q := by
  refine fr.1 q (not_oracle_sw ?_ ?_) ?_ ?_ ?_ ?_ ?_ <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ScanW, WSet, RSet, HdSet, sX, sY, sK, sCh, sLp, sRp, sH1, sFe, sFh, sNc, sCl, sT,
      sR5, sL7, sC3, lR0, lR1, lR2, accA, lO, ALLOC, sw] <;> omega

/-- The cost of the scan of the three regions. -/
def lhScanK (n0 n1 n2 : ℕ) : ℕ := 6 + (scanRK n0 + (scanRK n1 + scanRK n2))

attribute [grind =] lhScanK

set_option maxRecDepth 20000 in
/-- **The scan of the exit chords of the three regions** `lR0, lR1, lR2`. -/
theorem lhScan_irs
    (hI : IInv W c₀ c) (hK : Consts c₀) (hS : SEnv P W C N Mod R₀ x d c)
    (hB : c.nreg lNF = B) (hNW : NFWithin c.nmem B E N) (hEA : E ≤ c.nreg ALLOC)
 (h0 : c.nreg lR0 = r0) (h1 : c.nreg lR1 = r1) (h2 : c.nreg lR2 = r2)
    (hr0 : r0 < N.nRegions) (hr1 : r1 < N.nRegions) (hr2 : r2 < N.nRegions)
    (hacc : AccOK P accA Mod R₀ (C.model.pos P.sheared x) (dirOf d) L c)
    (hroom : c.nreg ALLOC + lhScanK (N.region r0).chords.length (N.region r1).chords.length
      (N.region r2).chords.length ≤ W) :
    IRS P W c₀ lhScan c (lhScanK (N.region r0).chords.length (N.region r1).chords.length
      (N.region r2).chords.length) (fun c' =>
      AccStep P C N Mod R₀ x d
        ((N.region r0).chords ++ ((N.region r1).chords ++ (N.region r2).chords)) L c' ∧
      XFr SSet c c') := by
  have hKc := hK.fix hI
  have hB11 := robust_addr1 fun m' hm' => (hNW m' hm').2.2.2.2.1
  have hAW : c.nreg ALLOC ≤ W := by omega
  obtain ⟨v1⟩ := scanInitL_val c.nmem c.nreg hKc.2.2.2.2.2.1 hKc.2.2.2.2.2.2
    hKc.2.2.2.2.1
  refine IRS.seq (K₂ := scanRK (N.region r0).chords.length + (scanRK (N.region r1).chords.length +
    scanRK (N.region r2).chords.length)) (IRS.block _ hI (auto scanInitL_ok c.nmem c.nreg hKc.2.2.2.2.2.1
      hKc.2.2.2.2.2.2 hKc.2.2.2.2.1)) ?_ |>.mono
    (by grind [scanInitL]) fun _ h => h
  rintro c₁ hI₁ - - hc1
  have_hm1
  have kk : agreesOn q c₁ c, ¬ ISet q := fun q hq => by
    rw [hc1]; exact auto scanInitL_other
  have fr1 : XFr SSet c c₁ := by grind [XFr.of_regs]
  have_hA1
  have w5 : c₁.nreg sR5 = c.nmem (B + 5) := by
    rw [hc1]; grind
  have w7 : c₁.nreg sL7 = c.nmem (B + 7) := by
    rw [hc1]; grind
  have w3 : c₁.nreg sC3 = c.nmem (B + 3) := by
    rw [hc1]; grind
  have hS₁ := hS.keep fr1
  have g1 : c₁.nreg lR1 = r1 := by
    grind
  refine IRS.seq
    (auto scanR_irs ((show ∀ q, q = lR0 ∨ q = lR1 ∨ q = lR2 → ¬ SSet q by
      grind) lR0 (Or.inl rfl)) hI₁ hK hS₁ hr0
      (hNW.transport fun a ha => by rw [hm1]) _ _ (by rw [w5, hm1])
      (by rw [w7, hm1]) (by rw [w3, hm1]) (hacc.transport (c' := c₁) ((by grind)))) ?_
  rintro c₂ hI₂ hA2 hA2' ⟨hst2, fr2⟩
  obtain ⟨L₁, a₁, s₁, gg₁, d₁⟩ := hst2
  have m2 : sameBelow (c.nreg ALLOC) c₂.nmem c.nmem := fun a ha => by
    rwd [fr2.2.2, hm1]
  have hS₂ := hS₁.keep (fr2.mono fun q h => scanW_sset h)
  refine IRS.seq
    (auto scanR_irs _ hI₂ hK hS₂ hr1
      (hNW.transport (by grind)) _
      (by grind [XFr.scanKeep])
      (by grind [XFr.scanKeep])
      (by grind [XFr.scanKeep])
      (by grind [XFr.scanKeep])) ?_
  rintro c₃ hI₃ hA3 hA3' ⟨hst3, fr3⟩
  obtain ⟨L₂, a₂, s₂, gg₂, d₂⟩ := hst3
  have m3 : sameBelow (c.nreg ALLOC) c₃.nmem c.nmem := fun a ha => by
    rwd [fr3.2.2, m2 a ha]
  refine (auto scanR_irs _ hI₃ hK (hS₂.keep (fr3.mono fun q h => scanW_sset h)) hr2
      (hNW.transport (by grind)) _
      (by rwd [fr3.scanKeep, fr2.scanKeep, show c₁.nreg lR2 = r2 by
              grind])
      (by rwd [fr3.scanKeep, fr2.scanKeep, w5, m3])
      (by rwd [fr3.scanKeep, fr2.scanKeep, w7, m3])
      (by rwd [fr3.scanKeep, fr2.scanKeep, w3, m3])).mono le_rfl ?_
  rintro c₄ ⟨hst4, fr4⟩
  refine ⟨AccStep.trans s₁ gg₁ d₁ (auto AccStep.trans), ?_⟩
  exact fr1.trans ((fr2.mono fun q h => scanW_sset h).trans
    ((fr3.mono fun q h => scanW_sset h).trans (fr4.mono fun q h => scanW_sset h)))
