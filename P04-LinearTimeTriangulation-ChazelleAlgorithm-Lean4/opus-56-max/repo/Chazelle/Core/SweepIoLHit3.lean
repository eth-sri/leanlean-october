module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoLHit2

/-!
# The sweep RAM (WP-D), answers: the local hit, part 3 (the chord ends)

The far ends of the exit chords of the three regions attached at `x` along the ray (`ChordAt`):
for each region, a loop over its exit chords tests the record words and offers the far end.
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc)
open OracleQ (sj sk ek succP predP)

@[expose] public section

variable {C : Chain} {N : NF} {k d src a : ℕ} {x : WPos} {L L' : Set ℝ} {Mod : ℕ → Chain}
  {R₀ τ : ℝ} {z : Point}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## The far end of a chord at `x` -/

/-- **A chord record attached at `x` along the direction** has its far end on the ray. -/
theorem chord_far (hNF : C.model.IsNF P.sheared N)
    (hk : k < N.nChords) (hca : Sweep.ChordAt (N.chord k) x d) :
    C.model.ProperPos P.sheared P.n (Sweep.farPos (N.chord k) d) ∧
      (Sweep.farPos (N.chord k) d).edge < C.model.W.n ∧
      ∃ τ, 0 < τ ∧ C.model.pos P.sheared (Sweep.farPos (N.chord k) d) =
        rayPt (C.model.pos P.sheared x) (dirOf d) τ := by
  have hA := hNF.2.2.1 k hk
  have hFam := hNF.1
  obtain ⟨-, -, -, reg, -, -, -, -, -, hhlt, -⟩ := hNF
  have hh := hhlt k hk
  rw [show P.sheared.n = P.n from shear_n _ _] at hh
  obtain ⟨y, a, b, hH, -, hey, -⟩ := Merge.augChords_spec (hFam.2.1 ⟨N.chord k, by unfold NF.chord; rw [NFLoc.getD_of_lt _ hk]; grind, rfl⟩)
  have hab := hH.lt
  obtain ⟨hla, hrb, -⟩ := auto Sweep.rec_pos_ends
  obtain ⟨⟨hlp, hl0, hl1, -⟩, ⟨hrp, hr0, hr1, -⟩⟩ := hA
  unfold Sweep.farPos
  rcases hca with ⟨hd, hlx, hhx⟩ | ⟨hd, hrx, hhx⟩
  · rw [ite_eq_left hd, show x = (N.chord k).lpos by
        unfold CRec.lpos; rw [hlx, hhx], hla, hrb, hd]
    refine ⟨⟨hr0, hr1, by grind [CRec.rpos]⟩, hrp, b - a, by linarith, ?_⟩
    grind [dirOf]
  · rw [ite_eq_right hd, show x = (N.chord k).rpos by
        unfold CRec.rpos; rw [hrx, hhx], hla, hrb]
    refine ⟨⟨hl0, hl1, by unfold CRec.lpos; grind⟩, hlp, b - a, by linarith, ?_⟩
    grind [dirOf]

/-! ## Registers and programs of the scan -/

def sX : ℕ := sw 1130
def sY : ℕ := sw 1131
def sNc : ℕ := sw 1132
def sCl : ℕ := sw 1133
def sT : ℕ := sw 1134
def sK : ℕ := sw 1135
def sCh : ℕ := sw 1136
def sLp : ℕ := sw 1137
def sRp : ℕ := sw 1138
def sH1 : ℕ := sw 1139
def sFe : ℕ := sw 1140
def sFh : ℕ := sw 1141
def sR5 : ℕ := sw 1142
def sL7 : ℕ := sw 1143
def sC3 : ℕ := sw 1144

/-- The registers of the scan. -/
def SSet (r : ℕ) : Prop := sw 1130 ≤ r ∧ r ≤ sw 1144

attribute [grind =] sX sY sNc sCl sT sK sCh sLp sRp sH1 sFe sFh sR5 sL7 sC3 SSet

/-- The bases of the normal form. -/
def scanInitL : List Instr :=
  [.addN sX lNF K5, .loadN sR5 sX, .addN sX sX K2, .loadN sL7 sX, .addN sX lNF K3, .loadN sC3 sX]

/-- The head of the scan of the region in `rr`. -/
def scanHeadL (rr : ℕ) : List Instr :=
  [.addN sX rr rr, .addN sX sX sX, .addN sX sX rr, .addN sX sR5 sX, .addN sY sX K2, .loadN sNc sY,
    .addN sY sX K3, .loadN sCl sY, .constN sT 0]

def scanHead (rr : ℕ) : Stmt :=
  block (scanHeadL rr) ;; .ifLtN K0 sNc (.instr (.addN sCl sCl sL7)) .skip

/-- Read the chord at place `sT`: its height code (plus one) and its walk edges. -/
def scanReadL : List Instr :=
  [.addN sX sCl sT, .loadN sK sX, .addN sX sK sK, .addN sX sX sX, .addN sX sX sK, .addN sX sC3 sX,
    .loadN sCh sX, .addN sY sX K1, .loadN sLp sY, .addN sY sY K1, .loadN sRp sY,
    .addN sH1 sCh K1]

/-- `s` if the registers `a`, `b` hold equal values. -/
def eqT (a b : ℕ) (s : Stmt) : Stmt := .ifLtN a b .skip (.ifLtN b a .skip s)

/-- Offer the position `(src, sH1)`. -/
def offerFar (src : ℕ) : Stmt :=
  block [.copyN sFe src, .copyN sFh sH1] ;; offerF accA lCD sFe sFh lT lD lN lO

/-- The test `ChordAt` and the offer of the far end. -/
def scanTest : Stmt :=
  .ifLtN lD K1 (eqT sRp lE (eqT sH1 lH (offerFar sLp)))
    (.ifLtN K1 lD (eqT sRp lE (eqT sH1 lH (offerFar sLp)))
      (eqT sLp lE (eqT sH1 lH (offerFar sRp))))

def scanBody : Stmt := block scanReadL ;; scanTest ;; block [.addN sT sT K1]

def scanR (rr : ℕ) : Stmt := scanHead rr ;; .whileLtN sT sNc scanBody

/-- **The chord ends of the three regions.** -/
def lhScan : Stmt := block scanInitL ;; scanR lR0 ;; scanR lR1 ;; scanR lR2

section
variable (m f : ℕ → ℕ) (hk1 : f K1 = 1)
include hk1

theorem scanReadL_val :
    regB m scanReadL f sLp = m (f sC3 + 5 * m (f sCl + f sT) + 1) ∧
    regB m scanReadL f sRp = m (f sC3 + 5 * m (f sCl + f sT) + 2) ∧
    regB m scanReadL f sH1 = m (f sC3 + 5 * m (f sCl + f sT)) + 1 := by
  simp only [scanReadL, regB, regI, upd, sX, sY, sCl, sT, sK, sC3, sCh, sLp, sRp, sH1, K1, sw]
  grind

theorem scanReadL_ok (hb : f sCl + f sT ≤ W)
    (hb2 : f sC3 + 5 * m (f sCl + f sT) + 2 ≤ W) (hb3 : m (f sC3 + 5 * m (f sCl + f sT)) + 1 ≤ W) :
    okB W m scanReadL f := by
  simp only [scanReadL, okB, okI, regI, upd, sX, sY, sCl, sT, sK, sC3, sCh, sLp, sRp, sH1, K1, sw]
  grind

end

/-! ## The accumulator during the scan -/

/-- The chords of a list whose far ends (attached at `x` along `d`) are offered. -/
def ChordsDone (P : Polygon) (C : Chain) (N : NF) (x : WPos) (d : ℕ) (ks : List ℕ)
    (L : Set ℝ) : Prop :=
  ∀ k ∈ ks, Sweep.ChordAt (N.chord k) x d → ∃ τ ∈ L,
    C.model.pos P.sheared (Sweep.farPos (N.chord k) d) =
      rayPt (C.model.pos P.sheared x) (dirOf d) τ

theorem chordsDone_mono {ks : List ℕ}
    (h : ChordsDone P C N x d ks L) (hL : L ⊆ L') : ChordsDone P C N x d ks L' := by
  grind [ChordsDone]

/-! ## Offering a far end -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem offerFar_irs (hsrc : src = sLp ∨ src = sRp)
 (hI : IInv W c₀ c) (hK : Consts c₀)
    (hG : P.GoodEnv) (hW3 : P.n + 3 ≤ W) (hctx : ChainCtx P W c lCD C)
    (hacc : AccOK P accA Mod R₀ z (dirOf (c.nreg lD)) L c)
    (htag : c.nreg lT ≤ 2) (hMod : Mod (c.nreg lT) = C) (hR : C.radius = R₀)
    (hn : c.nreg lN = 2 * C.m + 7)
    (he : c.nreg src < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n ⟨c.nreg src, c.nreg sH1⟩)
    (hpos : C.model.pos P.sheared ⟨c.nreg src, c.nreg sH1⟩ = rayPt z (dirOf (c.nreg lD)) τ)
    (hy : |z.2| < R₀) (hroom : c.nreg ALLOC + (2 + offerFK) ≤ W) :
    IRS P W c₀ (offerFar src) c (2 + offerFK) (fun c' =>
      (∃ L', AccOK P accA Mod R₀ z (dirOf (c.nreg lD)) L' c' ∧
        (L' = L ∨ (L' = insert τ L ∧ C.OnCB (rayPt z (dirOf (c.nreg lD)) τ))) ∧
        (z.2 ≤ C.top.2 → L' = insert τ L)) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ sFe → r ≠ sFh → (r < accA ∨ accA + 12 < r) → r ≠ lO →
        r ≠ lO + 1 → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  refine IRS.seq (K₂ := offerFK) (IRS.block _ hI (by grind [okB, okI])) ?_ |>.mono (by simp) fun _ h => h
  rintro c₁ hI₁ - - hc1
  have vFe : c₁.nreg sFe = c.nreg src := by
    rw [hc1]; simp only [regB, regI]
    grind
  have vFh : c₁.nreg sFh = c.nreg sH1 := by
    rw [hc1]; simp only [regB, regI]
    grind
  have k1 : keeps c₁ c [sFe, sFh] := by
    intro q h1 h2; rw [hc1]; simp only [regB, regI]; grind
  have_hm1
  have kk : agreesOn q c₁ c, ¬ SSet q := by grind
  have t1 := kk lT (by unfold SSet lT sw; omega)
  have d1 := kk lD (by unfold SSet lD sw; omega)
  have n1 := kk lN (by unfold SSet lN sw; omega)
  have cd1 := kk lCD (by unfold SSet lCD sw; omega)
  have hA1 := kk ALLOC (by unfold SSet ALLOC sw; omega)
  refine (offerF_irs (τ := τ) hI₁ hK hG hW3
    (by grind)
    (by grind)
    ⟨by grind, by grind, by grind,
      by grind, by grind, by grind,
      by grind, by grind, by grind,
      by grind, by grind, by grind,
      by grind, by grind, by grind,
      by grind, by grind⟩
    (by grind)
    (by rw [d1]; exact auto hacc.transport) (by rwa [t1])
    (by grind [ChainCtx])
    (by grind) (by grind) (by grind)
    (by grind) (by grind) hy
    (by omega)).mono le_rfl ?_
  rintro c' ⟨⟨L', hacc', hL', hc'⟩, k2, hA2⟩
  simp only [d1, t1, hMod] at hacc' hL' hc'
  refine ⟨by grind, fun r hr hs1 hs2 hra hro hro1 hrA => ?_, by grind⟩
  rw [auto k2 r]
  exact k1 r hs1 hs2

/-! ## The test of a chord -/

/-- The cost of the test. -/
def scanTestK : ℕ := 14 + offerFK

attribute [grind =] scanTestK

set_option maxRecDepth 20000 in
/-- **The double equality test and the offer.** -/
theorem eqOffer_irs (_ha : a = sLp ∨ a = sRp) (hsrc : src = sLp ∨ src = sRp)
 (hk : k < N.nChords)
 (hI : IInv W c₀ c) (hK : Consts c₀) (hG : P.GoodEnv) (hW3 : P.n + 3 ≤ W)
    (hctx : ChainCtx P W c lCD C) (hNF : C.model.IsNF P.sheared N)
    (hacc : AccOK P accA Mod R₀ z (dirOf (c.nreg lD)) L c)
    (htag : c.nreg lT ≤ 2) (hMod : Mod (c.nreg lT) = C) (hR : C.radius = R₀)
    (hn : c.nreg lN = 2 * C.m + 7)
    (hz : z = C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩) (hy : |z.2| < R₀)
    (hiff : (c.nreg a = c.nreg lE ∧ c.nreg sH1 = c.nreg lH) ↔
      Sweep.ChordAt (N.chord k) ⟨c.nreg lE, c.nreg lH⟩ (c.nreg lD))
    (hfar : Sweep.farPos (N.chord k) (c.nreg lD) = ⟨c.nreg src, c.nreg sH1⟩)
    (hroom : c.nreg ALLOC + (10 + offerFK) ≤ W) :
    IRS P W c₀ (eqT a lE (eqT sH1 lH (offerFar src))) c (10 + offerFK) (fun c' =>
      (∃ L', AccOK P accA Mod R₀ z (dirOf (c.nreg lD)) L' c' ∧ L ⊆ L' ∧
        (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ C.OnCB (rayPt z (dirOf (c.nreg lD)) τ))) ∧
        (z.2 ≤ C.top.2 → ChordsDone P C N ⟨c.nreg lE, c.nreg lH⟩ (c.nreg lD) [k] L')) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ sFe → r ≠ sFh → (r < accA ∨ accA + 12 < r) → r ≠ lO →
        r ≠ lO + 1 → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  -- no match: nothing offered
  have hnone : ¬ Sweep.ChordAt (N.chord k) ⟨c.nreg lE, c.nreg lH⟩ (c.nreg lD) → ∀ K',
      IRS P W c₀ .skip c K' (fun c' =>
        (∃ L', AccOK P accA Mod R₀ z (dirOf (c.nreg lD)) L' c' ∧ L ⊆ L' ∧
          (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ C.OnCB (rayPt z (dirOf (c.nreg lD)) τ))) ∧
          (z.2 ≤ C.top.2 → ChordsDone P C N ⟨c.nreg lE, c.nreg lH⟩ (c.nreg lD) [k] L')) ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ sFe → r ≠ sFh → (r < accA ∨ accA + 12 < r) → r ≠ lO →
          r ≠ lO + 1 → r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
    intro hnc K'
    refine IRS.skip hI ⟨⟨L, hacc, le_rfl, by grind, fun _ k' hk' hca => ?_⟩,
      by omega, le_rfl, by omega⟩
    grind
  unfold eqT
  by_cases h1 : c.nreg a < c.nreg lE
  · exact auto (IRS.ifT h1 (hnone (fun hca => by grind) (8 + offerFK))).mono
      _ fun _ h => h
  refine IRS.mono (K := (8 + offerFK) + 2) (IRS.ifF h1 ?_) (by omega) fun _ h => h
  by_cases h2 : c.nreg lE < c.nreg a
  · exact auto (IRS.ifT h2 (hnone (fun hca => by grind) (6 + offerFK))).mono
      _ fun _ h => h
  refine IRS.mono (K := (6 + offerFK) + 2) (IRS.ifF h2 ?_) (by omega) fun _ h => h
  by_cases h3 : c.nreg sH1 < c.nreg lH
  · exact auto (IRS.ifT h3 (hnone (fun hca => by grind) (4 + offerFK))).mono
      _ fun _ h => h
  refine IRS.mono (K := (4 + offerFK) + 2) (IRS.ifF h3 ?_) (by omega) fun _ h => h
  by_cases h4 : c.nreg lH < c.nreg sH1
  · exact auto (IRS.ifT h4 (hnone (fun hca => by grind) (2 + offerFK))).mono
      _ fun _ h => h
  refine IRS.mono (K := (2 + offerFK) + 2) (IRS.ifF h4 ?_) (by omega) fun _ h => h
  -- a match
  obtain ⟨hpp, hedge, τ, hτ, hpos⟩ := chord_far hNF hk (show Sweep.ChordAt (N.chord k) ⟨c.nreg lE, c.nreg lH⟩ (c.nreg lD) by grind)
  rw [hfar] at hpp hedge hpos
  rw [← hz] at hpos
  refine (auto offerFar_irs).mono le_rfl ?_
  rintro c' ⟨⟨L', hacc', hL', hc'⟩, k', hA', hm'⟩
  refine ⟨⟨L', hacc', ?_, fun τ' hτ' => ?_, fun hzt k'' hk'' hca' => ?_⟩, k', hA', hm'⟩
  · rcases hL' with rfl | ⟨rfl, -⟩
    all_goals grind
  · rcases hL' with rfl | ⟨rfl, hg⟩
    all_goals grind
  grind
