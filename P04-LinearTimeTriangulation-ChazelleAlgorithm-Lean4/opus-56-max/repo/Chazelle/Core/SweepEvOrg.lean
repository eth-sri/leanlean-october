module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvSym
public import Chazelle.Core.SweepEvOrgM
public import Chazelle.Core.SweepIoLH
public import Chazelle.Core.SweepIoHoleRam

/-!
# The sweep (WP-D), stages 2–3: the end of a chord of `N₂` on the RAM, part 1 (reading)

`orgHead k s`: read the record of chord `k` of `N₂` (normal form at `sw 4`) and select its end
`s` (`0`: the left end, shot east; `1`: the right end, shot west): the height index, the regions
`up`, `dn`, the end position `(oE, oC)` and the far end `(oFE, oFC)` (both with height code
`h + 1`), the direction code `oD` (`1` east, `0` west).  Then `normS` normalises `(oE, oC)`.

Registers: inputs `oK = sw 2200`, `oS = sw 2201`, outputs and scratch `sw 2202 … 2231`.
-/

namespace Chazelle.Core

namespace SweepEv

open Machine Machine.Stmt Programs SweepIo SweepRam

@[expose] public section

/-! ## Registers -/

def oK : ℕ := sw 2200
def oS : ℕ := sw 2201
def oX : ℕ := sw 2202
def oH : ℕ := sw 2203
def oL : ℕ := sw 2204
def oR : ℕ := sw 2205
def oUp : ℕ := sw 2206
def oDn : ℕ := sw 2207
def oE : ℕ := sw 2210
def oC : ℕ := sw 2211
def oFE : ℕ := sw 2212
def oFC : ℕ := sw 2213
def oD : ℕ := sw 2214
def oCl : ℕ := sw 2215
def oNo : ℕ := sw 2216
def oT : ℕ := sw 2218
def oJ : ℕ := sw 2219
def oSym : ℕ := sw 2220
def oAbsA : ℕ := sw 2224

attribute [grind =] oK oS oX oH oL oR oUp oDn oE oC oFE oFC oD oCl oNo oT oJ oSym oAbsA

/-! ## The program -/

/-- Read the record of chord `oK` of the normal form at `sw 4`. -/
def orgLoad : List Instr :=
  [.addN oX (sw 4) K3, .loadN oX oX, .addN oX oX oK, .addN oX oX oK, .addN oX oX oK,
    .addN oX oX oK, .addN oX oX oK, .loadN oH oX, .addN oX oX K1, .loadN oL oX,
    .addN oX oX K1, .loadN oR oX, .addN oX oX K1, .loadN oUp oX, .addN oX oX K1,
    .loadN oDn oX, .addN oC oH K1, .copyN oFC oC]

/-- Select the end. -/
def orgPick : Stmt :=
  .ifLtN oS K1 (block [.copyN oE oL, .copyN oFE oR, .constN oD 1])
    (block [.copyN oE oR, .copyN oFE oL, .constN oD 0])

/-- **Read and normalise the end `oS` of chord `oK`.** -/
def orgHead : Stmt := block orgLoad ;; orgPick ;; normS (sw 21) oE oC oNo

/-! ## The register effect of the blocks -/

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

section
variable (m f : ℕ → ℕ)

theorem orgLoad_val (hk1 : f K1 = 1) (hk3 : f K3 = 3) :
    regB m orgLoad f oH = m (m (f (sw 4) + 3) + 5 * f oK) ∧
    regB m orgLoad f oL = m (m (f (sw 4) + 3) + 5 * f oK + 1) ∧
    regB m orgLoad f oR = m (m (f (sw 4) + 3) + 5 * f oK + 2) ∧
    regB m orgLoad f oUp = m (m (f (sw 4) + 3) + 5 * f oK + 3) ∧
    regB m orgLoad f oDn = m (m (f (sw 4) + 3) + 5 * f oK + 4) ∧
    regB m orgLoad f oC = m (m (f (sw 4) + 3) + 5 * f oK) + 1 ∧
    regB m orgLoad f oFC = m (m (f (sw 4) + 3) + 5 * f oK) + 1 := by
  simp only [orgLoad, regB, regI, upd, oX, oK, oH, oL, oR, oUp, oDn, oC, oFC, K1, K3, sw]
  grind

theorem orgLoad_other {q : ℕ} (h : q < sw 2202 ∨ sw 2213 < q) :
    regB m orgLoad f q = f q :=
  regB_other m orgLoad f fun i hi => by
    simp only [orgLoad, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> simp only [dstI] <;> intro he <;> subst he <;>
      simp [oX, oH, oL, oR, oUp, oDn, oC, oFC, sw] at h

theorem orgLoad_ok (hk1 : f K1 = 1) (hk3 : f K3 = 3) (hb : f (sw 4) + 3 ≤ W)
    (hb2 : m (f (sw 4) + 3) + 5 * f oK + 4 ≤ W) (hh : m (m (f (sw 4) + 3) + 5 * f oK) + 1 ≤ W) :
    okB W m orgLoad f := by
  simp only [orgLoad, okB, okI, regI, upd, oX, oK, oH, oL, oR, oUp, oDn, oC, oFC, K1, K3, sw]
  grind

end

end

end SweepEv

end Chazelle.Core

namespace Chazelle.Core

namespace Sweep

@[expose] public section

/-- The ends of a chord of a normal form of a chain model are strictly inside the box band. -/
theorem endPos_band {C : Chain} {Q : Polygon} {N : NF} (hN : C.model.IsNF Q N) {k : ℕ}
    (hk : k < N.nChords) (s : ℕ) :
    |(C.model.pos Q (endPos N k s)).2| < C.radius ∧
      |(C.model.pos Q (farEnd N k s)).2| < C.radius := by
  obtain ⟨y, a, b, hab, heq, hl, hr, -⟩ := rec_ends hN hk
  obtain ⟨y', a', b', hH, -, heq', -⟩ :=
    Merge.augChords_spec (show _ ∈ C.augChords from hN.1.2.1 (by
      refine_chord
      grind))
  have hab' := hH.lt
  have hy : |y| < C.radius := by rw [show y = y' by
                                     have h1 : ((a + b) / 2, y) ∈ Visibility.hseg y a b := ⟨rfl, by linarith, by linarith⟩
                                     grind [Visibility.hseg]]; exact (C.dom_subset_box (hH.open_mem ((a' + b') / 2) (by linarith) (by linarith))).2
  grind [endPos, farEnd]

end

end Sweep

namespace SweepEv

open Machine Machine.Stmt Programs SweepIo SweepRam Sweep

@[expose] public section

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

theorem band_sw_not {r : ℕ} (h : 240000 ≤ r ∧ r < 250000) : bandOf r ∉ oracleBands :=
  not_oracle_sw h.1 h.2

/-- **The selection of the end.** -/
theorem orgPick_irs (hI : IInv W c₀ c) (hk1 : c.nreg K1 = 1) (hs : c.nreg oS ≤ 1) :
    IRS P W c₀ orgPick c 5 (fun c' => c'.nmem = c.nmem ∧
      c'.nreg oE = (if c.nreg oS = 0 then c.nreg oL else c.nreg oR) ∧
      c'.nreg oFE = (if c.nreg oS = 0 then c.nreg oR else c.nreg oL) ∧
      c'.nreg oD = (if c.nreg oS = 0 then 1 else 0) ∧
      keeps c' c [oE, oFE, oD]) := by
  unfold orgPick
  by_cases h0 : c.nreg oS < c.nreg K1
  · have hs0 : c.nreg oS = 0 := by omega
    refine (IRS.ifT h0 (IRS.block [.copyN oE oL, .copyN oFE oR, .constN oD 1] hI ?_)).mono
      (by simp) ?_
    · simp only [okB, okI, oE, oFE, oD, sw]
      exact ⟨by grind, by grind,
        ⟨by grind, by have := hI.hw.1 K1; omega⟩, trivial⟩
    · rintro c' rfl
      refine ⟨rfl, ?_, ?_, ?_, fun q h1 h2 h3 => ?_⟩
      · simp [regB, regI, upd, oE, oFE, oD, oL, oR, sw, ite_eq_left hs0]
      · simp [regB, regI, upd, oE, oFE, oD, oL, oR, sw, ite_eq_left hs0]
      · simp [regB, regI, upd, oD, sw, ite_eq_left hs0]
      · simp only [regB, regI, upd]
        grind
  · have hs1 : c.nreg oS ≠ 0 := by omega
    refine (IRS.ifF h0 (IRS.block [.copyN oE oR, .copyN oFE oL, .constN oD 0] hI ?_)).mono
      (by simp) ?_
    · simp only [okB, okI, oE, oFE, oD, sw]
      grind
    · rintro c' rfl
      refine ⟨rfl, ?_, ?_, ?_, fun q h1 h2 h3 => ?_⟩
      · simp [regB, regI, upd, oE, oFE, oD, oL, oR, sw, ite_eq_right hs1]
      · simp [regB, regI, upd, oE, oFE, oD, oL, oR, sw, ite_eq_right hs1]
      · simp [regB, regI, upd, oD, sw, ite_eq_right hs1]
      · simp only [regB, regI, upd]
        grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **Reading the end of a chord.** -/
theorem orgHead_irs {J : Merge.Junction} {N₂ : NF} {E : ℕ} (hI : IInv W c₀ c) (hK₀ : Consts c₀)
    (hctx : ChainCtx P W c (sw 21) J.right) (hNF : J.right.model.IsNF P.sheared N₂)
    (hNW : NFWithin c.nmem (c.nreg (sw 4)) E N₂) (hE : E ≤ c.nreg ALLOC)
    (hk : c.nreg oK < N₂.nChords) (hs : c.nreg oS ≤ 1)
    (hroom : c.nreg ALLOC + 11100 ≤ W) :
    IRS P W c₀ orgHead c 11100 (fun c' =>
      c'.nreg oH = (N₂.chord (c.nreg oK)).h ∧ c'.nreg oUp = (N₂.chord (c.nreg oK)).up ∧
      c'.nreg oDn = (N₂.chord (c.nreg oK)).dn ∧
      c'.nreg oD = (if c.nreg oS = 0 then 1 else 0) ∧
      c'.nreg oE = (endPos N₂ (c.nreg oK) (c.nreg oS)).edge ∧
      c'.nreg oC = nhgt J.right.model P.sheared (endPos N₂ (c.nreg oK) (c.nreg oS)) ∧
      c'.nreg oFE = (farEnd N₂ (c.nreg oK) (c.nreg oS)).edge ∧
      c'.nreg oFC = (farEnd N₂ (c.nreg oK) (c.nreg oS)).hgt ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → (r < sw 2202 ∨ sw 2217 < r) → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hK := hK₀.fix hI
  obtain_k0
  set k := c.nreg oK with hkdef
  set s := c.nreg oS with hsdef
  obtain ⟨hch, -⟩ := hNW.holds.2.2.2.2.2
  obtain ⟨b1, hb2, -⟩ := Restore.nf_bounds hNW
  obtain ⟨r0, r1, r2, r3⟩ := hch k hk
  have hhn := (regOf_spec hNF).2.2.2.2.2.1 k hk
  have_hQn
  have hPn : P.n ≤ W := by have := hctx.2.1; grind
  have hh : c.nmem (c.nmem (c.nreg (sw 4) + 3) + 5 * k) + 1 ≤ W := by
    omega
  -- the load block
  refine IRS.seq (K₂ := 11100 - orgLoad.length)
    (IRS.block orgLoad hI (auto orgLoad_ok c.nmem c.nreg)) ?_ |>.mono (by simp [orgLoad])
    fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' rfl
  obtain ⟨vH, vL, vR, vUp⟩ := orgLoad_val c.nmem c.nreg k1 k3
  set c₁ := { c with nreg := regB c.nmem orgLoad c.nreg } with hc₁
  have ko : agreesOn q c₁ c, (q < sw 2202 ∨ sw 2213 < q) :=
    fun q hq => auto orgLoad_other
  have c1S : c₁.nreg oS = s := by grind
  have c1K1 : c₁.nreg K1 = 1 := by grind
  -- the end position
  have hA := hNF.2.2.1 k hk
  have hpl : J.right.model.ProperPos P.sheared P.n (N₂.chord k).lpos :=
    ⟨hA.1.2.1, hA.1.2.2.1, by show (N₂.chord k).h + 1 ≤ P.n; omega⟩
  have hpr : J.right.model.ProperPos P.sheared P.n (N₂.chord k).rpos :=
    ⟨hA.2.2.1, hA.2.2.2.1, by grind [CRec.rpos]⟩
  obtain ⟨hbandE, -⟩ := endPos_band hNF hk s
  -- the selection
  refine IRS.seq (K₂ := 11100 - orgLoad.length - 5)
    (auto orgPick_irs) ?_ |>.mono
    (by simp [orgLoad]) fun _ h => h
  rintro c₂ hI₂ hA₂ hA₂' ⟨hm₂, vE, vFE, vD, k₂⟩
  have hl : orgLoad.length = 18 := rfl
  rw [c1S] at vE vFE vD
  have hE₂ : c₂.nreg oE = (endPos N₂ k s).edge := by
    rw [vE]; unfold endPos
    split_ifs
    · exact vL.trans r1
    · exact vR.trans r2
  have hFC₂ : c₂.nreg oFC = (N₂.chord k).h + 1 := by
    grind
  have hpos : (⟨c₂.nreg oE, c₂.nreg oC⟩ : WPos) = endPos N₂ k s := by
    rw [hE₂, show c₂.nreg oC = (N₂.chord k).h + 1 by
        grind]; unfold endPos; split_ifs <;> rfl
  refine (normS_irs (P := P) (C := J.right) hI₂ (hK₀.fix hI₂) (auto hctx.transport (by rw [(show ∀ q, q ≠ oE → q ≠ oFE → q ≠ oD → (q < sw 2202 ∨ sw 2213 < q) → c₂.nreg q = c.nreg q by grind) _ (by grind) (by grind)
        (by grind) (by grind)]))
    (by grind) (by unfold oNo oE oC sw; omega) (by
      rw [hE₂]; unfold endPos; split_ifs
      · exact hA.1.1
      · exact hA.2.1) (by rw [hpos]; unfold endPos; grind)
    (by grind) (by omega)).mono
    (by omega) ?_
  rintro c₃ ⟨vE₃, vC₃, k₃, hA₃⟩
  refine ⟨?_, ?_, ?_, ?_, by omega, by grind, ?_, ?_, ?_, by omega, ?_⟩
  · rw [auto k₃ oH (band_sw_not (by grind))]
    grind
  · rw [auto k₃ oUp (band_sw_not (by grind))]
    grind
  · rw [auto k₃ oDn (band_sw_not (by grind))]
    grind
  · rw [auto k₃ oD (band_sw_not (by grind)), vD]
  · rw [auto k₃ oFE (band_sw_not (by grind)), show c₂.nreg oFE = (farEnd N₂ k s).edge by
        rw [vFE]; unfold farEnd
        split_ifs
        · exact vR.trans r2
        · exact vL.trans r1]
  · rw [auto k₃ oFC (band_sw_not (by grind)), hFC₂]
    unfold farEnd; split_ifs <;> rfl
  · intro r hr hr2 hra
    rw [auto k₃ r, auto k₂ r]
    grind
  grind
