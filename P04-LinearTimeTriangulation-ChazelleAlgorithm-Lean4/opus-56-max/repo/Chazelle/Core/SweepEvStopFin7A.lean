module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopFin7S

/-!
# The sweep (WP-D), stage 2: the emission of the raw records (helpers)

* `slfRec_words`: the raw record of the words `slfWords pe ph dc` of a configuration;
* `slfRawV`: a raw record of an attachment of the stop chord on the `C₁` part is valid (`RawV`).
-/

namespace Chazelle.Core.SweepEv

open Set Programs SweepIo Sweep SweepStop

@[expose] public section

variable {m m' : ℕ → ℕ} {RB j pe ph dc kind k b d p h bitr : ℕ} {cc c : Config}

variable {P : Polygon} {J : Merge.Junction} {N : NF}

/-- **The raw record of the emitted words.** -/
theorem slfRec_words
    (hw : ∀ i, i < 11 → m (RB + 11 * j + i) = cc.nreg ((slfWords pe ph dc).getD i 0)) :
    rawRec m RB j = (cc.nreg pe, cc.nreg ph, cc.nreg oKd, cc.nreg oKk, cc.nreg oB) ∧
      rawDc m RB j = cc.nreg dc ∧
      rawAux m RB j = (cc.nreg slfA, cc.nreg slfN, cc.nreg slfL0, cc.nreg slfL1, cc.nreg oPar) := by
  have w := hw
  have w0 := auto w 0
  have w1 := auto w 1
  have w2 := auto w 2
  have w3 := auto w 3
  have w4 := auto w 4
  have w5 := auto w 5
  have w6 := auto w 6
  have w7 := auto w 7
  have w8 := auto w 8
  have w9 := auto w 9
  have w10 := auto w 10
  simp only [slfWords, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at w0 w1 w2 w3
  simp only [slfWords, List.getD_cons_zero, List.getD_cons_succ] at w4 w5 w6 w7
  simp only [slfWords, List.getD_cons_zero, List.getD_cons_succ] at w8 w9 w10
  grind [rawAux, rawDc, rawRec]

/-- **A valid raw record.** -/
theorem slfRawV (hD : OrgD P J N kind k b) (hd : d ≤ 1)
    (hA : J.whole.model.W.SideAttach (J.stopSet P.sheared N kind k b) p
      (J.whole.model.param P.sheared ⟨p, h⟩))
    (hpt : J.whole.model.W.sidePt p (J.whole.model.param P.sheared ⟨p, h⟩) =
      (if d = 1 then Merge.lend (J.stopSet P.sheared N kind k b)
        else Merge.rend (J.stopSet P.sheared N kind k b)))
    (hL : (Lst J) ≤ J.oW (p + J.whole.model.param P.sheared ⟨p, h⟩))
    (hpw : P.PosW J p h) {x : ℕ × ℕ × ℕ × ℕ × ℕ}
    (hax : AuxOK P J N (J.stopSet P.sheared N kind k b) x)
    (hr : rawRec m RB j = (p, h, kind, k, b)) (hdc : rawDc m RB j = d) (hx : rawAux m RB j = x) :
    RawV P J N m RB j := by
  unfold RawV
  rw [hr, hdc, hx]
  exact ⟨⟨hD.ok, hD.free, hA, hL, hd, hpt⟩, hpw, hax⟩

/-- The raw record only reads its eleven words. -/
theorem slfRec_congr
    (h : ∀ i, i < 11 → m' (RB + 11 * j + i) = m (RB + 11 * j + i)) :
    rawRec m' RB j = rawRec m RB j ∧ rawDc m' RB j = rawDc m RB j ∧
      rawAux m' RB j = rawAux m RB j := by
  have h0 := auto h 0
  grind [rawAux, rawDc, rawRec]

variable {W : ℕ} {c₀ : Config}

/-- **A conditional emission**: skipped when the bit is set. -/
theorem slfMaybe_irs (hpe : pe ≠ slfX) (hph : ph ≠ slfX) (hdc : dc ≠ slfX)
 (hI : IInv W c₀ c) (hk0 : c.nreg K0 = 0) (hk1 : c.nreg K1 = 1)
    (hA : c₀.nreg ALLOC ≤ c.nreg gRB) (hW : c.nreg gRB + 11 * (c.nreg gRC + 1) ≤ W)
    (hb : c.nreg bitr ≤ 1) :
    IRS P W c₀ (.ifLtN K0 bitr .skip (slfEmit pe ph dc)) c 37 (fun c' =>
      c'.nreg gRC = c.nreg gRC + (if c.nreg bitr = 1 then 0 else 1) ∧
      (c.nreg bitr ≠ 1 → ∀ i, i < 11 → c'.nmem (c.nreg gRB + 11 * c.nreg gRC + i) =
        c.nreg ((slfWords pe ph dc).getD i 0)) ∧
      (∀ a, (a < c.nreg gRB + 11 * c.nreg gRC ∨ c.nreg gRB + 11 * c.nreg gRC + 11 ≤ a) →
        c'.nmem a = c.nmem a) ∧
      keeps c' c [slfX, gRC]) := by
  refine_ite
  · refine auto IRS.skip
  · refine (slfEmit_irs hpe hph hdc hI hk1 hA hW).mono (by norm_num) ?_
    grind
