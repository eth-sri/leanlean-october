module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopFin7A

/-!
# The sweep (WP-D), stage 2: the emission of the raw records

**`slfEmits_spec : SlfEmitsSpec`**: the raw records of the attachments `A₀` (code `dc = b`) and
`A₁` (code `dc = 1 - b`) on the `C₁` part are emitted and valid (`orig_attach`), and every
attachment of the stop chord on the `C₁` part is one of them (`attach_two`).
-/

namespace Chazelle.Core.SweepEv

open Set SweepIo SweepRam Sweep SweepStop

@[expose] public section

set_option maxHeartbeats 4000000 in
theorem slfEmits_spec : SlfEmitsSpec := by
  intro sh Bs F X Ok P W c₀ c J N₁ N₂ E hI hD arr0 pw0 arr1 pw1 bit0 bit1 hax hR0 hR1 hroom
  set kind := c.nreg oKd with hkind
  set k := c.nreg oKk with hkk
  set b := c.nreg oB with hbb
  set e := J.stopSet P.sheared N₂ kind k b with he
  obtain ⟨i1, i2, -⟩ := orig_attach E.hP E.hNF₂ hD
  obtain ⟨A0, pt0⟩ := auto i1
  obtain ⟨A1, pt1⟩ := auto i2
  have hK := E.hK.fix hI
  have hX : ∀ r, r = oF0 + 1 ∨ r = oF0 + 2 ∨ r = oB ∨ r = a1F + 1 ∨ r = a1F + 2 ∨ r = slfDc →
      r ≠ slfX := by
    grind
  -- 1. the reversed code
  refine (IRS.seq (K₁ := 1) (K₂ := 37 + 37) (IRS.block [.subN slfDc K1 oB] hI
    ⟨auto iscr_sw, trivial⟩) ?_).mono
    (by norm_num) fun _ h => h
  rintro c₁ hI₁ - - rfl
  set c₁ := { c with nreg := regB c.nmem [.subN slfDc K1 oB] c.nreg } with hc₁
  have v1 : c₁.nreg slfDc = 1 - b := by simp [hc₁, regB, regI, upd, hK.2.1, hbb]
  have k1 : keeps c₁ c [slfDc] := fun q hq => by
    simp [hc₁, regB, regI, upd, hq]
  have rr1 : agreesOn q c₁ c, (sw 4000 ≤ q ∧ q ≤ sw 4066) ∨ q = K0 ∨ q = K1 ∨ q = ALLOC := by grind
  have c1RB : c₁.nreg gRB = c.nreg gRB := by grind
  have c1RC : c₁.nreg gRC = c.nreg gRC := by grind
  have c1O : c₁.nreg slfO = c.nreg slfO := by grind
  -- 2. the record of `A₀`
  refine IRS.seq (auto slfMaybe_irs _
    _ _ hI₁
    (by exact hK.1) (by exact hK.2.1)
    _ _
    (by exact bit0.1)) ?_
  rintro c₂ hI₂ - - ⟨g2, w2, m2, r2⟩
  simp only [c1O, c1RC, c1RB] at g2 w2 m2
  have c2r : keeps c₂ c [slfX, gRC, slfDc] :=
    by grind
  have c2RB : c₂.nreg gRB = c.nreg gRB :=
    auto c2r
  have c2O4 : c₂.nreg (slfO + 4) = c.nreg (slfO + 4) :=
    auto c2r
  have hgrc2 : c₂.nreg gRC ≤ c.nreg gRC + 1 := by grind
  -- 3. the record of `A₁`
  refine (slfMaybe_irs (by grind)
    (by grind) (by grind) hI₂
    (by rwd [c2r]; exact hK.1)
    (by rwd [c2r]; exact hK.2.1)
    (by omega) (by omega)
    (by rw [c2O4]; exact bit1.1)).mono (by norm_num) ?_
  rintro c' ⟨g3, w3, m3, r3⟩
  simp only [c2O4, c2RB] at g3 w3 m3
  -- the facts
  set t₀ := J.whole.model.param P.sheared ⟨c.nreg (oF0 + 1), c.nreg (oF0 + 2)⟩ with ht₀
  set t₁ := J.whole.model.param P.sheared ⟨c.nreg (a1F + 1), c.nreg (a1F + 2)⟩ with ht₁
  have hE0 : c.nreg slfO ≠ 1 → (Lst J) ≤ J.oW (c.nreg (oF0 + 1) + t₀) := fun h => by
    have := bit0.2; unfold slfOff at this; grind
  have hE1 : c.nreg (slfO + 4) ≠ 1 → (Lst J) ≤ J.oW (c.nreg (a1F + 1) + t₁) := fun h => by
    have := bit1.2; unfold slfOff at this; grind
  have hN0 : c.nreg slfO = 1 → J.oW (c.nreg (oF0 + 1) + t₀) < Lst J := fun h => by
    have := bit0.2; unfold slfOff at this; grind
  have hN1 : c.nreg (slfO + 4) = 1 → J.oW (c.nreg (a1F + 1) + t₁) < Lst J := fun h => by
    have := bit1.2; unfold slfOff at this; grind
  -- the record of `A₀` in `c'`
  have rec0 : c.nreg slfO ≠ 1 → RawV P J N₂ c'.nmem (c.nreg gRB) (c.nreg gRC) ∧
      rawRec c'.nmem (c.nreg gRB) (c.nreg gRC) =
        (c.nreg (oF0 + 1), c.nreg (oF0 + 2), kind, k, b) := by
    intro h
    obtain ⟨q1, q2, q3⟩ := slfRec_words (w2 h)
    have hc' := auto slfRec_congr (m := c₂.nmem) (m' := c'.nmem) (RB := c.nreg gRB) (j := c.nreg gRC)
    rw [← hc'.1] at q1
    rw [← hc'.2.1] at q2
    rw [← hc'.2.2] at q3
    have g : agreesOn q c₁ c, (q = oF0 + 1 ∨ q = oF0 + 2 ∨ q = oKd ∨ q = oKk ∨ q = oB ∨ q = slfA ∨ q = slfN ∨
        q = slfL0 ∨ q = slfL1 ∨ q = oPar) := by
      grind
    rwd [g (oF0 + 1) (by simp), g (oF0 + 2) (by simp), g, g,
      g] at q1
    rwd [g] at q2
    refine ⟨auto slfRawV hD hD.ok.2.1 A0 pt0 (hE0 h) pw0 (hax ⟨_, _, A0, hE0 h⟩), q1⟩
  -- the record of `A₁` in `c'`
  have rec1 : c.nreg (slfO + 4) ≠ 1 → RawV P J N₂ c'.nmem (c.nreg gRB) (c₂.nreg gRC) ∧
      rawRec c'.nmem (c.nreg gRB) (c₂.nreg gRC) =
        (c.nreg (a1F + 1), c.nreg (a1F + 2), kind, k, b) := by
    intro h
    obtain ⟨q1, q2, q3⟩ := slfRec_words (w3 h)
    have e2 : c₂.nreg (a1F + 2) = c.nreg (a1F + 2) :=
      by grind
    have g : agreesOn q c₂ c, (q = oKd ∨ q = oKk ∨ q = oB ∨ q = slfA ∨ q = slfN ∨ q = slfL0 ∨ q = slfL1 ∨
        q = oPar) := by
      intro q hq
      exact auto c2r q
    rw [show c₂.nreg (a1F + 1) = c.nreg (a1F + 1) by grind, e2, g oKd (by simp), g oKk (by simp), g oB (by simp)] at q1
    rw [show c₂.nreg slfDc = 1 - b by
        grind] at q2
    rw [g slfA (by simp), g slfN (by simp), g slfL0 (by simp), g slfL1 (by simp),
      g oPar (by simp)] at q3
    refine ⟨auto slfRawV hD _ A1 pt1 (hE1 h) pw1 (hax ⟨_, _, A1, hE1 h⟩),
      q1⟩
  -- the post
  refine ⟨by omega, by rw [g3, g2]; split_ifs <;> omega, fun i hi1 hi2 => ?_,
    fun _ p t hA hL => ?_, fun a ha hs => ?_, ?_, fun r hr hS hrA => ?_⟩
  · -- validity
    by_cases hlt : i < c₂.nreg gRC
    · grind
    · have hi : i = c₂.nreg gRC := by grind
      grind
  · -- completeness
    rcases auto attach_two E.hP E.hNF₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · grind
    · refine ⟨c₂.nreg gRC, by omega, by grind, ?_, ?_, ?_⟩
      all_goals grind
  · -- memory
    grind
  · -- the allocator
    rwd [r3,
      c2r]
  · -- the registers
    grind
