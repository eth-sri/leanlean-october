module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvKey2Fin

/-!
# The sweep (WP-D), stage 3: the next key (task K)

`keyProg`: the selection of the least candidate (`kqSel`); if there is one, the key and its flags
(`kqPre`), the skipping of the stops at the key (`skipS (skipS skip)`), the new label list
(`finLab`) and the log record (`writeLog`); otherwise `dF = 1`.

**`keyTask : KeyTask`** (cost `56000`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam

@[expose] public section

variable {r : ℕ}

/-- The steps after the selection, when there is a candidate. -/
def keyMain : Stmt := kqPre ;; skipS (skipS .skip) ;; finLab ;; writeLog

/-- **The next key.** -/
def keyProg : Stmt := kqSel ;; .ifLtN K0 kqF keyMain (block [.constN dF 1])

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

/-! ## Register sets -/

theorem selR_KR (h : SelR r) : KR r := by
  grind

theorem preR_KR (h : PreR r) : KR r := by
  grind

theorem skR_KR (h : SkR r) : KR r := by
  simp only [SkR, KStR, LblR, sP, kqSE, kqSH, kqO, kqA, kqX, kqV, kqY, kqN, kqL, sw] at h
  grind

section
variable (h : LblR kN kL r)
include h

theorem lbl_KR : KR r := by
  grind

theorem lbl_not :
    ¬ SelR r ∧ ¬ PreR r ∧ ¬ SkR r ∧ r ≠ kqX ∧ r ≠ kqY ∧ r ≠ lC ∧ 240000 ≤ r ∧ r < 250000 := by
  simp only [LblR, kN, kL, sw] at h
  simp only [SelR, OffR, PreR, SkR, KStR, LblR, kqF, kqE, kqH, kqO, kqSE, kqSH, kqX, kqV, kqY,
    kE, kH, dF, kqB, kqA, kqN, kqL, sP, lC, sw]
  omega

end

/-! ## The selection -/

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
include E hI

theorem sel_irs
    (hH : CandHyp P J c) (hroom : c.nreg ALLOC + 22100 ≤ W) :
    IRS P W c₀ kqSel c 22061 (fun d => SelInv P J c d True True) := by
  refine IRS.seq (K₂ := 22053) (auto selB_irs (J := J) hI E.hK) ?_
  rintro d hId - hA hS
  refine IRS.seq (K₂ := 11024) (auto selS_irs E.hK hH (E.ctxW' hId) (E.gw' hId)
    (kqGW_lt J)) ?_
  rintro d' hId' - hA' hS'
  exact auto selW_irs E.hK hH (E.ctxW' hId') (E.gw' hId') (kqGW_lt J)

/-! ## The next key -/

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 100000 in
/-- **The next key.** -/
theorem key_irs
    (hb : c.nreg bF = 1 → P.PosW J (c.nreg bE) (c.nreg bH))
    (hw : c.nreg wX = 0 → P.PosW J (c.nreg wE) (c.nreg wH))
    (hst : ∀ i, i < c.nreg sC → P.PosW J (stopE c i) (stopH c i))
    (hsort : ∀ i i', i ≤ i' → i' < c.nreg sC →
      P.offK J (stopE c i) (stopH c i) ≤ P.offK J (stopE c i') (stopH c i'))
    (htwo : ∀ i, i + 2 < c.nreg sC →
      P.offK J (stopE c i) (stopH c i) < P.offK J (stopE c (i + 2)) (stopH c (i + 2)))
    (hsPC : c.nreg sP ≤ c.nreg sC) (hkN : c.nreg kN ≤ 4) (hbN : c.nreg bN ≤ 4)
    (hsB : c.nreg sB + 5 * c.nreg sC ≤ c.nreg ALLOC) (haB : c.nreg aB + 5 * c.nreg sC ≤ c.nreg ALLOC)
    (hlB : c₀.nreg ALLOC ≤ c.nreg lB) (hlC : c.nreg lB + 7 * (c.nreg lC + 1) ≤ c.nreg ALLOC)
    (hroom : c.nreg ALLOC + 56000 ≤ W) :
    IRS P W c₀ keyProg c 56000 (KeyOut P J c) := by
  have hH : CandHyp P J c := ⟨hb, hw, hst, hsB⟩
  refine (IRS.seq (K₂ := 33461) (auto sel_irs) ?_).mono (by norm_num)
    fun _ h => h
  rintro d₁ hI₁ hA₁ hA₁' ⟨frS, hF, hFiff, hFmin⟩
  have nS : ∀ r, (r = bF ∨ r = bE ∨ r = bH ∨ r = bN ∨ r = sP ∨ r = sC ∨ r = sB ∨ r = aB ∨
      r = lB ∨ r = lC ∨ r = kN ∨ r = dF) → ¬ SelR r ∧ 240000 ≤ r ∧ r < 250000 := by
    intro r hr
    simp only [bF, bE, bH, bN, sP, sC, sB, aB, lB, lC, kN, dF, sw] at hr
    simp only [SelR, OffR, kqF, kqE, kqH, kqO, kqSE, kqSH, kqX, sw]
    omega
  have e1 : agreesOn r d₁ c, (r = bF ∨ r = bE ∨ r = bH ∨ r = bN ∨ r = sP ∨ r = sC ∨ r = sB ∨ r = aB ∨
      r = lB ∨ r = lC ∨ r = kN ∨ r = dF) :=
    fun r hr => auto (fun r h1 h2 => frS.kkeep h1 h2) r _ (nS r hr).2
  by_cases hc : d₁.nreg K0 < d₁.nreg kqF
  · -- a candidate exists
    have hF1 : d₁.nreg kqF = 1 := by omega
    obtain ⟨hCK, -⟩ := hFmin hF1
    have hpk := candK_posW hH hCK
    refine IRS.mono (K := 33459 + 2) (IRS.ifT hc ?_) (by norm_num) fun _ h => h
    unfold keyMain
    refine IRS.seq (K₁ := 11030) (K₂ := 22429) (auto pre_irs) ?_
    rintro d₀ hI₀ hA₀ hA₀' ⟨frP, eKE, eKH, eDF, eKA, hB1, hBiff, hBlab, hBlab0⟩
    have e0 : agreesOn r d₀ c, (r = bF ∨ r = bE ∨ r = bH ∨ r = bN ∨ r = sP ∨ r = sC ∨ r = sB ∨ r = aB ∨
        r = lB ∨ r = lC ∨ r = kN) := fun r hr =>
      (frP.kkeep ((show ∀ r, (r = bF ∨ r = bE ∨ r = bH ∨ r = bN ∨ r = sP ∨ r = sC ∨ r = sB ∨ r = aB ∨
        r = lB ∨ r = lC ∨ r = kN) → ¬ PreR r by
        intro r hr
        simp only [bF, bE, bH, bN, sP, sC, sB, aB, lB, lC, kN, sw] at hr
        simp only [PreR, LblR, kE, kH, dF, kqB, kqA, kqO, kqN, kqL, sw]
        omega) r hr) (nS r (by grind)).2).trans
        (by grind)
    have hS : SkCtx P J c d₀ :=
      { hsP := by grind, hsC := by grind, hsB := by grind,
        haB := by grind, hA := frS.2.1.trans frP.2.1,
        hm := fun x hx => (frP.2.2 x (lt_of_lt_of_le hx frS.2.1)).trans (frS.2.2 x hx),
        hpk := by grind,
        hmin := by grind,
        hps := hst, hsort := hsort, htwo := htwo, hsBA := hsB, haBA := haB }
    refine IRS.seq (K₁ := 22400) (K₂ := 29) (auto skip2_irs E hS hI₀ (skInv_zero hS hsPC (by
        by_cases h : d₀.nreg kqB = 1
        all_goals grind) eKA)) ?_
    rintro d₅ hI₅ hA₅ hA₅' ⟨j, ⟨frK, hsP5, hjC, hj2, hoff, hN5, hlb5, hA5, hAiff5⟩, hnext⟩
    have nK : ∀ r, (r = kE ∨ r = kH ∨ r = dF ∨ r = kqB ∨ r = lB ∨ r = lC ∨ r = kN) →
        ¬ SkR r ∧ 240000 ≤ r ∧ r < 250000 := by
      intro r hr
      simp only [kE, kH, dF, kqB, lB, lC, kN, sw] at hr
      simp only [SkR, KStR, LblR, sP, kqSE, kqSH, kqO, kqA, kqX, kqV, kqY, kqN, kqL, sw]
      omega
    have e5 : agreesOn r d₅ d₀, (r = kE ∨ r = kH ∨ r = dF ∨ r = kqB ∨ r = lB ∨ r = lC ∨ r = kN) := fun r hr => frK.kkeep (nK r hr).1 (nK r hr).2
    refine IRS.seq (K₁ := 9) (K₂ := 20) (auto fin_irs hI₅ E.hK) ?_
    rintro d₆ hI₆ hA₆ hA₆' ⟨f1, f2, f3, f4⟩
    have eLB6 : d₆.nreg lB = c.nreg lB := by
      rw [f1 lB (by simp only [LblR, lB, kN, kL, sw]; omega), e5 lB (by simp), e0 lB (by simp)]
    have eLC6 : d₆.nreg lC = c.nreg lC := by
      rw [f1 lC (by simp only [LblR, lC, kN, kL, sw]; omega), e5 lC (by simp), e0 lC (by simp)]
    refine (writeLog_irs hI₆ E.hK (by omega) (by omega)).mono
      le_rfl ?_
    rintro c' ⟨w1, w2, w3, w4, w5, w6, w7⟩
    rw [eLB6, eLC6] at w3 w4 w5 w6 w7
    -- registers of `c'`
    have g6 : agreesOn r c' d₅, r ≠ kqX → r ≠ kqY → r ≠ lC → ¬ LblR kN kL r :=
      by grind
    have nW : ∀ r, (r = kE ∨ r = kH ∨ r = dF ∨ r = kqB ∨ r = sP) →
        r ≠ kqX ∧ r ≠ kqY ∧ r ≠ lC ∧ ¬ LblR kN kL r := by
      intro r hr
      simp only [kE, kH, dF, kqB, sP, sw] at hr
      simp only [LblR, kqX, kqY, lC, kN, kL, sw]
      omega
    have g : agreesOn r c' d₅, (r = kE ∨ r = kH ∨ r = dF ∨ r = kqB ∨ r = sP) :=
      fun r hr => auto g6 r _ _ _ (nW r hr).2.2.2
    have cKE : c'.nreg kE = d₀.nreg kE := (g kE (by simp)).trans (e5 kE (by simp))
    have cKH : c'.nreg kH = d₀.nreg kH := (g kH (by simp)).trans (e5 kH (by simp))
    have cSP : c'.nreg sP = c.nreg sP + j := (g sP (by simp)).trans hsP5
    have ok : P.offK J (c'.nreg kE) (c'.nreg kH) = P.offK J (d₁.nreg kqE) (d₁.nreg kqH) := by
      grind
    have hCa : (d₅.nreg kqA = 1) ↔ ∃ i, c.nreg sP ≤ i ∧ i < c'.nreg sP ∧
        c.nmem (c.nreg aB + 5 * i) = 1 := by rw [cSP]; omega
    refine ⟨fun r hb hr hra => ?_, ?_, by grind, fun _ => ?_⟩
    · obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := (show ∀ r, ¬ KR r → r ≠ kqX ∧ r ≠ kqY ∧ r ≠ lC ∧ ¬ LblR kN kL r ∧ ¬ SkR r ∧
        ¬ PreR r ∧ ¬ SelR r by
          intro r hr
          refine ⟨fun h => hr ?_, fun h => hr ?_, fun h => hr ?_, fun h => hr (lbl_KR h),
            fun h => hr (skR_KR h), fun h => hr (preR_KR h), fun h => hr (selR_KR h)⟩ <;>
            subst h <;> simp only [KR, kqX, kqY, lC, kE, kH, kN, kL, sP, dF, sw] <;> norm_num) r hr
      rw [auto g6 r, auto frK.1 r, auto frP.1 r, auto frS.1 r]
    · rw [w2 ALLOC (by kqr) (by kqr) (by kqr)]; omega
    -- the candidate case
    have hlbK : agreesOn r d₅ c, LblR kN kL r := fun r hr => by
      obtain ⟨n1, n2, n3, -, -, -, n7⟩ := lbl_not hr
      rw [auto frK.kkeep, auto frP.kkeep, auto frS.kkeep]
    have hlbC : agreesOn r c' d₆, LblR kN kL r := fun r hr => by
      obtain ⟨-, -, -, n4, n5, n6, -⟩ := lbl_not hr
      exact auto w2 r
    have hmemC : sameBelow (c.nreg ALLOC) d₆.nmem c.nmem := fun x hx => by
      rw [f2, auto frK.2.2 x,
        frP.2.2 x (lt_of_lt_of_le hx frS.2.1), frS.2.2 x hx]
    refine ⟨((g dF (by simp)).trans (e5 dF (by simp))).trans eDF, by rw [cKE, cKH, eKE, eKH]; exact hCK, by grind,
      by grind, by grind,
      by omega, by omega, fun i h1 h2 => ?_, fun h => ?_, by
        rw [hlbC kN (Or.inl rfl)]
        by_cases hC : d₅.nreg kqB = 1 ∨ d₅.nreg kqA = 1
        · grind
        · rw [f4 hC kN, hlbK kN (Or.inl rfl)]; omega,
      fun hC => ?_, fun hC => ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cSP] at h2; rw [hoff i h1 h2, cKE, cKH]
    · grind
    · rw [kqLblOf_eq hlbC, (auto f3).1, hlb5, show d₀.lblOf kqN kqL = if c.nreg bF = 1 ∧
        P.offK J (c.nreg bE) (c.nreg bH) = P.offK J (c'.nreg kE) (c'.nreg kH)
        then c.lblOf bN bL else [] by
          split_ifs with h
          · rw [(hBlab ((e5 kqB (by simp)) ▸ (show (d₅.nreg kqB = 1) ↔ (c.nreg bF = 1 ∧
        P.offK J (c.nreg bE) (c.nreg bH) = P.offK J (c'.nreg kE) (c'.nreg kH)) by
                rw [e5 kqB (by simp), hBiff, ok, e1 bF (by simp), e1 bE (by simp), e1 bH (by simp)]).2 h)).2, (fun d d' X h hX => kqLblOf_eq fun q hq =>
                h.kkeep (hX q hq) (by simp only [LblR, bN, bL, sw] at hq ⊢; omega)) c d₁ SelR frS fun r hr => by
              simp only [LblR, bN, bL, sw] at hr
              simp only [SelR, OffR, kqF, kqE, kqH, kqO, kqSE, kqSH, kqX, sw]; omega]
          grind, cSP, Nat.add_sub_cancel_left]
    · have hC' : ¬ (d₅.nreg kqB = 1 ∨ d₅.nreg kqA = 1) := by
        rintro (h | h)
        · grind
        · exact hC (Or.inr (hCa.1 h))
      refine ⟨?_, ?_⟩
      · rw [kqLblOf_eq hlbC, kqLblOf_eq fun r _ => f4 hC' r, kqLblOf_eq hlbK]
      · rw [hlbC kN (Or.inl rfl), f4 hC' kN, hlbK kN (Or.inl rfl)]
    · rw [w3, w2 kE (by kqr) (by kqr) (by kqr)]
    · rw [w4, w2 kH (by kqr) (by kqr) (by kqr)]
    · rw [w5, w2 kN (by kqr) (by kqr) (by kqr)]
    · intro i hi
      rw [w6 i hi, w2 (kL + i) (by unfold kL kqX sw; omega) (by unfold kL kqY sw; omega)
        (by unfold kL lC sw; omega)]
    · intro x hx hx'
      rw [w7 x hx', hmemC x hx]
  · -- no candidate
    have hF0 : d₁.nreg kqF ≠ 1 := by rw [(E.hK.fix hI₁).1] at hc; omega
    refine IRS.mono (K := 1 + 2) (IRS.ifF hc (IRS.block [.constN dF 1] hI₁
      ⟨⟨auto iscr_sw', by omega⟩, trivial⟩)) (by norm_num) ?_
    rintro c' hc'
    have v2 : keeps c' d₁ [dF] := fun r hr => by
      rw [hc']; simp [regB, regI, upd, hr]
    refine ⟨fun r hb hr hra => ?_, by grind,
      fun _ => ⟨by rw [hc']; simp [regB, regI], by grind,
        fun x hx => by rw [show c'.nmem = d₁.nmem by grind]; exact frS.2.2 x hx⟩, by grind⟩
    rw [auto v2 r]
    exact frS.1 r hb (fun h => hr (selR_KR h)) hra

end

/-- **Task K: the next key.** -/
theorem keyTask : KeyTask :=
  ⟨keyProg, 56000, fun _ _ _ _ _ _ _ _ _ _ _ _ E hI _ hb hw hst hsort htwo hsPC hkN hbN hsB haB hlB hlC
    hroom => key_irs E hI hb hw hst hsort htwo hsPC hkN hbN hsB haB hlB hlC hroom⟩
