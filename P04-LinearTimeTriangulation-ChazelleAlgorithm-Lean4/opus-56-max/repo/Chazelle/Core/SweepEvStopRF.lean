module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopRE

/-!
# The sweep (WP-D), stage 2: the per-origin step (RAM, composition)

`orgProg m2 m1 fin sh`: `stLoad`; for an admissible code `stA`; for a free direction the candidate
of `C₂` (`M2Task`), the candidate of `C₁` (`M1Task`), the far end and its attachment (`stWin`),
and the finish (`FinTask`).

**`orgTask_of' : M2Task → M1Task → FinTask → OrgTask`**.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepRam Sweep SweepStop
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {c' c₁ : Config} {r kind k b : ℕ} {N : NF}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- **The per-origin step.** -/
def orgProg (m2 m1 : Stmt → Stmt) (fin : Stmt) (sh : Stmt) : Stmt :=
  stLoad ;; .ifLtN K0 oAd (stA ;; .ifLtN K0 oF0
    (m2 sh ;; m1 sh ;; stWin ;; fin) .skip) .skip

/-- A register outside the frame of a step is kept. -/
theorem EFr.keep {X : ℕ → Prop} {c : Config} (h : EFr X c c') (h1 : 240000 ≤ r)
    (h2 : r < 250000) (hX : ¬ X r) (hA : r ≠ ALLOC) : c'.nreg r = c.nreg r :=
  h.1 r (not_oracle_sw h1 h2) hX hA

/-- **`OrgOut` lifts** over a prefix keeping the raw array, the memory and the registers outside
`SOrgR`. -/
theorem OrgOut.lift {J : Merge.Junction}
    (h : OrgOut P J N kind k b c₁ c') (hC : c₁.nreg gRC = c.nreg gRC)
    (hB : c₁.nreg gRB = c.nreg gRB) (hA : c.nreg ALLOC ≤ c₁.nreg ALLOC)
    (hm : sameBelow (c.nreg ALLOC) c₁.nmem c.nmem)
    (hr : agreesOn r c₁ c, bandOf r ∉ oracleBands → ¬ SOrgR r → r ≠ ALLOC) :
    OrgOut P J N kind k b c c' := by
  obtain ⟨o1⟩ := h
  grind [OrgOut]

/-- **`OrgOut` without records**: for a code that is not admissible or not free. -/
theorem OrgOut.none {J : Merge.Junction}
    (hD : ¬ OrgD P J N kind k b) (hC : c'.nreg gRC = c.nreg gRC)
    (hA : c.nreg ALLOC ≤ c'.nreg ALLOC) (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem)
    (hr : agreesOn r c' c, bandOf r ∉ oracleBands → ¬ SOrgR r → r ≠ ALLOC) :
    OrgOut P J N kind k b c c' := by
  grind [OrgOut]

/-! ## The specifications of the pieces -/

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

/-- The body of `M2Task`. -/
def M2Spec (m2 : Stmt → Stmt) (κ : ℕ → ℕ) : Prop :=
  M2On m2 κ

/-- The body of `M1Task`. -/
def M1Spec (m1 : Stmt → Stmt) (κ : ℕ → ℕ) : Prop :=
  M1On m1 κ

/-- The body of `FinTask`. -/
def FinSpec (fin : Stmt) (κ : ℕ → ℕ) : Prop :=
  FinOn fin κ

/-! ## The main path -/

set_option maxHeartbeats 2000000 in
/-- **The main path** of the per-origin step: the candidates, the far end, the finish. -/
theorem orgMain_irs {m2 m1 : Stmt → Stmt} {fin : Stmt} {κ2 κ1 κF : ℕ → ℕ}
    (H2 : M2Spec m2 κ2) (H1 : M1Spec m1 κ1) (HF : FinSpec fin κF)
    (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (hM : MCtx P W J.right N₂ (c₀.nreg TBR) gMD2 gCD2 (sw 4) c)
    (hD : OrgD P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB))
    (hpos : OrgPos P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB) (c.nreg oPE) (c.nreg oPH))
    (hNB : c.nreg oNB = 1 - c.nreg oB)
    (hA0 : c.nreg (oF0 + 1) < J.whole.model.W.n ∧
      J.whole.model.ProperPos P.sheared P.n ⟨c.nreg (oF0 + 1), c.nreg (oF0 + 2)⟩ ∧
      Arrival J.whole.model.W (J.stOrig P.sheared N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB))
        (-dirOf (c.nreg oB)) (c.nreg (oF0 + 1))
        (J.whole.model.param P.sheared ⟨c.nreg (oF0 + 1), c.nreg (oF0 + 2)⟩))
    (hR0 : c₀.nreg ALLOC ≤ c.nreg gRB) (hR1 : c.nreg gRB + 11 * (c.nreg gRC + 2) ≤ c.nreg ALLOC)
    (hroom : c.nreg ALLOC + (κ2 (c₀.nreg (sw 6)) * (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1) +
      (κ1 (c₀.nreg (sw 6)) * (if c.nreg oKd = 1 then 1 else N₁.nChords + N₂.nChords + 1) *
        (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1) + (35600 + κF (c₀.nreg (sw 6)) *
        (if c.nreg oKd = 1 then 1 else N₁.nChords + N₂.nChords + 1) *
        (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1)))) ≤ W) :
    IRS P W c₀ (m2 sh ;; m1 sh ;; stWin ;; fin) c
      (κ2 (c₀.nreg (sw 6)) * (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1) +
      (κ1 (c₀.nreg (sw 6)) * (if c.nreg oKd = 1 then 1 else N₁.nChords + N₂.nChords + 1) *
        (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1) + (35600 + κF (c₀.nreg (sw 6)) *
        (if c.nreg oKd = 1 then 1 else N₁.nChords + N₂.nChords + 1) *
        (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1))))
      (OrgOut P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB) c) := by
  set kind := c.nreg oKd with hkind
  set k := c.nreg oKk with hk
  set b := c.nreg oB with hb
  set a := J.stOrig P.sheared N₂ kind k b with ha
  obtain ⟨-, ha2, -⟩ := stOrig_facts E.hP E.hNF₂ hD.ok
  -- 1. the candidate of `C₂`
  refine IRS.seq (auto H2 sh Bs F X Ok P W c₀ c J N₁ N₂) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨⟨r2, par2⟩, fr2⟩
  have e2 : agreesOn r c₂ c, 240000 ≤ r → r < 250000 → ¬ M2R r → r ≠ ALLOC :=
    fun r h1 h2 h3 h4 => auto fr2.keep
  have c2Kd : c₂.nreg oKd = kind := by grind
  refine IRS.seq ((auto H1 sh Bs F X Ok P W c₀ c₂ J N₁ N₂ E hI₂ _ _ (by rw [c2Kd]; omega)).mono
    (by rw [c2Kd]) fun _ h => h) ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨r1, fr3⟩
  rw [c2Kd, show c₂.nreg oKk = k by grind, show c₂.nreg oB = b by grind] at r1
  have e3 : agreesOn r c₃ c₂, 240000 ≤ r → r < 250000 → ¬ M1R r → r ≠ ALLOC :=
    fun r h1 h2 h3 h4 => auto fr3.keep
  have n3 : agreesOn r c₃ c₂, (sw 4010 ≤ r ∧ r ≤ sw 4026) ∨ (sw 4040 ≤ r ∧ r ≤ sw 4046) := fun r h =>
    auto e3 r _ _ (by unfold M1R sw at *; omega)
  refine IRS.seq (auto stWin_irs E hI₃ hD _ _ r1 (r2.transport fun i hi => n3 _ (Or.inr ⟨by grind, by grind⟩))) ?_
  rintro c₄ hI₄ hA₄ hA₄' ⟨w1, w2, w3, fr4⟩
  have e4 : agreesOn r c₄ c₃, 240000 ≤ r → r < 250000 → ¬ WinR r → r ≠ ALLOC :=
    fun r h1 h2 h3 h4 => auto fr4.keep
  have n4 : agreesOn r c₄ c, sw 4000 ≤ r → r ≤ sw 4023 := by
    intro r h1 h2
    rw [auto e4 r,
      auto e3 r,
      auto e2 r]
  have c4Kd : c₄.nreg oKd = kind := by grind
  have c4Kk : c₄.nreg oKk = k := auto n4
  have c4B : c₄.nreg oB = b := auto n4
  have c4RB : c₄.nreg gRB = c.nreg gRB := by grind
  have c4RC : c₄.nreg gRC = c.nreg gRC := auto n4
  have hpre : FinPre P J N₂ (c₄.nreg oKd) (c₄.nreg oKk) (c₄.nreg oB) c₄ := by
    rw [c4Kd, c4Kk, c4B]
    have f1 : c₄.nreg (oF0 + 1) = c.nreg (oF0 + 1) :=
      auto n4
    have f2 : c₄.nreg (oF0 + 2) = c.nreg (oF0 + 2) :=
      auto n4
    refine ⟨by omega, by grind, by grind,
      w1, w2, w3, fun hk1 => ?_⟩
    have p1 : c₄.nreg pE2 = c₂.nreg pE2 := by
      rw [auto e4,
        auto e3]
    rw [p1, show c₄.nreg pH2 = c₂.nreg pH2 by
        rw [auto e4,
          auto e3]]
    exact par2 hk1 (free_right hD.free ha2)
  refine (auto HF sh Bs F X Ok P W c₀ c₄ J N₁ N₂ E hI₄ _ hpre _
    _ (by rw [c4Kd]; omega)).mono (by rw [c4Kd]) ?_
  intro c' hout
  rw [c4Kd, c4Kk, c4B] at hout
  refine OrgOut.lift hout c4RC c4RB (by omega) (fun x hx => ?_) fun r h1 h2 h3 => ?_
  · rwd [fr4.2.2, fr3.2.2, fr2.2.2 x hx]
  · have h2' : ¬ ((sw 700 ≤ r ∧ r < sw 2200) ∨ r = gRC ∨ (sw 3000 ≤ r ∧ r < sw 4000) ∨
      (sw 4010 ≤ r ∧ r < sw 4200) ∨ (sw 5000 ≤ r ∧ r < sw 6000)) := h2
    rw [fr4.1 r h1 (by unfold WinR at *; unfold sw at *; omega) h3,
      fr3.1 r h1 (by unfold M1R at *; unfold sw at *; omega) h3,
      fr2.1 r h1 (by unfold M2R at *; unfold sw at *; omega) h3]

/-! ## The per-origin step -/

/-- The cost constant of the per-origin step. -/
def κOrg (κ2 κ1 κF : ℕ → ℕ) (D : ℕ) : ℕ := 70663 + κ2 D + κ1 D + κF D

theorem org_cost_le (κ2 κ1 κF : ℕ → ℕ) (D M G : ℕ) (hM : 1 ≤ M) (hG : 1 ≤ G) :
    30 + (35029 + (κ2 D * G + (κ1 D * M * G + (35600 + κF D * M * G)) + 2) + 2) ≤
      κOrg κ2 κ1 κF D * M * G := by
  have hMG : 1 ≤ M * G := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have e : κOrg κ2 κ1 κF D * M * G =
      70663 * (M * G) + κ2 D * (M * G) + κ1 D * M * G + κF D * M * G := by
    unfold κOrg; ring
  have h2 : κ2 D * G ≤ κ2 D * (M * G) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  omega

set_option maxHeartbeats 2000000 in
/-- **The per-origin step** from its pieces. -/
theorem orgTask_of' (h2 : M2Task) (h1 : M1Task) (hF : FinTask) : OrgTask := by
  obtain ⟨m2, κ2, H2⟩ := h2
  obtain ⟨m1, κ1, H1⟩ := h1
  obtain ⟨fin, κF, HF⟩ := hF
  refine ⟨orgProg m2 m1 fin, κOrg κ2 κ1 κF, ?_⟩
  intro sh Bs F X Ok P W c₀ c J N₁ N₂ E hI hM hkd hb hk hR0 hR1 hroom
  set D := c₀.nreg (sw 6) with hD
  set G := F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1 with hG
  set M := (if c.nreg oKd = 1 then 1 else N₁.nChords + N₂.nChords + 1) with hMdef
  have hcost := org_cost_le κ2 κ1 κF D M G (by grind) (by omega)
  set Km := κ2 D * G + (κ1 D * M * G + (35600 + κF D * M * G)) with hKm
  set kind := c.nreg oKd with hkind
  set k := c.nreg oKk with hkk
  set b := c.nreg oB with hbb
  have hK := E.hK.fix hI
  refine (IRS.seq (stLoad_irs E hI hkd hb hk (by
    omega)) ?_).mono hcost fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨⟨ld1, ld2, ld3, ld4⟩, fr1⟩
  have k1 : agreesOn r c₁ c, (sw 4000 ≤ r ∧ r ≤ sw 4012) ∨ (sw 4020 ≤ r ∧ r ≤ sw 4023) :=
    fun r h => (fun r h1 h2 h3 h4 => fr1.keep h1 h2 h3 h4) r (by grind) (by grind)
      (by grind) (by grind)
  have c1RB : c₁.nreg gRB = c.nreg gRB := by grind
  have k1K0 : c₁.nreg K0 = 0 := hK.1 ▸ (E.hK.fix hI₁).1
  have fr1S : agreesOn r c₁ c, bandOf r ∉ oracleBands → ¬ SOrgR r → r ≠ ALLOC :=
    fun r h1 h2 h3 => fr1.1 r h1 (fun hx => h2 (by
      unfold LdW LdW₀ oNB oPE oPH oAd tX tR at hx; unfold SOrgR; unfold sw at *; omega)) h3
  refine IRS.ite (fun hAd => ?_) fun hAd => ?_
  · -- an admissible code
    have hok : StOK P J N₂ kind k b := ld3.1 (by omega)
    have hpos := ld4 (by omega)
    refine IRS.seq (K₁ := 35029) (K₂ := Km + 2) (stA_irs E.hP E.hNF₂ hI₁ E.hK (E.fx hI₁) hok (by grind)
      hpos.2.2.2.1 hpos.2.2.1 hpos.2.1 (by have := E.hWn; omega) (by omega)) ?_
    rintro c₂ hI₂ hA₂ hA₂' ⟨f1, f2, f3, fr2⟩
    have k2 : agreesOn r c₂ c₁, sw 4000 ≤ r → r ≤ sw 4017 := fun r h1 h2 =>
      (fun r h1 h2 h3 h4 => fr2.keep h1 h2 h3 h4) r (by grind) (by grind)
        (by unfold StAW CvSet oXE cX cT cDd oF0 sw at *; omega) (by grind)
    have c2Kd : c₂.nreg oKd = kind := by grind
    have c2B : c₂.nreg oB = b := by grind
    have c2NB : c₂.nreg oNB = 1 - b := by
      grind
    have c2RB : c₂.nreg gRB = c.nreg gRB := by grind
    have c2RC : c₂.nreg gRC = c.nreg gRC := by grind
    have k2K0 : c₂.nreg K0 = 0 := hK.1 ▸ (E.hK.fix hI₂).1
    have fr2S : agreesOn r c₂ c, bandOf r ∉ oracleBands → ¬ SOrgR r → r ≠ ALLOC :=
      fun r h1 h2 h3 => (fr2.1 r h1 (fun hx => h2 (by
        unfold StAW CvSet oXE cX cT cDd oF0 at hx; unfold SOrgR; unfold sw at *; omega)) h3).trans
        (fr1S r h1 h2 h3)
    have hmem2 : sameBelow (c.nreg ALLOC) c₂.nmem c.nmem := fun x hx => by
      rw [fr2.2.2 x (by omega), fr1.2.2 x hx]
    refine IRS.ite (fun hF0 => ?_) fun hF0 => ?_
    · -- a free direction
      have hF1 : c₂.nreg oF0 = 1 := by omega
      have hDo : OrgD P J N₂ kind k b := ⟨hok, f2.1 hF1⟩
      have hmain := orgMain_irs (sh := sh) H2 H1 HF E hI₂ (by
          refine (hM.transport (fun r hr => ?_) fr1.2.2 fr1.2.1).transport (fun r hr => ?_)
            fr2.2.2 fr2.2.1
          · rcases hr with rfl | rfl | rfl | rfl | rfl <;>
              exact (fun r h1 h2 h3 h4 => fr1.keep h1 h2 h3 h4) _ (by simp only [gMD2, gCD2, TBR, TLR, sw]; omega)
                (by simp only [gMD2, gCD2, TBR, TLR, sw]; omega)
                (by simp only [LdW, LdW₀, oNB, oPE, oPH, oAd, tX, tR, gMD2, gCD2, TBR, TLR, sw]; omega)
                (by simp only [ALLOC, gMD2, gCD2, TBR, TLR, sw]; omega)
          · rcases hr with rfl | rfl | rfl | rfl | rfl <;>
              exact (fun r h1 h2 h3 h4 => fr2.keep h1 h2 h3 h4) _ (by simp only [gMD2, gCD2, TBR, TLR, sw]; omega)
                (by simp only [gMD2, gCD2, TBR, TLR, sw]; omega)
                (by simp only [StAW, CvSet, oXE, cX, cT, cDd, oF0, gMD2, gCD2, TBR, TLR, sw]; omega)
                (by simp only [ALLOC, gMD2, gCD2, TBR, TLR, sw]; omega)) (by grind) (by grind) (by omega)
        (by grind) (by omega) (by omega)
        (by rw [c2Kd]; show c₂.nreg ALLOC + Km ≤ W; omega)
      rw [c2Kd, show c₂.nreg oKk = k by grind, c2B] at hmain
      refine hmain.mono le_rfl fun c' hout => OrgOut.lift hout c2RC c2RB (by omega) hmem2 fr2S
    · -- not free
      refine IRS.skip hI₂ (OrgOut.none (fun hDo => (show c₂.nreg oF0 ≠ 1 by omega) (f2.2 hDo.free)) c2RC (by omega) hmem2
        fr2S)
  · -- not admissible
    refine IRS.skip hI₁ (OrgOut.none (fun hDo => (show c₁.nreg oAd ≠ 1 by omega) (ld3.2 hDo.ok)) (by grind) fr1.2.1 fr1.2.2 fr1S)
