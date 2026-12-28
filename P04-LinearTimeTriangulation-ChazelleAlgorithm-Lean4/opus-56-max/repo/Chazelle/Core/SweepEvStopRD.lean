module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopM4

/-!
# The sweep (WP-D), stage 2: the origin of a code (RAM)

`stLoad`: from the code `(oKd, oKk, oB)`, the reversed code `oNB = 1 - oB`, the admissibility flag
`oAd` (`StOK`) and, for an admissible code, the position `(oPE, oPH)` of its origin in the walk of
`C₂` (`OrgPos`): `(6 + tpos C₂ 0, 0)` for the shared vertex, `(6, 0)` for the top of `C₂`, the end
`1 - b` of the chord `k` of `N₂` for a wall end (`stLoad_irs`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo WalkEmbed SweepRam Sweep SweepStop
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {r v a k b q E : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

def oAd : ℕ := sw 4019
def tX : ℕ := sw 4092
def tH : ℕ := sw 4093
def tL : ℕ := sw 4094
def tR : ℕ := sw 4095

/-- **The position of the origin** of the code `(kind, k, b)` in the walk of `C₂`. -/
def OrgPos (P : Polygon) (J : Merge.Junction) (N : NF) (kind k b e h : ℕ) : Prop :=
  e < J.right.model.W.n ∧ J.right.model.ProperPos P.sheared P.n ⟨e, h⟩ ∧
    PosClass J.right P.sheared ⟨e, h⟩ ∧
    J.right.model.pos P.sheared ⟨e, h⟩ = J.stOrig P.sheared N kind k b ∧
    (kind ≠ 1 → h = 0 ∧ 6 ≤ e ∧ e < 2 * J.right.m + 6) ∧
    (kind = 1 → (⟨e, h⟩ : WPos) = endPos N k (1 - b))

/-- The post of `stLoad`. -/
def LdOK (P : Polygon) (J : Merge.Junction) (N : NF) (kind k b : ℕ) (c : Config) : Prop :=
  c.nreg oNB = 1 - b ∧ c.nreg oAd ≤ 1 ∧ (c.nreg oAd = 1 ↔ StOK P J N kind k b) ∧
    (c.nreg oAd = 1 → OrgPos P J N kind k b (c.nreg oPE) (c.nreg oPH))

/-- The registers the branches of `stLoad` write. -/
def LdW₀ (r : ℕ) : Prop := r = oPE ∨ r = oPH ∨ r = oAd ∨ (tX ≤ r ∧ r ≤ tR)

/-- The registers `stLoad` writes. -/
def LdW (r : ℕ) : Prop := r = oNB ∨ LdW₀ r

attribute [grind =] oAd tX tH tL tR LdW₀ LdW

/-! ## The program -/

def ldV : List Instr := [.copyN oPE (sw 41), .constN oPH 0, .constN oAd 1]

def ldT : Stmt :=
  block [.constN oPE 6, .constN oPH 0] ;;
    .ifLtN K0 cTop (.instr (.constN oAd 1)) (.instr (.constN oAd 0))

def ldRd : List Instr :=
  [.addN tX (sw 4) K3, .loadN tX tX, .addN tX tX oKk, .addN tX tX oKk, .addN tX tX oKk,
    .addN tX tX oKk, .addN tX tX oKk, .loadN tH tX, .addN tX tX K1, .loadN tL tX,
    .addN tX tX K1, .loadN tR tX, .addN oPH tH K1]

def ldW : Stmt :=
  block ldRd ;; .ifLtN oNB K1 (.instr (.copyN oPE tL)) (.instr (.copyN oPE tR)) ;;
    .ifLtN oPE K6 (.instr (.constN oAd 1)) (.instr (.constN oAd 0))

/-- **The origin of a code.** -/
def stLoad : Stmt :=
  .instr (.subN oNB K1 oB) ;; .ifLtN oKd K1 (block ldV) (.ifLtN K1 oKd ldT ldW)

/-! ## A one-register assignment -/

section
variable (hI : IInv W c₀ c) (hr : 240700 ≤ r ∧ r < 250000)
include hI hr

theorem set1_irs (hv : v ≤ W) :
    IRS P W c₀ (.instr (.constN r v)) c 1 (fun c' => c'.nreg r = v ∧
      keeps c' c [r] ∧ c'.nmem = c.nmem) := by
  refine (IRS.instr1 (i := .constN r v) hI ⟨iscr_sw hr.1 hr.2, hv⟩).mono le_rfl ?_
  rintro_c_3

theorem copy1_irs :
    IRS P W c₀ (.instr (.copyN r a)) c 1 (fun c' => c'.nreg r = c.nreg a ∧
      keeps c' c [r] ∧ c'.nmem = c.nmem) := by
  refine (IRS.instr1 (i := .copyN r a) hI (iscr_sw hr.1 hr.2)).mono le_rfl ?_
  rintro_c_3

end

/-! ## The branches -/

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

theorem orgPos_v (P : Polygon) (N : NF) (k b : ℕ) :
    OrgPos P J N 0 k b (6 + J.right.tpos 0) 0 := by
  have hτ := tpos_lt J.right 0
  have hn := cm_n J.right
  have hp0 : J.right.model.param P.sheared ⟨6 + J.right.tpos 0, 0⟩ = 0 := rfl
  refine ⟨by omega, ⟨by grind, by grind, Nat.zero_le _⟩,
    auto Or.inr, ?_, by grind⟩
  rw [right_v_pos]; unfold Merge.Junction.stOrig; grind

theorem orgPos_t (P : Polygon) (N : NF) (k b : ℕ) : OrgPos P J N 2 k b 6 0 := by
  have hn := cm_n J.right
  have h1 := J.right.one_le
  have hp0 : J.right.model.param P.sheared ⟨6, 0⟩ = 0 := rfl
  refine ⟨by omega, ⟨by grind, by grind, Nat.zero_le _⟩,
    auto Or.inr, ?_, by grind⟩
  rw [right_top_pos]; grind [Merge.Junction.stOrig]

theorem orgPos_w (hP : J.P.Simple) (hN : J.right.model.IsNF P.sheared N₂)
    (hk : k < N₂.nChords) (hb : b ≤ 1) :
    OrgPos P J N₂ 1 k b (endPos N₂ k (1 - b)).edge (endPos N₂ k (1 - b)).hgt := by
  obtain ⟨hcl, -⟩ := end_off_iff hN hk (s := 1 - b)
  have hA := endPos_attach hN hk (1 - b)
  have hhn := (regOf_spec hN).2.2.2.2.2.1 k hk
  have_hQn
  refine ⟨hA.1, ⟨hA.2.1, hA.2.2.1, by grind [CRec.rpos, endPos, CRec.lpos]⟩, hcl, (auto stOrig_wall).1.symm, by omega, fun _ => rfl⟩

/-! ## The read of the chord record -/

section
variable (m f : ℕ → ℕ)

theorem ldRd_val (hk1 : f K1 = 1) (hk3 : f K3 = 3) :
    regB m ldRd f tH = m (m (f (sw 4) + 3) + 5 * f oKk) ∧
    regB m ldRd f tL = m (m (f (sw 4) + 3) + 5 * f oKk + 1) ∧
    regB m ldRd f tR = m (m (f (sw 4) + 3) + 5 * f oKk + 2) ∧
    regB m ldRd f oPH = m (m (f (sw 4) + 3) + 5 * f oKk) + 1 := by
  simp only [ldRd, regB, regI, upd, tX, oKk, tH, tL, tR, oPH, K1, K3, sw]
  grind

theorem ldRd_other (h : q ≠ tX ∧ q ≠ tH ∧ q ≠ tL ∧ q ≠ tR ∧ q ≠ oPH) :
    regB m ldRd f q = f q :=
  regB_other m ldRd f fun i hi => by
    simp only [ldRd, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dstI] <;> intro he <;> subst he <;> simp at h

theorem ldRd_ok (hk1 : f K1 = 1) (hk3 : f K3 = 3) (hb : f (sw 4) + 3 ≤ W)
    (hb2 : m (f (sw 4) + 3) + 5 * f oKk + 4 ≤ W) (hh : m (m (f (sw 4) + 3) + 5 * f oKk) + 1 ≤ W) :
    okB W m ldRd f := by
  simp only [ldRd, okB, okI, regI, upd, tX, oKk, tH, tL, tR, oPH, K1, K3, sw]
  grind

end

/-! ## The main lemma -/

/-- The post of a branch of `stLoad`. -/
def LdBr (P : Polygon) (J : Merge.Junction) (N : NF) (kind k b : ℕ) (c₁ c' : Config) : Prop :=
  (agreesOn q c' c₁, ¬ LdW₀ q) ∧ c'.nmem = c₁.nmem ∧ c'.nreg oAd ≤ 1 ∧
    (c'.nreg oAd = 1 ↔ StOK P J N kind k b) ∧
    (c'.nreg oAd = 1 → OrgPos P J N kind k b (c'.nreg oPE) (c'.nreg oPH))

set_option hygiene false

local macro "simp_ldV" : tactic => `(tactic| (
    simp only [ldV, regB, regI, upd, oPE, oPH, oAd, sw]
    grind))

section
variable (hI : IInv W c₀ c)
include hI

theorem ldV_irs (hfx : Fx P W J c) (hb : b ≤ 1) (hW : 1 ≤ W) :
    IRS P W c₀ (block ldV) c 3 (LdBr P J N₂ 0 k b c) := by
  refine (IRS.block ldV hI ?_).mono (by simp [ldV]) ?_
  · simp only [ldV, okB, okI]
    grind
  · rintro c' rfl
    have g1 := auto hfx.r40 1
    simp only [cstR, List.getD_cons_zero, List.getD_cons_succ] at g1
    have vE : regB c.nmem ldV c.nreg oPE = 6 + J.right.tpos 0 := by
      simp_ldV
    have vH : regB c.nmem ldV c.nreg oPH = 0 := by
      simp_ldV
    have vA : regB c.nmem ldV c.nreg oAd = 1 := by
      simp_ldV
    refine ⟨fun q hq => ?_, rfl, by grind, by grind [StOK], fun _ => by grind [orgPos_v]⟩
    refine_regB_other
    grind [ldV, dstI]

theorem ldT_irs (hO : OrgK P J c) (hK : Consts c) (hb : b ≤ 1)
    (hW : 6 ≤ W) :
    IRS P W c₀ ldT c 7 (LdBr P J N₂ 2 k b c) := by
  refine IRS.seq (K₂ := 5) (IRS.block _ hI ?_) ?_
  · simp only [okB, okI]
    grind
  rintro c₁ hI₁ - - rfl
  set c₁ := { c with nreg := regB c.nmem [.constN oPE 6, .constN oPH 0] c.nreg } with hc₁
  have vE : c₁.nreg oPE = 6 := by
    simp only [hc₁, regB, regI, upd, oPE, oPH, sw]
    grind
  have vH : c₁.nreg oPH = 0 := by
    simp only [hc₁, regB, regI, upd, oPE, oPH, sw]
    grind
  have ko : keeps c₁ c [oPE, oPH] := fun q h1 h2 => by
    simp only [hc₁, regB, regI, upd, ite_eq_right h1, ite_eq_right h2]
  have k0 : c₁.nreg K0 = 0 := by exact hK.1
  have kT : c₁.nreg cTop = J.right.topIdx := by
    exact hO.top
  have post : ∀ v, v ≤ 1 → (v = 1 ↔ J.right.topIdx ≠ 0) → ∀ c', c'.nreg oAd = v ∧
      keeps c' c₁ [oAd] ∧ c'.nmem = c₁.nmem → LdBr P J N₂ 2 k b c c' := by
    grind [StOK, orgPos_t, LdBr]
  refine_ite
  · refine auto (set1_irs hI₁ (by grind)
      (by omega)).mono _ (post 1 le_rfl (by omega))
  · refine auto (set1_irs hI₁ (by grind)
      (by omega)).mono _ (post 0 (by norm_num) (by omega))

set_option maxHeartbeats 1000000 in
theorem ldW_irs (hK : Consts c) (hP : J.P.Simple)
    (hN : J.right.model.IsNF P.sheared N₂) (hNW : NFWithin c.nmem (c.nreg (sw 4)) E N₂)
    (hEW : E ≤ W) (hPn : P.n ≤ W) (hkk : c.nreg oKk = k) (hk : k < N₂.nChords)
    (hb : b ≤ 1) (hNB : c.nreg oNB = 1 - b) :
    IRS P W c₀ ldW c 21 (LdBr P J N₂ 1 k b c) := by
  obtain ⟨b1, hb2, -⟩ := Restore.nf_bounds hNW
  obtain ⟨hch, -⟩ := hNW.holds.2.2.2.2.2
  obtain ⟨r0, r1, r2, -⟩ := hch k hk
  have hhn := (regOf_spec hN).2.2.2.2.2.1 k hk
  have_hQn
  have k1 := hK.2.1
  have k3 := hK.2.2.2.2.2.2
  have k6 := hK.2.2.1
  refine IRS.seq (K₂ := 8) (IRS.block ldRd hI (by grind [ldRd_ok])) ?_
  rintro c₁ hI₁ - - rfl
  obtain ⟨vH, vL, vR, vPH⟩ := ldRd_val c.nmem c.nreg k1 k3
  set c₁ := { c with nreg := regB c.nmem ldRd c.nreg } with hc₁
  rw [hkk] at vH vL vR vPH
  have ko : keeps c₁ c [tX, tH, tL, tR, oPH] :=
    fun q a1 a2 a3 a4 a5 => auto ldRd_other
  have c1PH : c₁.nreg oPH = (endPos N₂ k (1 - b)).hgt := by
    grind [CRec.rpos, endPos, CRec.lpos]
  -- the edge
  refine (IRS.seq (K₂ := 3) (show IRS P W c₀ (.ifLtN oNB K1 (.instr (.copyN oPE tL)) (.instr (.copyN oPE tR))) c₁ 3
      (fun c₂ => c₂.nreg oPE = (endPos N₂ k (1 - b)).edge ∧
        keeps c₂ c₁ [oPE] ∧ c₂.nmem = c₁.nmem) by
      refine_ite
      · refine_copy1_irs
        rintro c₂ ⟨a1, a2, a3⟩
        refine ⟨?_, a2, a3⟩
        rw [a1]
        show regB c.nmem ldRd c.nreg tL = _
        rw [vL, r1]; unfold endPos; rw [auto ite_eq_left]; rfl
      · refine_copy1_irs
        grind [CRec.rpos, endPos]) ?_).mono (by norm_num) fun _ h => h
  rintro c₂ hI₂ - - ⟨e2⟩
  have c2K6 : c₂.nreg K6 = 6 := by grind
  have hwp := auto orgPos_w
  have post : ∀ v, v ≤ 1 → (v = 1 ↔ (endPos N₂ k (1 - b)).edge < 6) → ∀ c', c'.nreg oAd = v ∧
      keeps c' c₂ [oAd] ∧ c'.nmem = c₂.nmem → LdBr P J N₂ 1 k b c c' := by
    grind [StOK, LdBr]
  refine_ite
  · refine (set1_irs hI₂ (by grind)
      (by omega)).mono le_rfl (post 1 le_rfl (by omega))
  · refine (set1_irs hI₂ (by grind)
      (by omega)).mono le_rfl (post 0 (by norm_num) (by omega))

end

/-- **The origin of a code** as a run step. -/
theorem stLoad_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (hkd : c.nreg oKd ≤ 2) (hb : c.nreg oB ≤ 1) (hk : c.nreg oKd = 1 → c.nreg oKk < N₂.nChords)
    (hroom : c.nreg ALLOC + 30 ≤ W) :
    IRS P W c₀ stLoad c 30 (fun c' => LdOK P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB) c' ∧
      EFr LdW c c') := by
  have k1 := (E.hK.fix hI).2.1
  refine IRS.seq (K₂ := 29) (IRS.instr1 hI
    (auto iscr_sw)) ?_
  rintro c₁ hI₁ - hA₁ rfl
  set c₁ := { c with nreg := regI c.nmem (.subN oNB K1 oB) c.nreg } with hc₁
  have vNB : c₁.nreg oNB = 1 - c.nreg oB := by simp [hc₁, regI, upd, k1]
  have ko : keeps c₁ c [oNB] := fun q hq => by simp [hc₁, regI, upd, hq]
  have post : ∀ kind, kind = c.nreg oKd → ∀ c', LdBr P J N₂ kind (c.nreg oKk) (c.nreg oB) c₁ c' →
      LdOK P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB) c' ∧ EFr LdW c c' := by
    rintro kind rfl c' ⟨a1⟩
    have hnb : c'.nreg oNB = c₁.nreg oNB := by grind
    grind [LdOK, EFr]
  refine IRS.ite (fun h0 => ?_) fun h0 => ?_
  · refine auto (ldV_irs hI₁ (E.fx hI₁) hb (by omega)).mono _
      (post 0 (show c.nreg oKd = 0 by grind).symm)
  refine IRS.ite (fun h2 => ?_) fun h2 => ?_
  · refine auto (ldT_irs hI₁ (E.hO.fix hI₁) (E.hK.fix hI₁) hb
      (by omega)).mono _ (post 2 (show c.nreg oKd = 2 by grind).symm)
  · have hk1 : c.nreg oKd = 1 := by grind
    refine (auto ldW_irs hI₁ (E.hK.fix hI₁) E.hP E.hNF₂ (by
        rw [auto hI₁.hin]
        exact E.hNW₂.transport hI₁.hm) (by have := hI₁.hA; omega)
      (by have := E.hWh; grind) _ (hk hk1)).mono (by norm_num) (post 1 hk1.symm)
