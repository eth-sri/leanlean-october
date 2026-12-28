module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopM3
public import Chazelle.Core.SweepEvGenM

/-!
# The sweep (WP-D), stage 2: a positive height code for a walk position (RAM)

`hHgt dsc nr` (after the generator's (`SweepEvGen`) `gHgt`, for any chain descriptor register `dsc` and walk-length
register `nr`): normalise the position `(lE, lH)` and give a vertex position a positive height
code naming its height (`hHgt_irs`), as the local hit needs (`LHGeo`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {dsc nr e : ℕ} {C : Chain}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- The registers allowed as descriptor or length registers: fixed, or of stage 2. -/
def DR (r : ℕ) : Prop := (240000 ≤ r ∧ r < 240700) ∨ (244000 ≤ r ∧ r < 246000)

attribute [grind =] DR

/-! ## A positive height code -/

/-- **The vertex fix**: the edge (`2m + 6 ↦ 6`, the other copy of the top), its symbolic point,
the height code `i + 1` (vertex `i`) or `h + 1` (a point of an edge at the height of vertex `h`). -/
def hFix (dsc nr : ℕ) : Stmt :=
  block [.addN (sw 722) lE K1] ;;
    .ifLtN (sw 722) nr (.instr (.copyN (sw 723) lE)) (.instr (.copyN (sw 723) K6)) ;;
      callSym dsc (sw 723) lH (sw 724) ;;
        .ifLtN (sw 724) K1 (.instr (.addN lH (sw 724 + 1) K1))
          (.instr (.addN lH (sw 724 + 2) K1))

/-- **A positive height code**: normalise; at a vertex, fix the code. -/
def hHgt (dsc nr : ℕ) : Stmt := normS dsc lE lH (sw 720) ;; .ifLtN lH K1 (hFix dsc nr) .skip

section
variable (hdr : DR dsc) (hnr : DR nr) (hI : IInv W c₀ c) (hK : Consts c₀)
  (hctx : ChainCtx P W c dsc C) (hn : c.nreg nr = 2 * C.m + 7)
include hdr hnr hI hK hctx hn

set_option maxRecDepth 20000 in
theorem hFix_irs
    (hE : c.nreg lE = e) (hH : c.nreg lH = 0)
    (h6 : 6 ≤ e) (he : e ≤ 2 * C.m + 6) (hroom : c.nreg ALLOC + 31013 ≤ W) (hPW : P.n + 1 ≤ W) :
    IRS P W c₀ (hFix dsc nr) c 31013 (fun c' => ∃ k, c'.nreg lH = k + 1 ∧ k < P.n ∧
        (P.sheared.vtx k).2 = (C.model.pos P.sheared ⟨e, 0⟩).2 ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ lH → (r < sw 722 ∨ sw 726 < r) → r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hKc := hK.fix hI
  obtain ⟨-, k1, k6, -⟩ := hKc
  have hW2 := hctx.2.2.2.2.2
  refine_seq
  have qN : c₁.nreg nr = 2 * C.m + 7 := by grind
  -- 2. the edge `e'`
  refine IRS.seq (K₂ := 31009) (show IRS P W c₀ (.ifLtN (sw 722) nr (.instr (.copyN (sw 723) lE))
      (.instr (.copyN (sw 723) K6))) c₁ 3 (fun c' => ∃ e', c'.nreg (sw 723) = e' ∧ 6 ≤ e' ∧
        e' < 2 * C.m + 6 ∧ C.model.pos P.sheared ⟨e', 0⟩ = C.model.pos P.sheared ⟨e, 0⟩ ∧
        (agreesOn r c' c₁, r ≠ sw 723) ∧ c'.nmem = c₁.nmem) by
      refine IRS.ite (fun hlt => ?_) fun hlt => ?_
      · refine (IRS.instr1 hI₁ (i := .copyN (sw 723) lE) (auto iscr_sw)).mono (by omega) ?_
        rintro_c_6
        · simp only [regI, upd_same]
          grind
        · simp only [regI]; grind
      · refine (IRS.instr1 hI₁ (i := .copyN (sw 723) K6) (auto iscr_sw)).mono (by omega) ?_
        rintro c' rfl
        refine ⟨6, ?_, le_rfl, by have := C.one_le; omega, ?_, fun r hr => ?_, rfl⟩
        · simp only [regI, upd_same]
          grind
        · rw [show e = 2 * C.m + 6 by omega, pos_top_copies]
        · simp only [regI]; grind) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨e', q23, he6, he', hpe, q2, qm2⟩
  refine IRS.seq (K₂ := 3) (auto callSym_irs hI₂ (auto hctx.transport)
    _ _
    _ _
    (by grind [Core.Model.ProperPos, Model.param])
    (by grind [Model.param])) ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨⟨s, hs, hsl, hse⟩, q3, hA₃'', qm3⟩
  rw_q23
  have k1₃ := (Consts.fix hK hI₃).2.1
  -- 4. the code
  have hfin : ∀ j, (j = sw 724 + 1 ∨ j = sw 724 + 2) → c₃.nreg j = k →
      IRS P W c₀ (.instr (.addN lH j K1)) c₃ 1 (fun c' => ∃ k, c'.nreg lH = k + 1 ∧ k < P.n ∧
        (P.sheared.vtx k).2 = (C.model.pos P.sheared ⟨e, 0⟩).2 ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ lH → (r < sw 722 ∨ sw 726 < r) → r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
    intro_j
    · simp only [regI, upd_same]; omega
    · simp only [regI]
      rw [auto upd_other, auto q3 r,
        auto q2, auto q1]
    · simp only [regI]
      rw [auto upd_other]
      omega
    · rw [qm3 a (by rwa [show c₂.nreg ALLOC = c.nreg ALLOC by
                        grind]), qm2, show c₁.nmem = c.nmem by grind]
  refine_ite_2
  · exact by grind
  · exact by grind

set_option maxRecDepth 20000 in
/-- **A positive height code** naming the height of the arrival position, with the same
parameter and point. -/
theorem hHgt_irs
    {x : WPos} (hE : c.nreg lE = x.edge)
    (hH : c.nreg lH = x.hgt) (he : x.edge < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n x) (hcl : PosClass C P.sheared x)
    (hy : |(C.model.pos P.sheared x).2| < C.radius)
    (hroom : c.nreg ALLOC + 42030 ≤ W) (hPW : P.n + 1 ≤ W) :
    IRS P W c₀ (hHgt dsc nr) c 42030 (fun c' => ∃ k, c'.nreg lE = x.edge ∧ c'.nreg lH = k + 1 ∧ k < P.n ∧
      (P.sheared.vtx k).2 = (C.model.pos P.sheared x).2 ∧
      C.model.param P.sheared ⟨x.edge, k + 1⟩ = C.model.param P.sheared x ∧
      C.model.pos P.sheared ⟨x.edge, k + 1⟩ = C.model.pos P.sheared x ∧
      C.model.ProperPos P.sheared P.n ⟨x.edge, k + 1⟩ ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ lH → (r < sw 720 ∨ sw 726 < r) → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hR := C.radius_pos
  unfold hHgt
  have hxw : (⟨c.nreg lE, c.nreg lH⟩ : WPos) = x := by rw [hE, hH]
  -- 1. normalise
  refine IRS.seq (K₂ := 31015) (auto normS_irs hI (hK.fix hI)) ?_
  rintro_c₁_2
  rw [← hh₁] at hpp₁ hpar₁ hpos₁ hnorm₁
  have k1₁ := (hK.fix hI₁).2.1
  have keep1 : agreesOn r c₁ c, bandOf r ∉ oracleBands → r ≠ lH → (r < sw 720 ∨ sw 726 < r) → r ≠ ALLOC := fun r h1 h2 h3 h4 =>
    auto q1 r
  refine_ite_3
  · -- a vertex: fix the code
    have h0 : h₁ = 0 := by omega
    have_hpar0
    refine (auto hFix_irs hdr hnr hI₁ hK (hctx.transport
        (auto keep1 dsc (not_oracle_sw (by grind) (by grind)))
        qm1 hA₁'') (by rw [auto keep1 nr (not_oracle_sw (by grind) (by grind))]; omega) (q1E.trans hE) _ he6.1 he6.2).mono
      le_rfl ?_
    rintro c' ⟨k, hk1, hkl, hkh, hk2, hk3, hk4⟩
    rw [← hposv] at hkh
    obtain ⟨vpar⟩ := auto vtx_fix (M := C.model) (Q := P.sheared) (e := x.edge) (h' := k)
    refine_k
    · rw [auto hk2 lE (by unfold lE sw; exact not_oracle_sw (by omega) (by omega))]
      omega
    all_goals grind
  · -- inside an edge: the code is positive
    obtain ⟨k, hk⟩ : ∃ k, h₁ = k + 1 := ⟨h₁ - 1, by omega⟩
    have hkh := auto hgt_of_pos (M := C.model) (Q := P.sheared) (x := ⟨x.edge, h₁⟩)
    refine IRS.skip hI₁ (by grind [Core.Model.ProperPos])
