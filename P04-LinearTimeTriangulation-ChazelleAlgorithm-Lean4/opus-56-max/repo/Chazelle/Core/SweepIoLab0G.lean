module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoLab0R

/-!
# The sweep RAM (WP-D), answers: the label candidates of a side-0 query, the gap regions

`gapS`: the list address `gL` (the allocator), the inputs of the local hit in the model of `C₂`
(model descriptor `sw 31`, normal form `sw 4`), then part 1 of the local hit (`lh1`) at the walk
positions `(2 m₂ + 6, 0)` and `(6, 0)` of `C₂` (the two copies of the top at the slit): the three
regions `nbrRegs N₂ j` of each, stored as six words at `gL`.
-/

namespace Chazelle.Core.SweepIo

namespace Lab0

open Machine Machine.Stmt Programs SweepRam WalkEmbed
open Chazelle.Chain (sideInArc)
open OracleQ (sk ek)

@[expose] public section

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- The setup of the gap part. -/
def gS0 : List Instr :=
  [.copyN gL ALLOC, .copyN lMD (sw 31), .addN lCD lMD K1, .copyN lNF (sw 4),
    .subN lE (sw 34) K1, .constN lH 0]

/-- **The gap regions.** -/
def gapS : Stmt := block gS0 ;; lh1 ;; block [.constN lE 6] ;; lh1

/-- The cost of the gap part. -/
def gapK (T : ℕ) : ℕ := 6 + (lh1K T + (1 + lh1K T))

attribute [grind =] gapK

/-- **An answer of double identification** for the key `p` (parameter `0`). -/
def LocAt (C : Chain) (Q : Polygon) (N : NF) (p j : ℕ) : Prop :=
  j < N.arcs.length ∧
    (¬ C.model.IsCut (N.F C.model Q) p →
      N.F C.model Q = ∅ ∨
        sideInArc (sk C.model Q N j) (ek C.model Q N j) p) ∧
    (C.model.IsCut (N.F C.model Q) p →
      sk C.model Q N j = p ∨ ek C.model Q N j = p)

section
variable (M : Model) (Q : Polygon)

theorem key_zero (p : ℕ) : M.key Q ⟨p, 0⟩ = p := by
  grind [Model.key, Model.param]

theorem pp_zero (n p : ℕ) : M.ProperPos Q n ⟨p, 0⟩ := by
  grind [Core.Model.ProperPos, Model.param]

end

set_option hygiene false

local macro "simp_gS0" : tactic => `(tactic| (
    simp only [gS0, regB, regI, upd, gL, lMD, lCD, lNF, lE, lH, K1, ALLOC, sw]
    grind))

section
variable (m f : ℕ → ℕ)

theorem gS0_val :
    regB m gS0 f gL = f ALLOC ∧ regB m gS0 f lMD = f (sw 31) ∧
    regB m gS0 f lCD = f (sw 31) + f K1 ∧ regB m gS0 f lNF = f (sw 4) ∧
    regB m gS0 f lE = f (sw 34) - f K1 ∧ regB m gS0 f lH = 0 ∧
    ∀ q, q ≠ gL → ¬ (sw 1100 ≤ q ∧ q ≤ sw 1119) → regB m gS0 f q = f q := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun q h1 h2 => regB_other _ _ _ fun i hi => ?_⟩
  · simp_gS0
  · simp_gS0
  · simp_gS0
  · simp_gS0
  · simp_gS0
  · simp_gS0
  grind [dstI, gS0]

theorem gS0_ok (hb : f (sw 31) + f K1 ≤ W) : okB W m gS0 f := by
  simp only [gS0, okB, okI, regI, upd, gL, lMD, lCD, lNF, lE, lH, K1, ALLOC, sw]
  grind

end

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The gap regions**: the three regions at each of the walk vertices `2 m₂ + 6` and `6` of
`C₂`, as six words at the list address `gL`. -/
theorem gap_irs {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction} {H : Host}
    {N₁ N₂ : NF} {E : ℕ} (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hI : IInv W c₀ c)
    (hroom : c.nreg ALLOC + gapK (c₀.nreg TLR) ≤ W) :
    IRS P W c₀ gapS c (gapK (c₀.nreg TLR)) (fun c' =>
      c'.nreg gL = c.nreg ALLOC ∧ c'.nreg ALLOC = c.nreg ALLOC + 6 ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ gL → ¬ (sw 1100 ≤ r ∧ r ≤ sw 1119) → r ≠ ALLOC) ∧
      ∃ j₁ j₂, LocAt J.right P.sheared N₂ (2 * J.right.m + 6) j₁ ∧
        LocAt J.right P.sheared N₂ 6 j₂ ∧
        ∀ i, i < 3 → c'.nmem (c.nreg ALLOC + i) = (Sweep.nbrRegs N₂ j₁).getD i 0 ∧
          c'.nmem (c.nreg ALLOC + 3 + i) = (Sweep.nbrRegs N₂ j₂).getD i 0) := by
  have hS := sideD₂ hA
  have hfix : agreesOn q c c₀, IFix q := hI.hin
  have e31 : c.nreg (sw 31) = c₀.nreg (sw 31) := by grind
  have e4 : c.nreg (sw 4) = c₀.nreg (sw 4) := by grind
  have e34 := (hfix _ (by grind)).trans hS.hnr
  have k1 := (hA.hK.fix hI).2.1
  unfold gapS gapK
  refine IRS.seq
    ((IRS.block gS0 hI (gS0_ok _ _ (by
      rw [e31, k1]; have := hS.hmwf.1; have := hI.hA; omega))).mono (by simp [gS0]) fun _ h => h) ?_
  rintro c₁ hI₁ hA₁ hA₁' rfl
  obtain ⟨v1, v2, v3, v4, v5, v6, vo⟩ := gS0_val c.nmem c.nreg
  set c₁ := { c with nreg := regB c.nmem gS0 c.nreg } with hc₁
  have eA1 : c₁.nreg ALLOC = c.nreg ALLOC :=
    by grind
  have eT1 : c₁.nreg TLR = c₀.nreg TLR := by grind
  have hE1 : c₁.nreg lE = 2 * J.right.m + 6 := by
    grind
  have hH1 : c₁.nreg lH = 0 := v6
  have hn₂ := cm_n J.right
  refine IRS.seq
    ((lh1_irs hI₁ hA.hK (auto lctx_of hS hI₁ hA.htab hA.hTB hA.hTW) (by omega) (by grind [pp_zero])
      (by grind)).mono (by grind) fun _ h => h) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨hj1, hl1, hl2, hLL2, hAl2, hlist2, hm2, fr2, -⟩
  have fr2' : agreesOn q c₂ c₁, bandOf q ∉ oracleBands → ¬ (sw 1108 ≤ q ∧ q ≤ sw 1119) → q ≠ ALLOC := by grind
  refine IRS.seq
    (IRS.block [.constN lE 6] hI₂ (by grind [okB, okI])) ?_
  rintro c₃ hI₃ hA₃ hA₃' rfl
  set c₃ := { c₂ with nreg := regB c₂.nmem [.constN lE 6] c₂.nreg } with hc₃
  have o3 : keeps c₃ c₂ [lE] := fun q hq => by
    simp only [hc₃, regB, regI]; grind
  have hE3 : c₃.nreg lE = 6 := by simp only [hc₃, regB, regI]; grind
  have nO : ∀ q, 240000 ≤ q → q < 250000 → bandOf q ∉ oracleBands := fun q h1 h2 =>
    not_oracle_sw h1 h2
  have k32 : agreesOn q c₃ c₁, (q = lMD ∨ q = lCD ∨ q = lNF ∨ q = lH ∨ q = gL) := by
    intro q hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      (rw [auto o3]
       grind)
  have hH3 : c₃.nreg lH = 0 := by grind
  have eT3 : c₃.nreg TLR = c₀.nreg TLR := auto hI₃.hin
  have eA3 : c₃.nreg ALLOC = c.nreg ALLOC + 3 := by
    grind
  refine ((lh1_irs hI₃ hA.hK (auto lctx_of hS hI₃ hA.htab hA.hTB hA.hTW) (by omega) (by grind [pp_zero])
      (by grind)).mono (by grind) ?_)
  rintro c₄ ⟨hj4, hl4, hl4', hLL4, hAl4, hlist4, hm4, fr4, -⟩
  have fr4' : agreesOn q c₄ c₃, bandOf q ∉ oracleBands → ¬ (sw 1108 ≤ q ∧ q ≤ sw 1119) → q ≠ ALLOC := fr4
  refine ⟨?_, by omega, fun a ha => ?_, fun r h1 h2 h3 h4 => ?_, c₂.nreg lJ, c₄.nreg lJ,
    ⟨hj1, ?_, ?_⟩, ⟨hj4, ?_, ?_⟩, fun i hi => ⟨?_, ?_⟩⟩
  · grind
  · grind
  · grind
  · intro hc; rw [hE1, hH1, key_zero] at hl1; exact hl1 hc
  · intro hc; rw [hE1, hH1, key_zero] at hl2; exact hl2 hc
  · intro hc; rw [hE3, hH3, key_zero] at hl4; exact hl4 hc
  · intro hc; rw [hE3, hH3, key_zero] at hl4'; grind
  · rw [auto hm4, show c₃.nmem = c₂.nmem from rfl, ← eA1, hlist2 i hi]
  · rw [show c.nreg ALLOC + 3 + i = c₃.nreg ALLOC + i by omega, hlist4 i hi]
