module

public import Chazelle.Auto
public import Chazelle.Core.NFBuildPhaseBAux

/-!
# WP-C (BuildNF), RAM part 22: phase B up to the end of the main pass

`phaseB1_exec`: `setupB`, `lohiS` and the main pass `passLoop`, from the state after the sort,
reach `PassInv (2K)` with the fixed registers `BConst`.
-/

namespace Chazelle.Core.BuildRam

open Machine Programs SignK NFLoc
open BuildNF (stk gapsB)

@[expose] public section

/-- The first part of phase B. -/
def phaseB1 : Stmt := setupB ;; lohiS ;; passLoop

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 1000000 in
/-- **Phase B up to the end of the main pass.** -/
theorem phaseB1_exec (hG : P.GoodEnv) (hWn : hostWords P.n ≤ W) (c : Config)
    (hw : WordsBounded W c) {M : Model} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {D T SE B H : ℕ}
    (hI : BuildNF.Input M P.sheared L E) (hlen : E.length = 2 * L.length)
    (hD : c.nreg 40000 = D) (hT : c.nreg 42000 = T) (hN : c.nreg 42001 = 2 * L.length)
    (hB : c.nreg 43001 = B) (hK : c.nreg 43002 = L.length) (h0 : c.nreg 43010 = 0)
    (h1 : c.nreg 43011 = 1) (hSEr : c.nreg 30005 = SE) (hH : c.nreg 9999 = H)
    (hwf : ModelDescWF P H c.nmem D) (hM : ModelDescAt c.nmem D P.sheared M)
    (hR : RecsAt c.nmem T L) (hTH : T + 8 * L.length ≤ H) (hCL : ChordListAt c.nmem B L)
    (hBH : B + 3 * L.length ≤ H) (hSE : ∀ j, j < E.length → c.nmem (SE + j) = E.getD j 0)
    (hSEH : SE + E.length ≤ H) (hroom : H + sizeB L.length ≤ W) :
    ∃ c₃ k, Exec P W phaseB1 c c₃ k ∧ k ≤ 11702 * E.length + 48 ∧ 12 * E.length ≤ k ∧
      WordsBounded W c₃ ∧
      BConst D T L.length B H (loOf c.nmem D) (hdOf c.nmem D P.n) (c.nmem D) c₃ ∧
      ∃ (F : PassFix P W M L E D H T SE B (H + 12) (H + 12 + 5 * L.length)
          (H + 17 + 26 * L.length) (H + 17 + 28 * L.length) (loOf c.nmem D)
          (hdOf c.nmem D P.n) c.nmem) (c₂ : Config), PassInv F c₂ c₃ E.length := by
  set K := L.length with hKdef
  have hHW : H ≤ W := by omega
  obtain ⟨hDW, hCW⟩ := auto locChainWF_of
  obtain ⟨c₁, k₁, x₁, hk₁, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
    s16, s17, s18⟩ := auto setupB_exec (P := P) c
  have f₁ := exec_frameB x₁ wr_setupB
  obtain ⟨c₂, k₂, x₂, hk₂, l1, l2, l3, l4, f₂⟩ := auto lohiS_exec (P := P) c₁ x₁.wb_right
    (by rwd [f₁.1, hD]) (by rw [f₁.2.2.1]; exact twice_m_le hM hCW)
  rw [f₁.2.2.1] at l1 l2 l3
  have g₂ : keeps c₂ c₁ [41023, 41019, 44020, 44021, 44022] := by grind
  have mm₂ : c₂.nmem = c.nmem := by grind
  have G₂ : agreesOn r c₂ c, BsetupB r = false → r ≠ 41023 → r ≠ 41019 → r ≠ 44020 → r ≠ 44021 →
      r ≠ 44022 := by grind
  have C₂ : BConst D T K B H (loOf c.nmem D) (hdOf c.nmem D P.n) (c.nmem D) c₂ :=
    { rD := by rwd [G₂, hD]
      rT := by rwd [G₂, hT]
      rN := by rwd [G₂, hN]
      r1a := by grind
      rB := by rwd [G₂, hB]
      rK := by rwd [G₂, hK]
      r0 := by rwd [G₂, h0]
      r1 := by rwd [G₂, h1]
      r3 := by grind
      rR := by grind
      rH := by grind
      rCT := by grind
      rAT := by grind
      rRT := by grind
      rQT := by grind
      rLT := by grind
      rST := by grind
      rWT := by grind
      rCA := by grind
      rFA := by grind
      rFC := by grind
      rA := by grind
      rlo := l1
      rhd := l2
      r19 := l4
      r23 := l3 }
  -- 3. the main pass
  obtain ⟨hcI, hcW⟩ := BuildRam.countedIv hM
  have hlohi : loOf c.nmem D ≤ hiOf c.nmem D P.n := by
    unfold loOf hiOf; split_ifs <;> omega
  have F : PassFix P W M L E D H T SE B (H + 12) (H + 12 + 5 * K) (H + 17 + 26 * K)
      (H + 17 + 28 * K) (loOf c.nmem D) (hdOf c.nmem D P.n) c.nmem :=
    { inp := hI, good := hG, hwords := hWn, len := hlen, wf := hwf, desc := hM, HW := hHW,
      recs := hR, TH := hTH, chl := hCL, BH := hBH, codes := hSE, SEH := hSEH,
      l1 := by omega, l2 := by omega, l3 := by omega, l4 := by omega,
      l5 := by grind
      cnt := fun p hp => by rw [hcI p hp, hdOf_eq]; omega
      cntW := by rw [hdOf_eq]; omega }
  have n101 : c₂.nreg 43101 = (stk E 0).length := by
    rwd [g₂, s17]; rfl
  have n102 : c₂.nreg 43102 = (gapsB M P.sheared L E 0).length := by
    grind [gapsB]
  have I₀ : PassInv F c₂ c₂ 0 :=
    { m_le := Nat.zero_le _, r100 := (by grind), r103 := (by grind), r104 := (by grind), r101 := n101,
      sp_le := by grind, r102 := n102,
      rD := C₂.rD, rT := C₂.rT, rN := (by rw [C₂.rN, hlen]), r1a := C₂.r1a, rB := C₂.rB,
      r0 := C₂.r0, r1 := C₂.r1, rCT := C₂.rCT, rAT := C₂.rAT, rST := C₂.rST, rWT := C₂.rWT,
      rlo := C₂.rlo, rhd := C₂.rhd, r19 := C₂.r19, r23 := C₂.r23,
      low := by grind,
      stack := by grind,
      chords := fun x _ hx => by grind,
      arcs := by grind,
      frame := FrameM.refl _ _ }
  obtain ⟨c₃, k₃, x₃, hk₃, hk₃', w₃, I₃⟩ := passLoop_exec F I₀ x₂.wb_right
  have C₃ := auto C₂.frame I₃.frame
  exact ⟨c₃, _, x₁ ;; x₂ ;; x₃, by omega, by omega, w₃, C₃, F, c₂, I₃⟩
