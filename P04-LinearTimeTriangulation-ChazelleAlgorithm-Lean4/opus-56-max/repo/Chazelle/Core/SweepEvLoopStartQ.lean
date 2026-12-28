module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvLoopStartP

/-!
# The sweep (WP-D), stage 3: the start of the event loop (task L0, the run step)

`start_irs`: the run step of `start` with the raw post `SRaw`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepRam Sweep

@[expose] public section

variable {q j W : ℕ}

section
variable (m f : ℕ → ℕ)

theorem stHead_val :
    regB m stHead f kE = f cGL ∧ regB m stHead f kH = 0 ∧ regB m stHead f kN = 0 ∧
      regB m stHead f sP = 0 ∧ regB m stHead f aF = 0 ∧ regB m stHead f dF = 0 := by
  simp only [stHead, regB, regI, upd, kE, kH, kN, sP, aF, dF, cGL, sw]
  grind

/-- The registers of the head. -/
def HdR (q : ℕ) : Prop := q = kE ∨ q = kH ∨ q = kN ∨ q = sP ∨ q = aF ∨ q = dF

attribute [grind =] HdR

theorem stHead_other (h : ¬ HdR q) : regB m stHead f q = f q :=
  regB_other m stHead f (by grind [stHead, dstI])

end

/-- A register outside all write sets of the start keeps its value along the parts. -/
def Untouched (q : ℕ) : Prop :=
  bandOf q ∉ oracleBands ∧ ¬ HdR q ∧ ¬ WS q ∧ ¬ FPR q ∧ ¬ LblR kN kL q ∧ ¬ GapR q ∧ q ≠ zX ∧
    q ≠ lC ∧ q ≠ ALLOC

attribute [grind =] Untouched

theorem untouched_of (hq : bandOf q ∉ oracleBands) (h : ¬ StR q) (ha : q ≠ ALLOC) :
    Untouched q :=
  ⟨hq, by grind, fun h' => h (ws_stR h'), fun h' => h (fpr_stR h'),
    by grind, by grind, by grind,
    by grind, ha⟩

theorem untouched_sw (hj : j < 10000)
    (h : ¬ (2400 ≤ j ∧ j ≤ 2406) ∧ ¬ (2440 ≤ j ∧ j ≤ 2442) ∧ j ≠ 2450 ∧ j ≠ 2451 ∧ j ≠ 2431 ∧
      ¬ (2480 ≤ j ∧ j < 2500) ∧ ¬ (700 ≤ j ∧ j < 2200) ∧ ¬ (2610 ≤ j ∧ j ≤ 2612) ∧
      ¬ (3000 ≤ j ∧ j < 6000)) : Untouched (sw j) := by
  refine untouched_of (not_oracle_sw (by grind) (by grind)) ?_
    (by grind)
  unfold StR
  simp only [kE, kH, kN, kL, gN, gR, sP, dF, lC, sw]
  omega

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- **The run step of the start.** -/
theorem start_irs {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} {P : Polygon} {c₀ c : Config} {J : Merge.Junction}
    {N₁ N₂ : NF} (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    {rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (hSD : StopData P J N₂ c rs ax)
    (hlay : c.nreg sB + 5 * c.nreg sC ≤ c.nreg ALLOC ∧ c.nreg aB + 5 * c.nreg sC ≤ c.nreg ALLOC)
    (hlB : c₀.nreg ALLOC ≤ c.nreg lB) (hlB7 : c.nreg lB + 7 ≤ c.nreg ALLOC)
    (hroom : c.nreg ALLOC + startK (c₀.nreg TLR) ≤ W) :
    IRS P W c₀ start c (startK (c₀.nreg TLR)) (SRaw P J N₂ rs ax c) := by
  have hlen := hSD.1
  have hlax := hSD.2.1
  unfold start startK
  unfold startK at hroom
  -- 1. the head
  refine IRS.seq (K₁ := stHead.length) (K₂ := stStepK + (stStepK + ((fposK 3 (c₀.nreg TLR) + 4) +
    ((fposK 1 (c₀.nreg TLR) + fposK 2 (c₀.nreg TLR) + 5) + 16)))) (IRS.block stHead hI (by
      simp only [stHead, okB, okI]
      grind)) ?_ |>.mono
    (by simp [stHead]) fun _ h => h
  rintro c₂ hI₂ - - hc₂
  obtain ⟨vE, vH, vN, vP, vA, vD⟩ := stHead_val c.nmem c.nreg
  have o2 : agreesOn q c₂ c, ¬ HdR q := fun q hq => by
    rw [hc₂]; exact auto stHead_other
  have m2 : c₂.nmem = c.nmem := by grind
  have e2E : c₂.nreg kE = pK0 J := by
    rw [hc₂]; show regB _ _ _ kE = _; rw [vE, (E.hM.fix hI).gl]; rfl
  have e2H : c₂.nreg kH = 0 := by rw [hc₂]; omega
  have e2N : c₂.nreg kN = 0 := by rw [hc₂]; omega
  have e2P : c₂.nreg sP = 0 := by rw [hc₂]; omega
  have e2A : c₂.nreg aF = 0 := by rw [hc₂]; omega
  have hA2 : c₂.nreg ALLOC = c.nreg ALLOC := by grind
  have sC2 : c₂.nreg sC = c.nreg sC := by grind
  have sB2 : c₂.nreg sB = c.nreg sB := by grind
  have aB2 : c₂.nreg aB = c.nreg aB := by grind
  have hSD2 : StopData P J N₂ c₂ rs ax := auto stopData_transport
  refine IRS.seq (K₁ := stStepK) (stStep_irs E hI₂ hSD2 (by omega) (by
      have hl : c₂.lblOf kN kL = [] := by grind [Config.lblOf]
      refine ⟨by omega, by omega, by omega, by omega, by grind,
        by omega, by grind, by omega, ?_⟩
      omega) e2E e2H (by omega)) ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨S3, a3, b3, fr3, A3, m3⟩
  have ws : ∀ j, j = 2600 ∨ j = 2601 ∨ j = 2602 ∨ j = 2430 ∨ j = 2400 ∨ j = 2401 ∨ j = 2451 →
      ¬ WS (sw j) := by
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [WS, LblR, zX, zE, zH, zO, zA, zN, zL, zM, aF, sP, kN, kL, sw]
  have kp3 : ∀ j, (j = 2600 ∨ j = 2601 ∨ j = 2602 ∨ j = 2430 ∨ j = 2400 ∨ j = 2401 ∨ j = 2451) →
      c₃.nreg (sw j) = c₂.nreg (sw j) := fun j hj =>
    auto fr3 _ (not_oracle_sw (by grind) (by unfold sw; omega))
      (ws j hj)
  refine IRS.seq (K₁ := stStepK) (stStep_irs E hI₃ (auto stopData_transport) (by
      grind) S3 (by grind) (by grind) (by omega)) ?_
  rintro c₄ hI₄ hA₄ hA₄' ⟨S4, a4, b4, fr4, A4, m4⟩
  have hptr : ∀ i (hi : i < rs.length), i < c₄.nreg sP ↔ P.soff J rs[i] = Lst J := by
    obtain ⟨h1a, h1b⟩ := stepRes a3 b3 0 e2P.symm
    exact ptr_char E.hP E.hNF₂ hSD.2.2.2.2.1 (s1 := c₃.nreg sP) h1a h1b a4 b4 fun i hi h => S4.2.2.2.1 i hi h
  -- 4. the label from a face
  obtain ⟨sN4, sP4, sPl4, sAt4, sLen4, sLab4, sReg4, aF4, aFi4⟩ := S4
  refine IRS.seq (K₁ := fposK 3 (c₀.nreg TLR) + 4) (stLab_irs E hI₄ aF4 (by omega)) ?_
  rintro c₅ hI₅ hA₅ hA₅' ⟨l5a, l5b, fr5, A5, m5⟩
  -- 5. the gap regions
  refine IRS.seq (K₁ := fposK 1 (c₀.nreg TLR) + fposK 2 (c₀.nreg TLR) + 5)
    (stGap_irs E hI₅ (by omega)) ?_
  rintro c₆ hI₆ hA₆ hA₆' ⟨g1, g2, g3, fr6, A6, m6⟩
  -- registers kept by stLab and stGap
  have lB6 : c₆.nreg lB = c.nreg lB := (show ∀ q, Untouched q → c₆.nreg q = c.nreg q by
      grind) _ (untouched_sw (j := 2430) (by norm_num) (by omega))
  -- 6. the log record
  refine (stLog_irs E.hK hI₆ (by omega) (by omega)).mono
    le_rfl ?_
  rintro c₇ ⟨lc7, fr7, mem7, r70, r71, r72, r73⟩
  rw [lB6] at mem7 r70 r71 r72 r73
  -- values at the end
  have k7 : keeps c₇ c₆ [zX, lC] := fr7
  have sP7 : c₇.nreg sP = c₄.nreg sP := by
    obtain ⟨h1⟩ := (show ∀ q, (q = sP ∨ q = aF) → ¬ FPR q ∧ ¬ LblR kN kL q ∧ ¬ GapR q ∧ q ≠ zX ∧ q ≠ lC ∧
      bandOf q ∉ oracleBands ∧ q ≠ ALLOC by
        rintro q (rfl | rfl) <;> refine ⟨?_, ?_, ?_, ?_, ?_, not_oracle_sw (by simp [sP, aF, sw])
          (by simp [sP, aF, sw]), by grind⟩ <;>
          simp [FPR, FR, LblR, GapR, zT, fE, fA, fR, kN, kL, gN, gR, sP, aF, zX, lC, sw]) sP (Or.inl rfl)
    grind
  have hd : ∀ j, (j = 2400 ∨ j = 2401 ∨ j = 2451) → c₇.nreg (sw j) = c₂.nreg (sw j) := by
    intro j hj
    have hj' : 2400 ≤ j ∧ j ≤ 2451 := by omega
    rw [k7 _ (by unfold zX sw; omega) (by unfold lC sw; omega)]
    refine (show ∀ q, bandOf q ∉ oracleBands → ¬ WS q → ¬ FPR q → ¬ LblR kN kL q → ¬ GapR q →
      q ≠ ALLOC → c₆.nreg q = c₂.nreg q by grind) _ (not_oracle_sw (by grind) (by grind)) ?_ ?_ ?_ ?_
      (by grind)
    · grind
    · unfold FPR FR; simp only [zT, fE, fA, fR, sw]; omega
    · unfold LblR; simp only [kN, kL, sw]; omega
    · unfold GapR; simp only [gN, gR, sw]; omega
  have hl57 : agreesOn q c₇ c₅, LblR kN kL q := by
    intro q hq
    have hq' : 242402 ≤ q ∧ q ≤ 242406 := by
      unfold LblR at hq; simp only [kN, kL, sw] at hq; omega
    rw [k7 q (by unfold zX sw; omega) (by unfold lC sw; omega)]
    exact auto fr6 q (not_oracle_sw (by omega) (by omega))
      (by unfold FPR FR; simp only [zT, fE, fA, fR, sw]; omega)
      (by unfold GapR; simp only [gN, gR, sw]; omega)
  have hlbl7 : c₇.lblOf kN kL = c₅.lblOf kN kL := lblOf_congrK hl57
  have hg67 : agreesOn q c₇ c₆, GapR q := fun q hq => by
    unfold GapR at hq
    exact k7 q (by simp only [gN, gR, zX, sw] at hq ⊢; omega)
      (by simp only [gN, gR, lC, sw] at hq ⊢; omega)
  have hlab45 : c₄.nreg aF = 1 → c₅.lblOf kN kL = c₄.lblOf kN kL := fun h =>
    lblOf_congrK (l5a h)
  have hN75 : c₇.nreg kN = c₅.nreg kN := hl57 kN (Or.inl rfl)
  have one : ∀ (cc : Config), cc.nreg kN = 1 → cc.lblOf kN kL = [cc.nreg kL] := fun cc h => by
    simp [Config.lblOf, h]
  have hnot : (∀ i (hi : i < rs.length), P.soff J rs[i] = Lst J → (ax.getD i d5).1 ≠ 1) →
      c₄.nreg aF ≠ 1 := by
    intro hall h1
    obtain ⟨i⟩ := aFi4.1 h1
    grind
  have hA7 : c₇.nreg ALLOC = c₆.nreg ALLOC := k7 _ (by simp [ALLOC, zX, sw]) (by simp [ALLOC, lC, sw])
  refine ⟨?_, ?_, ?_, lc7, by omega, fun i hi => by grind, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hd 2400 (Or.inl rfl)).trans e2E
  · exact (auto hd 2401).trans e2H
  · exact (auto hd 2451).trans (show c₂.nreg dF = 0 by rw [hc₂]; omega)
  · rw [hN75]
    by_cases h : c₄.nreg aF = 1
    · rw [l5a h kN (Or.inl rfl)]; omega
    omega
  · intro v hv
    rw [hlbl7] at hv
    by_cases h : c₄.nreg aF = 1
    · grind
    · obtain ⟨h1, h2, -⟩ := l5b h
      rw [one c₅ h1] at hv
      simp only [List.mem_singleton] at hv
      omega
  · intro i hi hik hia v hv
    have h1 : c₄.nreg aF = 1 := aFi4.2 ⟨i, (hptr i hi).2 hik, hia⟩
    grind
  · intro hall
    obtain ⟨h1⟩ := l5b (hnot hall)
    grind
  · rw [hg67 gN (Or.inl rfl)]; omega
  · intro i hi
    rw [hg67 gN (Or.inl rfl)] at hi
    rw [auto hg67 (gR + i)]
    grind
  · intro V hV
    obtain ⟨i, hi, hiV⟩ := g3 V hV
    have hi2 : i < 2 := by omega
    exact ⟨i, by rw [hg67 gN (Or.inl rfl)]; omega,
      by rw [auto hg67 (gR + i)]; omega⟩
  · rw [r70, k7 kE (by simp [kE, zX, sw]) (by simp [kE, lC, sw])]
  · rw [r71, k7 kH (by simp [kH, zX, sw]) (by simp [kH, lC, sw])]
  · rw [r72, k7 kN (by simp [kN, zX, sw]) (by simp [kN, lC, sw])]
  · intro i hi
    rw [r73 i hi, k7 (kL + i) (by unfold kL zX sw; omega) (by unfold kL lC sw; omega)]
  · intro x hx hx'
    rw [mem7 x hx', auto m6 x, auto m5 x, auto m4 x, auto m3 x, m2]
  · intro r hr hs hra
    have hu := auto untouched_of
    grind
  omega
