module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvKey2Skip

/-!
# The sweep (WP-D), stage 3: the next key (task K), the other steps

* `pre`: the key `(kE, kH)` := the least candidate, `dF = 0`, the flag `kqB` (the best candidate
  is at the key, one `callOff`), the label list under construction (the best's labels if `kqB`,
  else empty): `pre_irs`;
* `finLab`: the label list is copied to `(kN, kL)` iff `kqB = 1 ∨ kqA = 1`: `fin_irs`;
* `writeLog`: the log record `(kE, kH, kN, kL … kL + 3)` at `lB + 7 lC`, `lC += 1`:
  `writeLog_irs`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepPrim SweepRam Sweep

@[expose] public section

/-! ## The program -/

/-- Set the key and reset the flags. -/
def setKL : List Instr :=
  [.copyN kE kqE, .copyN kH kqH, .constN dF 0, .constN kqB 0, .constN kqA 0]

/-- The flag "the best candidate is at the key". -/
def bestAt : Stmt :=
  kqIsOne bF (callOff (sw 2) kE kH bE bH cGW kqO ;; .ifLtN K0 kqO .skip (block [.constN kqB 1]))

/-- Copy the best's labels. -/
def cpBestL : List Instr :=
  [.copyN kqN bN, .copyN kqL bL, .copyN (kqL + 1) (bL + 1), .copyN (kqL + 2) (bL + 2),
    .copyN (kqL + 3) (bL + 3)]

/-- The initial label list under construction. -/
def initLab : Stmt := .ifLtN K0 kqB (block cpBestL) (block [.constN kqN 0])

/-- The steps before the skipping. -/
def kqPre : Stmt := block setKL ;; bestAt ;; initLab

/-- Copy the label list under construction to `(kN, kL)`. -/
def cpLabL : List Instr :=
  [.copyN kN kqN, .copyN kL kqL, .copyN (kL + 1) (kqL + 1), .copyN (kL + 2) (kqL + 2),
    .copyN (kL + 3) (kqL + 3)]

/-- **The new label list** (iff `kqB = 1 ∨ kqA = 1`). -/
def finLab : Stmt := .ifLtN K0 kqB (block cpLabL) (.ifLtN K0 kqA (block cpLabL) .skip)

/-- The address of the log record: `kqX = lB + 7 lC`. -/
def logAddrL : List Instr :=
  [.addN kqY lC lC, .addN kqX kqY kqY, .addN kqX kqX kqY, .addN kqX kqX lC, .addN kqX kqX lB]

/-- The registers of the log record. -/
def logRegs : List ℕ := [kE, kH, kN, kL, kL + 1, kL + 2, kL + 3]

/-- **The log record.** -/
def writeLog : Stmt :=
  block logAddrL ;; storeL kqX logRegs ;; block [.addN lC lC K1]

/-- The registers `pre` writes. -/
def PreR (r : ℕ) : Prop :=
  r = kE ∨ r = kH ∨ r = dF ∨ r = kqB ∨ r = kqA ∨ r = kqO ∨ r = kqO + 1 ∨ LblR kqN kqL r

attribute [grind =] PreR

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c d : Config} {J : Merge.Junction} {N₁ N₂ : NF}

/-- A copy of a label list. -/
theorem kqLblOf_copy {c c' : Config} {N L N' L' : ℕ} (hN : c'.nreg N' = c.nreg N)
    (hL : ∀ i, i < 4 → c'.nreg (L' + i) = c.nreg (L + i)) : c'.lblOf N' L' = c.lblOf N L := by
  unfold Config.lblOf
  rw [hN]
  apply List.map_congr_left
  grind

set_option hygiene false

local macro "refine_mono" : tactic => `(tactic| (
    refine IRS.mono (auto IRS.ifF _ (IRS.block _ hI₂
      ⟨⟨by grind, by omega⟩, trivial⟩)) (by norm_num) ?_
    rintro d' hd'))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **The steps before the skipping.** -/
theorem pre_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hId : IInv W c₀ d)
    (hpk : P.PosW J (d.nreg kqE) (d.nreg kqH))
    (hbP : d.nreg bF = 1 → P.PosW J (d.nreg bE) (d.nreg bH))
    (hmin : d.nreg bF = 1 →
      P.offK J (d.nreg kqE) (d.nreg kqH) ≤ P.offK J (d.nreg bE) (d.nreg bH))
    (hroom : d.nreg ALLOC + 11030 ≤ W) :
    IRS P W c₀ kqPre d 11030 (fun d' =>
      EFr PreR d d' ∧ d'.nreg kE = d.nreg kqE ∧ d'.nreg kH = d.nreg kqH ∧ d'.nreg dF = 0 ∧
      d'.nreg kqA = 0 ∧ d'.nreg kqB ≤ 1 ∧
      (d'.nreg kqB = 1 ↔ (d.nreg bF = 1 ∧
        P.offK J (d.nreg bE) (d.nreg bH) = P.offK J (d.nreg kqE) (d.nreg kqH))) ∧
      (d'.nreg kqB = 1 → d'.nreg kqN = d.nreg bN ∧ d'.lblOf kqN kqL = d.lblOf bN bL) ∧
      (d'.nreg kqB ≠ 1 → d'.lblOf kqN kqL = [] ∧ d'.nreg kqN = 0)) := by
  refine (IRS.seq (K₁ := 5) (K₂ := 11025) (IRS.block setKL hId (by
    simp only [setKL, okB, okI]
    grind)) ?_).mono le_rfl
    fun _ h => h
  rintro d₁ hI₁ hA₁ hA₁' hd₁
  have v1 : d₁.nreg kE = d.nreg kqE := by rw [hd₁]; simp [setKL, regB, regI, upd, kE, kH, dF, kqB, kqA, kqE, sw]
  have v2 : d₁.nreg kH = d.nreg kqH := by rw [hd₁]; simp [setKL, regB, regI, upd, kE, kH, dF, kqB, kqA, kqH, sw]
  have v3 : d₁.nreg dF = 0 := by rw [hd₁]; simp [setKL, regB, regI, upd, kE, kH, dF, kqB, kqA, sw]
  have v4 : d₁.nreg kqB = 0 := by rw [hd₁]; simp [setKL, regB, regI, upd, kE, kH, dF, kqB, kqA, sw]
  have v5 : d₁.nreg kqA = 0 := by rw [hd₁]; simp [setKL, regB, regI, upd, kE, kH, dF, kqB, kqA, sw]
  have fr1 : EFr PreR d d₁ := by
    rw [hd₁]; exact auto kqEfr_block _ (by simp [setKL, dstI, PreR])
  have kp1 : agreesOn r d₁ d, ¬ PreR r → 240000 ≤ r ∧ r < 250000 := fun r h1 h2 =>
    fr1.kkeep h1 h2
  have eBF : d₁.nreg bF = d.nreg bF := auto kp1 _ _ (by kqr)
  have eBE : d₁.nreg bE = d.nreg bE := auto kp1 _ _ (by kqr)
  have eBH : d₁.nreg bH = d.nreg bH := auto kp1 _ _ (by kqr)
  refine IRS.seq (K₂ := 10) (show IRS P W c₀ bestAt d₁ 11015 (fun d₂ => EFr PreR d₁ d₂ ∧ d₂.nreg kqB ≤ 1 ∧
      (d₂.nreg kqB = 1 ↔ (d.nreg bF = 1 ∧
        P.offK J (d.nreg bE) (d.nreg bH) = P.offK J (d.nreg kqE) (d.nreg kqH))) ∧
      (agreesOn r d₂ d₁, r = kE ∨ r = kH ∨ r = dF ∨ r = kqA)) by
      refine kqIsOne_irs hI₁ (E.hK.fix hI₁) (fun h1 => ?_) fun h1 => ?_
      · rw [eBF] at h1
        have hbp := hbP h1
        have hgw₁ := E.gw' hI₁
        refine IRS.seq (K₂ := 3) (auto callOff_irs hI₁ (E.ctxW' hI₁)
          _
          _ (by rw [v1]; exact hpk.1)
          (by rw [eBE]; exact hbp.1) (by rw [hgw₁]; exact kqGW_lt J) (by rw [v1, v2]; exact hpk.2.1)
          (by rw [eBE, eBH]; exact hbp.2.1) (by rw [v1, v2]; exact hpk.2.2)
          (by rw [eBE, eBH]; exact hbp.2.2)) ?_
        rintro d₂ hI₂ hA₂ hA₂' ⟨b1, -, k₂, ha₂, hm₂⟩
        rw [show ((d₁.nreg cGW : ℕ)) = (gW J) by grind, v1, v2, eBE, eBH] at b1
        change BitIs d₂ kqO (P.offK J (d.nreg kqE) (d.nreg kqH) <
          P.offK J (d.nreg bE) (d.nreg bH)) at b1
        have fr2 : EFr PreR d₁ d₂ := ⟨by grind, ha₂, hm₂⟩
        have kp2 : agreesOn r d₂ d₁, r = kE ∨ r = kH ∨ r = dF ∨ r = kqA ∨ r = kqB := by
          intro r hr
          have hr' : r = 242400 ∨ r = 242401 ∨ r = 242451 ∨ r = 242488 ∨ r = 242487 := by
            grind
          exact k₂ r (not_oracle_sw (by omega) (by omega)) (by unfold kqO sw; omega)
            (by unfold kqO sw; omega) (by unfold ALLOC; omega)
        have k02 := (E.hK.fix hI₂).1
        by_cases h2 : d₂.nreg K0 < d₂.nreg kqO
        · rw [k02] at h2
          have hlt := b1.2.1 (by have := b1.1; omega)
          refine IRS.mono (K := 0 + 2) (auto IRS.ifT _ (IRS.skip hI₂ rfl))
            (by norm_num) ?_
          rintro d' rfl
          have eB : d₂.nreg kqB = 0 := by grind
          refine ⟨fr2, by omega, ⟨by omega, by grind⟩,
            by grind⟩
        · rw [k02] at h2
          have hnlt : ¬ P.offK J (d.nreg kqE) (d.nreg kqH) < P.offK J (d.nreg bE) (d.nreg bH) :=
            fun h => by have := b1.2.2 h; omega
          refine_mono
          have w1 : d'.nreg kqB = 1 := by rw [hd']; simp [regB, regI]
          have w2 : keeps d' d₂ [kqB] := fun r hr => by
            rw_hd
          refine ⟨fr2.trans ⟨by grind,
            by rw [w2 ALLOC (by kqr)], fun a _ => by rw [hd']⟩, by omega,
            by grind, fun r hr => ?_⟩
          grind
      · exact ⟨EFr.refl _ _, by grind⟩) ?_
  rintro d₂ hI₂ hA₂ hA₂' ⟨fr2, hb1⟩
  have hK₂ := E.hK.fix hI₂
  have common : ∀ d' : Config, EFr PreR d₂ d' → d'.nreg kqB = d₂.nreg kqB →
      (agreesOn r d' d₂, r = kE ∨ r = kH ∨ r = dF ∨ r = kqA) →
      EFr PreR d d' ∧ d'.nreg kE = d.nreg kqE ∧ d'.nreg kH = d.nreg kqH ∧ d'.nreg dF = 0 ∧
      d'.nreg kqA = 0 ∧ d'.nreg kqB ≤ 1 ∧
      (d'.nreg kqB = 1 ↔ (d.nreg bF = 1 ∧
        P.offK J (d.nreg bE) (d.nreg bH) = P.offK J (d.nreg kqE) (d.nreg kqH))) := by
    intro d' fr hB' hk
    refine ⟨fr1.trans (fr2.trans fr), ?_, ?_, ?_, ?_, by grind⟩
    all_goals grind
  unfold initLab
  by_cases h3 : d₂.nreg K0 < d₂.nreg kqB
  · rw [hK₂.1] at h3
    refine IRS.mono (K := 5 + 2) (IRS.ifT (by rw [hK₂.1]; omega) (IRS.block cpBestL hI₂ (by
      simp only [cpBestL, okB, okI]
      grind)))
      (by norm_num) ?_
    rintro d' hd'
    have fr3 : EFr PreR d₂ d' := by
      rw [hd']; exact auto kqEfr_block _ (by simp [cpBestL, dstI, PreR, LblR, kqN, kqL, sw])
    have w0 : agreesOn r d' d₂, r = kE ∨ r = kH ∨ r = dF ∨ r = kqA ∨ r = kqB := by
      intro r hr
      rw [hd']
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [cpBestL, regB, regI, upd, kE, kH, dF, kqA, kqB, kqN, kqL, sw]
    have wN : d'.nreg kqN = d.nreg bN := by
      rw [hd', ← (fr2.kkeep (by unfold PreR; kqr) (by kqr)).trans
          (kp1 _ (by unfold PreR; kqr) (by kqr))]; simp [cpBestL, regB, regI, upd, kqN, kqL, bN, bL, sw]
    have wL : ∀ i, i < 4 → d'.nreg (kqL + i) = d.nreg (bL + i) := by
      intro i hi
      rw [← (fun i hi =>
          (fr2.kkeep (by unfold PreR; kqr) (by kqr)).trans (kp1 _ (by unfold PreR; kqr) (by kqr))) i hi, hd']
      interval_cases i <;> simp [cpBestL, regB, regI, upd, kqN, kqL, bN, bL, sw]
    grind [kqLblOf_copy]
  · rw [hK₂.1] at h3
    have hB0 : d₂.nreg kqB ≠ 1 := by omega
    refine_mono
    have wN : d'.nreg kqN = 0 := by rw [hd']; simp [regB, regI]
    have w0 : keeps d' d₂ [kqN] := fun r hr => by
      rw_hd
    obtain ⟨c1⟩ := auto common d' (by rw [hd']; exact auto kqEfr_block _ (by simp [dstI, PreR, LblR]))
    grind [Config.lblOf]

section
variable (hId : IInv W c₀ d) (hK₀ : Consts c₀)
include hId hK₀

/-- **The new label list.** -/
theorem fin_irs (hB : d.nreg kqB ≤ 1)
    (hA : d.nreg kqA ≤ 1) :
    IRS P W c₀ finLab d 9 (fun d' =>
      (agreesOn r d' d, ¬ LblR kN kL r) ∧ d'.nmem = d.nmem ∧
      ((d.nreg kqB = 1 ∨ d.nreg kqA = 1) →
        d'.lblOf kN kL = d.lblOf kqN kqL ∧ d'.nreg kN = d.nreg kqN) ∧
      (¬ (d.nreg kqB = 1 ∨ d.nreg kqA = 1) → ∀ r, d'.nreg r = d.nreg r)) := by
  have hK := hK₀.fix hId
  have cp : IRS P W c₀ (block cpLabL) d 5 (fun d' =>
      (agreesOn r d' d, ¬ LblR kN kL r) ∧ d'.nmem = d.nmem ∧
      ((d.nreg kqB = 1 ∨ d.nreg kqA = 1) →
        d'.lblOf kN kL = d.lblOf kqN kqL ∧ d'.nreg kN = d.nreg kqN)) := by
    refine (IRS.block cpLabL hId (by
      simp only [cpLabL, okB, okI]
      grind)).mono le_rfl ?_
    rintro d' hd'
    have wN : d'.nreg kN = d.nreg kqN := by
      rw [hd']; simp [cpLabL, regB, regI, upd, kN, kL, kqN, kqL, sw]
    refine ⟨fun r hr => ?_, by grind, fun _ => ⟨kqLblOf_copy wN fun i hi => ?_, wN⟩⟩
    · have h1 : r ≠ kL := by grind
      have h2 : r ≠ kL + 1 := by grind
      rw [hd']
      simp only [cpLabL, regB, regI]
      grind
    · rw [hd']
      interval_cases i <;> simp [cpLabL, regB, regI, upd, kN, kL, kqN, kqL, sw]
  unfold finLab
  by_cases h1 : d.nreg K0 < d.nreg kqB
  · refine (IRS.ifT h1 cp).mono (by norm_num) fun _ ⟨a, b, e⟩ => ⟨a, b, e, fun h => ?_⟩
    exact absurd (auto Or.inl) h
  · refine (IRS.ifF (K := 5 + 2) h1 ?_).mono (by norm_num) fun _ h => h
    by_cases h2 : d.nreg K0 < d.nreg kqA
    · refine (IRS.ifT h2 cp).mono le_rfl fun _ ⟨a, b, e⟩ => ⟨a, b, e, fun h => ?_⟩
      exact absurd (auto Or.inr) h
    · refine IRS.ifF h2 (IRS.skip hId ⟨by omega, rfl, fun h => ?_, by omega⟩)
      rw [hK.1] at h1 h2; omega

/-- **The log record.** -/
theorem writeLog_irs (hA : c₀.nreg ALLOC ≤ d.nreg lB)
    (hW : d.nreg lB + 7 * d.nreg lC + 7 ≤ W) :
    IRS P W c₀ writeLog d 20 (fun d' =>
      d'.nreg lC = d.nreg lC + 1 ∧ keeps d' d [kqX, kqY, lC] ∧
      d'.nmem (d.nreg lB + 7 * d.nreg lC) = d.nreg kE ∧
      d'.nmem (d.nreg lB + 7 * d.nreg lC + 1) = d.nreg kH ∧
      d'.nmem (d.nreg lB + 7 * d.nreg lC + 2) = d.nreg kN ∧
      (∀ i, i < 4 → d'.nmem (d.nreg lB + 7 * d.nreg lC + 3 + i) = d.nreg (kL + i)) ∧
      (∀ y, (y < d.nreg lB + 7 * d.nreg lC ∨ d.nreg lB + 7 * d.nreg lC + 7 ≤ y) →
        d'.nmem y = d.nmem y)) := by
  have hK1 := (hK₀.fix hId).2.1
  refine IRS.seq (K₂ := 15) (IRS.block logAddrL hId (by
    simp [logAddrL, okB, okI, regI, upd, kqX, kqY, lC, lB, sw, IScr]
    grind)) ?_
  rintro d₁ hI₁ - - hd₁
  have a1 : d₁.nreg kqX = d.nreg lB + 7 * d.nreg lC := by
    rw [hd₁]; simp [logAddrL, regB, regI, upd, kqX, kqY, lC, lB, sw]; ring
  have a2 : keeps d₁ d [kqX, kqY] := fun r h1 h2 => by
    rw [hd₁]; simp [logAddrL, regB, regI, upd, h1, h2]
  refine IRS.seq (K₂ := 1) (auto storeL_irs _
    (by kqr) logRegs hI₁ (hK₀.fix hI₁).2.1 (by simp [logRegs, kE, kH, kN, kL, kqX, sw])
    _ (by rw [a1]; simp [logRegs]; omega)) ?_
  rintro d₂ hI₂ - - ⟨s1, s2, s3⟩
  refine (IRS.block [.addN lC lC K1] hI₂ (by grind [okB, okI])).mono le_rfl ?_
  rintro d' hd'
  have w2 : keeps d' d₂ [lC] := fun r hr => by
    rw_hd
  have wm : d'.nmem = d₂.nmem := by grind
  have kr : keeps d₂ d [kqX, kqY] := by grind
  have st : ∀ i h,
      d'.nmem (d.nreg lB + 7 * d.nreg lC + i) = d.nreg (logRegs[i]) := by
    intro i h
    have h7 : i < 7 := by simpa [logRegs] using h
    grind [logRegs]
  refine ⟨by rw [hd']; simp [regB, regI, (hK₀.fix hI₂).2.1, show d₂.nreg lC = d.nreg lC by grind], by grind,
    by simpa [logRegs] using st 0 (by simp [logRegs]), by simpa [logRegs] using st 1 (by simp [logRegs]),
    by simpa [logRegs] using st 2 (by simp [logRegs]), fun i hi => ?_,
    fun y hy => by rw [wm, s2 y (by rw [a1]; simpa [logRegs] using hy), show d₁.nmem = d.nmem by grind]⟩
  have := st (3 + i) (by simp [logRegs]; omega)
  rw [← Nat.add_assoc] at this
  rw [this]
  interval_cases i <;> simp [logRegs]
