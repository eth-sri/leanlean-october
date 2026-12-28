module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoS0CandQ1

/-!
# The sweep RAM (WP-D), answers: the side-0 stop and table candidates of a query, part 2

The blocks of `candQ` (`cIn`, `cAddr`, `cSlot`, `cRead`), the direction step `cDir`, and the
slot part `cHit` (`hit_irs`): read the slot of the log record found in the query direction and,
if it is flagged, offer its origin (`offerF`, tag `1`, the model of `C₂`).
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Set Machine Programs SweepRam
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- The registers written by the per-query procedure (outside the oracle bands, besides the
allocator). -/
def QSet (r : ℕ) : Prop := (sw 2000 ≤ r ∧ r ≤ sw 2012) ∨ (sw 4000 ≤ r ∧ r ≤ sw 4111)

attribute [grind =] QSet

/-- The frame of the per-query procedure and of its parts. -/
def FrQ (c c' : Config) : Prop :=
  (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ QSet r → r ≠ ALLOC) ∧
    c.nreg ALLOC ≤ c'.nreg ALLOC ∧ (sameBelow (c.nreg ALLOC) c'.nmem c.nmem)

theorem FrQ.trans {c₁ c₂ c₃ : Config} (h₁ : FrQ c₁ c₂) (h₂ : FrQ c₂ c₃) : FrQ c₁ c₃ :=
  ⟨fun r a b d => (auto h₂.1 r).trans (auto h₁.1 r), h₁.2.1.trans h₂.2.1,
    fun a ha => (h₂.2.2 a (by have := h₁.2.1; omega)).trans (h₁.2.2 a ha)⟩

theorem nob {r : ℕ} (h1 : 240000 ≤ r) (h2 : r < 250000) : bandOf r ∉ oracleBands :=
  not_oracle_sw h1 h2

/-! ## The blocks -/

section
variable (m f : ℕ → ℕ)

theorem cIn_val :
    regB m cIn f lsxE = f zP ∧ regB m cIn f lsxH = f zPh ∧
      ∀ q, q ≠ lsxE → q ≠ lsxH → regB m cIn f q = f q := by
  refine ⟨?_, ?_, fun q h1 h2 => ?_⟩
  · simp [cIn, regB, regI, upd, lsxE, lsxH, zP, zPh, sw]
  · simp [cIn, regB, regI, upd, lsxE, lsxH, zP, zPh, sw]
  · simp only [cIn, regB, regI]
    grind

theorem cIn_ok : okB W m cIn f := by
  simp only [cIn, okB, okI]
  grind

theorem cAddr_val (hk1 : f K1 = 1) :
    regB m cAddr f kE = m (f (sw 300) + 7 * f lsI) ∧
      regB m cAddr f kH = m (f (sw 300) + 7 * f lsI + 1) ∧
      ∀ q, q ≠ kA → q ≠ kE → q ≠ kH → regB m cAddr f q = f q := by
  refine ⟨?_, ?_, fun q h1 h2 h3 => ?_⟩
  · simp only [cAddr, regB, regI, upd, kA, kE, kH, lsI, K1, sw]
    grind
  · simp only [cAddr, regB, regI, upd, kA, kE, kH, lsI, K1, sw]
    grind
  · refine regB_other m cAddr f fun i hi => ?_
    simp only [cAddr, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dstI] <;> intro he <;> subst he <;> simp_all

theorem cAddr_ok (hk1 : f K1 = 1) (hb : f (sw 300) + 7 * f lsI + 1 ≤ W) :
    okB W m cAddr f := by
  simp only [cAddr, okB, okI, regI, upd, kA, kE, kH, lsI, K1, sw]
  grind

theorem cSlot_val :
    regB m cSlot f kS = f sB + 6 * f lsI ∧ ∀ q, q ≠ kS → regB m cSlot f q = f q := by
  refine ⟨?_, fun q h1 => ?_⟩
  · simp only [cSlot, regB, regI, upd, kS, sB, lsI, sw]
    grind
  · refine regB_other m cSlot f fun i hi => ?_
    simp only [cSlot, List.mem_cons, List.not_mem_nil, or_false] at hi
    grind [dstI]

theorem cSlot_ok (hb : f sB + 6 * f lsI ≤ W) : okB W m cSlot f := by
  simp only [cSlot, okB, okI, regI, upd, kS, sB, lsI, sw]
  grind

end

set_option hygiene false

local macro "simp_cRead" : tactic => `(tactic| (
    simp only [cRead, regB, regI, upd, kS, kF, kPe, kPh, K1, sw]
    grind))

section
variable (m f : ℕ → ℕ) (hk1 : f K1 = 1)
include hk1

theorem cRead_val :
    regB m cRead f kF = m (f kS) ∧ regB m cRead f kPe = m (f kS + 1) ∧
      regB m cRead f kPh = m (f kS + 2) ∧
      ∀ q, q ≠ kS → q ≠ kF → q ≠ kPe → q ≠ kPh → regB m cRead f q = f q := by
  refine ⟨?_, ?_, ?_, fun q h1 h2 h3 h4 => ?_⟩
  · simp_cRead
  · simp_cRead
  · simp_cRead
  · refine regB_other m cRead f fun i hi => ?_
    grind [cRead, dstI]

theorem cRead_ok (hb : f kS + 2 ≤ W) : okB W m cRead f := by
  simp only [cRead, okB, okI, regI, upd, kS, kF, kPe, kPh, K1, sw]
  grind

end

/-! ## The direction -/

theorem cDir_irs (hI : IInv W c₀ c) (hK : Consts c) (hb : c.nreg kS + 3 ≤ W) :
    IRS P W c₀ cDir c 5 (fun c' => c'.nreg kS = c.nreg kS + 3 * qS (c.nreg qD) ∧
      keeps c' c [kS] ∧ c'.nmem = c.nmem) := by
  have k1 := hK.2.1
  have k3 := hK.2.2.2.2.2.2
  unfold cDir
  by_cases h0 : c.nreg qD < c.nreg K1
  · refine (IRS.ifT h0 (IRS.skip (K := 0) hI ⟨?_, fun _ _ => rfl, rfl⟩)).mono (by norm_num)
      fun _ h => h
    unfold qS; rw [auto ite_eq_right]; ring
  · refine (IRS.ifF h0 ?_).mono (K := 3 + 2) (by norm_num) fun _ h => h
    by_cases h1 : c.nreg K1 < c.nreg qD
    · refine (IRS.ifT h1 (IRS.skip (K := 0) hI ⟨?_, fun _ _ => rfl, rfl⟩)).mono (by norm_num)
        fun _ h => h
      unfold qS; rw [auto ite_eq_right]; ring
    · refine (IRS.ifF h1 (IRS.instr1 (i := .addN kS kS K3) hI
        ⟨by grind, by omega⟩)).mono
        (by norm_num) ?_
      rintro c' rfl
      refine ⟨?_, fun q hq => ?_, rfl⟩
      · simp only [regI, upd_same, k3]
        grind
      · simp only [regI]; grind
