module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvTasks3

/-!
# The sweep (WP-D), stage 3: the preparation (task P)

`prep`: from a configuration whose allocator is the table base `cTB`, zero the `6 K₂` words of the
endpoint table (in particular the flags at `cTB + 3 j`, `j < 2 K₂`), raising the allocator past
the table one word at a time; then set the log base `lB` to the allocator, `lC = 0`, and raise the
allocator by `7 · 16 (K₁ + K₂ + 1)` words (one word per step, like `put4`).

`prepTask : PrepTask` (cost `400 (K₁ + K₂ + 1)`).  Scratch registers `sw 2480 … 2490` (`PR`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam

@[expose] public section

/-! ## Registers and program -/

variable {T U K₁ K₂ : ℕ}

/-- The chord counts `K₂`, `K₁`, the table end, the sum `K₁ + K₂ + 1` and its multiples, the log
end. -/
def pK2 : ℕ := sw 2480
def pK1 : ℕ := sw 2481
def pT : ℕ := sw 2482
def pS : ℕ := sw 2483
def p2 : ℕ := sw 2484
def p4 : ℕ := sw 2485
def p8 : ℕ := sw 2486
def p16 : ℕ := sw 2487
def p32 : ℕ := sw 2488
def p64 : ℕ := sw 2489
def pU : ℕ := sw 2490

attribute [grind =] pK2 pK1 pT pS p2 p4 p8 p16 p32 p64 pU

/-- The head: read `K₂`, `K₁`; the table end `pT = ALLOC + 6 K₂`. -/
def prepHead : List Instr :=
  [.loadN pK2 (sw 4), .loadN pK1 (sw 3), .copyN pT ALLOC, .addN pT pT pK2, .addN pT pT pK2,
    .addN pT pT pK2, .addN pT pT pK2, .addN pT pT pK2, .addN pT pT pK2]

/-- Zero the table, one word per iteration. -/
def zeroLoop : Stmt :=
  .whileLtN ALLOC pT (.instr (.storeN ALLOC K0) ;; .instr (.addN ALLOC ALLOC K1))

/-- The middle: `lB`, `lC`, and the log end `pU = ALLOC + 112 (K₁ + K₂ + 1)`. -/
def prepMid : List Instr :=
  [.copyN lB ALLOC, .copyN lC K0, .addN pS pK1 pK2, .addN pS pS K1, .addN p2 pS pS,
    .addN p4 p2 p2, .addN p8 p4 p4, .addN p16 p8 p8, .addN p32 p16 p16, .addN p64 p32 p32,
    .copyN pU ALLOC, .addN pU pU p16, .addN pU pU p32, .addN pU pU p64]

/-- Raise the allocator to `pU`, one word per iteration. -/
def allocLoop : Stmt := .whileLtN ALLOC pU (.instr (.addN ALLOC ALLOC K1))

/-- **The preparation.** -/
def prep : Stmt := block prepHead ;; zeroLoop ;; block prepMid ;; allocLoop

/-! ## Steps -/

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

section
variable (hI : IInv W c₀ c)
include hI

/-- One word of allocation. -/
theorem allocOne_irs (hK1 : c.nreg K1 = 1) (hroom : c.nreg ALLOC + 1 ≤ W) :
    IRS P W c₀ (.instr (.addN ALLOC ALLOC K1)) c 1
      (fun c' => c' = { c with nreg := upd c.nreg ALLOC (c.nreg ALLOC + 1) }) := by
  have ex := auto Exec.addN (P := P) hI.hw ALLOC ALLOC K1
  rw [hK1] at ex
  exact auto IRS.ofExec hI ex le_rfl _ rfl _ rfl rfl
    (by simp) (by simp) rfl

/-- The zeroing loop. -/
theorem zeroLoop_irs (hK : Consts c) (hT : c.nreg pT = T)
    (hAT : c.nreg ALLOC ≤ T) (hroom : c.nreg ALLOC + 4 * (T - c.nreg ALLOC) ≤ W) :
    IRS P W c₀ zeroLoop c (4 * (T - c.nreg ALLOC) + 2) (fun c' =>
      c'.nreg ALLOC = T ∧ keeps c' c [ALLOC] ∧
      (∀ x, c.nreg ALLOC ≤ x → x < T → c'.nmem x = 0) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  set A := c.nreg ALLOC with hA
  have k0 := hK.1
  have k1 := hK.2.1
  have nT : pT ≠ ALLOC := by grind
  have n0 : K0 ≠ ALLOC := by grind
  have n1 : K1 ≠ ALLOC := by grind
  let I : Config → Prop := fun c' => A ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ T ∧
    keeps c' c [ALLOC] ∧
    (∀ x, A ≤ x → x < c'.nreg ALLOC → c'.nmem x = 0) ∧
    (sameBelow A c'.nmem c.nmem)
  have h := IRS.while (P := P) (a := ALLOC) (b := pT)
    (body := .instr (.storeN ALLOC K0) ;; .instr (.addN ALLOC ALLOC K1)) I
    (fun c' => T - c'.nreg ALLOC) 2
    (by grind) ?_ hI
    (by grind) (by omega)
  · refine (h.mono (by omega) ?_)
    grind
  · intro c' hI' hc hlt hroom'
    rw [(show ∀ c', I c' → c'.nreg pT = T by grind) c' hc] at hlt
    obtain ⟨h1⟩ := hc
    refine IRS.seq (K₂ := 1) (IRS.store hI' hI'.hA) ?_
    rintro c₁ hI₁ - - rfl
    refine (allocOne_irs hI₁ (by grind) (by grind)).mono le_rfl ?_
    rintro c'' rfl
    grind

/-- The allocation loop. -/
theorem allocLoop_irs (hK : Consts c) (hU : c.nreg pU = U)
    (hAU : c.nreg ALLOC ≤ U) (hroom : c.nreg ALLOC + 3 * (U - c.nreg ALLOC) ≤ W) :
    IRS P W c₀ allocLoop c (3 * (U - c.nreg ALLOC) + 2) (fun c' =>
      c'.nreg ALLOC = U ∧ keeps c' c [ALLOC] ∧ c'.nmem = c.nmem) := by
  set A := c.nreg ALLOC with hA
  have k1 := hK.2.1
  have nU : pU ≠ ALLOC := by grind
  have n1 : K1 ≠ ALLOC := by grind
  let I : Config → Prop := fun c' => A ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ U ∧
    keeps c' c [ALLOC] ∧ c'.nmem = c.nmem
  have h := IRS.while (P := P) (a := ALLOC) (b := pU)
    (body := .instr (.addN ALLOC ALLOC K1)) I (fun c' => U - c'.nreg ALLOC) 1
    (by grind) ?_ hI
    (by grind) (by omega)
  · refine (h.mono (by omega) ?_)
    grind
  · intro c' hI' hc hlt hroom'
    rw [(show ∀ c', I c' → c'.nreg pU = U by grind) c' hc] at hlt
    obtain ⟨h1⟩ := hc
    refine (allocOne_irs hI' (by grind) (by omega)).mono le_rfl ?_
    rintro c'' rfl
    grind

/-- The head. -/
theorem prepHead_irs (h2 : c.nmem (c.nreg (sw 4)) = K₂)
    (h1 : c.nmem (c.nreg (sw 3)) = K₁) (hroom : c.nreg ALLOC + 6 * K₂ ≤ W) :
    IRS P W c₀ (block prepHead) c 9 (fun c' => c'.nreg pK2 = K₂ ∧ c'.nreg pK1 = K₁ ∧
      c'.nreg pT = c.nreg ALLOC + 6 * K₂ ∧
      keeps c' c [pK2, pK1, pT] ∧ c'.nmem = c.nmem) := by
  simp only [sw, ALLOC] at h1 h2 hroom
  refine (IRS.block prepHead hI ?_).mono le_rfl ?_
  · simp [prepHead, okB, okI, regI, upd, pK2, pK1, pT, sw, ALLOC, IScr, h2]
    omega
  · rintro c' rfl
    simp [prepHead, regB, regI, upd, pK2, pK1, pT, sw, ALLOC, h1, h2]
    grind

/-- The middle block. -/
theorem prepMid_irs (hK : Consts c) (h1 : c.nreg pK1 = K₁)
    (h2 : c.nreg pK2 = K₂) (hroom : c.nreg ALLOC + 112 * (K₁ + K₂ + 1) ≤ W) :
    IRS P W c₀ (block prepMid) c 14 (fun c' => c'.nreg lB = c.nreg ALLOC ∧ c'.nreg lC = 0 ∧
      c'.nreg pU = c.nreg ALLOC + 112 * (K₁ + K₂ + 1) ∧
      (agreesOn r c' c, r ≠ lB → r ≠ lC → (r < pS ∨ pU < r)) ∧ c'.nmem = c.nmem) := by
  have k0 := hK.1
  have k1 := hK.2.1
  simp only [K0, K1, sw, ALLOC, pK1, pK2] at h1 h2 hroom k0 k1
  refine (IRS.block prepMid hI ?_).mono le_rfl ?_
  · simp [prepMid, okB, okI, regI, upd, pK2, pK1, pS, p2, p4, p8, p16, p32, p64, pU, lB, lC, sw,
      ALLOC, IScr, K0, K1, h1, h2, k1]
    omega
  · rintro c' rfl
    simp [prepMid, regB, regI, upd, pK2, pK1, pS, p2, p4, p8, p16, p32, p64, pU, lB, lC, sw,
      ALLOC, K0, K1, h1, h2, k0, k1]
    grind

end

theorem nw₁' {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
    {J : Merge.Junction} {N₁ N₂ : NF} (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂)
    (hI : IInv W c₀ c) : NFWithin c.nmem (c.nreg (sw 3)) (c.nreg ALLOC) N₁ := by
  rw [auto hI.hin]
  exact (E.hNW₁.transport (hI.hm)).mono hI.hA

/-- **Task P: the preparation.** -/
theorem prepTask : PrepTask := by
  refine ⟨prep, 400, ?_⟩
  intro sh Bs F X Ok P W c₀ c J N₁ N₂ E hI hAc hroom
  have h2 : c.nmem (c.nreg (sw 4)) = N₂.nChords := (E.nw₂' hI).nfAt.1
  have h1 : c.nmem (c.nreg (sw 3)) = N₁.nChords := (nw₁' E hI).nfAt.1
  set K₁ := N₁.nChords with hK₁
  set K₂ := N₂.nChords with hK₂
  set t := K₁ + K₂ + 1 with ht
  set A := c.nreg ALLOC with hA
  refine IRS.mono (K := 9 + ((4 * (A + 6 * K₂ - A) + 2) + (14 + (3 * (A + 6 * K₂ + 112 * t -
    (A + 6 * K₂)) + 2)))) ?_ (by omega) fun _ h => h
  refine IRS.seq (auto prepHead_irs) ?_
  rintro c₁ hI₁ - - ⟨a2, a1, aT, afr⟩
  have e1A : c₁.nreg ALLOC = A := by grind
  refine IRS.seq (auto (zeroLoop_irs hI₁ (E.hK.fix hI₁) aT (by omega) (by omega)).mono _ fun _ h => h) ?_
  rintro c₂ hI₂ - - ⟨z1, z2, z3, z4⟩
  rw [e1A] at z3 z4
  refine IRS.seq (auto prepMid_irs hI₂ (E.hK.fix hI₂) (by rwd [z2, a1]) (by rwd [z2, a2])) ?_
  rintro c₃ hI₃ - - ⟨m1, m2, m3, m4, m5⟩
  rw [z1] at m1 m3
  have e3A : c₃.nreg ALLOC = A + 6 * K₂ := by
    grind
  refine (allocLoop_irs hI₃ (E.hK.fix hI₃) m3 (by omega) (by omega)).mono (by omega) ?_
  rintro c' ⟨f1, f2, f3⟩
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, by grind, fun r hr hpr hra => ?_⟩
  · rw [f3, m5, hAc.symm]; grind
  all_goals grind
