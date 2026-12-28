module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoS0CandInitTab

/-!
# The sweep RAM (WP-D), answers: the slot table of the side-0 candidates (the contract)

**`SweepIo.S0C.initPart (hL : LSearchSpec) : InitPartSpec`**: the initialisation `initC`
(`SweepIoS0CandInitProg`) establishes `AuxCore` (from the slot invariant `SInv` after all stop
records and table entries, `auxCore_of_sinv`), hence `Aux` (`aux_of_core`); `Aux` survives a
write of `sw 11` (`aux_sw11`).
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Machine Programs SweepRam SweepEv

@[expose] public section

variable {B κL : ℕ}

/-- **The slot table from the invariant.** -/
theorem auxCore_of_sinv {P : Polygon} {J : Merge.Junction} {N₂ : NF} {c : Config}
    (h1 : c.nreg sB + 6 * c.nreg (sw 301) ≤ c.nreg ALLOC)
    (h2 : c.nreg (sw 300) + 7 * c.nreg (sw 301) ≤ c.nreg ALLOC)
    (h3 : c.nreg (sw 200) + 5 * c.nreg (sw 201) ≤ c.nreg ALLOC)
    (h4 : c.nreg (sw 302) + 3 * (2 * N₂.nChords) ≤ c.nreg ALLOC)
    (hS : SInv P J N₂ (c.nreg (sw 200)) (c.nreg (sw 300)) (c.nreg (sw 301)) (c.nreg (sw 302))
      (c.nreg sB) c.nmem (c.nreg (sw 201)) (2 * N₂.nChords)) : AuxCore P J N₂ c :=
  ⟨h1, h2, h3, h4, hS.1, hS.2.1, hS.2.2⟩

/-- `midT` from the fields of the chain descriptor. -/
theorem midT_desc {C : Chain} {m : ℕ → ℕ} {Q : Polygon} {H : Host}
    (h : ChainDescAt m B Q H C) :
    (if m (B + 4) = 1 then 2 * m (B + 2) - 2 * m (B + 3)
      else if m (B + 3) < m (B + 2) then 2 * m (B + 3) else 0) = midT C := by
  grind [midT, ChainDescAt]

/-- The cost constant. -/
def kIn (κL : ℕ) : ℕ := 30000 + 2 * κL

attribute [grind =] kIn

theorem cost_le (κL S E K t : ℕ) (ht : 1 ≤ t) :
    27 + (4 * (6 * E) + 2) + ((kSt κL (t - 1) + 2) * S + 2) +
        ((2 * (kTb κL (t - 1) + 9) + 3) * K + 2) + 1 ≤
      kIn κL * (S + E + 2 * K + 1) * t := by
  obtain_u_2
  simp only [Nat.add_sub_cancel]
  unfold kSt kTb kIn
  grind

/-- The cost of the run part of the initialisation. -/
def kRun (κL TL S E K : ℕ) : ℕ :=
  27 + (4 * (6 * E) + 2) + ((kSt κL TL + 2) * S + 2) + ((2 * (kTb κL TL + 9) + 3) * K + 2)

attribute [grind =] kRun

section main

variable {P : Polygon} {W : ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction}
  {H : Host} {N₁ N₂ : NF} {Eb : ℕ} {c : Config} {rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
  {ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}

/-- **The run part of the initialisation** (all but the final write of `sw 620`). -/
theorem body_irs {lsS : Stmt} (hls : LSBody lsS κL)
    (e : IE P W X Ok J H N₁ N₂ Eb c rs ls) (hw : WordsBounded W c)
    (hroom : c.nreg ALLOC + kRun κL (c.nreg TLR) (c.nreg (sw 201)) (c.nreg (sw 301))
      N₂.nChords + 1 ≤ W) :
    IRS P W c (hdr ;; zeroLoop ;; stLoop lsS ;; tbLoop lsS) c
      (kRun κL (c.nreg TLR) (c.nreg (sw 201)) (c.nreg (sw 301)) N₂.nChords) (fun c' =>
        c'.nreg ipB = c.nreg ALLOC ∧ c.nreg ALLOC + 6 * c.nreg (sw 301) ≤ c'.nreg ALLOC ∧
        SInv P J N₂ (c.nreg (sw 200)) (c.nreg (sw 300)) (c.nreg (sw 301)) (c.nreg (sw 302))
          (c.nreg ALLOC) c'.nmem (c.nreg (sw 201)) (2 * N₂.nChords)) := by
  obtain ⟨-, -, -, -, -, -, -, -, d21, w21, -⟩ := e.hA.hst
  have hWc := hw.1 ALLOC
  have f2 := d21.2.2.2.1
  have f3 := d21.2.2.2.2.1
  have hWm := e.hA.hWm
  have hmm : J.right.m ≤ J.whole.m := sideChain_m_le J 1
  have hst := e.st0
  unfold kRun at hroom ⊢
  refine (IRS.seq (K₂ := (4 * (6 * c.nreg (sw 301)) + 2) + (((kSt κL (c.nreg TLR) + 2) * c.nreg (sw 201) + 2) + ((2 * (kTb κL (c.nreg TLR) + 9) + 3) * N₂.nChords + 2)))
    (auto hdr_irs ⟨hw, by omega, le_rfl, by omega, by grind⟩ e.hA.hK (by have := w21.1; omega) _ (by
      grind [Chain.topIdx])) ?_).mono (by omega) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨a1, a2, a3, a4, a5, a6⟩
  have c1A : c₁.nreg ALLOC = c.nreg ALLOC := by grind
  refine IRS.seq (auto (zeroLoop_irs hI₁ (e.hA.hK.fix hI₁) a2 (by omega)
    (by omega)).mono _ fun _ h => h) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨z1, z2, z3, z4⟩
  rw [c1A] at z3
  have nA : ∀ r, r = ipB ∨ r = ipX ∨ r = ipJ ∨ r = ipKc ∨ r = ipM5 ∨ r = ipM6 → r ≠ ALLOC := by
    grind
  have b2 : c₂.nreg ipB = c.nreg ALLOC := by grind
  refine IRS.seq
    (auto stLoop_irs hls e hI₂ b2 _ _ (auto SInv.zero)) ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨p1, p2, p3⟩
  have pr : agreesOn r c₃ c₁, PReg r := by grind
  refine (auto tbLoop_irs hls e hI₃ ((pr _ (Or.inl rfl)).trans a1) _
    _
    (by grind [midT_desc])
    ((pr _ (by grind)).trans a4)
    ((pr _ (by grind)).trans (a5.trans e.hA.hK₂))).mono le_rfl ?_
  rintro c' ⟨t1, t2, t3⟩
  exact ⟨t2.trans ((pr _ (Or.inl rfl)).trans a1), by omega, t3⟩

/-- **The initialisation of the side-0 stop and table candidates.** -/
theorem initPart (hL : LSearchSpec) : InitPartSpec := by
  obtain ⟨lsS, κL, hls⟩ := hL
  refine ⟨initC lsS, fun _ => kIn κL, fun P W X Ok J H N₁ N₂ Eb c hw hA hroom => ?_,
    fun P J N₂ c v h => aux_sw11 h⟩
  obtain ⟨rs, ls, od⟩ := OD.of_out hA.hout
  simp only [rd_sw] at hroom ⊢
  have hcost := auto cost_le κL (c.nreg (sw 201)) (c.nreg (sw 301)) N₂.nChords (c.nreg TLR + 1)
  simp only [Nat.add_sub_cancel] at hcost
  obtain ⟨c₁, k₁, ex₁, hk₁, hI₁, hfr₁, q1⟩ :=
    auto body_irs hls ⟨hA, od⟩
  unfold kRun at hk₁
  obtain ⟨r₁, rr₁, o₁, a₁⟩ := hfr₁
  have nS : ∀ r, bandOf r ∉ sweepBands ∪ oracleBands → r ≠ sB := by
    grind
  have hsA : ALLOC ≠ sB := by grind
  refine ⟨_, k₁ + 1, Exec.seq ex₁ (Exec.copyN hI₁.hw sB ipB), by omega, ?_, fun j hj hj' => ?_, ?_⟩
  · refine ⟨by grind, by grind, hI₁.hm,
      hI₁.hrm, o₁, ?_, ?_⟩
    all_goals grind
  · simp only
    rw [auto upd_other]
    exact auto hI₁.hin
  · apply aux_of_core
    have fx : ∀ k, k < 700 → k ≠ 620 →
        (upd c₁.nreg sB (c₁.nreg ipB)) (sw k) = c.nreg (sw k) := fun k hk h620 => by
      rw [auto upd_other]
      exact auto hI₁.hin
    have hB : (upd c₁.nreg sB (c₁.nreg ipB)) sB = c.nreg ALLOC := by grind
    have hAl : (upd c₁.nreg sB (c₁.nreg ipB)) ALLOC = c₁.nreg ALLOC := by grind
    have hlog := hA.hlog
    have hst := hA.hstops
    have htw := hA.htabw
    simp only [rd_sw] at hlog hst htw
    grind [auxCore_of_sinv]
