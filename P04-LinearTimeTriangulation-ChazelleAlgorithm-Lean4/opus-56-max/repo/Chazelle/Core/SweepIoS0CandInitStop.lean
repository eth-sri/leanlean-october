module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoS0CandInitEnv

/-!
# The sweep RAM (WP-D), answers: the slot table of the side-0 candidates (the stop loop)

`stB_irs`: one stop record (its origin, the search of its key, the write of its slot) extends the
slot invariant `SInv` by one record; `stLoop_irs`: all stop records.
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Machine Programs SweepRam

@[expose] public section

variable {b K κL : ℕ} {s lsS : Stmt}

/-- The cost of one stop record. -/
def kSt (κL TL : ℕ) : ℕ := 11137 + κL * (TL + 1)

attribute [grind =] kSt

theorem sOf_eq (hb : b ≤ 1) : 1 - b = sOf b := by grind

/-- A run step also gives the invariant at its end. -/
theorem IRS.withInv {P : Polygon} {W : ℕ} {c₀ c : Config}
    {Q : Config → Prop} (h : IRS P W c₀ s c K Q) :
    IRS P W c₀ s c K (fun c' => Q c' ∧ IInv W c₀ c') := by
  obtain_c_5
  exact ⟨c', k, ex, hk, hI, hfr, hq, hI⟩

/-- The persistent registers of the loops. -/
def PReg (r : ℕ) : Prop := r = ipB ∨ r = ipM6 ∨ r = ipM5 ∨ r = ipJ ∨ r = ipKc

attribute [grind =] PReg

section stop

variable {P : Polygon} {W : ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction}
  {H : Host} {N₁ N₂ : NF} {Eb : ℕ} {c₀ c : Config} {rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
  {ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}

section
variable (hls : LSBody lsS κL) (e : IE P W X Ok J H N₁ N₂ Eb c₀ rs ls) (hI : IInv W c₀ c)
  (hB : c.nreg ipB = c₀.nreg ALLOC) (hAl : c₀.nreg ALLOC + 6 * c₀.nreg (sw 301) ≤ c.nreg ALLOC)
include hls e hI hB hAl

set_option maxHeartbeats 8000000 in
/-- **One stop record.** -/
theorem stB_irs
    (hx : c.nreg ipX < c₀.nreg (sw 201))
    (hS : SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
      (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c.nmem (c.nreg ipX) 0)
    (hroom : c.nreg ALLOC + kSt κL (c₀.nreg TLR) ≤ W) :
    IRS P W c₀ (stB lsS) c (kSt κL (c₀.nreg TLR)) (fun c' =>
      c'.nreg ipX = c.nreg ipX + 1 ∧ (agreesOn r c' c, PReg r) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧
      SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
        (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c'.nmem (c.nreg ipX + 1) 0) := by
  set_AS
  set AT := c₀.nreg (sw 302) with hATd
  set B := c₀.nreg ALLOC with hBd
  set x := c.nreg ipX with hxd
  have hst := e.hA.hstops
  have hlog := e.hA.hlog
  have htw := e.hA.htabw
  simp only [rd_sw] at hst hlog htw
  have hAc := hI.hA
  have od := e.odc hI.hm
  simp only [rd_sw] at od
  obtain ⟨pw, hkind, hb1, hkk⟩ := od.stopR hx
  have mc : ∀ d, IInv W c₀ d → sameBelow B d.nmem c.nmem :=
    fun d hd a ha => (hd.hm a ha).trans (hI.hm a ha).symm
  refine IRS.seq (K₂ := kSt κL (c₀.nreg TLR) - 14)
    (auto stLd_irs hI (e.hA.hK.fix hI) (auto e.fix) rfl) ?_ |>.mono
    (by grind) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨l1, l2, l3, l4, l5, lfr, lm⟩
  -- the origin
  refine IRS.seq (K₂ := kSt κL (c₀.nreg TLR) - 14 - 11110)
    (auto stOrg_irs e hI₁ l3 l4 (by rw [l5]; exact sOf_eq hb1)) ?_ |>.mono (by grind) fun _ h => h
  rintro c₂ hI₂ hA₂ hA₂' ⟨o1, o2, ofr, oA, om⟩
  have k21 : agreesOn r c₂ c₁, bandOf r ∉ oracleBands → sw 2217 < r → r ≠ ipE → r ≠ ipH → r ≠ ALLOC := by grind
  have q1 : c₂.nreg lsxE = c.nmem (AS + 5 * x) :=
    (k21 _ (not_oracle_sw (by grind) (by grind))
      (by grind) (by grind) (by grind)
      (by grind)).trans l1
  have q2 : c₂.nreg lsxH = c.nmem (AS + 5 * x + 1) :=
    (k21 _ (not_oracle_sw (by grind) (by grind))
      (by grind) (by grind) (by grind)
      (by grind)).trans l2
  -- the search
  refine IRS.seq (K₂ := 13)
    (auto e.search) ?_ |>.mono
    (by unfold kSt; omega) fun _ h => h
  rintro c₃ hI₃ hA₃ hA₃' ⟨s1, s2, sfr, sA, sm⟩
  rw [show (⟨c₂.nreg lsxE, c₂.nreg lsxH⟩ : WPos) =
      ⟨c₂.nmem (AS + 5 * x), c₂.nmem (AS + 5 * x + 1)⟩ by
      rw [q1, q2, auto mc c₂, auto mc c₂ hI₂ (AS + 5 * x + 1)]] at s1 s2
  have od₂ := e.odc hI₂.hm
  simp only [rd_sw] at od₂
  obtain ⟨ht, e1, e2, hv⟩ := auto stop_step od₂ e.hA.hP e.hA.hNF₂ rfl
  rw [auto mc c₂ hI₂ (AS + 5 * x + 2), auto mc c₂ hI₂ (AS + 5 * x + 3),
    auto mc c₂ hI₂ (AS + 5 * x + 4)] at hv
  -- registers after the search
  have keep : agreesOn r c₃ c, 244100 ≤ r → r ≤ 244129 → r ≠ ipA → r ≠ ipK → r ≠ ipKk → r ≠ ipBb →
      r ≠ ipS → r ≠ ipE → r ≠ ipH := by
    intro r h1 h2 n1 n2 n3 n4 n5 n6 n7
    rw [auto sfr r (not_oracle_sw (by omega) (by omega)), auto k21 r (not_oracle_sw (by omega) (by omega))]
    exact auto lfr r
  have k3S : c₃.nreg ipS = sOf (c.nmem (AS + 5 * x + 4)) := by
    rw [auto sfr _ (not_oracle_sw (by grind) (by grind)),
      auto k21 _ (not_oracle_sw (by grind) (by grind)), l5, sOf_eq hb1]
  have k3B : c₃.nreg ipB = B := (auto keep ipB).trans hB
  refine IRS.seq (K₂ := 1) (slotSt_irs hI₃ (e.hA.hK.fix hI₃) k3B rfl k3S le_rfl (by
    have hs1 := ini_sOf_le (c.nmem (AS + 5 * x + 4))
    omega)) ?_
  rintro c₄ hI₄ hA₄ hA₄' ⟨w1, w2⟩
  have k1 := (e.hA.hK.fix hI₄).2.1
  have k4X : c₄.nreg ipX = x := by
    rwd [w2]
    exact auto keep ipX
  refine (IRS.instr1 (i := .addN ipX ipX K1) hI₄ ⟨auto iscr_sw, by omega⟩).mono le_rfl ?_
  rintro c' rfl
  refine ⟨?_, fun r hr => ?_, ?_, ?_⟩
  · simp only [regI, upd_same]; omega
  · simp only [regI]
    rw [upd_other _ _ _ (by
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> grind), w2 r (by
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> grind)]
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact keep _ (by simp [ipB, ipM6, ipM5, ipJ, ipKc, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, ipA, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, ipK, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, ipKk, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, ipBb, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, ipS, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, ipE, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, ipH, sw])
  · simp only [regI]
    rw [auto upd_other]
    omega
  · rw [w1]
    -- the invariant at the memory before the write
    have r4 : c₃.nmem (AS + 5 * x + 4) = c.nmem (AS + 5 * x + 4) := auto mc c₃
    have h := (auto hS.congr (show ∀ a, a < B + 6 * E → c₃.nmem a = c.nmem a by grind)).stopStep (m₂ := c₂.nmem) (by grind) (by omega) (by omega) (by omega) ht e1 e2 (show SlotVal P J ⟨c₃.nreg ipE, c₃.nreg ipH⟩ (sOf (c₂.nmem (AS + 5 * x + 4)))
        (logPt P J c₂.nmem AL (c₃.nreg lsI)) by
        rw [auto sfr _ (not_oracle_sw (by grind)
            (by grind)), auto sfr _ (not_oracle_sw (by grind)
            (by grind)), o1, o2, auto mc c₂ hI₂ (AS + 5 * x + 4)]
        omega)
    grind

/-- **The stop loop.** -/
theorem stLoop_irs
    (hx : c.nreg ipX = 0)
    (hS : SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
      (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c.nmem 0 0)
    (hroom : c.nreg ALLOC + (kSt κL (c₀.nreg TLR) + 2) * c₀.nreg (sw 201) ≤ W) :
    IRS P W c₀ (stLoop lsS) c ((kSt κL (c₀.nreg TLR) + 2) * c₀.nreg (sw 201) + 2) (fun c' =>
      (agreesOn r c' c, PReg r) ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧
      SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
        (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c'.nmem (c₀.nreg (sw 201)) 0) := by
  have f201 : ∀ d : Config, IInv W c₀ d → d.nreg (sw 201) = c₀.nreg (sw 201) :=
    fun d hd => auto e.fix
  let I : Config → Prop := fun d => (agreesOn r d c, PReg r) ∧
    c.nreg ALLOC ≤ d.nreg ALLOC ∧ d.nreg ipX ≤ c₀.nreg (sw 201) ∧
    SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
      (c₀.nreg (sw 302)) (c₀.nreg ALLOC) d.nmem (d.nreg ipX) 0 ∧ d.nreg (sw 201) = c₀.nreg (sw 201)
  have hpB : PReg ipB := Or.inl rfl
  have h := auto IRS.while (a := ipX) (b := sw 201) I
    (fun d => c₀.nreg (sw 201) - d.nreg ipX) (kSt κL (c₀.nreg TLR))
    _
    fun d hId hd hlt hr => by
      obtain ⟨d1, d2, d3, d4, -⟩ := hd
      rw [f201 d hId] at hlt
      refine (IRS.withInv (auto stB_irs)).mono le_rfl ?_
      grind
  rw [hx] at h
  refine h.mono le_rfl ?_
  grind
