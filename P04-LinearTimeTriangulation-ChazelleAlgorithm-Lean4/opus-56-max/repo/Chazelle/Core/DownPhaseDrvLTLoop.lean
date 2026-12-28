module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvLTGat

/-!
# Down-phase level tail (D12), part 4: the gather loop

`GEnv`: the fixed data of the gather (the start allocator `A₀`, memory `m₀` and registers `r₀`,
the table `T`, the lower bound `B` of the kept lists, the number `R` of regions, the bound `Mx` of
the kept lengths, the kept lists `Lx`); `GGood` its facts (the table entries `RegMem`);
`LInv G j e`: the state after `j` regions (`L₂`'s first `j` lists at `A₀`, their buckets at
`A₀ + 3 K₂`).  `body_step`, **`loop_exec`**.
-/

namespace Chazelle.Core.DrvLT

open Machine Programs BuildRam
open SortL (seg)

@[expose] public section

variable {a b n q j : ℕ} {e : Config}

/-- **The fixed data of the gather.** -/
structure GEnv where
  P : Polygon
  W : ℕ
  A₀ : ℕ
  m₀ : ℕ → ℕ
  r₀ : ℕ → ℕ
  T : ℕ
  B : ℕ
  R : ℕ
  Mx : ℕ
  Q : Polygon
  N : NF
  Lx : ℕ → List (ℕ × ℕ × ℕ)

namespace GEnv

variable (G : GEnv)

/-- The first `j` kept lists. -/
def flat (j : ℕ) : List (ℕ × ℕ × ℕ) := (List.range j).flatMap G.Lx

/-- The total kept length. -/
def K₂ : ℕ := (G.flat G.R).length

end GEnv

/-- **The facts of the gather's data.** -/
structure GGood (G : GEnv) : Prop where
  hTB : G.T + 3 * G.R ≤ G.B
  hBA : G.B ≤ G.A₀
  hmem : ∀ r, r < G.R → DrvR.RegMem G.m₀ G.A₀ G.T G.B G.Q G.N r (G.Lx r)
  hMx : ∀ r, r < G.R → (G.Lx r).length ≤ G.Mx
  room : G.A₀ + 5 * G.K₂ + 1 ≤ G.W

/-- **The state after `j` regions.** -/
structure LInv (G : GEnv) (j : ℕ) (e : Config) : Prop where
  wb : WordsBounded G.W e
  r30 : e.nreg 211130 = j
  r11 : e.nreg 211011 = G.R
  r31 : e.nreg 211131 = G.T + 3 * j
  r00 : e.nreg 211100 = 1
  r01 : e.nreg 211101 = 3
  r34 : e.nreg 210034 = 1
  r10 : e.nreg 211110 = G.A₀
  r12 : e.nreg 211112 = G.A₀ + 3 * G.K₂
  r13 : e.nreg 211113 = G.A₀ + 3 * (G.flat j).length
  r14 : e.nreg 211114 = G.A₀ + 3 * G.K₂ + 2 * (G.flat j).length
  alloc : e.nreg ALLOC = G.A₀ + 5 * G.K₂
  keep : ∀ r, BL r = false → r ≠ ALLOC → e.nreg r = G.r₀ r
  low : ∀ a, a < G.A₀ → e.nmem a = G.m₀ a
  list : ChordListAt e.nmem G.A₀ (G.flat j)
  bkt : ∀ q, q < 2 * (G.flat j).length →
    e.nmem (G.A₀ + 3 * G.K₂ + q) = DrvR.keyBkt G.Q G.N (DrvR.endPos (G.flat j) q)
  jle : j ≤ G.R

theorem seg_pt {m m' : ℕ → ℕ} (h : seg m' a n = seg m b n) (hq : q < n) :
    m' (a + q) = m (b + q) := by
  have := congrArg (fun l => l.getD q 0) h
  simp only [SortL.seg_getD _ hq] at this
  exact this

theorem B1_BL : ∀ r, B1 r = true → BL r = true := by
  grind

theorem B2_BL : ∀ r, B2 r = true → BL r = true := by
  grind

theorem B3_BL : ∀ r, B3 r = true → BL r = true := by
  grind

theorem Bcp_BL : ∀ r, DrvR.Bcp r = true → BL r = true := by
  grind

set_option maxHeartbeats 4000000 in
/-- **One region of the gather.** -/
theorem body_step {G : GEnv} (hG : GGood G) (hI : LInv G j e)
    (hj : j < G.R) :
    ∃ e' k, Exec G.P G.W ltBody e e' k ∧ LInv G (j + 1) e' ∧
      Restore.RF DrvR.drvBands G.A₀ e e' k ∧ k ≤ 35 * G.Mx + 30 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hG.hmem j hj
  have hTB := hG.hTB
  have hBA := hG.hBA
  have hroom := hG.room
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (G.Lx j).length = ℓ := by grind
  obtain ⟨F, hF⟩ : ∃ F, (G.flat j).length = F := by grind
  rw [hℓ] at g1 g3 g6
  have hF1 : (G.flat (j + 1)).length = F + ℓ := by
    show ((List.range (j + 1)).flatMap G.Lx).length = _
    rw [flat_succ, List.length_append, ← hℓ, ← hF]; rfl
  have hFK : F + ℓ ≤ G.K₂ := by
    rw [← hF1]; exact auto flat_length_mono G.Lx
  have hℓM := hℓ ▸ hG.hMx j hj
  have r13 := hI.r13
  have r14 := hI.r14
  rw [hF] at r13 r14
  -- the table entry
  have t0 : e.nmem (G.T + 3 * j) = G.m₀ (G.T + 3 * j) := auto hI.low
  have t1 : e.nmem (G.T + 3 * j + 1) = ℓ := by grind [LInv.low]
  have t2 : e.nmem (G.T + 3 * j + 1 + 1) = G.m₀ (G.T + 3 * j + 2) := auto hI.low
  -- 1. the entry
  obtain ⟨e₁, k₁, x₁, hk₁, a40, a43, a44, a45, a61, a62, a63, m₁, f₁⟩ :=
    auto ltB1_exec (P := G.P) e hI.wb hI.r31 hI.r00
  rw [t0] at a40 a62
  rw [t1] at a44 a45 a61
  rw [t2] at a43
  have k₁r := f₁.1
  -- 2. the triples
  obtain ⟨e₂, k₂, x₂, hk₂, w₂, sg₂, mo₂, f₂⟩ := auto DrvR.cpS_exec (P := G.P) x₁.wb_right a61 a62 a63
    (by grind [LInv.r34])
  have k₂r := f₂.1
  -- 3. the bucket arguments
  obtain ⟨e₃, k₃, x₃, hk₃, a13, b61, b62, b63, m₃, f₃⟩ := auto ltB2_exec (P := G.P) e₂ w₂
    (a := G.A₀ + 3 * F) (ℓ := ℓ) (b := G.m₀ (G.T + 3 * j + 2))
    (D₂ := G.A₀ + 3 * G.K₂ + 2 * F)
  have k₃r := f₃.1
  -- 4. the buckets
  obtain ⟨e₄, k₄, x₄, hk₄, w₄, sg₄, mo₄, f₄⟩ := auto DrvR.cpS_exec (P := G.P) x₃.wb_right b61 b62 b63
    (by grind [LInv.r34])
  have k₄r := f₄.1
  -- 5. the pointers
  obtain ⟨e₅, k₅, x₅, hk₅, c14, c31, c30, m₅, f₅⟩ := auto ltB3_exec (P := G.P) e₄ w₄
    (D₂ := G.A₀ + 3 * G.K₂ + 2 * F) (ℓ := ℓ) (p := G.T + 3 * j) (j := j)
    _
    _
    (by grind [LInv.r31])
    (by grind [LInv.r01])
    (by grind [LInv.r30])
    (by grind [LInv.r00])
  have k₅r := f₅.1
  -- the memory
  have mem5 : ∀ a, e₅.nmem a = if G.A₀ + 3 * G.K₂ + 2 * F ≤ a ∧
      a < G.A₀ + 3 * G.K₂ + 2 * F + 2 * ℓ then e₄.nmem a
      else if G.A₀ + 3 * F ≤ a ∧ a < G.A₀ + 3 * F + 3 * ℓ then e₂.nmem a else e.nmem a := by
    grind
  have low5 : sameBelow G.A₀ e₅.nmem e.nmem := fun a ha => by
    rwd [mem5 a, ite_eq_right, ite_eq_right]
  -- the frame
  have fr :=
    ((((BL_mono B1_BL (BuildRam.FrameB.toM f₁)).trans (BL_mono Bcp_BL f₂)).trans
      (BL_mono B2_BL (BuildRam.FrameB.toM f₃))).trans
      (BL_mono Bcp_BL f₄)).trans (BL_mono B3_BL (BuildRam.FrameB.toM f₅))
  have r5 : agreesOn r e₅ e, BL r = false := fr.1
  refine ⟨e₅, k₁ + (k₂ + (k₃ + (k₄ + k₅))), Exec.seq x₁ (Exec.seq x₂ (Exec.seq x₃
    (Exec.seq x₄ x₅))), ?_, DrvD.rf_of_frameM inDrv_BL fr low5, by omega⟩
  refine ⟨x₅.wb_right, by omega, by grind [LInv.r11], by omega,
    by grind [LInv.r00],
    by grind [LInv.r01],
    by grind [LInv.r34],
    by grind [LInv.r10],
    by grind [LInv.r12], ?_, by omega,
    by grind [LInv.alloc],
    fun r hr hra => by grind [LInv.keep], fun a ha => by grind [LInv.low],
    ?_, ?_, by omega⟩
  · -- the triple pointer
    grind
  · -- the triples
    show ChordListAt e₅.nmem G.A₀ ((List.range (j + 1)).flatMap G.Lx)
    rw [flat_succ]
    refine DrvR.chordListAt_append ?_ ?_
    · refine DrvR.clAt_congr hI.list fun x hx1 hx2 => ?_
      have hF' : ((List.range j).flatMap G.Lx).length = F := hF
      rwd [mem5 x, ite_eq_right, ite_eq_right]
    · rw [show (List.range j).flatMap G.Lx = G.flat j from rfl, hF]
      refine DrvR.chordListAt_of_seg g4 ?_
      rw [hℓ]
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rwd [mem5, ite_eq_right, ite_eq_left, seg_pt sg₂ hi, m₁, hI.low]
  · -- the buckets
    intro q hq
    rw [hF1] at hq
    rw [show G.flat (j + 1) = G.flat j ++ G.Lx j from flat_succ G.Lx j]
    rcases Nat.lt_or_ge q (2 * F) with hq1 | hq1
    · rwd [mem5, ite_eq_right, ite_eq_right, hI.bkt,
        DrvLM.endPos_append_left]
    · obtain ⟨q', rfl⟩ : ∃ q', q = 2 * F + q' := ⟨q - 2 * F, by omega⟩
      have ea := DrvLM.endPos_append_right (G.flat j) (G.Lx j) q'
      rw [hF] at ea
      rw [ea, mem5, auto ite_eq_left,
        show G.A₀ + 3 * G.K₂ + (2 * F + q') = G.A₀ + 3 * G.K₂ + 2 * F + q' by ring,
        seg_pt sg₄ (by omega), m₃, auto mo₂, m₁, auto hI.low]
      grind

/-- **The gather loop.** -/
theorem loop_exec {G : GEnv} (hG : GGood G) (hI : LInv G 0 e) :
    ∃ e' k, Exec G.P G.W ltLoop e e' k ∧ LInv G G.R e' ∧
      Restore.RF DrvR.drvBands G.A₀ e e' k ∧ k ≤ (35 * G.Mx + 32) * G.R + 2 := by
  obtain ⟨e', k, ex, ⟨j, hJ⟩, hx, RFl, hk⟩ := Restore.whileLtN_frame (P := G.P)
    (a := 211130) (b := 211011) (body := ltBody) (B := DrvR.drvBands) (A₀ := G.A₀)
    (fun e => ∃ j, LInv G j e) (fun e => G.R - e.nreg 211130) (35 * G.Mx + 30)
    (fun e ⟨_, h⟩ => h.wb)
    (by grind [LInv.r30, LInv.r11, body_step]) ⟨0, hI⟩
  have hjR : j = G.R := by rw [hJ.r30, hJ.r11] at hx; have := hJ.jle; omega
  subst hjR
  refine ⟨e', k, ex, hJ, RFl, ?_⟩
  grind [LInv.r30]
