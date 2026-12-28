module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranInitA

/-!
# WP-F, init part 14: the second half of the initialisation

`initB = positions; chord ends and counts; top := K, nlive := K, r52 := 0` (`initB_exec`), from
the intermediate state `InitMid`.
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {W MD NFH D γ : ℕ}

/-- `top := K`, `nlive := K`, `r52 := 0`. -/
def finStmt : Stmt := block [.copyN 90050 90010, .copyN 90051 90010, .constN 90052 0]

/-- The second half. -/
def initB : Stmt := posLoop ;; ndLoop ;; finStmt

/-- The start edge of position `u`. -/
def edgeOf (N : NF) (u : ℕ) : ℕ := (N.arc (N.seq.getD u 0)).s.edge

/-- The start height code of position `u`. -/
def hgtOf (N : NF) (u : ℕ) : ℕ := (N.arc (N.seq.getD u 0)).s.hgt

/-- Reading an array. -/
def rdArr (m : ℕ → ℕ) (base : ℕ) : ℕ → ℕ := fun i => m (base + i)

/-- The state after the initialisation (layout `dmOf K A R D b0`, `b0` the entry allocator). -/
structure InitEnd (P : Polygon) (W MD NFH D γ : ℕ) (M : Model) (N : NF) (c₀ c : Config) :
    Prop where
  wb : WordsBounded W c
  r00 : c.nreg 90000 = MD
  r01 : c.nreg 90001 = NFH
  r02 : c.nreg 90002 = D
  r03 : c.nreg 90003 = γ
  r10 : c.nreg 90010 = N.nChords
  r13 : c.nreg 90013 = c₀.nmem (NFH + 3)
  r18 : c.nreg 90018 = szOf P (c₀.nmem MD) (c₀.nmem (MD + 3))
  r14 : c.nreg 90014 = γ
  r19 : c.nreg 90019 = 1
  r20 : c.nreg 90020 = 3
  r21 : c.nreg 90021 = 2
  r28 : c.nreg 90028 =
    c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oList
  r50 : c.nreg 90050 = N.nChords
  r51 : c.nreg 90051 = N.nChords
  r52 : c.nreg 90052 = 0
  bases : Bases c (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC))
  alloc : c₀.nreg ALLOC +
    (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oEnd ≤ c.nreg ALLOC
  live : ∀ u, u < N.nChords → c.nmem (c₀.nreg ALLOC + u) = 1 ∧
    c.nmem (c₀.nreg ALLOC + N.nChords + u) = (N.chord u).up ∧
    c.nmem (c₀.nreg ALLOC + 2 * N.nChords + u) = (N.chord u).dn
  stk : ∀ u, u < (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).cap →
    c.nmem (c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oStk + u) =
      u
  cls : ∀ x, x < N.nRegions →
    c.nmem (c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oDeg + x) =
      (N.region x).chords.length ∧
    c.nmem (c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oWt + x) =
      (N.region x).wt ∧
    c.nmem (c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oExb + x) =
      c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oEx + D * x ∧
    ∀ t, t < D → c.nmem (c₀.nreg ALLOC +
      (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oEx + D * x + t) =
      (N.region x).chords.getD t 0
  ring : ∀ j, j < N.arcs.length →
    c.nmem (c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oNxt + j) =
      (if j + 1 < N.arcs.length then j + 1 else 0) ∧
    c.nmem (c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oPrv + j) =
      (if 0 < j then j - 1 else N.arcs.length - 1) ∧
    c.nmem (c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oEg + j) =
      bB (decide (c₀.nmem MD = 0)) (edgeOf N j) ∧
    c.nmem (c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oPz + j) ≤ 1 ∧
    (c.nmem (c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oPz + j) = 1 ↔
      M.counted (edgeOf N j) ∧ M.param P.sheared ⟨edgeOf N j, hgtOf N j⟩ ≠ 0)
  cnt : ∀ j, j < N.arcs.length →
    c.nmem (c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c₀.nreg ALLOC)).oCnt + j) =
      cntInit N.nChords
        (rdArr c.nmem (c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D
          (c₀.nreg ALLOC)).oNd0))
        (rdArr c.nmem (c₀.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D
          (c₀.nreg ALLOC)).oNd1)) j
  nd0 : ∀ u, u < N.nChords →
    c.nmem (c₀.nreg ALLOC + 3 * N.nChords + u) < N.arcs.length ∧
    pk M P.sheared N (c.nmem (c₀.nreg ALLOC + 3 * N.nChords + u)) = M.key P.sheared (N.chord u).lpos
  nd1 : ∀ u, u < N.nChords →
    c.nmem (c₀.nreg ALLOC + 4 * N.nChords + u) < N.arcs.length ∧
    pk M P.sheared N (c.nmem (c₀.nreg ALLOC + 4 * N.nChords + u)) = M.key P.sheared (N.chord u).rpos
  mem : ∀ a, a < c₀.nreg ALLOC → c.nmem a = c₀.nmem a

set_option hygiene false

local macro "rw_auto_4" : tactic => `(tactic| (
    rw [auto m8, auto M₆]; omega))

local macro "simp_Bpos" : tactic => `(tactic| (
    simp only [Bpos, Binit, Bpz, NFLoc.Bdir, Bool.or_eq_false_iff, decide_eq_false_iff_not]))

set_option maxHeartbeats 4000000 in
theorem initB_exec {P : Polygon} {c c₅ : Config} {M : Model} {N : NF}
    (hI : InitMid P W MD NFH D γ N c c₅) (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    (hwf : ModelDescWF P (c.nreg ALLOC) c.nmem MD) (hMD : ModelDescAt c.nmem MD P.sheared M)
    (hGM : M.GoodModel) (hNW : NFWithin c.nmem NFH (c.nreg ALLOC) N) (hNF : M.IsNF P.sheared N)
    (hne : (N.F M P.sheared).Nonempty)
    (hroom : c₅.nreg ALLOC + N.nChords * (2 * NFLoc.locCost 5100 N.arcs.length + 30) ≤ W) :
    ∃ c' k, Exec P W initB c₅ c' k ∧
      k ≤ 6052 * N.arcs.length + N.nChords * (2 * NFLoc.locCost 5100 N.arcs.length + 32) + 12 ∧
      InitEnd P W MD NFH D γ M N c c' ∧ GF (c.nreg ALLOC) c₅ c' k := by
  set b0 := c.nreg ALLOC with hb0
  set K := N.nChords with hKd
  set_A_3
  obtain_y1
  have yN0 : d.oNd0 = 3 * d.K := rfl
  have_hdK
  obtain ⟨aB, aCh, aRg, aLst, aArc, aSeq⟩ := nf_areas hNW
  have hsl := NFLoc.seq_length hNF
  have hmem5 : sameBelow b0 c₅.nmem c.nmem := fun a ha => hI.mem a (Or.inl ha)
  have al5 : c₅.nreg ALLOC = b0 + d.oEnd := hI.alloc
  obtain ⟨hdesc₅, hwf₅⟩ := auto desc_agree'
  -- 1. the positions
  have hPE : PosEnv P W A MD (c.nmem (NFH + 6)) (c.nmem (NFH + 4)) d M (edgeOf N) (hgtOf N) c₅ :=
    { hG := hG, hW := hWh, hA := rfl, bW := (by omega), bases := hI.bases, h11 := hI.r11,
      h15 := hI.r15, h17 := hI.r17, h19 := hI.r19,
      h23 := by rw [hI.r23, hmem5 _ (by have := hwf.1; omega)],
      h50 := hI.l00, wf := hwf₅, desc := hdesc₅,
      arcs := fun u hu => by
        have hs := auto aSeq u
        have ha := NFLoc.seq_lt hNF hu
        have hA4 := aArc _ ha
        have e1 : c₅.nmem (c.nmem (NFH + 6) + u) = N.seq.getD u 0 := by
          rwd [hmem5]; exact auto hNW.holds.2.2.2.2.2.2.2.2.1 u
        obtain ⟨-, s1, s2, -⟩ := hNW.holds.2.2.2.2.2.2.1 _ ha
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rwd [e1, hmem5]; exact s1
        · rwd [e1, hmem5]; exact s2
      edge_lt := fun u hu => auto edge_lt'
      hgt_le := fun u hu => by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, hpp⟩ := id hNF
        have := (hpp _ (NFLoc.seq_lt hNF hu)).1.2.2
        rw [show P.sheared.n = P.n from shear_n _ _] at this; exact this }
  obtain ⟨c₆, k₆, e₆, hk₆, R₆, M₆, F₆⟩ := auto posLoop_exec hI.wb
  have g₆ := F₆.1
  have hmem6 : sameBelow b0 c₆.nmem c.nmem := by grind
  obtain ⟨hdesc₆, hwf₆⟩ := desc_agree' hwf hMD hmem6
  have hK1 : 1 ≤ K := by
    obtain_x
    omega
  have al6 : c₆.nreg ALLOC = b0 + d.oEnd := by rwd [g₆, al5]
  -- 2. the chord ends
  have hNE : NdEnv P W MD NFH (c.nmem (NFH + 3)) d M N c₆ :=
    { hG := hG, hWh := hWh, hGM := hGM, hNF := hNF, hne := hne, hK := rfl, hA := rfl,
      bases := hI.bases.frame fun r a1 a2 => g₆ r (by
        simp_Bpos
        omega),
      r00 := by rwd [g₆, hI.r00], r01 := by rwd [g₆, hI.r01],
      r10 := by rwd [g₆, hI.r10], r13 := by rwd [g₆, hI.r13],
      r19 := by rwd [g₆, hI.r19], r21 := by rwd [g₆, hI.r21],
      alloc := al6, wf := hwf₆, desc := hdesc₆,
      nfw := hNW.transport hmem6,
      chords := fun i hi => by
        obtain ⟨a0, a1, a2, -⟩ := hNW.holds.2.2.2.2.2.1 i hi
        grind,
      cbB := (by have := auto aCh (K - 1); omega),
      room := by grind,
      cnt0 := fun j hj => (R₆ j hj).1 }
  obtain ⟨c₇, k₇, e₇, hk₇, I₇, i₇, a₇⟩ := auto ndLoop_exec e₆.wb_right
  have w₇ := I₇.wb
  have g₇ := I₇.r9
  have t7 : agreesOn r c₇ c₅, 90000 ≤ r → r < 90070 → Bpos r = false :=
    by grind
  -- 3. the end
  obtain ⟨c₈, k₈, e₈, hk₈, f50, f51, f52, fr, fm⟩ : runsEq P W finStmt c₇ 3 c₈,
    c₈.nreg 90050 = K ∧ c₈.nreg 90051 = K ∧ c₈.nreg 90052 = 0 ∧
      keeps c₈ c₇ [90050, 90051, 90052] ∧ c₈.nmem = c₇.nmem := by
    have t10 : c₇.nreg 90010 = K := by rwd [t7, hI.r10]
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, ?_, fun r a1 a2 a3 => by simp [upd, a1, a2, a3], rfl⟩ <;> config_simp
      all_goals omega
  have u8 : agreesOn r c₈ c₅, 90000 ≤ r → r < 90050 → Bpos r = false :=
    fun r a1 a2 a3 => by rwd [fr, t7]
  have m8 : ∀ a, a < c₆.nreg ALLOC → (a < d.b0 + d.oNd0 ∨ d.b0 + d.oDeg ≤ a) →
      (a < d.b0 + d.oCnt ∨ d.b0 + d.oNxt ≤ a) → c₈.nmem a = c₆.nmem a := fun a h1 h2 h3 => by
    rw [fm, auto I₇.mem a]
  have hBp : ∀ r, bandOf r ∉ granBands → Bpos r = false := by
    intro r hr
    simp_Bpos
    have h1 : ¬ (10000 ≤ r ∧ r < 20000) := fun h => hr (by
      simp only [bandOf, granBands, kernelBands, bSign, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; omega)
    have h5 : ¬ (50000 ≤ r ∧ r < 60000) := fun h => hr (by
      simp only [bandOf, granBands, kernelBands, bLocate, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; omega)
    have h9 : ¬ (90000 ≤ r ∧ r < 100000) := fun h => hr (by
      simp only [bandOf, granBands, kernelBands, bGran, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; omega)
    omega
  have hGF6 : GF b0 c₅ c₆ k₆ := ⟨fun r hr _ => g₆ r (hBp r hr), fun r hr => F₆.2.1 r (hBp r hr),
    fun a ha => auto M₆ a, fun a _ => by rw [F₆.2.2.1], F₆.2.2.2,
    by omega, by omega⟩
  have hGF7 : GF b0 c₆ c₇ k₇ := ⟨fun r hr ha => I₇.fr r (fun h => hr (by
      simp only [granBands, kernelBands, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at h ⊢; tauto)) ha,
    fun r hr => I₇.frr r fun h => hr (by
      simp only [granBands, kernelBands, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at h ⊢; tauto),
    fun a ha => auto I₇.mem a,
    fun a ha => auto I₇.frm a, I₇.fro, I₇.al1, a₇⟩
  refine ⟨c₈, _, e₆ ;; e₇ ;; e₈, ?_, ⟨by exact e₈.wb_right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, f50, f51, f52, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (hGF6.trans (hGF7.trans (auto GF.of_nat e₈ (Bw := fun r => decide (90050 ≤ r ∧ r < 90053))
      _ _
      (fun r hr => by
        have : 90050 ≤ r ∧ r < 90053 := by grind
        exact auto band9_gran)
      fun a _ => by grind))).mono le_rfl⟩
  · grind
  · rwd [u8, hI.r00]
  · rwd [u8, hI.r01]
  · rwd [u8, hI.r02]
  · rwd [u8, hI.r03]
  · rwd [u8, hI.r10]
  · rwd [u8, hI.r13]
  · rwd [u8, hI.r18]
  · rwd [u8, hI.r14]
  · rwd [u8, hI.r19]
  · rwd [u8, hI.r20]
  · rwd [u8, hI.r21]
  · rwd [u8, hI.r28]
  · exact hI.bases.frame fun r a1 a2 => auto u8 r _ _ (by
      simp_Bpos
      omega)
  · change b0 + d.oEnd ≤ _
    rwd [fr]
    have := I₇.al1; omega
  · intro u hu
    change u < K at hu
    obtain ⟨l1, l2, l3⟩ := hI.live u hu
    change c₅.nmem (b0 + u) = 1 at l1
    change c₅.nmem (b0 + K + u) = _ at l2
    change c₅.nmem (b0 + 2 * K + u) = _ at l3
    change c₈.nmem (b0 + u) = 1 ∧ c₈.nmem (b0 + K + u) = _ ∧ c₈.nmem (b0 + 2 * K + u) = _
    refine_script
    · rw_auto_4
    · rw_auto_4
    · rw_auto_4
  · intro u hu
    change u < d.cap at hu
    change c₈.nmem (b0 + d.oStk + u) = u
    rwd [m8, M₆]
    exact hI.stk u hu
  · intro x hx
    change x < R at hx
    obtain ⟨l1, l2, l3, l4⟩ := hI.cls x hx
    change ∀ t, t < D → c₅.nmem (b0 + d.oEx + D * x + t) = _ at l4
    have hs := slot_le (D := D) hx (le_refl _)
    change c₈.nmem (b0 + d.oDeg + x) = _ ∧ c₈.nmem (b0 + d.oWt + x) = _ ∧
      c₈.nmem (b0 + d.oExb + x) = b0 + d.oEx + D * x ∧
      ∀ t, t < D → c₈.nmem (b0 + d.oEx + D * x + t) = _
    refine ⟨?_, ?_, ?_, fun t ht => ?_⟩
    · rw_auto_4
    · rw_auto_4
    · rw_auto_4
    · rw [auto m8, auto M₆]
      exact l4 t ht
  · intro j hj
    obtain ⟨-, r1, r2, r3, r4, r5⟩ := R₆ j hj
    rw [auto m8 (b0 + d.oNxt + j),
      auto m8 (b0 + d.oPrv + j),
      auto m8 (b0 + d.oEg + j),
      auto m8 (b0 + d.oPz + j)]
    rw [hmem5 MD (by have := hwf.1; omega)] at r3
    exact ⟨r1, r2, r3, r4, r5⟩
  · intro j hj
    have := I₇.cnt j hj
    rw [i₇] at this
    change c₈.nmem (b0 + d.oCnt + j) = cntInit K (rdArr c₈.nmem (b0 + d.oNd0))
      (rdArr c₈.nmem (b0 + d.oNd1)) j
    rwa [fm]
  · intro u hu
    have := auto I₇.nd0 u
    rw [fm]
    exact this
  · intro u hu
    have := auto I₇.nd1 u
    rw [fm]
    exact this
  · intro a ha
    rwd [m8, hmem6 a ha]
