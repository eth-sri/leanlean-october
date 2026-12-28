module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SpecAssembly
public import Chazelle.Final.RamDiag
public import Chazelle.Final.RamOrient
public import Chazelle.Final.RamOutput

/-!
# The final stage: from the visibility tables to the triangulation

`finalStmt` composes, on the configuration left by the visibility-map stage (`TablesReady Q`):

1. the layout of the scratch memory above the allocator `A = nreg 9999`
   (`M = |T| + |C|`, the diagonal band `DB = A`, heads `HB = A + 2M`, siblings `SB = HB + n`,
   the splitting work area `B = SB + M`, the marks `MB = B + 4 NN + n`, the piece work band
   `WB = MB + NN`, with `NN = n + 2 ND`);
2. `diagStmt`: the list `E` of the inserted diagonals, a permutation of `diagList Q T C`;
3. `orientStmt`: `σ = orient Q`;
4. `splitStmt`: the linked structure `runState P σ (initState n) E`, whose cycles are the pieces
   (`runState_spec` for `Q`, `runState_shear`);
5. `outStmt`: every piece triangulated once.

**Main result**: `finalStage : Chazelle.Core.FinalStageSpec`, with the constants `C = 10000`,
`K = 100`.
-/

namespace Chazelle.Final

open Machine Machine.Stmt Programs
open Chazelle.Split (EnumDiags)
open Chazelle.Mountain (orient)

@[expose] public section

/-- **The final-stage program.** -/
def finalStmt : Stmt :=
  block [.inputSize 252, .addN 253 9991 9993, .copyN 200 9999, .addN 201 200 253,
      .addN 201 201 253, .addN 202 201 252] ;;
    diagStmt ;; orientStmt ;;
      block [.addN 100 202 253, .copyN 101 200, .copyN 102 206] ;;
        splitStmt ;;
          block [.copyN 240 115, .addN 241 109 252, .copyN 249 106, .copyN 250 105,
            .addN 251 241 240] ;; outStmt

/-- Enumerations of the inserted diagonals are closed under permutation. -/
theorem EnumDiags.perm {Q : Polygon} {D D' : List (ℕ × ℕ)} (h : EnumDiags Q D)
    (hp : D.Perm D') : EnumDiags Q D' where
  sound d hd := h.sound d (hp.mem_iff.2 hd)
  complete d hd := by
    rcases h.complete d hd with h1 | h1
    all_goals grind
  distinct := auto hp.pairwise h.distinct

/-- The final-stage input is no longer than the two tables together. -/
theorem diagList_length_le_tables (Q : Polygon) (T : TrapTable) (C : List ChordRec) :
    (diagList Q T C).length ≤ T.length + C.length := by
  unfold diagList
  have h1 := (List.dedup_sublist ((trapPairs Q T ++ chordPairs C).map sortPair)).length_le
  grind [trapPairs, chordPairs]

set_option maxHeartbeats 4000000 in
/-- **The final stage** (`Chazelle.Core.FinalStageSpec`): from any configuration holding valid
tables of a simple polygon `Q` related to the input `P` by a shear, `finalStmt` emits a
triangulation of `Q` in at most `10000 (n + 1)` steps, using the memory `[A, A + 100 (n + 1))`
above the allocator `A`. -/
theorem finalStage : Core.FinalStageSpec := by
  classical
  refine ⟨finalStmt, 10000, 100, ?_⟩
  intro P Q hP hQ hPQ W c hc hready hroom
  obtain ⟨T, Cs, hT, hC, h9991, hTab, h9993, hCab, hTB, hCB, hout0⟩ := hready
  have hPQ' := hPQ
  obtain ⟨ε, -, hQe, hag⟩ := hPQ'
  have hQn := hPQ.n_eq
  have hn3 := hQn ▸ hQ.1
  have hTL := hQn ▸ hT.length_le hQ
  have hCL := hQn ▸ hC.length_le
  set A := c.nreg Core.ALLOC with hA
  set M := T.length + Cs.length with hM
  change c.nreg 9991 = T.length at h9991
  change c.nreg 9993 = Cs.length at h9993
  change Core.TrapTableAt c.nmem (c.nreg 9990) T at hTab
  change Core.ChordTableAt c.nmem (c.nreg 9992) Cs at hCab
  change c.nreg 9990 + 4 * T.length ≤ c.nreg 9999 at hTB
  change c.nreg 9992 + 3 * Cs.length ≤ c.nreg 9999 at hCB
  have hA' : c.nreg 9999 = A := rfl
  have hML : M ≤ 4 * P.n + 1 := by omega
  -- 1. the layout
  refine spec_seq ?_
  exec_block
  · omega
  · grind
  · grind
  · grind
  · grind
  refine_spec_name
  have r1 : keeps c₁ c [200, 201, 202, 252, 253] := by
    intro r a b d e f; rw [hc₁]; grind
  have c200 : c₁.nreg 200 = A := by rw [hc₁]; grind
  have c201 : c₁.nreg 201 = A + 2 * M := by
    rw [hc₁]; grind
  have c202 : c₁.nreg 202 = A + 2 * M + P.n := by
    rw [hc₁]; grind
  have c252 : c₁.nreg 252 = P.n := by rw [hc₁]; config_simp
  have c253 : c₁.nreg 253 = M := by rw [hc₁]; grind
  have_m1
  -- 2. the diagonal list
  refine spec_seq (spec_use (diagStmt_exec hQ hQn hT hC c₁ hw₁ c200 c201 c202
    (by grind)
    (by grind)
    (by grind)
    (by grind)
    (by grind)
    (by grind)
    le_rfl le_rfl (by omega) le_rfl (by omega)) ?_)
  rintro c₂ k₂ hk₂ hw₂ ⟨E, hE, h206⟩
  have hED := EnumDiags.perm (auto enumDiags_diagList) hE.symm
  have hElen : E.length ≤ M := hE.length_eq ▸ diagList_length_le_tables Q T Cs
  have hElen' : E.length ≤ 4 * P.n + 1 := by omega
  have hElt : ∀ d ∈ E, d.1 < P.n ∧ d.2 < P.n ∧ d.1 ≠ d.2 := by
    intro d hd
    have := diagList_lt hQ hT hC (hE.mem_iff.1 hd)
    omega
  set ND := E.length with hND
  set NN := P.n + 2 * ND with hNN
  set B := A + 2 * M + P.n + M with hB
  -- 3. the orientation
  refine spec_seq (spec_use (auto orientStmt_exec hPQ hQ c₂) ?_)
  rintro c₃ k₃ hk₃ hw₃ ⟨hσ₃⟩
  refine spec_seq ?_
  exec_block
  · grind
  refine spec_name fun c₄ hc₄ => ?_
  have c4_100 : c₄.nreg 100 = B := by
    rw [hc₄]; grind
  have c4_101 : c₄.nreg 101 = A := by
    rw [hc₄]; grind
  have c4_102 : c₄.nreg 102 = ND := by
    rw [hc₄]; grind
  have m4 : c₄.nmem = c₂.nmem := by grind
  -- 5. the splitting
  refine spec_seq (spec_use (auto splitStmt_exec
    (NN := NN) (σ := orient Q) c₄ _ c4_100 c4_101 c4_102 (by rw [hc₄]; omega) rfl rfl hElt _
    _ ((by omega))) ?_)
  rintro c₅ k₅ hk₅ hw₅ ⟨hS₅, h115, hfn₅, hfr₅⟩
  -- 6. the output registers
  have e252 : c₅.nreg 252 = P.n := by
    rwd [hfn₅, hc₄]; grind
  refine spec_seq ?_
  exec_block
  · config_simp; rw [hS₅.r109, e252]; omega
  · config_simp; rw [hS₅.r109, e252, h115]; omega
  refine spec_name fun c₆ hc₆ => ?_
  set S := runState P (orient Q) (initState P.n) E with hSdef
  obtain ⟨cs, hR, hp⟩ := runState_spec hQ hED
  rw [show runState Q (orient Q) (initState Q.n) E = S by
      rw [hSdef, hQn, hQe, runState_shear]] at hR hp
  have hcnt : S.cnt = NN := by
    rw [hSdef, cnt_runState]; rfl
  have hX : OutCtx P Q W S cs NN (B + 4 * NN + P.n) (B + NN) B (B + 4 * NN + P.n + NN) :=
    { simple := hQ
      shear := ⟨ε, hQe, hag⟩
      enum := ⟨E, hED, hp⟩
      repr := hR
      cnt := hcnt
      lay1 := by omega
      lay2 := by omega
      lay3 := by omega
      lay4 := by omega }
  refine spec_use (auto outStmt_exec (P := P) (W := W) hX c₆ _ (by
      intro y hy
      rw [show c₆.nmem = c₅.nmem by grind]
      exact ⟨auto hS₅.mem.vtx y, auto hS₅.mem.nxt y⟩)
    (by rw [hc₆]; config_simp; omega)
    (by rw [hc₆]; config_simp; rw [hS₅.r109, e252])
    (by rw [hc₆]; exact hS₅.r106)
    (by rw [hc₆]; exact hS₅.r105)
    (by rw [hc₆]; config_simp; rw [hS₅.r109, e252, h115])) ?_
  rintro c₇ k₇ hk₇ hw₇ ⟨X⟩
  refine ⟨?_, ?_⟩
  · -- the cost
    have hrc : runCost P (orient Q) (initState P.n) E ≤ 2 * 11 * E.length := by
      refine runCost_le E (initState P.n) (fun d hd => (hElt d hd).2.2) fun v => ?_
      have h1 := length_cop_init P.n v
      have h2 := countP_diagList_le hQ hT hC v
      rw [← hE.countP_eq] at h2
      omega
    grind
  grind
