module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildMain

/-!
# Down phase, L1: the normal-form build over presorted events (`BuildNFSortedSpec`)

`BuildNFSpec` sorts the `2K` event codes (`K ⌈log₂ K⌉` steps).  The down phase keeps the event
order sorted by splicing, so it needs the build without the sort: `sortedStmt` runs the record
part of phase A (`setupA`, `recLoop`), points phase B's event pointer `r30005` at the caller's
event list (register `bBuild 4`), and runs phase B unchanged (`phaseB_exec`).  Cost `κ (K + 1)`.

* `phaseAS_exec`: the records;
* **`buildNFSorted : BuildNFSortedSpec`**: the normal form `buildNF M Q L E` of the given sorted
  ordering `E`, with `IsNF`, the chord list and no decomposition (`BuildNF.isNF_goodModel`).

Design: `docs/design-downphase-nf.md` §2.
-/

namespace Chazelle.Core

@[expose] public section

open Machine Programs SortL

/-- The judgement of `BuildNFSortedSpec`. -/
def BuildNFSortedOn (s : Stmt) (κ : ℕ) : Prop :=
  Meets s {bBuild, bSort, bSign}
    (fun P W c => P.GoodEnv ∧ hostWords P.n ≤ W ∧
      ModelDescWF P (c.nreg ALLOC) c.nmem (rd c bBuild 0) ∧
      ∃ M L E, ModelDescAt c.nmem (rd c bBuild 0) P.sheared M ∧
      M.GoodModel ∧ rd c bBuild 2 = L.length ∧ rd c bBuild 1 + 3 * L.length ≤ c.nreg ALLOC ∧
      ChordListAt c.nmem (rd c bBuild 1) L ∧ M.ChordTriplesOK P.sheared L ∧
      rd c bBuild 4 + 2 * L.length ≤ c.nreg ALLOC ∧
      seg c.nmem (rd c bBuild 4) (2 * L.length) = E ∧
      E.Perm (List.range (2 * L.length)) ∧ E.Pairwise (M.codeLe P.sheared L))
    (fun P c c' => ∀ M L, ModelDescAt c.nmem (rd c bBuild 0) P.sheared M →
      rd c bBuild 2 = L.length → ChordListAt c.nmem (rd c bBuild 1) L →
        c.nreg ALLOC ≤ rd c' bBuild 3 ∧
        NFWithin c'.nmem (rd c' bBuild 3) (c'.nreg ALLOC)
          (BuildNF.buildNF M P.sheared L (seg c.nmem (rd c bBuild 4) (2 * L.length))) ∧
        M.IsNF P.sheared (BuildNF.buildNF M P.sheared L (seg c.nmem (rd c bBuild 4) (2 * L.length))) ∧
        (BuildNF.buildNF M P.sheared L (seg c.nmem (rd c bBuild 4) (2 * L.length))).chords.map
          (fun r => (r.h, r.lp, r.rp)) = L ∧
        (BuildNF.buildNF M P.sheared L (seg c.nmem (rd c bBuild 4) (2 * L.length))).dec = [])
    fun _ c => κ * (rd c bBuild 2 + 1)

/-- **L1: the normal-form build over presorted events.**  Inputs as in `BuildNFSpec` (model
descriptor `bBuild 0`, chord list `bBuild 1`, length `bBuild 2`) and the event list at
`bBuild 4`: a permutation `E` of the `2K` event codes sorted by `codeLe`, below the allocator.
Output (`bBuild 3`): a fresh handle of the normal form `buildNF M Q L E` of that very ordering,
which is a normal form with the given chords and no decomposition.  Cost `κ (K + 1)`. -/
def BuildNFSortedSpec : Prop :=
  ∃ (s : Stmt) (κ : ℕ), BuildNFSortedOn s κ

attribute [grind =] BuildNFSortedSpec

namespace DownNF

open BuildRam

/-- The record part of phase A, then the event pointer. -/
def phaseAS : Stmt := setupA ;; recLoop ;; .instr (.copyN 30005 40004)

/-- **The procedure of `BuildNFSortedSpec`.** -/
def sortedStmt : Stmt :=
  .instr (.constN 43250 0) ;; .ifLtN 43250 40002 (phaseAS ;; phaseB) zeroCase

/-- The constant of the cost bound. -/
def κSorted : ℕ := 24000

attribute [grind =] κSorted

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The records and the event pointer.** -/
theorem phaseAS_exec (hWn : hostWords P.n ≤ W) (c : Config)
    (hw : WordsBounded W c) {M : Model} {L : List (ℕ × ℕ × ℕ)} {D B SE : ℕ}
    (hL : M.ChordTriplesOK P.sheared L) (hCL : ChordListAt c.nmem B L)
    (hB : B + 3 * L.length ≤ c.nreg ALLOC) (hD : c.nreg 40000 = D) (hB' : c.nreg 40001 = B)
    (hK : c.nreg 40002 = L.length) (hSE : c.nreg 40004 = SE)
    (hroom : c.nreg ALLOC + 32 * L.length + 22 ≤ W) :
    ∃ c' k, Exec P W phaseAS c c' k ∧ k ≤ 32 * L.length + 18 ∧ WordsBounded W c' ∧
      Frame {bBuild, bSort, bSign} c c' k ∧
      c'.nreg 40000 = D ∧ c'.nreg 42000 = c.nreg ALLOC ∧ c'.nreg 42001 = 2 * L.length ∧
      c'.nreg 43001 = B ∧ c'.nreg 43002 = L.length ∧ c'.nreg 43010 = 0 ∧ c'.nreg 43011 = 1 ∧
      RecsAt c'.nmem (c.nreg ALLOC) L ∧ c'.nreg 30005 = SE ∧
      c'.nreg ALLOC = c.nreg ALLOC + 10 * L.length := by
  set A₀ := c.nreg ALLOC with hA₀
  set K := L.length with hKdef
  have_hA_6
  have hWn' : P.n + 3 ≤ W := by grind
  -- setup
  obtain ⟨c₁, k₁, x₁, hk₁, v₁⟩ := auto setupA_exec (P := P) c
  obtain_r1
  have_hI₁
  obtain ⟨c₂, k₂, x₂, hk₂, hk₂', w₂, I₂, i₂⟩ :=
    auto recLoop_exec (P := P) hCL hB rfl _ (fun x hx => by
      have := hL.2.2.2 x hx
      have_hn
      omega) x₁.wb_right
  -- the event pointer
  obtain ⟨c₃, x₃, n₃, m₃, rr₃, rm₃, out₃⟩ := SortR.copyN_char (P := P) w₂ 30005 40004
  have e₃ : keeps c₃ c₂ [30005] := fun r hr => by rw [n₃]; grind
  have s₃ : c₃.nreg 30005 = c₂.nreg 40004 := by rw [n₃]; grind
  -- registers untouched by the setup and the loop
  have hc₂ : agreesOn r c₂ c, r < 43020 → r ≠ 43001 → r ≠ 43002 → r ≠ 43010 → r ≠ 43011 → r ≠ 42001 →
      r ≠ 42000 → r ≠ 9999 := fun r h0 h1 h2 h3 h4 h5 h6 h9 => by
    rw [I₂.fr r (Or.inl h0)]
    grind
  have hA₃ : c₃.nreg 9999 = A₀ + 10 * K := by
    rwd [e₃, I₂.fr, r8]
  refine ⟨c₃, _, x₁ ;; x₂ ;; x₃, by omega, x₃.wb_right, ⟨fun r hr hra => ?_, fun r hr => ?_,
    fun a ha => ?_, fun a ha => ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hA₃⟩
  · rw [auto e₃ r, auto I₂.fr]
    grind
  · rw [rr₃, I₂.rr, rr₁]
  · rw [m₃, I₂.mem, i₂]; grind [recMem]
  · rw [rm₃, I₂.rm, rm₁]
  · rw [out₃, I₂.out, out₁]
  · grind
  · grind
  · grind
  · rwd [e₃, I₂.fr, r6]
  · rwd [e₃, I₂.fr, r5]
  · rwd [e₃, I₂.fr, r1]
  · rwd [e₃, I₂.rK]
  · rwd [e₃, I₂.r0]
  · rwd [e₃, I₂.r1]
  · refine recsAt_of fun q hq => ?_
    rw [m₃, I₂.mem, i₂]; unfold recMem; rwd [ite_eq_left, show A₀ + q - A₀ = q by omega]
  grind

set_option maxHeartbeats 4000000 in
/-- **L1: `BuildNFSortedSpec`.** -/
theorem buildNFSorted : BuildNFSortedSpec := by
  refine ⟨sortedStmt, κSorted, ?_⟩
  intro P W c hw hpre hcost
  obtain ⟨hG, hWn, hwf, M, L, E, hM, hgood, hlen, hBL, hCL, hok, hSEL, hE, hperm, hsort⟩ := hpre
  simp only [rd, bandReg, bBuild] at hwf hM hlen hBL hCL hSEL hE ⊢
  norm_num at hwf hM hlen hBL hCL hSEL hE ⊢
  set K := L.length with hKdef
  set A₀ := c.nreg ALLOC with hA₀
  set SE := c.nreg 40004 with hSEdef
  have_hA_6
  have hcost' : A₀ + κSorted * (K + 1) ≤ W := by
    grind [rd]
  unfold κSorted at hcost'
  have hNF := auto BuildNF.isNF_goodModel
  -- the first instruction
  have_x₀
  have g₀ : keeps c₀ c [43250] := by grind
  by_cases hK : 0 < K
  · -- records
    have hc0A : c₀.nreg ALLOC = A₀ := by grind
    obtain ⟨c₁, k₁, x₁, hk₁, w₁, F₁, d1, d2, d3, d4, d5, d6, d7, hrec, hSE₁, hH₁⟩ :=
      auto phaseAS_exec (P := P) hWn c₀ x₀.wb_right (M := M) (L := L) (D := c.nreg 40000)
        (B := c.nreg 40001) (SE := SE)
    rw [hc0A] at d2 hrec hH₁
    have hm₀ : c₀.nmem = c.nmem := by grind
    set H := c₁.nreg 9999 with hHdef
    have hHv : H = A₀ + 10 * K := hH₁
    have hlow₁ : sameBelow A₀ c₁.nmem c.nmem := by grind
    have hk₁' : 10 * K ≤ k₁ := by
      grind
    obtain ⟨hM₁, hwf₁⟩ := auto desc_agree
    have_hElen
    obtain ⟨c₂, k₂, x₂, hk₂⟩ := auto phaseB_exec (P := P) hG
      hWn c₁ w₁ (M := M) (L := L) (E := E) (D := c.nreg 40000) (T := A₀) (SE := SE)
      (B := c.nreg 40001) (H := H) ⟨walkAx_of_goodModel hgood, hok, hperm,
          auto BuildNF.sorted_of_codeLe (walkAx_of_goodModel hgood)⟩ hK d1 d2 d3 d4 d5 d6 d7 hSE₁ rfl
      (auto modelDescWF_mono) hM₁ hrec _ (fun i hi => by
        obtain ⟨a1⟩ := hCL i hi
        grind) _
      fun j hj => by
        rw [auto hlow₁]
        exact auto seg_getD
    refine ⟨c₂, _, x₀ ;; auto .ifLtN_true _ (x₁ ;; x₂), ?_, fun M' L' hM' hlen' hL' => ?_, ?_⟩
    · grind
    · obtain rfl := NFLoc.modelDesc_unique hM hM'
      obtain rfl := BuildNF.chordListAt_unique hCL hL' (hlen.symm.trans hlen')
      grind
    · refine ⟨fun r hr hra => ?_, fun r hr => ?_, by grind, by grind, ?_, ?_, ?_⟩
      · grind
      · rw [exec_frameM2 x₂ wrM2_phaseB r (BRb_false hr), F₁.2.1 r hr]
      all_goals grind
  · -- `K = 0`
    obtain ⟨c', k, x, hk⟩ := auto zeroCase_exec (P := P) hWn
      c₀ x₀.wb_right (M := M) (L := L) (E := E) (D := c.nreg 40000) (H := A₀)
    refine ⟨c', _, x₀ ;; auto .ifLtN_false, by grind, fun M' L' hM' hlen' hL' => ?_, ?_⟩
    · obtain rfl := NFLoc.modelDesc_unique hM hM'
      grind
    · have F₀ : FrameM BphaseB c c₀ := by grind
      have R' : ∀ r, BRb r = false → c'.rreg r = c.rreg r := fun r hr =>
        auto (exec_frameM2 x wrM2_zeroCase r hr).trans
      grind

end exec

end DownNF

/-- **L1: `BuildNFSortedSpec`** (the procedure `DownNF.sortedStmt`). -/
theorem buildNFSorted : BuildNFSortedSpec := DownNF.buildNFSorted
