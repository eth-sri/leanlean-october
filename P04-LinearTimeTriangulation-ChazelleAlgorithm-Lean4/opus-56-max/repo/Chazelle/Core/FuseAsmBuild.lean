module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmCollStage

/-!
# WP-F fusion assembly, part 25: the normal form of the fused chord list

`bldStage sB`: a model descriptor of the whole chain at the allocator (`descF`), then `BuildNF`
(`sB`) on it with the chord list at `70242` (length `70219`), and the handle of the result in
`70007` (`bldStage_exec`).
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs MergeAsm

@[expose] public section

variable {P : Polygon} {W A bw κB : ℕ}

/-- The precondition of `BuildNF`. -/
def BPre (P : Polygon) (W : ℕ) (c : Config) : Prop :=
  P.GoodEnv ∧ hostWords P.n ≤ W ∧
    ModelDescWF P (c.nreg ALLOC) c.nmem (rd c bBuild 0) ∧
    ∃ M L, ModelDescAt c.nmem (rd c bBuild 0) P.sheared M ∧
    M.GoodModel ∧ rd c bBuild 2 = L.length ∧ rd c bBuild 1 + 3 * L.length ≤ c.nreg ALLOC ∧
    ChordListAt c.nmem (rd c bBuild 1) L ∧ M.ChordTriplesOK P.sheared L

/-- The postcondition of `BuildNF`. -/
def BPost (P : Polygon) (c c' : Config) : Prop :=
  ∀ M L, ModelDescAt c.nmem (rd c bBuild 0) P.sheared M →
    rd c bBuild 2 = L.length → ChordListAt c.nmem (rd c bBuild 1) L →
      ∃ N, c.nreg ALLOC ≤ rd c' bBuild 3 ∧ NFWithin c'.nmem (rd c' bBuild 3) (c'.nreg ALLOC) N ∧
        M.IsNF P.sheared N ∧ N.chords.map (fun r => (r.h, r.lp, r.rp)) = L ∧ N.dec = []

/-- The cost of `BuildNF`. -/
def BCost (κ : ℕ) (_ : Polygon) (c : Config) : ℕ :=
  κ * (rd c bBuild 2 * (Nat.clog 2 (rd c bBuild 2) + 1) + 1)

theorem build_meets (hB : BuildNFSpec) :
    ∃ s κ, Meets s {bBuild, bSort, bSign} BPre BPost (BCost κ) := hB

/-- A model descriptor of the whole chain at the allocator. -/
def descF : Stmt := block [.constN 70165 1, .constN 70166 5, .copyN 70160 ALLOC,
  .constN 70161 0, .storeN 70160 70161, .copyN 70162 70002, .addN 70163 70160 70165,
  .loadN 70164 70162, .storeN 70163 70164, .addN 70162 70162 70165,
  .addN 70163 70163 70165,
  .loadN 70164 70162, .storeN 70163 70164, .addN 70162 70162 70165,
  .addN 70163 70163 70165,
  .loadN 70164 70162, .storeN 70163 70164, .addN 70162 70162 70165,
  .addN 70163 70163 70165,
  .loadN 70164 70162, .storeN 70163 70164, .addN 70162 70162 70165,
  .addN 70163 70163 70165,
  .loadN 70164 70162, .storeN 70163 70164,
  .constN 70167 6, .addN ALLOC ALLOC 70167]

theorem descF_exec (c : Config) (hw : WordsBounded W c)
    (hA : c.nreg ALLOC = A) (hbw : c.nreg 70002 = bw) (hbA : bw + 5 ≤ A) (hAW : A + 6 ≤ W) :
    runsEq P W descF c 27 c', c'.nreg 70160 = A ∧ c'.nreg ALLOC = A + 6 ∧
      c'.nmem A = 0 ∧ (∀ j, j < 5 → c'.nmem (A + 1 + j) = c.nmem (bw + j)) ∧
      (∀ a, (a < A ∨ A + 6 ≤ a) → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, (r < 70160 ∨ 70167 < r) → r ≠ ALLOC) ∧
      sameRest c' c := by
  unfold descF
  have_hA_4
  refine ⟨rfl, ?_, ?_, ?_, fun j hj => ?_, fun a ha => ?_, fun r h1 h2 => ?_, rfl, rfl,
    rfl⟩
  · simp_disch_3
  · simp_disch_3
  · simp (disch := omega) only [Machine.upd_same,
      Machine.upd_other, hA', hbw, ALLOC]
  · interval_cases j <;>
      simp (disch := omega) only [Machine.upd_same,
        Machine.upd_other, hA', hbw, ALLOC, add_zero]
  · simp (disch := omega) only [Machine.upd_other, hA', hbw, ALLOC]
  · simp_disch

/-- The arguments of `BuildNF`. -/
def bldSet : Stmt := block [.copyN 40000 70160, .copyN 40001 70242, .copyN 40002 70219]

/-- The output handle. -/
def bldOut : Stmt := block [.copyN 70007 40003]

/-- **The normal form of the fused chord list.** -/
def bldStage (sB : Stmt) : Stmt := descF ;; bldSet ;; sB ;; bldOut

theorem bldStage_exec {sB : Stmt}
    (hB : Meets sB {bBuild, bSort, bSign} BPre BPost (BCost κB))
    (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv) (hHW : hostWords P.n ≤ W)
    {J : Merge.Junction} {H : Host} (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 70002))
    (hC : ChainDescAt c.nmem (c.nreg 70002) P.sheared H J.whole) (hP : J.P.Simple)
    {D : List (ℕ × ℕ × ℕ)} (h42 : ChordListAt c.nmem (c.nreg 70242) D)
    (h19 : c.nreg 70219 = D.length) (hD : c.nreg 70242 + 3 * D.length ≤ c.nreg ALLOC)
    (hok : J.whole.model.ChordTriplesOK P.sheared D)
    (hroom : c.nreg ALLOC + 40 + κB * (D.length * (Nat.clog 2 D.length + 1) + 1) ≤ W) :
    ∃ c' k N, Exec P W (bldStage sB) c c' k ∧
      k ≤ 40 + κB * (D.length * (Nat.clog 2 D.length + 1) + 1) ∧
      c.nreg ALLOC ≤ c'.nreg 70007 ∧ NFWithin c'.nmem (c'.nreg 70007) (c'.nreg ALLOC) N ∧
      J.whole.model.IsNF P.sheared N ∧ N.chords.map (fun r => (r.h, r.lp, r.rp)) = D ∧
      Frame FB c c' k ∧
      (agreesOn r c' c, bandOf r = bFuse → r ≠ 70007 → (r < 70160 ∨ 70167 < r)) := by
  obtain_A
  obtain ⟨bw, hbw⟩ : ∃ x, c.nreg 70002 = x := by grind
  rw [hbw] at hwf hC
  have h5 := hwf.1
  obtain ⟨c₁, k₁, e₁, hk₁, v60, a₁, m0, mc, mo, r₁, rr₁, rm₁, o₁⟩ :=
    auto descF_exec (P := P) c
  have w₁ := e₁.wb_right
  obtain ⟨hMD⟩ := auto modelDesc_copy (E' := c₁.nreg ALLOC)
    _ hC le_rfl _ m0 mc
  have r42 : c₁.nreg 70242 = c.nreg 70242 := by grind
  have r19 : c₁.nreg 70219 = D.length := by grind
  obtain ⟨c₂, k₂, e₂, hk₂, q0, q1, q2, qr, qm, qrr, qrm, qo⟩ : runsEq P W bldSet c₁ 3 c₂,
    c₂.nreg 40000 = A ∧ c₂.nreg 40001 = c.nreg 70242 ∧ c₂.nreg 40002 = D.length ∧
      (agreesOn r c₂ c₁, (r < 40000 ∨ 40002 < r)) ∧ c₂.nmem = c₁.nmem ∧
      sameRest c₂ c₁ := by
    exec_block
    grind
  have a₂ : c₂.nreg ALLOC = A + 6 := by grind
  have hL₂ : ChordListAt c₂.nmem (c.nreg 70242) D :=
    chordList_agree h42 (by omega) (by grind)
  have hcost : BCost κB P c₂ = κB * (D.length * (Nat.clog 2 D.length + 1) + 1) := by
    show κB * (c₂.nreg 40002 * (Nat.clog 2 (c₂.nreg 40002) + 1) + 1) = _; grind
  obtain ⟨c₃, k₃, e₃, hk₃, post, F₃⟩ := auto hB P W c₂ e₂.wb_right (by
      refine ⟨hG, hHW, by grind [rd], J.whole.model, D, by grind [rd], Or.inl ⟨J.whole, hP, rfl⟩, q2, ?_, ?_, hok⟩
      all_goals grind [rd])
  rw [hcost] at hk₃
  obtain ⟨N, hN1, hN2, hN3, hN4, -⟩ := post J.whole.model D
    (by show ModelDescAt c₂.nmem (c₂.nreg 40000) P.sheared J.whole.model
        grind) q2 (by show ChordListAt c₂.nmem (c₂.nreg 40001) D; grind)
  have w₃ := e₃.wb_right
  obtain ⟨c₄, k₄, e₄, hk₄, t7, tr, tm, trr, trm, tou⟩ : runsEq P W bldOut c₃ 1 c₄,
    c₄.nreg 70007 = c₃.nreg 40003 ∧ keeps c₄ c₃ [70007] ∧
      c₄.nmem = c₃.nmem ∧ sameRest c₄ c₃ := by
    exec_block
    grind
  refine ⟨c₄, _, N, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, ?_, ?_, hN3, hN4, ftrF ⟨by grind, by grind, by grind, by grind, o₁, by grind⟩ (ftrF ⟨fun r hr ha => auto qr r, by grind, by grind,
          by grind, qo, by grind⟩ (ftrF (auto F₃.mono) ⟨by grind,
        by grind, by grind, by grind, tou,
        by rwd [tr], by rw [auto tr]; omega⟩)), fun r h1 h2 h3 => ?_⟩
  · have e3 : rd c₃ bBuild 3 = c₃.nreg 40003 := rfl
    omega
  · rwd [t7, tr, tm]; exact hN2
  · have hb3 : bandOf r ∉ ({bBuild, bSort, bSign} : Finset ℕ) := by rw [h1]; decide
    grind
