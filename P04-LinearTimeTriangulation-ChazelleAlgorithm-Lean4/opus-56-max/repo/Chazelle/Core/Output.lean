module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OutputRam

/-!
# WP-N: the output phase

`Output.prog`: the orientation of the walk, the constants, the reads of the normal-form header,
then the region loop (`OutputRam.lean`).  `outputSpecH : OutputSpecH` proves the output phase for
normal forms whose chord records have their height vertex below `n`.

**Spec gap (reported).**  `OutputSpec` itself is `OutputSpecH` without the hypothesis
`∀ k < N.nChords, (N.chord k).h < P.n`: `IsNF` does not bound the height vertex of a chord record,
and a record with `h ≥ n` (then `vtx h = (0, 0)`) describes a chord at height `0` without naming
its vertex, which the machine cannot recover from `P` (the height `0` of `Q` is not a comparison
between symbolic points).  Adding `(N.chord k).h < Q.n` to `IsNF` (or to the down phase's
postcondition and the output phase's precondition) closes the gap; every chord record produced
from symbolic points satisfies it.
-/

namespace Chazelle.Core

namespace Output

open Machine Machine.Stmt Programs OutTrap OutNF

@[expose] public section

/-! ## The program -/

/-- Constants: `n`, `1`, `0`, `2`, `3`, `4`, `5`, `7`, `n - 1`, `n - 2`, and the real `0`. -/
def initS : Stmt :=
  block [.inputSize 220000, .constN 220001 1, .constN 220002 0, .constN 220019 2,
    .constN 220020 3, .constN 220011 4, .constN 220012 5, .constN 220021 7,
    .subN 220017 220000 220001, .subN 220018 220017 220001, .constR 220000 0]

/-- The reversal flag: `1` iff the orientation (real register `100`) is negative. -/
def revS : Stmt := .ifLtR 100 220000 (.instr (.constN 220003 1)) (.instr (.constN 220003 0))

/-- The header of the normal form (handle in `coreReg 3`), the table base `T₀ = ALLOC`, the loop
registers and the hand-off registers. -/
def readS : Stmt :=
  block [.copyN 220004 230003, .addN 220117 220004 220019, .loadN 220005 220117,
    .addN 220117 220004 220020, .loadN 220006 220117, .addN 220117 220004 220012,
    .loadN 220007 220117, .addN 220117 220004 220021, .loadN 220008 220117,
    .copyN 220009 9999, .constN 220010 0, .copyN 220013 220007, .copyN 220016 220009,
    .copyN 9990 220009, .copyN 9991 220005, .copyN 9992 220009, .constN 9993 0]

/-- The preparation. -/
def prepS : Stmt := initS ;; revS ;; readS

/-- **The output program.** -/
def prog : Stmt := Final.orientStmt ;; prepS ;; regionLoop

section prep

variable {P : Polygon} {W : ℕ}

/-- Spec of the preparation: constants, the reversal flag from the orientation, the header of the normal form, the table base and the hand-off registers; cost `≤ 40`. -/
theorem prepS_spec {c : Config} (hc : WordsBounded W c) {σ : ℝ} {B T0 : ℕ}
    (hσ : c.rreg 100 = σ) (hB : c.nreg 230003 = B) (hT0 : c.nreg 9999 = T0) (hb : B + 7 ≤ W)
    (hn : P.n + 7 ≤ W) :
    runs P W prepS c 40 c', ArithRegs c' (decide (σ < 0)) P.n ∧
      c'.nreg 220005 = c.nmem (B + 2) ∧ c'.nreg 220006 = c.nmem (B + 3) ∧
      c'.nreg 220007 = c.nmem (B + 5) ∧ c'.nreg 220008 = c.nmem (B + 7) ∧
      c'.nreg 220009 = T0 ∧ c'.nreg 220011 = 4 ∧ c'.nreg 220012 = 5 ∧ c'.nreg 220019 = 2 ∧
      c'.nreg 220020 = 3 ∧ c'.nreg 220010 = 0 ∧ c'.nreg 220013 = c.nmem (B + 5) ∧
      c'.nreg 220016 = T0 ∧ c'.nreg 9990 = T0 ∧ c'.nreg 9991 = c.nmem (B + 2) ∧
      c'.nreg 9992 = T0 ∧ c'.nreg 9993 = 0 ∧ c'.nreg 9999 = T0 ∧
      (agreesOn r c' c, 240000 ≤ r) ∧ (∀ r, 240000 ≤ r → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  refine spec_seq ?_
  exec_block
  all_goals try omega
  refine Final.spec_name fun c1 hc1 => ?_
  have r1 : c1.rreg 100 = σ := by rw [hc1]; grind
  have r0 : c1.rreg 220000 = 0 := by rw [hc1]; grind
  have hA1 : ∀ bb : Bool, c1.nreg 220000 = P.n ∧ c1.nreg 220001 = 1 ∧ c1.nreg 220002 = 0 ∧
      c1.nreg 220017 = P.n - 1 ∧ c1.nreg 220018 = P.n - 2 ∧ c1.nreg 220019 = 2 ∧
      c1.nreg 220020 = 3 ∧ c1.nreg 220011 = 4 ∧ c1.nreg 220012 = 5 ∧ c1.nreg 220021 = 7 ∧
      c1.nreg 230003 = B ∧ c1.nreg 9999 = T0 := fun _ => by
    rw [hc1]; config_simp
    omega
  obtain ⟨b0, b1, b2, b17, b18, b19, b20, b11, b12, b21, b3, b9999⟩ := hA1 true
  have fr1 : agreesOn r c1 c, 240000 ≤ r := fun r hr => by
    rw [hc1]; simp (disch := omega) only [Machine.upd_other]
  have rr1 : ∀ r, 240000 ≤ r → c1.rreg r = c.rreg r := fun r hr => by
    rw [hc1]; grind
  have m1 : c1.nmem = c.nmem := by grind
  have hrev : runs P W revS c1 3 c2,
    c2 = { c1 with nreg := upd c1.nreg 220003 (decide (σ < 0)).toNat } := by
    unfold revS
    by_cases hneg : σ < 0
    · refine spec_ifLtR_true (by grind)
        (spec_instr (auto Exec.constN _ 220003 1) fun _ => ?_)
      grind
    · refine spec_ifLtR_false (by grind)
        (spec_instr (auto Exec.constN _ 220003 0) fun _ => ?_)
      grind
  obtain ⟨c2, k2, e2, hk2, rfl⟩ := hrev
  refine spec_seq ⟨_, k2, e2, ?_⟩
  unfold readS
  have hw2 := e2.wb_right
  exec_block
  all_goals try (config_simp; simp only [b3, b19, b20, b12, b21]; omega)
  all_goals try omega
  refine ⟨by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  all_goals try (config_simp; simp only [b0, b1, b2, b17, b18, b19, b20, b11, b12, b21, b3, b9999, m1]; done)
  all_goals try (config_simp; done)
  · rw [← fr1 r hr]; simp (disch := omega) only [Machine.upd_other]
  · rw [← rr1 r hr]
  all_goals first | exact m1 | grind | grind

end prep

end

end Output

end Chazelle.Core

namespace Chazelle.Core

@[expose] public section

open Machine Machine.Stmt Programs OutTrap OutNF Output

/-- **WP-N with the height hypothesis**: `OutputSpec` with the extra precondition that the chord
records of the normal form name their height vertex (`h < n`); see the module docstring. -/
def OutputSpecH : Prop :=
  ∃ s κ, Meets s outBands
    (fun P W c => P.GoodEnv ∧ P.n + 3 ≤ W ∧ c.output = [] ∧
      ∃ N, Robust (c.nreg ALLOC) c.nmem (fun m => NFAt m (c.nreg (coreReg 3)) N) ∧
        P.sheared.interiorModel.IsNF P.sheared N ∧
        N.F P.sheared.interiorModel P.sheared = P.sheared.interiorModel.Full ∧
        ∀ k, k < N.nChords → (N.chord k).h < P.n)
    (fun P _ c' => TablesReady P.sheared c')
    fun P _ => κ * (P.n + 1)

attribute [grind =] OutputSpecH

/-- The reversal flag computed from the orientation. -/
theorem decide_orient_neg (Q : Polygon) : decide (Mountain.orient Q < 0) = Q.revOf := by
  grind [Mountain.orient]

/-- A register outside the output bands is at least `240000`. -/
theorem ge_of_band {r : ℕ} (h : bandOf r ∉ outBands) : 240000 ≤ r := by
  grind

/-- **WP-N (proved, with the height hypothesis)**: the output program meets `OutputSpecH` with
the constant `κ = 700`. -/
theorem outputSpecH : OutputSpecH := by
  refine ⟨Output.prog, 700, ?_⟩
  intro P W c hw ⟨hge, hn3, hout, N, hRob, hNF, hfull, hhlt⟩ hroom
  have hQ : P.sheared.Simple := (shearInvariance P.epsOf P).1 hge.1
  have hdh : P.sheared.DistinctHeights := (goodShear_epsOf hge.2).2.1
  have hPQ := shearRel_Qof hge.2
  have_hQn
  have hn3' := hge.1.1
  obtain ⟨reg, hcorr, hsides, -, hregs, -⟩ := hNF.2.2.2
  have H : RegCtx P.sheared N reg :=
    ⟨hQ, hdh, hNF, hfull, by grind, hcorr, hsides, hregs⟩
  have hT := table_ok H
  have hnR : N.nRegions ≤ 2 * P.n + 1 := by
    have := hT.length_le hQ
    grind
  have hc3 : coreReg 3 = 230003 := rfl
  rw [show ALLOC = 9999 from rfl] at hroom hRob
  rw [hc3] at hRob
  simp only at hroom
  set B := c.nreg 230003 with hBdef
  set T0 := c.nreg 9999 with hT0def
  have hRd := nfReads_of_robust hRob
  have hB2 := hRd.nr
  -- stage 1: the orientation
  obtain ⟨c1, k1, e1, hk1, hσ, fn1, fr1, m1, rm1⟩ :=
    auto Final.orientStmt_exec hPQ hQ c
  -- stage 2: the preparation
  obtain ⟨c2, k2, e2, hk2, hA2, v5, v6, v7, v8, v9, v11, v12, v19, v20, v10, v13, v16, v9990, v9991,
    v9992⟩ := auto prepS_spec (P := P) e1.wb_right hσ
      (by rwd [fn1]) (by rwd [fn1])
  rw [decide_orient_neg] at hA2
  rw [m1] at v5 v6 v7 v8 v13 v9991
  -- stage 3: the regions
  have hC : RegConsts c2 P.sheared.revOf P.n N.nRegions (c.nmem (B + 3)) (c.nmem (B + 7)) T0 :=
    ⟨hA2, by grind, v6, v8, v9, v11, v12, v19, v20⟩
  obtain ⟨c3, k3, e3, hI3, h10⟩ := auto regionLoop_spec (P := P) hC hRd rfl rfl rfl
    (fun r hr => chords_length_le H hr) (fun r hr t ht => (((hregs r hr).1 _).1 (by
          grind)).1) (fun k hk => by
      obtain ⟨hl, hr, -⟩ := rec_attach hNF hk
      grind) _ _ _ ⟨e2.wb_right, by omega, by grind, rfl, rfl, by grind⟩
  obtain ⟨hw3, hfr3, hrr3, hrm3, ho3, -, -, -, hal3⟩ := hI3
  refine ⟨c3, _, e1.seq (e2.seq e3), ?_, ?_, ?_⟩
  · -- cost
    grind
  · -- the tables
    refine ⟨_, [], hT, vtxChordTable_nil hQ hdh, by grind, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals grind [ChordTableAt, TrapTableAt, TrapAt]
  grind [ge_of_band]

/-! ## Composition with the strengthened down phase -/

/-- `DownPhaseSpec` whose normal form also names the height vertex of each chord record. -/
def DownPhaseSpecH (X : MemCtx) : Prop :=
  ∃ s κ, Meets s phaseBands
    (fun P W c => P.GoodEnv ∧ P.n + 3 ≤ W ∧
      Robust (c.nreg ALLOC) c.nmem (fun m => SetupAt m (c.nreg (coreReg 0)) P.n (c.nreg ALLOC)) ∧
      X.holds P c.nmem (c.nreg (coreReg 1)) (c.nreg ALLOC) ∧
      P.n - 1 ≤ X.cap P c.nmem (c.nreg (coreReg 1)) ∧
      ∃ C N, TopChain P C ∧ Robust (c.nreg ALLOC) c.nmem (fun m => NFAt m (c.nreg (coreReg 2)) N) ∧
        IsCanonicalNF C.model P.sheared N (topGran P.n) 4)
    (fun P _ c' => ∃ N, Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (c'.nreg (coreReg 3)) N) ∧
      P.sheared.interiorModel.IsNF P.sheared N ∧
      N.F P.sheared.interiorModel P.sheared = P.sheared.interiorModel.Full ∧
      ∀ k, k < N.nChords → (N.chord k).h < P.n)
    fun P _ => κ * (P.n + 1)

/-- **The core stage from the phases, with the height hypothesis** (the proof of
`core_of_phases`, with `DownPhaseSpecH` and `OutputSpecH`). -/
theorem core_of_phasesH (hS : SetupSpec) (hUD : ∃ X, UpPhaseSpec X ∧ DownPhaseSpecH X)
    (hO : OutputSpecH) (hgood : GoodShearExistsSpec) (hsh : ShearInvarianceSpec) :
    CoreStageSpec := by
  obtain ⟨⟨sS, κS, hS⟩, ⟨X, ⟨sU, κU, hU⟩, ⟨sD, κD, hD⟩⟩, ⟨sO, κO, hO⟩⟩ := And.intro hS
    (And.intro hUD hO)
  refine ⟨sS ;; sU ;; sD ;; sO, κS + κU + κD + κO, κS + κU + κD + κO + 3, ?_⟩
  intro P hP W hW
  have hge : P.GoodEnv := ⟨hP, hgood P hP⟩
  obtain ⟨bS, hbS⟩ : ∃ b, b = κS * (P.n + 1) := by grind
  obtain ⟨bU, hbU⟩ : ∃ b, b = κU * (P.n + 1) := by grind
  obtain ⟨bD, hbD⟩ : ∃ b, b = κD * (P.n + 1) := by grind
  obtain ⟨bO, hbO⟩ : ∃ b, b = κO * (P.n + 1) := by grind
  have hsum : (κS + κU + κD + κO + 3) * (P.n + 1) = bS + bU + bD + bO + 3 * (P.n + 1) := by
    grind
  have hC : (κS + κU + κD + κO) * (P.n + 1) = bS + bU + bD + bO := by
    grind
  have ha0 : initConfig.nreg ALLOC = 0 := rfl
  obtain ⟨c₁, k₁, e₁, hk₁, hq₁, hf₁⟩ := auto hS P W initConfig ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  replace hk₁ : k₁ ≤ bS := by grind
  have ha₁ : c₁.nreg ALLOC ≤ k₁ := by grind
  obtain ⟨c₂, k₂, e₂, hk₂, ⟨hkeep₂, hX₂⟩, hf₂⟩ :=
    auto hU P W c₁ e₁.wb_right
  replace hk₂ : k₂ ≤ bU := by grind
  have ha₂ := hf₂.2.2.2.2.2.2
  have hset₂ : Robust (c₂.nreg ALLOC) c₂.nmem
      (fun m => SetupAt m (c₂.nreg (coreReg 0)) P.n (c₂.nreg ALLOC)) := by
    rwd [hkeep₂]
    intro m hm
    have hq := (hq₁.frame hf₂) m hm
    grind [SetupAt]
  obtain ⟨c₃, k₃, e₃, hk₃, ⟨N'⟩, hf₃⟩ :=
    auto hD P W c₂ e₂.wb_right
  replace hk₃ : k₃ ≤ bD := by grind
  have ha₃ := hf₃.2.2.2.2.2.2
  obtain ⟨c₄, k₄, e₄, hk₄, hq₄, hf₄⟩ :=
    auto hO P W c₃ e₃.wb_right (by grind [initConfig])
  replace hk₄ : k₄ ≤ bO := by grind
  have ha₄ := hf₄.2.2.2.2.2.2
  refine ⟨c₄, k₁ + (k₂ + (k₃ + k₄)), e₁ ;; e₂ ;; e₃ ;; e₄, ?_, ?_,
    P.sheared, shearRel_Qof (hgood P hP), (hsh P.epsOf P).1 hP, hq₄⟩
  all_goals omega

end

end Chazelle.Core

namespace Chazelle.Core
