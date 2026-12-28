module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvPList

/-!
# Down-phase pieces (D4), part 12: the build and the granularity enforcement

* `buildS_exec`: `BuildNFSpec`'s procedure on the descriptor `218010` and the chord list
  (`218016`, length `218017`); the normal form into `218018`;
* `granS_exec`: `GranularizeSpec`'s procedure on it, cap `4`, target `γ` (`218007`); the
  canonical normal form into `218011`.
-/

namespace Chazelle.Core.DrvP

open Machine Machine.Stmt Programs SignK

@[expose] public section

section exec

variable {s sBd sG : Stmt} {k lo hi κBd : ℕ} {M : Model}

variable {P : Polygon} {W : ℕ}

section
variable (c : Config)

theorem rdBd0 : rd c bBuild 0 = c.nreg 40000 := rfl
theorem rdBd1 : rd c bBuild 1 = c.nreg 40001 := rfl
theorem rdBd2 : rd c bBuild 2 = c.nreg 40002 := rfl
theorem rdBd3 : rd c bBuild 3 = c.nreg 40003 := rfl
theorem rdG0 : rd c bGran 0 = c.nreg 90000 := rfl
theorem rdG1 : rd c bGran 1 = c.nreg 90001 := rfl
theorem rdG2 : rd c bGran 2 = c.nreg 90002 := rfl
theorem rdG3 : rd c bGran 3 = c.nreg 90003 := rfl
theorem rdG4 : rd c bGran 4 = c.nreg 90004 := rfl

end

theorem build_sub : ({bBuild, bSort, bSign} : Finset ℕ) ⊆ DrvR.drvBands := by decide
theorem gran_sub : granBands ⊆ DrvR.drvBands := by decide
theorem band21_not_gran : 21 ∉ granBands := by decide

/-- A frame of a block of register copies into one band of the driver. -/
theorem frame_copies {c c' : Config} (e : Exec P W s c c' k)
    (hs : wr (fun r => decide (lo ≤ r ∧ r < hi)) s = true)
    (hband : ∀ r, lo ≤ r → r < hi → bandOf r ∈ DrvR.drvBands) (hA : ¬ (lo ≤ ALLOC ∧ ALLOC < hi)) :
    Frame DrvR.drvBands c c' k :=
  auto frame_of_wr

/-- **The build.** -/
theorem buildS_exec (hBd : BuildM sBd κBd) (c : Config)
    (hw : WordsBounded W c) (hG : P.GoodEnv) (hW : hostWords P.n ≤ W)
    (hD : ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg 218010))
    {L : List (ℕ × ℕ × ℕ)} (hM : ModelDescAt c.nmem (c.nreg 218010) P.sheared M)
    (hGM : M.GoodModel) (hK : c.nreg 218017 = L.length)
    (hB : c.nreg 218016 + 3 * L.length ≤ c.nreg ALLOC)
    (hCL : ChordListAt c.nmem (c.nreg 218016) L) (hok : M.ChordTriplesOK P.sheared L)
    (hroom : c.nreg ALLOC + κBd * (L.length * (Nat.clog 2 L.length + 1) + 1) + 4 ≤ W) :
    ∃ c' k, Exec P W (buildS sBd) c c' k ∧
      k ≤ κBd * (L.length * (Nat.clog 2 L.length + 1) + 1) + 4 ∧ Frame DrvR.drvBands c c' k ∧
      (agreesOn r c' c, bandOf r = 21 → r ≠ 218018) ∧
      ∃ N, c.nreg ALLOC ≤ c'.nreg 218018 ∧ NFWithin c'.nmem (c'.nreg 218018) (c'.nreg ALLOC) N ∧
        M.IsNF P.sheared N ∧ N.chords.map (fun r => (r.h, r.lp, r.rp)) = L := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.copyN 40000 218010, .copyN 40001 218016, .copyN 40002 218017]) c 3 c₁,
    c₁.nreg 40000 = c.nreg 218010 ∧ c₁.nreg 40001 = c.nreg 218016 ∧
      c₁.nreg 40002 = c.nreg 218017 ∧ (agreesOn r c₁ c, (r < 40000 ∨ 40003 ≤ r)) := by
    exec_block
    grind
  have hm₁ := (auto exec_frameB e₁ (B := fun r => decide (40000 ≤ r ∧ r < 40003))).2.2.1
  obtain ⟨c₂, k₂, e₂, hk₂, hpost, F₂⟩ := hBd P W c₁ e₁.wb_right
    (by grind [rdBd1, rdBd2, rdBd0])
    (by grind [rdBd2])
  replace hk₂ : k₂ ≤ κBd * (L.length * (Nat.clog 2 L.length + 1) + 1) := by
    grind [rdBd2]
  obtain ⟨N, hN1, hN2, hN3, hN4, -⟩ := hpost M L (by grind [rdBd0])
    (by grind [rdBd2]) (by grind [rdBd1])
  rw [rdBd3] at hN1 hN2
  have w₂ := e₂.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, v18, r₃⟩ : runsEq P W (block [.copyN 218018 40003]) c₂ 1 c₃,
    c₃.nreg 218018 = c₂.nreg 40003 ∧
      c₃ = { c₂ with nreg := upd c₂.nreg 218018 (c₂.nreg 40003) } := by
    exec_block
    grind
  have hA₃ : c₃.nreg ALLOC = c₂.nreg ALLOC := by rw [r₃]; grind
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega,
    ((auto frame_copies e₁ (lo := 40000) (hi := 40003)).trans ((F₂.mono build_sub le_rfl).trans (frame_of_wr e₃ (B := fun r => r == 218018)
      (by decide) (fun r hr => by grind) (by decide)))).mono (by simp) (by omega), fun r hr h18 => ?_, N, ?_, ?_, hN3, hN4⟩
  · rw [r₃]; grind
  all_goals grind

/-- **The granularity enforcement** (cap `4`, target `γ` from `218007`). -/
theorem granS_exec {κG : ℕ → ℕ} (hGm : GranM sG κG) (c : Config)
    (hw : WordsBounded W c) (hG : P.GoodEnv) (hW : hostWords P.n ≤ W)
    (hD : ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg 218010)) {N : NF}
    (hM : ModelDescAt c.nmem (c.nreg 218010) P.sheared M) (hGM : M.GoodModel)
    (hN : NFWithin c.nmem (c.nreg 218018) (c.nreg ALLOC) N) (hNF : M.IsNF P.sheared N)
    (hdeg : M.DegLe (N.F M P.sheared) 4) (hwt : M.Semigranular (N.F M P.sheared) (c.nreg 218007))
    (hroom : c.nreg ALLOC + κG 4 * (N.chords.length * (Nat.clog 2 N.chords.length + 1) + 1) + 5
      ≤ W) :
    ∃ c' k, Exec P W (granS sG) c c' k ∧
      k ≤ κG 4 * (N.chords.length * (Nat.clog 2 N.chords.length + 1) + 1) + 5 ∧
      Frame DrvR.drvBands c c' k ∧
      (agreesOn r c' c, bandOf r = 21 → r ≠ 218011) ∧
      ∃ N', c.nreg ALLOC ≤ c'.nreg 218011 ∧
        NFWithin c'.nmem (c'.nreg 218011) (c'.nreg ALLOC) N' ∧
        IsCanonicalNF M P.sheared N' (c.nreg 218007) 4 := by
  obtain ⟨c₁, k₁, e₁, hk₁, v0, v1, v2, v3, r₁⟩ : runsEq P W (block [.copyN 90000 218010, .copyN 90001 218018, .constN 90002 4, .copyN 90003 218007]) c 4 c₁,
    c₁.nreg 90000 = c.nreg 218010 ∧ c₁.nreg 90001 = c.nreg 218018 ∧ c₁.nreg 90002 = 4 ∧
      c₁.nreg 90003 = c.nreg 218007 ∧ (agreesOn r c₁ c, (r < 90000 ∨ 90004 ≤ r)) := by
    exec_block
    all_goals grind
  have hm₁ := (auto exec_frameB e₁ (B := fun r => decide (90000 ≤ r ∧ r < 90004))).2.2.1
  have hK : c₁.nmem (c₁.nreg 90001) = N.chords.length := by
    rw [hm₁, v1]; exact hN.nfAt.1
  obtain ⟨c₂, k₂, e₂, hk₂, hpost, F₂⟩ := hGm P W c₁ e₁.wb_right
    ⟨hG, hW, by grind [rdG2], by grind [rdG0], M, N,
      by grind [rd], hGM, by grind [rdG1], hNF,
      by grind [rd], by grind [rd]⟩
    (by grind [rdG2, rdG1])
  replace hk₂ : k₂ ≤ κG 4 * (N.chords.length * (Nat.clog 2 N.chords.length + 1) + 1) := by
    grind [rdG2, rdG1]
  obtain ⟨N', hN1, hN2, -, hN3⟩ := hpost M N (by grind [rdG0])
    (by rw [rdG1, v1, hm₁]; exact hN.nfAt)
  rw [rdG4] at hN1 hN2
  rw [rdG3, rdG2, v3, v2] at hN3
  have w₂ := e₂.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, v11, r₃⟩ : runsEq P W (block [.copyN 218011 90004]) c₂ 1 c₃,
    c₃.nreg 218011 = c₂.nreg 90004 ∧
      c₃ = { c₂ with nreg := upd c₂.nreg 218011 (c₂.nreg 90004) } := by
    exec_block
    grind
  have hA₃ : c₃.nreg ALLOC = c₂.nreg ALLOC := by rw [r₃]; grind
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega,
    ((auto frame_copies e₁ (lo := 90000) (hi := 90004)).trans ((F₂.mono gran_sub le_rfl).trans (frame_of_wr e₃ (B := fun r => r == 218011)
      (by decide) (fun r hr => by simp only [beq_iff_eq] at hr; subst hr; decide) (by decide)))).mono (by simp) (by omega), fun r hr h11 => ?_, N', ?_, ?_, hN3⟩
  · rw [r₃]; grind [band21_not_gran]
  all_goals grind
