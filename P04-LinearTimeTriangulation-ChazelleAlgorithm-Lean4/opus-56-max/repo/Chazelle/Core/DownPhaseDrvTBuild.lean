module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvTFiltS

/-!
# Down-phase transition (D2), RAM part 6: the normal form with its event list

`buildT` is the procedure of `BuildNFSpec` (`BuildRam.buildStmt`: phase A sorts the `2K` event
codes by `codeLe`, phase B builds the normal form of that ordering) with one instruction added
between the phases: it saves phase A's event pointer (register `30005`) in register `190020`.
So the sorted event list `E` stays available below the allocator next to the normal form
`buildNF M Q L E` (`buildT_exec`) — what the level invariant `Inv(λ)` needs (finding F-D5).
-/

namespace Chazelle.Core.DrvT

open Machine Machine.Stmt Programs SortL BuildRam

@[expose] public section

/-- **The build with the event pointer.** -/
def buildT : Stmt :=
  block [.constN 190020 0, .constN 43250 0] ;;
    .ifLtN 43250 40002 (phaseA ;; .instr (.copyN 190020 30005) ;; phaseB) zeroCase

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The build with the event pointer**: the event list `E` at register `190020` and the normal
form `buildNF M Q L E` at register `40003`, both below the allocator. -/
theorem buildT_exec (hG : P.GoodEnv) (hWn : hostWords P.n ≤ W) (c : Config)
    (hw : WordsBounded W c) {M : Model} {L : List (ℕ × ℕ × ℕ)} {D B : ℕ}
    (hwf : ModelDescWF P (c.nreg ALLOC) c.nmem D) (hM : ModelDescAt c.nmem D P.sheared M)
    (hgood : M.GoodModel) (hok : M.ChordTriplesOK P.sheared L) (hCL : ChordListAt c.nmem B L)
    (hBL : B + 3 * L.length ≤ c.nreg ALLOC) (h0 : c.nreg 40000 = D) (h1 : c.nreg 40001 = B)
    (h2 : c.nreg 40002 = L.length)
    (hcost : c.nreg ALLOC + κBuild * (L.length * (Nat.clog 2 L.length + 1) + 1) + 4 ≤ W) :
    ∃ c' k, Exec P W buildT c c' k ∧
      k ≤ κBuild * (L.length * (Nat.clog 2 L.length + 1) + 1) + 4 ∧
      (∃ E, E.Perm (List.range (2 * L.length)) ∧ E.Pairwise (M.codeLe P.sheared L) ∧
        c'.nreg 190020 + 2 * L.length ≤ c'.nreg ALLOC ∧
        seg c'.nmem (c'.nreg 190020) (2 * L.length) = E ∧
        c.nreg ALLOC ≤ c'.nreg 40003 ∧
        NFWithin c'.nmem (c'.nreg 40003) (c'.nreg ALLOC) (BuildNF.buildNF M P.sheared L E)) ∧
      (agreesOn r c' c, bandOf r ∉ ({bBuild, bSort, bSign} : Finset ℕ) → r ≠ ALLOC → r ≠ 190020) ∧
      Frame {bBuild, bSort, bSign, bTrans} c c' k := by
  set K := L.length with hKdef
  set A₀ := c.nreg ALLOC with hA₀
  have_hA_6
  have hX : 1 ≤ K * (Nat.clog 2 K + 1) + 1 := by omega
  have hsc := sortCost_le K
  have hcost' := hcost
  unfold κBuild at hcost'
  -- the first two instructions
  obtain ⟨c₀, k₀, x₀, hk₀, q20, q50, g₀, m₀⟩ : runsEq P W (block [.constN 190020 0, .constN 43250 0]) c 2 c₀,
    c₀.nreg 190020 = 0 ∧
      c₀.nreg 43250 = 0 ∧ keeps c₀ c [190020, 43250] ∧
      c₀.nmem = c.nmem ∧ sameRest c₀ c := by
    exec_block
    all_goals grind
  obtain ⟨m₀, rr₀, rm₀⟩ := m₀
  have w₀ := x₀.wb_right
  have hc0A : c₀.nreg ALLOC = A₀ := by grind
  by_cases hK : 0 < K
  · -- phase A
    obtain ⟨c₁, k₁, x₁, hk₁, w₁, F₁, d1, d2, d3, d4, d5, d6, d7, hrec, e1, e2, E, hE, hperm,
      hsort⟩ := phaseA_exec hG hWn c₀ w₀ (D := D) (B := B)
        (by grind) (by grind) hok (by grind)
        (by omega) (by grind)
        (by grind)
        (by grind)
        (by grind)
    rw [hc0A] at d2 hrec e1
    -- the event pointer
    set SE := c₁.nreg 30005 with hSEdef
    set H := c₁.nreg 9999 with hHdef
    have xc := Exec.copyN (P := P) w₁ 190020 30005
    set c₁' := { c₁ with nreg := upd c₁.nreg 190020 (c₁.nreg 30005) } with hc₁'
    have_hElen
    have hAH : A₀ ≤ H := by grind
    obtain ⟨hM₁, hwf₁⟩ := desc_agree hwf hM (show ∀ a, a < A₀ → c₁.nmem a = c.nmem a by grind)
    obtain ⟨c₂, k₂, x₂, hk₂⟩ := auto phaseB_exec hG
      hWn c₁' xc.wb_right
      (B := B) ⟨walkAx_of_goodModel hgood, hok, hperm,
          auto BuildNF.sorted_of_codeLe (walkAx_of_goodModel hgood)⟩ hK _ _
      _ _
      _ _
      _ _
      _
      (modelDescWF_mono hwf₁ hAH) hM₁ hrec _ (fun i hi => by
        obtain ⟨a1⟩ := hCL i hi
        grind) _
      fun j hj => auto seg_getD
    refine ⟨c₂, _, x₀ ;; auto .ifLtN_true _ (x₁ ;; xc ;; x₂), ?_, ⟨E, hperm, hsort, ?_, ?_, ?_, ?_⟩, fun r hr' hra h19 => ?_, ?_⟩
    · unfold κBuild
      grind
    · grind
    · rw [show c₂.nreg 190020 = SE by grind, ← hE]
      apply List.map_congr_left
      grind
    · omega
    · grind
    · grind
    · refine ⟨fun r hr hra => ?_, fun r hr => ?_, by grind, by grind, ?_, ?_, ?_⟩
      · grind
      · rw [exec_frameM2 x₂ wrM2_phaseB r (auto BRb_false), show c₁'.rreg = c₁.rreg from rfl,
          auto F₁.2.1 r, rr₀]
      all_goals grind
  · -- `K = 0`
    have hK0 : K = 0 := by omega
    obtain ⟨c', k, x, hk, hk', w', F', h40003⟩ := auto zeroCase_exec (P := P) hWn c₀
      w₀ (M := M) (L := L) (E := []) (D := D) (H := A₀) hK0
      _ hc0A _
      _ (by nlinarith)
    refine ⟨c', _, x₀ ;; auto .ifLtN_false, by grind, ⟨[], by grind,
      List.Pairwise.nil, ?_, ?_, ?_, ?_⟩, fun r hr' hra h19 => ?_, ?_⟩
    · grind
    · grind [seg]
    · omega
    · grind
    · rw [F'.1 r (BphaseB_false hr' hra), g₀ r h19 (by
          intro h; subst h; exact hr' (by simp [bandOf, bBuild]))]
    · have R' : ∀ r, BRb r = false → c'.rreg r = c.rreg r := fun r hr =>
        auto (exec_frameM2 x wrM2_zeroCase r hr).trans
      grind
