module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseBaseLoop2
public import Chazelle.Core.NFBuildMain

/-!
# Down phase, A1: dropping the augmented chords (`DropAugSpec`)

At the base of the down phase the chord family of the interior map contains `Full`, and
`OutputSpec` needs exactly `Full`.  `dropStmt` removes the chords that are not vertex chords
(`keepX`: no walk edge of the record starts at its height vertex) in linear time, keeping the
event order: the new chord list `keepL` and the renumbered event list `dropE` are a valid input of
`BuildNFSortedSpec` (`ChordTriplesOK`, a `codeLe`-sorted permutation), and the new family is the
old one intersected with `Full` (`family_keepL`).

**`dropAug : DropAugSpec`**, cost `80 (K + 1)`.  Design: `docs/design-downphase-nf.md` §3.
-/

namespace Chazelle.Core

@[expose] public section

open Machine Programs SortL

variable {D B K A₀ b : ℕ}

/-- The `LeftInside` bit of an interior descriptor at `D`. -/
def liBit (m : ℕ → ℕ) (D : ℕ) : Bool := decide (m (D + 1) = 1)

/-- **A1: drop the augmented chords.**  Inputs (band `bDown`): the interior descriptor `D`
(`bDown 0`, word `D + 1` the `LeftInside` bit), the chord list `B` (`bDown 1`) of length `K`
(`bDown 2`), the event list `SE` (`bDown 3`, a `codeLe`-sorted permutation of the codes).
Outputs, fresh above the allocator: the kept chord list (`bDown 4`) of length `K'` (`bDown 5`)
and the renumbered event list (`bDown 6`); the kept family is the old family intersected with
`Full`, and the outputs are a valid sorted input of `BuildNFSortedSpec`.  Cost `κ (K + 1)`. -/
def DropAugSpec : Prop :=
  ∃ s κ, Meets s {bDown}
    (fun P W c => P.GoodEnv ∧ hostWords P.n ≤ W ∧ rd c bDown 0 + 2 ≤ c.nreg ALLOC ∧
      (c.nmem (rd c bDown 0 + 1) = 1 ↔ P.sheared.LeftInside) ∧
      ∃ L, rd c bDown 2 = L.length ∧
        rd c bDown 1 + 3 * L.length ≤ c.nreg ALLOC ∧ ChordListAt c.nmem (rd c bDown 1) L ∧
        P.sheared.interiorModel.ChordTriplesOK P.sheared L ∧
        rd c bDown 3 + 2 * L.length ≤ c.nreg ALLOC ∧
        (seg c.nmem (rd c bDown 3) (2 * L.length)).Perm (List.range (2 * L.length)) ∧
        (seg c.nmem (rd c bDown 3) (2 * L.length)).Pairwise
          (P.sheared.interiorModel.codeLe P.sheared L))
    (fun P c c' => ∀ L, rd c bDown 2 = L.length →
      ChordListAt c.nmem (rd c bDown 1) L →
        c.nreg ALLOC ≤ rd c' bDown 4 ∧
        rd c' bDown 4 + 3 * (DownBase.keepL (liBit c.nmem (rd c bDown 0)) P.sheared.n L).length ≤
          c'.nreg ALLOC ∧
        ChordListAt c'.nmem (rd c' bDown 4)
          (DownBase.keepL (liBit c.nmem (rd c bDown 0)) P.sheared.n L) ∧
        rd c' bDown 5 = (DownBase.keepL (liBit c.nmem (rd c bDown 0)) P.sheared.n L).length ∧
        c.nreg ALLOC ≤ rd c' bDown 6 ∧
        rd c' bDown 6 +
            2 * (DownBase.keepL (liBit c.nmem (rd c bDown 0)) P.sheared.n L).length ≤
          c'.nreg ALLOC ∧
        seg c'.nmem (rd c' bDown 6)
            (2 * (DownBase.keepL (liBit c.nmem (rd c bDown 0)) P.sheared.n L).length) =
          DownBase.dropE (liBit c.nmem (rd c bDown 0)) P.sheared.n L
            (seg c.nmem (rd c bDown 3) (2 * L.length)) ∧
        {x | ∃ y ∈ DownBase.keepL (liBit c.nmem (rd c bDown 0)) P.sheared.n L,
            x = (recOf y).toSet P.sheared.interiorModel P.sheared} =
          {x | ∃ y ∈ L, x = (recOf y).toSet P.sheared.interiorModel P.sheared} ∩
            P.sheared.interiorModel.Full ∧
        P.sheared.interiorModel.ChordTriplesOK P.sheared
          (DownBase.keepL (liBit c.nmem (rd c bDown 0)) P.sheared.n L) ∧
        (DownBase.dropE (liBit c.nmem (rd c bDown 0)) P.sheared.n L
            (seg c.nmem (rd c bDown 3) (2 * L.length))).Perm
          (List.range (2 * (DownBase.keepL (liBit c.nmem (rd c bDown 0)) P.sheared.n L).length)) ∧
        (DownBase.dropE (liBit c.nmem (rd c bDown 0)) P.sheared.n L
            (seg c.nmem (rd c bDown 3) (2 * L.length))).Pairwise
          (P.sheared.interiorModel.codeLe P.sheared
            (DownBase.keepL (liBit c.nmem (rd c bDown 0)) P.sheared.n L)))
    fun _ c => κ * (rd c bDown 2 + 1)

attribute [grind =] liBit DropAugSpec

namespace DownBase

section exec

variable {P : Polygon} {W : ℕ}

section
variable (c : Config) (hw : WordsBounded W c)
include hw

set_option maxHeartbeats 8000000 in
/-- The setup block. -/
theorem dSetup_exec
    (h0 : c.nreg 200000 = D) (h1 : c.nreg 200001 = B) (h2 : c.nreg 200002 = K)
    (hA : c.nreg 9999 = A₀) (hDW : D + 1 ≤ W) (hAW : A₀ + 7 * K + 2 ≤ W) (hnW : P.n ≤ W) :
    runsEq P W dSetup c 22 c', c'.nreg 200100 = 1 ∧ c'.nreg 200101 = 0 ∧ c'.nreg 200105 = 2 ∧
      c'.nreg 200104 = P.n - 1 ∧ c'.nreg 200106 = c.nmem (D + 1) ∧ c'.nreg 200103 = 0 ∧
      c'.nreg 200136 = 2 * K ∧ c'.nreg 200004 = A₀ ∧ c'.nreg 200121 = A₀ + 3 * K ∧
      c'.nreg 200122 = A₀ + 5 * K ∧ c'.nreg 9999 = A₀ + 7 * K ∧
      c'.nreg 200006 = A₀ + 5 * K ∧ c'.nreg 200110 = 0 ∧ c'.nreg 200111 = B ∧
      c'.nreg 200117 = A₀ + 3 * K ∧ c'.nreg 200118 = 0 ∧ c'.nreg 200119 = A₀ ∧
      (agreesOn r c' c, (r < 200000 ∨ 210000 ≤ r) → r ≠ 9999) ∧
      (agreesOn r c' c, (200000 ≤ r ∧ r < 200004)) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals try omega
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, h0, h1, h2, hA]; omega)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun r hr hra => ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  all_goals simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, h0, h1, h2, hA]
  all_goals omega

/-- The normalised bit. -/
theorem dBit_exec (hW : 1 ≤ W)
    (h106 : c.nreg 200106 = b) (h105 : c.nreg 200105 = 2) (h101 : c.nreg 200101 = 0)
    (h103 : c.nreg 200103 = 0) :
    runs P W dBit c 4 c', c'.nreg 200103 = (if b = 1 then 1 else 0) ∧
      keeps c' c [200103] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  by_cases hb1 : b < 2
  · by_cases hb0 : 0 < b
    · exact ⟨_, _, auto .ifLtN_true _ (auto .ifLtN_true _ (Exec.constN hw 200103 1 hW)), by omega,
        by grind, by grind, rfl, rfl, rfl, rfl⟩
    · exact ⟨c, _, auto .ifLtN_true _ (auto .ifLtN_false _ (.skip hw)), by omega,
        by grind, by omega, rfl, rfl, rfl, rfl⟩
  · exact ⟨c, _, auto .ifLtN_false _ (.skip hw), by omega,
      by grind, by omega, rfl, rfl, rfl, rfl⟩

/-- Between the passes. -/
theorem dMid_exec :
    runsEq P W dMid c 4 c', c'.nreg 200005 = c.nreg 200118 ∧
      c'.nreg 200130 = 0 ∧ c'.nreg 200131 = c.nreg 200003 ∧ c'.nreg 200134 = c.nreg 200122 ∧
      keeps c' c [200005, 200130, 200131, 200134] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals try omega
  refine ⟨rfl, ?_, ?_, ?_, ?_, by grind, rfl, rfl, rfl, rfl⟩
  all_goals grind
