module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutCore2

/-!
# WP-G, part 34: the arc-cutter's `emit`

The arc-cutter runs the core with `cutEmit`, which writes the record of each piece (seven words:
the two ends, the kind, the descriptor and normal-form handles of the grade chain of a kind-`1`
piece) at the pointer `140000` (band `bShoot`, which the cutter may write and the core does not),
from the list base `A₀ + 1` on.  A guard `ptr < LIM` keeps the pointer below the word bound;
`LIM` leaves room for more pieces than the core ever hands.

* `RecOK`: the records in memory;
* `CutI`: the invariant of `cutEmit`; `cutEmit_ok`: its contract (`EmitOK`).
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## The programs -/

variable {p en L : ℕ} {pc : Pc}

/-- The five words of the ends and the kind. -/
def cutStore : Stmt := block [.storeN 140000 150050, .addN 140000 140000 140003,
  .storeN 140000 150051, .addN 140000 140000 140003, .storeN 140000 150052,
  .addN 140000 140000 140003, .storeN 140000 150053, .addN 140000 140000 140003,
  .storeN 140000 150054, .addN 140000 140000 140003]

/-- Kind `0`: two zero words. -/
def cutK0 : Stmt := block [.storeN 140000 140006, .addN 140000 140000 140003,
  .storeN 140000 140006, .addN 140000 140000 140003]

/-- Kind `1`: the descriptor and normal-form handles of the grade-table entry `150055`. -/
def cutK1 : Stmt := block [.loadN 140004 150055, .storeN 140000 140004,
  .addN 140000 140000 140003, .addN 140005 150055 140003, .loadN 140004 140005,
  .storeN 140000 140004, .addN 140000 140000 140003]

/-- **The arc-cutter's `emit`**: the record of the piece, if there is room. -/
def cutEmit : Stmt :=
  .ifLtN 140000 140007
    (cutStore ;; .ifLtN 150054 140003 cutK0 cutK1 ;; .instr (.addN 140002 140002 140003))
    .skip

/-! ## The records -/

/-- The records of the pieces `ps` from the list base `L + 1` on. -/
def RecOK (m₀ mem : ℕ → ℕ) (L : ℕ) (ps : List Pc) : Prop :=
  ∀ i hi,
    mem (L + 1 + 7 * i) = (ps[i]'hi).s.edge ∧ mem (L + 1 + 7 * i + 1) = (ps[i]'hi).s.hgt ∧
    mem (L + 1 + 7 * i + 2) = (ps[i]'hi).e.edge ∧ mem (L + 1 + 7 * i + 3) = (ps[i]'hi).e.hgt ∧
    mem (L + 1 + 7 * i + 4) = (ps[i]'hi).kind ∧
    ((ps[i]'hi).kind = 1 → mem (L + 1 + 7 * i + 5) = m₀ (ps[i]'hi).entry ∧
      mem (L + 1 + 7 * i + 6) = m₀ ((ps[i]'hi).entry + 1))

/-- **The invariant of `cutEmit`** (`Nmax` records fit below `LIM = A₀ + 1 + 7 Nmax`). -/
structure CutI (W A₀ Nmax : ℕ) (m₀ : ℕ → ℕ) (ps : List Pc) (c : Config) : Prop where
  alloc : c.nreg ALLOC = A₀
  base : c.nreg 140001 = A₀
  one : c.nreg 140003 = 1
  zero : c.nreg 140006 = 0
  lim : c.nreg 140007 = A₀ + 1 + 7 * Nmax
  limW : A₀ + 1 + 7 * Nmax + 7 ≤ W
  mem : ∀ a, a < A₀ → c.nmem a = m₀ a
  ptr : c.nreg 140000 = A₀ + 1 + 7 * min ps.length Nmax
  cnt : c.nreg 140002 = min ps.length Nmax
  recs : RecOK m₀ c.nmem A₀ (ps.take Nmax)

/-! ## The pieces of `cutEmit` -/

section
variable (c : Config)

theorem cutStore_exec {P : Polygon} {W : ℕ} (hw : WordsBounded W c)
    (h00 : c.nreg 140000 = p) (h03 : c.nreg 140003 = 1) (hp : p + 5 ≤ W) :
    runsEq P W cutStore c 10 c', c'.nreg 140000 = p + 5 ∧
      c'.nmem p = c.nreg 150050 ∧ c'.nmem (p + 1) = c.nreg 150051 ∧
      c'.nmem (p + 2) = c.nreg 150052 ∧ c'.nmem (p + 3) = c.nreg 150053 ∧
      c'.nmem (p + 4) = c.nreg 150054 ∧ sameBelow p c'.nmem c.nmem ∧
      keeps c' c [140000] := by
  exec_block
  all_goals_h00

theorem cutK0_exec {P : Polygon} {W : ℕ} (hw : WordsBounded W c)
    (h00 : c.nreg 140000 = p) (h03 : c.nreg 140003 = 1) (h06 : c.nreg 140006 = 0)
    (hp : p + 2 ≤ W) :
    runsEq P W cutK0 c 4 c', c'.nreg 140000 = p + 2 ∧ c'.nmem p = 0 ∧
      c'.nmem (p + 1) = 0 ∧ sameBelow p c'.nmem c.nmem ∧
      keeps c' c [140000] := by
  exec_block
  all_goals grind

theorem cutK1_exec {P : Polygon} {W : ℕ} (hw : WordsBounded W c)
    (h00 : c.nreg 140000 = p) (h03 : c.nreg 140003 = 1) (h55 : c.nreg 150055 = en)
    (hen : en + 1 < p) (hp : p + 2 ≤ W) :
    runsEq P W cutK1 c 7 c', c'.nreg 140000 = p + 2 ∧
      c'.nmem p = c.nmem en ∧ c'.nmem (p + 1) = c.nmem (en + 1) ∧
      sameBelow p c'.nmem c.nmem ∧
      keeps c' c [140000, 140004, 140005] := by
  exec_block
  all_goals grind

end

/-! ## The contract of `cutEmit` -/

variable {O : OracleIface} {P : Polygon} {C : Chain} {H : Host} {Hh h γ : ℕ} {m₀ : ℕ → ℕ}
  {A₀ W : ℕ}

/-- The grade-table entry of a kind-`1` piece lies below `A₀`. -/
theorem entry_lt (S : SEnv O P C H Hh h γ m₀ A₀ W) (hp : PcOK P C m₀ h γ pc)
    (hk : pc.kind = 1) : pc.entry + 2 < A₀ := by
  obtain ⟨g, b, -, hg, hb, hE, -⟩ := hp.2.2.2.2.2.2 hk
  rw [hE]
  exact (grade_entry S.hR hg hb).2.2

theorem recOK_append {m₀ mem mem' : ℕ → ℕ} {ps : List Pc}
    (hold : RecOK m₀ mem L ps) (hsame : sameBelow (L + 1 + 7 * ps.length) mem' mem)
    (h0 : mem' (L + 1 + 7 * ps.length) = pc.s.edge)
    (h1 : mem' (L + 1 + 7 * ps.length + 1) = pc.s.hgt)
    (h2 : mem' (L + 1 + 7 * ps.length + 2) = pc.e.edge)
    (h3 : mem' (L + 1 + 7 * ps.length + 3) = pc.e.hgt)
    (h4 : mem' (L + 1 + 7 * ps.length + 4) = pc.kind)
    (h56 : pc.kind = 1 → mem' (L + 1 + 7 * ps.length + 5) = m₀ pc.entry ∧
      mem' (L + 1 + 7 * ps.length + 6) = m₀ (pc.entry + 1)) :
    RecOK m₀ mem' L (ps ++ [pc]) := by
  intro_i

/-- **The contract of the arc-cutter's `emit`.** -/
theorem cutEmit_ok (S : SEnv O P C H Hh h γ m₀ A₀ W) (Nmax : ℕ) :
    EmitOK P W cutEmit A₀ (PcOK P C m₀ h γ) (CutI W A₀ Nmax m₀) 30 := by
  refine ⟨fun ps c c' hI fr => ?_, fun ps pc c hw hI hR hv => ?_⟩
  · exact ⟨by grind [CutI.alloc], by grind [CutI.base],
      by grind [CutI.one], by grind [CutI.zero],
      by grind [CutI.lim], hI.limW, fun a ha => by rw [fr.2.2.1]; exact hI.mem a ha,
      by grind [CutI.ptr], by grind [CutI.cnt],
      by grind [CutI.recs]⟩
  · obtain ⟨hA, hB, h1, h0, hL, hLW, hm, hp, hc, hrec⟩ := hI
    obtain ⟨r50⟩ := hR
    have hkind := hv.2.2.2.2.1
    by_cases hlt : ps.length < Nmax
    · rw [min_eq_left hlt.le] at hp hc
      rw [List.take_of_length_le hlt.le] at hrec
      set p := A₀ + 1 + 7 * ps.length with hpdef
      obtain ⟨c₁, k₁, e₁, hk₁, q00, q0⟩ := auto cutStore_exec (P := P) c
      obtain ⟨c₂, k₂, e₂, hk₂⟩ : runs P W (.ifLtN 150054 140003 cutK0 cutK1) c₁ 9 c₂,
        c₂.nreg 140000 = p + 7 ∧
          (pc.kind = 1 → c₂.nmem (p + 5) = m₀ pc.entry ∧ c₂.nmem (p + 6) = m₀ (pc.entry + 1)) ∧
          True ∧ sameBelow (p + 5) c₂.nmem c₁.nmem ∧
          keeps c₂ c₁ [140000, 140004, 140005] := by
        rcases hkind with hk0 | hk1
        · obtain ⟨c₂, k₂, e₂, hk₂, a0, -, -, am, ar⟩ := cutK0_exec c₁ e₁.wb_right q00 (by grind)
            (by grind) (by omega)
          exact ⟨c₂, _, auto .ifLtN_true, by omega, by omega,
            by omega, trivial, am, by grind⟩
        · have he := auto entry_lt
          obtain ⟨c₂, k₂, e₂, hk₂, a0, a5, a6, am, ar⟩ := cutK1_exec
            (en := pc.entry) c₁ e₁.wb_right q00 (by grind)
            (by grind) (by omega) (by omega)
          refine ⟨c₂, _, auto .ifLtN_false, by omega, by omega, by grind, trivial,
            am, ar⟩
          all_goals grind
      have b02 : c₂.nreg 140002 = ps.length := by
        grind
      have b03' : c₂.nreg 140003 = 1 := by grind
      have e₃ := auto Exec.addN (P := P) e₂.wb_right 140002 140002 140003
      set c₃ := ({ c₂ with nreg := upd c₂.nreg 140002 (c₂.nreg 140002 + c₂.nreg 140003) } :
        Config) with hc₃
      have mem3 : sameBelow p c₃.nmem c.nmem := by grind
      refine ⟨c₃, _, auto .ifLtN_true _ (e₁ ;; e₂ ;; e₃), by omega, ⟨?_, ?_, ?_, ?_, ?_, hLW,
        by grind, ?_, ?_, ?_⟩, fun r hr => ?_,
        by grind⟩
      · grind
      · grind
      · grind
      · grind
      · grind
      · grind
      · grind
      · rw [auto List.take_of_length_le]
        grind [recOK_append]
      grind
    · refine ⟨c, _, auto .ifLtN_false _ (.skip hw), by omega, ⟨hA, hB, h1, h0, hL, hLW, hm, ?_, ?_, ?_⟩,
        by grind⟩
      all_goals grind
