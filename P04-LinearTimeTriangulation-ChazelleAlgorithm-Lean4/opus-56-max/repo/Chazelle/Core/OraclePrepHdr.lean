module

public import Chazelle.Auto
public import Chazelle.Core.OraclePrepMem

/-!
# Lemma 3.6 (WP-H), preprocessing part 31: the header and the allocator payment

* `stores L`: the registers of `L` stored at consecutive words from the pointer `110005`;
* `hdrS`: the 18-word header of the structure at the allocator (its address in `110003`, the
  bound `E` after it stored as its fourth word);
* `payS`: a counting loop of `ALLOC - A₀` rounds (`A₀` in `120026`), so that the growth of the
  allocator is paid by steps.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs

@[expose] public section

variable {P : Polygon} {W p O A₀ E : ℕ} {c : Config}

/-- Store the registers of `L` at consecutive words from the pointer `110005`. -/
def stores : List ℕ → Stmt
  | [] => .skip
  | r :: L => block [.storeN 110005 r, .addN 110005 110005 120011] ;; stores L

theorem stores_exec (L : List ℕ) (hw : WordsBounded W c)
 (hp : c.nreg 110005 = p) (h1 : c.nreg 120011 = 1) (hL : ∀ r ∈ L, r ≠ 110005)
    (hW : p + L.length ≤ W) :
    runsEq P W (stores L) c (2 * L.length) c', c'.nreg 110005 = p + L.length ∧
      keeps c' c [110005] ∧
      (∀ i, i < L.length → c'.nmem (p + i) = c.nreg (L.getD i 0)) ∧
      (∀ a, (a < p ∨ p + L.length ≤ a) → c'.nmem a = c.nmem a) ∧
      sameRest c' c := by
  induction L generalizing c p with
  | nil =>
    exact ⟨c, 0, .skip hw, rfl, by omega, by omega, by grind,
      by omega, rfl, rfl, rfl⟩
  | cons r L ih =>
    have hr : r ≠ 110005 := by grind
    obtain ⟨c₁, k₁, e₁, hk₁, v5, R₁, m₁, rr₁⟩ : runsEq P W (block [.storeN 110005 r, .addN 110005 110005 120011]) c 2 c₁,
      c₁.nreg 110005 = p + 1 ∧ keeps c₁ c [110005] ∧
        c₁.nmem = upd c.nmem p (c.nreg r) ∧ sameRest c₁ c := by
      exec_block
      all_goals grind
    obtain ⟨c₂, k₂, e₂, hk₂, v5', R₂, m₂, m₂', rr₂⟩ := auto ih e₁.wb_right
    refine ⟨c₂, _, e₁ ;; e₂, by grind, by grind,
      by grind, fun i hi => ?_, fun a ha => ?_,
      by grind⟩
    · rcases i with _ | j
      · rwd [Nat.add_zero, m₂', m₁]; grind
      grind
    · rw [auto m₂' a, m₁, auto upd_other]

/-- The registers of the header, in order. -/
def hdrRegs : List ℕ :=
  [120013, 120014, 120049, 9999, 120030, 120031, 130004, 130005, 60100, 60102, 60007, 60110,
    120038, 120039, 120040, 120041, 120042, 60034]

/-- **The header** at the allocator (address in `110003`). -/
def hdrS : Stmt :=
  block [.copyN 110003 9999, .constN 110004 18, .addN 9999 9999 110004, .copyN 110005 110003] ;;
    stores hdrRegs

section
variable (hw : WordsBounded W c)
include hw

theorem hdrS_exec
    (hAl : c.nreg 9999 = O) (h1 : c.nreg 120011 = 1) (hW : O + 18 ≤ W) :
    runsEq P W hdrS c 40 c', c'.nreg 110003 = O ∧ c'.nreg 9999 = O + 18 ∧
      keeps c' c [110003, 110004, 110005, 9999] ∧
      (∀ i, i < 18 → i ≠ 3 → c'.nmem (O + i) = c.nreg (hdrRegs.getD i 0)) ∧
      c'.nmem (O + 3) = O + 18 ∧
      (∀ a, (a < O ∨ O + 18 ≤ a) → c'.nmem a = c.nmem a) ∧
      sameRest c' c := by
  obtain ⟨c₁, k₁, e₁, hk₁, a3, a9, a5, R₁⟩ : runsEq P W (block [.copyN 110003 9999, .constN 110004 18, .addN 9999 9999 110004,
        .copyN 110005 110003]) c 4 c₁,
    c₁.nreg 110003 = O ∧ c₁.nreg 9999 = O + 18 ∧
      c₁.nreg 110005 = O ∧
      keeps c₁ c [110003, 110004, 110005, 9999] ∧
      c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    exec_block
    all_goals grind
  obtain ⟨c₂, k₂, e₂, hk₂, v5, R₂, mm, mo⟩ := auto stores_exec (P := P) hdrRegs
    e₁.wb_right a5 _
    _ (by simp [hdrRegs]; omega)
  have hl : hdrRegs.length = 18 := rfl
  refine ⟨c₂, _, e₁ ;; e₂, by omega, by grind,
    by grind, by grind,
    fun i hi h3 => ?_, ?_, by grind⟩
  · rwd [mm]
    have hne : hdrRegs.getD i 0 ≠ 110003 ∧ hdrRegs.getD i 0 ≠ 110004 ∧
        hdrRegs.getD i 0 ≠ 110005 ∧ hdrRegs.getD i 0 ≠ 9999 := by
      interval_cases i <;> simp_all [hdrRegs]
    grind
  grind [hdrRegs]

/-! ## The payment of the allocator -/

/-- **The payment**: `ALLOC - A₀` rounds of a counting loop (`A₀` in `120026`). -/
def payS : Stmt := .instr (.subN 110008 9999 120026) ;; forS 110009 110008 120011 .skip

theorem payS_exec
    (h26 : c.nreg 120026 = A₀) (hAl : c.nreg 9999 = E) (h1 : c.nreg 120011 = 1) :
    ∃ c' k, Exec P W payS c c' k ∧ k ≤ 3 * (E - A₀) + 4 ∧ E - A₀ ≤ k ∧
      keeps c' c [110008, 110009] ∧ c'.nmem = c.nmem ∧
      sameRest c' c := by
  have e₁ := Exec.subN (P := P) hw 110008 9999 120026
  set c₁ := { c with nreg := upd c.nreg 110008 (c.nreg 9999 - c.nreg 120026) } with hc₁
  have R₁ : keeps c₁ c [110008] := by grind
  let I : ℕ → Config → Prop := fun _ d => WordsBounded W d ∧ d.nreg 110008 = E - A₀ ∧
    d.nreg 120011 = 1 ∧ keeps d c₁ [110009] ∧ d.nmem = c₁.nmem ∧
    d.rreg = c₁.rreg ∧ d.rmem = c₁.rmem ∧ d.output = c₁.output
  obtain ⟨c₂, k₂, e₂, hk₂, ⟨-, -, -, R₂, m₂, rr₂, rm₂, o₂⟩, -, hn⟩ := auto forS_exec (P := P)
    (ri := 110009) (rn := 110008) (r1 := 120011) _ _
    (n := E - A₀) I
    _
    _
    (fun i d _ h hri => ⟨d, 0, .skip h.1, le_rfl, hri, h⟩)
    e₁.wb_right (by rw [← show c₁.nreg 110008 = E - A₀ by grind]; exact e₁.wb_right.1 _)
  refine ⟨c₂, _, e₁ ;; e₂, by omega, by omega, by grind, m₂,
    rr₂, rm₂, o₂⟩
