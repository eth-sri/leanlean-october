module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvLoopStartG

/-!
# The sweep (WP-D), stage 3: the start of the event loop (task L0, the program)

`start = head ; stStep ; stStep ; stLab ; stGap ; stLog` and its run step `start_irs` with the
raw post `SRaw` (the registers and memory of the start, read off the parts).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo Sweep

@[expose] public section

variable {rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {s s' s1 s2 r : ℕ}

/-- The head: the start key `(cGL, 0)`, empty labels, pointer `0`, flags `0`. -/
def stHead : List Instr :=
  [.copyN kE cGL, .constN kH 0, .constN kN 0, .constN sP 0, .constN aF 0, .constN dF 0]

/-- **The program of the start of the event loop.** -/
def start : Stmt := block stHead ;; stStep ;; stStep ;; stLab ;; stGap ;; stLog

/-- The cost of the start. -/
def startK (T : ℕ) : ℕ :=
  6 + (stStepK + (stStepK + ((fposK 3 T + 4) + ((fposK 1 T + fposK 2 T + 5) + 16))))

attribute [grind =] startK

theorem startK_le (T : ℕ) : startK T ≤ 200000 * (T + 1) := by
  grind

/-! ## The pointer after two steps -/

section Ptr

variable {P : Polygon} {J : Merge.Junction} {N₂ : NF}

theorem stepRes
    (ha : ∀ hi, P.soff J rs[s] = Lst J → s' = s + 1)
    (hb : (∀ hi, P.soff J rs[s] ≠ Lst J) → s' = s) (j : ℕ) (hj : j = s) :
    (∀ hi, P.soff J rs[j] = Lst J → s' = j + 1) ∧
      ((∀ hi, P.soff J rs[j] ≠ Lst J) → s' = j) := by
  grind

/-- **The pointer after two stop steps** skips exactly the stops at the start key. -/
theorem ptr_char (hP : J.P.Simple) (hN : J.right.model.IsNF P.sheared N₂)
    (hst : StopsOK J (N₂.F J.right.model P.sheared) (stopsOf J P.sheared N₂ rs))
    (h1a : ∀ hi, P.soff J rs[0] = Lst J → s1 = 0 + 1)
    (h1b : (∀ hi, P.soff J rs[0] ≠ Lst J) → s1 = 0)
    (h2a : ∀ hi, P.soff J rs[s1] = Lst J → s2 = s1 + 1)
    (h2b : (∀ hi, P.soff J rs[s1] ≠ Lst J) → s2 = s1)
    (hat : ∀ i hi, i < s2 → P.soff J rs[i] = Lst J) :
    ∀ i hi, i < s2 ↔ P.soff J rs[i] = Lst J := by
  have ge : ∀ i (hi : i < rs.length), (Lst J) ≤ P.soff J rs[i] := fun i hi =>
    (stop_facts hst hi).2.2.2
  intro i hi
  refine ⟨hat i hi, fun hie => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h2
  · grind
  · have h0 : P.soff J (rs[0]'(by omega)) = Lst J := by
      have := auto stops_sorted hst (i := 0)
      grind
    grind
  · exfalso
    have h3 := auto stops_two hP hN hst (i := i - 2)
    grind

end Ptr

/-! ## The stop data along the start -/

theorem stopData_transport {P : Polygon} {J : Merge.Junction} {N₂ : NF} {c c' : Config}
 (h : StopData P J N₂ c rs ax)
    (hsC : c'.nreg sC = c.nreg sC) (hsB : c'.nreg sB = c.nreg sB) (haB : c'.nreg aB = c.nreg aB)
    (hlay : c.nreg sB + 5 * c.nreg sC ≤ c.nreg ALLOC ∧ c.nreg aB + 5 * c.nreg sC ≤ c.nreg ALLOC)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) : StopData P J N₂ c' rs ax := by
  obtain_hl_2
  · rwd [hsB, hm, hm, hm, hm, hm]
    exact hSR i hi
  · rwd [haB, hm, hm, hm, hm, hm]
    exact hAR i hi

/-! ## Register sets -/

theorem fpr_stR (h : FPR r) : StR r := by
  grind

/-- The raw post of the start. -/
def SRaw (P : Polygon) (J : Merge.Junction) (N₂ : NF) (rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (c c' : Config) : Prop :=
  c'.nreg kE = pK0 J ∧ c'.nreg kH = 0 ∧ c'.nreg dF = 0 ∧ c'.nreg lC = 1 ∧
  c'.nreg sP ≤ rs.length ∧ (∀ i hi, i < c'.nreg sP ↔ P.soff J rs[i] = Lst J) ∧
  c'.nreg kN ≤ 4 ∧ (∀ v ∈ c'.lblOf kN kL, v < N₂.nRegions) ∧
  (∀ i hi, P.soff J rs[i] = Lst J → (ax.getD i d5).1 = 1 →
    ∀ v ∈ axLabs (ax.getD i d5), v ∈ c'.lblOf kN kL) ∧
  ((∀ i hi, P.soff J rs[i] = Lst J → (ax.getD i d5).1 ≠ 1) →
    c'.nreg kN = 1 ∧ c'.nreg kL < N₂.nRegions ∧
    BeforeFaces J.right.model (vEnd J) 0
      (regOf J.right.model P.sheared N₂ (c'.nreg kL))) ∧
  c'.nreg gN ≤ 2 ∧ (∀ i, i < c'.nreg gN → c'.nreg (gR + i) < N₂.nRegions) ∧
  (∀ V, J.GapLab (N₂.F J.right.model P.sheared) V →
    ∃ i, i < c'.nreg gN ∧ regOf J.right.model P.sheared N₂ (c'.nreg (gR + i)) = V) ∧
  c'.nmem (c.nreg lB) = c'.nreg kE ∧ c'.nmem (c.nreg lB + 1) = c'.nreg kH ∧
  c'.nmem (c.nreg lB + 2) = c'.nreg kN ∧
  (∀ i, i < 4 → c'.nmem (c.nreg lB + 3 + i) = c'.nreg (kL + i)) ∧
  (∀ x, x < c.nreg ALLOC → (x < c.nreg lB ∨ c.nreg lB + 7 ≤ x) → c'.nmem x = c.nmem x) ∧
  (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ StR r → r ≠ ALLOC) ∧
  c.nreg ALLOC ≤ c'.nreg ALLOC
