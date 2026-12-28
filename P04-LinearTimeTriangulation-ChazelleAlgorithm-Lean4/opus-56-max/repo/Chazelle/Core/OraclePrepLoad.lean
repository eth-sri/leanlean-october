module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepSort

/-!
# Lemma 3.6 (WP-H), preprocessing part 2: loading the constants

`pLoad` reads the chain descriptor (`110000`) and the normal form (`110001`) of the
preprocessing into the constant registers of the query (`120010 …`, as `QConst` needs them for
the routines shared with the query): `n`, `1`, `0`, `2`, `6`, the descriptor, the normal form,
`s`, `m`, the top index, the orientation, `2 m`, `2 m + 7`, `2 m + 6`, `sideS`, the top vertex,
the areas of the normal form, and `A` (`120030`), `K` (`120039`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK

@[expose] public section

/-- The small constants and the handles. -/
def pLoadA : Stmt :=
  block [.inputSize 120010, .constN 120011 1, .constN 120012 0, .constN 120048 2,
    .constN 120028 6, .copyN 120013 110000, .copyN 120014 110001]

/-- `sideS` and the top vertex. -/
def pLoadC : Stmt :=
  ifEq 120018 120011 (.instr (.copyN 120021 120017)) (.instr (.subN 120021 120019 120017)) ;;
    .instr (.addN 120022 120015 120017) ;; modSub 120022 120010

/-- `A` and `K`. -/
def pLoadD : Stmt :=
  block [.addN 120190 120014 120011, .loadN 120030 120190, .loadN 120039 120014]

/-- **Loading the constants of the preprocessing.** -/
def pLoad : Stmt := pLoadA ;; qLoadB ;; pLoadC ;; pLoadD

/-- The registers written by `pLoad`. -/
def BPL (r : ℕ) : Bool := decide (120010 ≤ r ∧ r ≤ 120049) || decide (120190 ≤ r ∧ r ≤ 120191)

attribute [grind =] BPL

theorem wr_pLoad : wr BPL pLoad = true := by decide

/-- The facts loaded by `pLoad`. -/
structure PLoaded (P : Polygon) (D NB s mm ti bb A K CB AB RB SB LB : ℕ) (c : Config) : Prop where
  n : c.nreg 120010 = P.n
  one : c.nreg 120011 = 1
  zero : c.nreg 120012 = 0
  two : c.nreg 120048 = 2
  six : c.nreg 120028 = 6
  rD : c.nreg 120013 = D
  rNB : c.nreg 120014 = NB
  rs : c.nreg 120015 = s
  rm : c.nreg 120016 = mm
  rti : c.nreg 120017 = ti
  rbb : c.nreg 120018 = bb
  twoM : c.nreg 120019 = 2 * mm
  nW : c.nreg 120020 = 2 * mm + 7
  tEnd : c.nreg 120029 = 2 * mm + 6
  sS : c.nreg 120021 = (if bb = 1 then ti else 2 * mm - ti)
  tv : c.nreg 120022 = (s + ti) % P.n
  rA : c.nreg 120030 = A
  rK : c.nreg 120039 = K
  rCB : c.nreg 120043 = CB
  rAB : c.nreg 120044 = AB
  rRB : c.nreg 120045 = RB
  rSB : c.nreg 120046 = SB
  rLB : c.nreg 120047 = LB

/-- **The load of the preprocessing.** -/
theorem pLoad_exec {P : Polygon} {W : ℕ} (c : Config) (hw : WordsBounded W c)
    {H : Host} {C : Chain} {N : NF} (hD : ChainDescAt c.nmem (c.nreg 110000) P.sheared H C)
    (hCQ : C.P = P.sheared) (hsl : C.s < C.P.n) (hNF : NFAt c.nmem (c.nreg 110001) N)
    (hDW : c.nreg 110000 + 5 ≤ W) (hNW : c.nreg 110001 + 7 ≤ W) (hW : 8 * P.n + 32 ≤ W) :
    runs P W pLoad c 60 c', FrameB BPL c c' ∧
      PLoaded P (c.nreg 110000) (c.nreg 110001) C.s C.m C.topIdx (c.nmem (c.nreg 110000 + 4))
        N.arcs.length N.chords.length (c.nmem (c.nreg 110001 + 3)) (c.nmem (c.nreg 110001 + 4))
        (c.nmem (c.nreg 110001 + 5)) (c.nmem (c.nreg 110001 + 6)) (c.nmem (c.nreg 110001 + 7)) c' := by
  have_hQn
  obtain ⟨-, -, hd1, hd2, hd3, -⟩ := hD
  have hmn : C.m < P.n := by have := C.m_lt; grind
  have htl := C.topIdx_le
  set D := c.nreg 110000
  set NB := c.nreg 110001
  -- the constants and handles
  obtain ⟨c₁, k₁, e₁, hk₁, v₁⟩ : runsEq P W pLoadA c 7 c₁,
    (c₁.nreg 120010 = P.n ∧ c₁.nreg 120011 = 1 ∧ c₁.nreg 120012 = 0 ∧ c₁.nreg 120048 = 2 ∧
        c₁.nreg 120028 = 6 ∧ c₁.nreg 120013 = D ∧ c₁.nreg 120014 = NB ∧ c₁.nmem = c.nmem) := by
    exec_block
    all_goals grind
  obtain ⟨a10, a11, a12, a48, a28, a13, a14, m₁⟩ := v₁
  obtain ⟨c₂, k₂, e₂, hk₂, v₂⟩ : runsEq P W qLoadB c₁ 25 c₂,
    (c₂.nreg 120015 = C.s ∧ c₂.nreg 120016 = C.m ∧ c₂.nreg 120017 = C.topIdx ∧
        c₂.nreg 120018 = c.nmem (D + 4) ∧ c₂.nreg 120019 = 2 * C.m ∧ c₂.nreg 120020 = 2 * C.m + 7 ∧
        c₂.nreg 120029 = 2 * C.m + 6 ∧ c₂.nreg 120043 = c.nmem (NB + 3) ∧
        c₂.nreg 120044 = c.nmem (NB + 4) ∧ c₂.nreg 120045 = c.nmem (NB + 5) ∧
        c₂.nreg 120046 = c.nmem (NB + 6) ∧ c₂.nreg 120047 = c.nmem (NB + 7)) := by
    have w₁ := e₁.wb_right
    exec_block
    all_goals (config_simp; (try simp only [a11, a13, a14, m₁, hd2, Nat.add_assoc] at *); (try norm_num); (try omega))
  obtain ⟨b15, b16, b17, b18, b19⟩ := v₂
  have f₂ := exec_frameB e₂ wr_qLoadB
  obtain ⟨c₃, k₃, e₃, hk₃, v21, v22, r₃, m₃⟩ : runs P W pLoadC c₂ 10 c₃,
    c₃.nreg 120021 = (if c.nmem (D + 4) = 1 then C.topIdx else 2 * C.m - C.topIdx) ∧
      c₃.nreg 120022 = (C.s + C.topIdx) % P.n ∧
      keeps c₃ c₂ [120021, 120022] ∧ c₃.nmem = c₂.nmem := by
    have h11 : c₂.nreg 120011 = 1 := by grind
    obtain ⟨c₁', k₁', e₁', hk₁', v₁', r₁'⟩ : runs P W (ifEq 120018 120011
        (.instr (.copyN 120021 120017)) (.instr (.subN 120021 120019 120017))) c₂ 5 c₁',
      c₁'.nreg 120021 = (if c.nmem (D + 4) = 1 then C.topIdx else 2 * C.m - C.topIdx) ∧
        keeps c₁' c₂ [120021] := by
      by_cases hb : c.nmem (D + 4) = 1
      · obtain ⟨cc, ec, vc, rc⟩ := copy_exec e₂.wb_right 120021 120017
        exact ⟨cc, _, auto ifEq_eq_exec, by omega,
          by grind, rc⟩
      · obtain ⟨k'⟩ := ifEq_ne_exec (S := .instr (.copyN 120021 120017))
          (show c₂.nreg 120018 ≠ c₂.nreg 120011 by rwa [b18, h11])
          (Exec.subN (P := P) e₂.wb_right 120021 120019 120017)
        grind
    obtain ⟨cA, eA, vA, rA, mA⟩ := add_exec e₁'.wb_right 120022 120015 120017 (by grind)
    rwd [r₁', r₁', b15, b17] at vA
    obtain ⟨cB, kB, eB, hkB, vB, rB, mB, -⟩ := modSub_exec (r := 120022) (nr := 120010)
      (by decide) cA eA.wb_right (by grind)
    rwd [vA, rA, r₁', show c₂.nreg 120010 = P.n by grind] at vB
    refine ⟨cB, _, e₁' ;; eA ;; eB, by omega, by
        grind, vB, fun r h1 h2 => ?_, ?_⟩
    · rw [rB r h2, rA r h2, r₁' r h1]
    · rw [mB, mA]
      exact exec_frameB e₁' (B := fun r => decide (r = 120021)) (by decide) |>.2.2.1
  have w₃ := e₃.wb_right
  -- `A` and `K`
  obtain ⟨c₄, k₄, e₄, hk₄⟩ : runsEq P W pLoadD c₃ 3 c₄,
    c₄.nreg 120030 = N.arcs.length ∧ c₄.nreg 120039 = N.chords.length ∧
      keeps c₄ c₃ [120190, 120030, 120039] := by
    have h14 : c₃.nreg 120014 = NB := by grind
    have h11 : c₃.nreg 120011 = 1 := by grind
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, fun r h1 h2 h3 => ?_⟩
      · config_simp; rw [h14, h11, m₃, f₂.2.2.1.trans m₁]; exact hNF.2.1
      · config_simp; rw [h14, m₃, f₂.2.2.1.trans m₁]; exact hNF.1
      grind
  have ex : Exec P W pLoad c c₄ _ := e₁ ;; e₂ ;; e₃ ;; e₄
  -- the final values
  refine ⟨c₄, _, ex, by omega, exec_frameB ex wr_pLoad, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (grind)
    | (grind; assumption)
    | grind
    | assumption
