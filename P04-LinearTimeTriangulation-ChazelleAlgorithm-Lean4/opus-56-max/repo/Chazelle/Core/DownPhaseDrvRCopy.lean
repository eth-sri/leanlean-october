module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvRLib
public import Chazelle.Core.SortList

/-!
# Down-phase driver (RAM side): copying a memory block

`cpS` copies `len = r210061` words from `src = r210062` to `dst = r210063` (counter `r210060`,
scratch `r210064`, `r210065`, the constant `r210034 = 1`): `cpS_exec`.  `cpArgs` sets the three
arguments from three registers.
-/

namespace Chazelle.Core.DrvR

open Machine Machine.Stmt Programs SortL BuildRam

@[expose] public section

variable {i S D len : ℕ}

/-- One word. -/
def cpBody : Stmt :=
  block [.addN 210064 210062 210060, .loadN 210065 210064, .addN 210064 210063 210060,
    .storeN 210064 210065, .addN 210060 210060 210034]

/-- **Copy `len` words from `src` to `dst`.** -/
def cpS : Stmt := .instr (.constN 210060 0) ;; .whileLtN 210060 210061 cpBody

/-- The registers `cpS` writes. -/
def Bcp (r : ℕ) : Bool := decide (r = 210060) || decide (r = 210064) || decide (r = 210065)

attribute [grind =] Bcp

theorem wrM_cpBody : wrM Bcp cpBody = true := by decide

section exec

variable {P : Polygon} {W : ℕ}

theorem cpBody_exec (d : Config) (hw : WordsBounded W d)
    (h60 : d.nreg 210060 = i) (h62 : d.nreg 210062 = S) (h63 : d.nreg 210063 = D)
    (h34 : d.nreg 210034 = 1) (hW1 : S + i ≤ W) (hW2 : D + i ≤ W) (hW3 : i + 1 ≤ W) :
    runsEq P W cpBody d 5 d', d'.nreg 210060 = i + 1 ∧
      d'.nmem = upd d.nmem (D + i) (d.nmem (S + i)) ∧ FrameM Bcp d d' := by
  obtain ⟨d', k, ex, hk, h1, h2⟩ : runsEq P W cpBody d 5 d',
    d'.nreg 210060 = i + 1 ∧ d'.nmem = upd d.nmem (D + i) (d.nmem (S + i)) := by
    exec_block
    all_goals grind
  exact ⟨d', k, ex, hk, h1, h2, exec_frameM ex wrM_cpBody⟩

/-- **The copy.** -/
theorem cpS_exec {d : Config} (hw : WordsBounded W d)
    (h61 : d.nreg 210061 = len) (h62 : d.nreg 210062 = S) (h63 : d.nreg 210063 = D)
    (h34 : d.nreg 210034 = 1) (hsep : S + len ≤ D ∨ D + len ≤ S)
    (hW : S + len ≤ W) (hW' : D + len + 1 ≤ W) :
    runs P W cpS d (7 * len + 3) d', WordsBounded W d' ∧
      seg d'.nmem D len = seg d.nmem S len ∧
      (∀ a, (a < D ∨ D + len ≤ a) → d'.nmem a = d.nmem a) ∧ FrameM Bcp d d' := by
  have e₀ := Exec.constN (P := P) hw 210060 0 (Nat.zero_le _)
  set d₀ := { d with nreg := upd d.nreg 210060 0 } with hd₀
  have g₀ : keeps d₀ d [210060] := by grind
  let Inv : ℕ → Config → Prop := fun i e => WordsBounded W e ∧ e.nreg 210060 = i ∧
    e.nreg 210061 = len ∧ e.nreg 210062 = S ∧ e.nreg 210063 = D ∧ e.nreg 210034 = 1 ∧
    FrameM Bcp d e ∧
    ∀ a, e.nmem a = if D ≤ a ∧ a < D + i then d.nmem (S + (a - D)) else d.nmem a
  obtain ⟨d', k, ex, ⟨w', _, _, _, _, _, hf', hm'⟩, hk⟩ := auto forLoop (W := W)
    (ir := 210060) (nr := 210061) Inv 5 len
    _
    (fun i e hi ⟨hw, h1, h2, h3, h4, h5, hf, hm⟩ => by
      obtain ⟨e', k, ex, hk, h1', hm', hf'⟩ := auto cpBody_exec (P := P) e
      have_g
      by_cases ha : a = D + i
      all_goals grind) ⟨e₀.wb_right, by rw [hd₀]; simp, by rwd [g₀, h61],
      by rwd [g₀, h62], by rwd [g₀, h63], by rwd [g₀, h34],
      (by grind), fun a => by rwd [ite_eq_right]⟩ (Nat.zero_le _)
  refine ⟨d', 1 + k, e₀ ;; ex, by omega, w', ?_, fun a ha => ?_, hf'⟩
  · apply List.map_congr_left; grind
  · rwd [hm', ite_eq_right]
