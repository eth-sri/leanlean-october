module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvRLvlSpec
public import Chazelle.Core.DownPhaseDrvRPad
public import Chazelle.Core.DownPhaseDrvRProg
public import Chazelle.Core.Setup

/-!
# Down-phase driver (RAM side): one level, the parameters

`lvPar`: from the setup record (`coreReg 0`, tables of `2^i` and `⌈i/5⌉`) and the level `λ`
(register `210000`), the parameters of the level: `211000` `S`, `211001` `p`, `211002`
`μ = nextLvl λ`, `211003` `⌈βμ⌉`, `211004` `C = 2^μ`, `211006` `γ₀ = 3 · 2^(⌈βμ⌉+10)`,
`211007` `γ_r = 2^(⌈βμ⌉+12)`, `211008` the `LeftInside` bit (normalized from the interior model
descriptor), constants `211014 … 211017` (`1, 3, 0, 2`); the region table `T` (`211009`, three
words per region, `K + 1` regions, `211011`), padded (`padS`); loop registers `211010` (region),
`211012` (total kept), `211013` (largest kept) set to `0` (`lvPar_exec`).
-/

namespace Chazelle.Core.DrvR

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {S n lam MD K : ℕ}

/-- The parameters of the level. -/
def lvParA : Stmt := block [
  .copyN 211000 230000, .constN 211014 1, .constN 211015 3, .constN 211016 0, .constN 211017 2,
  .addN 211021 211000 211014, .loadN 211001 211021,
  .constN 211022 4, .addN 211023 211000 211001, .addN 211023 211023 211022,
  .addN 211021 211023 210000, .loadN 211002 211021, .constN 211022 11,
  .addN 211002 211002 211022,
  .addN 211021 211023 211002, .loadN 211003 211021,
  .addN 211024 211000 211017,
  .addN 211021 211024 211002, .loadN 211004 211021,
  .constN 211022 10, .addN 211021 211024 211003, .addN 211021 211021 211022,
  .loadN 211005 211021,
  .addN 211006 211005 211005, .addN 211006 211006 211005,
  .addN 211021 211021 211017, .loadN 211007 211021,
  .addN 211021 210001 211014, .loadN 211025 211021, .constN 211008 0]

section exec

variable {P : Polygon} {W : ℕ}

/-- The registers `lvParA` writes. -/
def Bpar (r : ℕ) : Bool := decide (211000 ≤ r ∧ r < 211030)

attribute [grind =] Bpar

theorem wr_lvParA : SignK.wr Bpar lvParA = true := by decide

section
variable (c : Config) (hw : WordsBounded W c)
include hw

set_option maxHeartbeats 4000000 in
theorem lvParA_exec
    (h0 : c.nreg 230000 = S) (hl : c.nreg 210000 = lam) (h1 : c.nreg 210001 = MD)
    (hS : SetupAt c.nmem S n (c.nreg ALLOC)) (h16 : 16 ≤ lam) (hlp : lam ≤ topGrade n)
    (hMD : MD + 6 ≤ c.nreg ALLOC) (hAW : c.nreg ALLOC ≤ W) (hW : 11 ≤ W) :
    runsEq P W lvParA c 30 c',
      c'.nreg 211000 = S ∧ c'.nreg 211001 = topGrade n ∧ c'.nreg 211002 = nextLvl lam ∧
      c'.nreg 211003 = Cost.ceilBeta (nextLvl lam) ∧ c'.nreg 211004 = 2 ^ nextLvl lam ∧
      c'.nreg 211005 = 2 ^ (Cost.ceilBeta (nextLvl lam) + 10) ∧
      c'.nreg 211006 = 3 * 2 ^ (Cost.ceilBeta (nextLvl lam) + 10) ∧
      c'.nreg 211007 = 2 ^ (Cost.ceilBeta (nextLvl lam) + 12) ∧
      c'.nreg 211025 = c.nmem (MD + 1) ∧ c'.nreg 211008 = 0 ∧
      c'.nreg 211014 = 1 ∧ c'.nreg 211015 = 3 ∧ c'.nreg 211016 = 0 ∧ c'.nreg 211017 = 2 ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  obtain ⟨hS0, hS1, hT⟩ := hS
  set p := topGrade n with hp
  have hμl := nextLvl_lt h16
  have hcb := Setup.ceilBeta_eq
  have hμ : nextLvl lam = (lam + 4) / 5 + 11 := by grind
  have hb12 : Cost.ceilBeta (nextLvl lam) + 12 ≤ nextLvl lam := by grind
  have t1 : c.nmem (S + p + 4 + lam) = Cost.ceilBeta lam := by grind
  have t2 : c.nmem (S + p + 4 + nextLvl lam) = Cost.ceilBeta (nextLvl lam) :=
    by grind
  have t3 : c.nmem (S + 2 + nextLvl lam) = 2 ^ nextLvl lam := by grind
  have t4 : c.nmem (S + 2 + (Cost.ceilBeta (nextLvl lam) + 10)) =
      2 ^ (Cost.ceilBeta (nextLvl lam) + 10) := by grind
  have t5 : c.nmem (S + 2 + (Cost.ceilBeta (nextLvl lam) + 12)) =
      2 ^ (Cost.ceilBeta (nextLvl lam) + 12) := by grind
  have w5 := hw.2 (S + 2 + (Cost.ceilBeta (nextLvl lam) + 12))
  rw [t5] at w5
  have hpow : 2 ^ (Cost.ceilBeta (nextLvl lam) + 12) = 4 * 2 ^ (Cost.ceilBeta (nextLvl lam) + 10) := by
    grind
  have hμ' : Cost.ceilBeta lam + 11 = nextLvl lam := rfl
  have w3 := hw.2 (S + 2 + nextLvl lam)
  rw [t3] at w3
  have wm := hw.2 (MD + 1)
  have cb1 := Cost.ceilBeta_le lam
  have cb2 := by omega
  have hAW' : c.nreg 9999 ≤ W := hAW
  have t4' : c.nmem (S + 2 + Cost.ceilBeta (nextLvl lam) + 10) =
      2 ^ (Cost.ceilBeta (nextLvl lam) + 10) := by
    omega
  have t5' : c.nmem (S + 2 + Cost.ceilBeta (nextLvl lam) + 10 + 2) =
      2 ^ (Cost.ceilBeta (nextLvl lam) + 12) := by
    omega
  unfold lvParA
  exec_block
  all_goals try (config_simp; (try simp only [h0, hl, h1, hS1, t1, hμ', t2, t3, t4', t5']); omega)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    config_simp <;> (try simp only [h0, hl, h1, hS1, t1, hμ', t2, t3, t4', t5']); omega

/-- The `LeftInside` bit, normalized: `1` iff the word is `1`. -/
def lvParB : Stmt :=
  .ifLtN 211025 211017 (.ifLtN 211016 211025 (.instr (.constN 211008 1)) .skip) .skip

/-- The table of the regions (three words per region) and the loop registers. -/
def lvParC : Stmt :=
  block [.copyN 211009 9999, .addN 211011 210003 211014, .addN 211026 211011 211011,
    .addN 211026 211026 211011, .addN 9999 9999 211026, .constN 211010 0, .constN 211012 0,
    .constN 211013 0]

theorem lvParB_exec (h16 : c.nreg 211016 = 0)
    (h17 : c.nreg 211017 = 2) (h08 : c.nreg 211008 = 0) (hW : 1 ≤ W) :
    runs P W lvParB c 4 c', c'.nreg 211008 ≤ 1 ∧
      (c'.nreg 211008 = 1 ↔ c.nreg 211025 = 1) ∧
      keeps c' c [211008] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  unfold lvParB
  by_cases ha : c.nreg 211025 < c.nreg 211017
  · by_cases hb : c.nreg 211016 < c.nreg 211025
    · refine ⟨_, _, .ifLtN_true ha (.ifLtN_true hb (Exec.constN hw 211008 1 hW)), by omega, by simp, ?_, by grind, rfl, rfl, rfl, rfl⟩
      grind
    · refine ⟨_, _, .ifLtN_true ha (.ifLtN_false hb (.skip hw)), by omega, by omega, ?_,
        by omega, rfl, rfl, rfl, rfl⟩
      omega
  · refine ⟨_, _, .ifLtN_false ha (.skip hw), by omega, by omega, ?_, by omega, rfl, rfl,
      rfl, rfl⟩
    omega

end

/-- The registers `lvParC` writes. -/
def BparC (r : ℕ) : Bool :=
  decide (211009 ≤ r ∧ r ≤ 211013) || decide (r = 211026) || decide (r = 9999)

attribute [grind =] BparC

theorem wr_lvParC : SignK.wr BparC lvParC = true := by decide

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem lvParC_exec (h03 : c.nreg 210003 = K)
    (h14 : c.nreg 211014 = 1) (hW : c.nreg ALLOC + 3 * (K + 1) ≤ W) :
    runsEq P W lvParC c 8 c', c'.nreg 211009 = c.nreg 9999 ∧
      c'.nreg 211011 = K + 1 ∧ c'.nreg 9999 = c.nreg 9999 + 3 * (K + 1) ∧
      c'.nreg 211010 = 0 ∧ c'.nreg 211012 = 0 ∧ c'.nreg 211013 = 0 ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  have hA : c.nreg 9999 + 3 * (K + 1) ≤ W := hW
  exec_block
  all_goals try (config_simp; (try simp only [h03, h14]); omega)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> config_simp <;> (try simp only [h03, h14]);
    (try omega)

/-- **The parameters of the level** and the region table. -/
def lvPar : Stmt := lvParA ;; lvParB ;; lvParC ;; padS 211009

theorem lvPar_exec
    (h0 : c.nreg 230000 = S) (hl : c.nreg 210000 = lam) (h1 : c.nreg 210001 = MD)
    (h03 : c.nreg 210003 = K)
    (hS : SetupAt c.nmem S n (c.nreg ALLOC)) (h16 : 16 ≤ lam) (hlp : lam ≤ topGrade n)
    (hMD : MD + 6 ≤ c.nreg ALLOC) (hAW : c.nreg ALLOC + 3 * (K + 1) ≤ W) (hW : 11 ≤ W) :
    ∃ c' k, Exec P W lvPar c c' k ∧ k ≤ 9 * (K + 1) + 46 ∧
      c'.nreg 211000 = S ∧ c'.nreg 211001 = topGrade n ∧ c'.nreg 211002 = nextLvl lam ∧
      c'.nreg 211003 = Cost.ceilBeta (nextLvl lam) ∧ c'.nreg 211004 = 2 ^ nextLvl lam ∧
      c'.nreg 211006 = 3 * 2 ^ (Cost.ceilBeta (nextLvl lam) + 10) ∧
      c'.nreg 211007 = 2 ^ (Cost.ceilBeta (nextLvl lam) + 12) ∧
      c'.nreg 211008 ≤ 1 ∧ (c'.nreg 211008 = 1 ↔ c.nmem (MD + 1) = 1) ∧
      c'.nreg 211014 = 1 ∧ c'.nreg 211015 = 3 ∧ c'.nreg 211016 = 0 ∧ c'.nreg 211017 = 2 ∧
      c'.nreg 211009 = c.nreg ALLOC ∧ c'.nreg 211011 = K + 1 ∧
      c'.nreg ALLOC = c.nreg ALLOC + 3 * (K + 1) ∧
      c'.nreg 211010 = 0 ∧ c'.nreg 211012 = 0 ∧ c'.nreg 211013 = 0 ∧ WordsBounded W c' ∧
      (agreesOn q c' c, (q < 211000 ∨ 211030 ≤ q) → q ≠ 210068 → q ≠ 210069 → q ≠ ALLOC) ∧
      c'.nmem = c.nmem ∧ Frame {bDownDrv} c c' k := by
  obtain ⟨c₁, k₁, e₁, hk₁, a00, a01, a02, a03, a04, a05, a06, a07, a25, a08, a14, a15, a16, a17,
    m₁⟩ :=
    auto lvParA_exec (P := P) c
  have g₁ := exec_frameB e₁ wr_lvParA
  obtain ⟨c₂, k₂, e₂, hk₂⟩ :=
    auto lvParB_exec (P := P) c₁ e₁.wb_right
  have qA : c₂.nreg 9999 = c.nreg 9999 := by grind
  obtain ⟨c₃, k₃, e₃, hk₃⟩ :=
    auto lvParC_exec (P := P) c₂ e₂.wb_right (show c₂.nreg 210003 = K by grind)
  have g₃ := exec_frameB e₃ wr_lvParC
  obtain ⟨c₄, e₄, g₄, rr₄, m₄, rm₄, o₄, w₄⟩ :=
    auto padS_exec (P := P) (src := 211009) e₃.wb_right
  have v : agreesOn r c₄ c, Bpar r = false → BparC r = false → r ≠ 211008 → r ≠ 210068 → r ≠ 210069 := by grind
  rw [show 3 * (c₃.nreg 9999 - c₃.nreg 211009) + 4 = 9 * (K + 1) + 4 by
      omega] at e₄
  have hA4 : c₄.nreg 9999 = c.nreg 9999 + 3 * (K + 1) := by
    grind
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, ?_, ?_,
    hA4, ?_, ?_, ?_, w₄, fun q hq h68 h69 hA => auto v q, by grind, ?_⟩
  all_goals grind
