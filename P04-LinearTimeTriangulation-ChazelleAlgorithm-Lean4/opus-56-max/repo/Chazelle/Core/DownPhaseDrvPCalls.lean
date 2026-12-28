module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvPCost

/-!
# Down-phase pieces (D4), part 9: the sub-procedures and the program

The contracts of the sub-procedures as named predicates (`L41M`, `BruteM`, `BuildM`, `GranM`:
the `Meets` judgements of `Lemma41Spec`, `BruteSpec`, `BuildNFSpec`, `GranularizeSpec` for a
given program and constant), the program `pieceS sL sB sBd sG` of a piece, and the grade loop
`clogS` (`218019 := ⌈log₂ m⌉`, `clogS_exec`).
-/

namespace Chazelle.Core.DrvP

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## The contracts of the sub-procedures -/

/-- The judgement of `Lemma41Spec O` for the program `s` and the constant `κ`. -/
def L41M (O : OracleIface) (s : Stmt) (κ : ℕ) : Prop :=
  Lemma41On O s κ

theorem lemma41Spec_iff (O : OracleIface) : Lemma41Spec O ↔ ∃ s κ, L41M O s κ := Iff.rfl

/-- The judgement of `BruteSpec`. -/
def BruteM (s : Stmt) (κ : ℕ) : Prop :=
  BruteOn s κ

theorem bruteSpec_iff : BruteSpec ↔ ∃ s κ, BruteM s κ := Iff.rfl

/-- The judgement of `BuildNFSpec`. -/
def BuildM (s : Stmt) (κ : ℕ) : Prop :=
  BuildNFOn s κ

theorem buildNFSpec_iff : BuildNFSpec ↔ ∃ s κ, BuildM s κ := Iff.rfl

/-- The judgement of `GranularizeSpec`. -/
def GranM (s : Stmt) (κ : ℕ → ℕ) : Prop :=
  GranularizeOn s κ

theorem granularizeSpec_iff : GranularizeSpec ↔ ∃ s κ, GranM s κ := Iff.rfl

/-! ## The program -/

/-- The empty list of a connector. -/
def connS : Stmt := block [.constN 218016 0, .constN 218017 0]

/-- `218019 := ⌈log₂ m⌉` (`218023 = 2^218019`). -/
def clogS : Stmt := block [.constN 218019 0, .constN 218023 1] ;;
  .whileLtN 218023 218002 (block [.addN 218023 218023 218023, .addN 218019 218019 218021])

/-- Lemma 4.1 on the leaf, at grade `⌈log₂ m⌉`. -/
def l41Call (sL : Stmt) : Stmt := clogS ;; block [.copyN 160000 218008,
  .copyN 160001 218004, .copyN 160002 218002, .copyN 160003 218019] ;;
  sL ;; block [.copyN 218015 160004]

/-- Brute force on the leaf (`γ' = 1` for one edge, else `2`). -/
def bruteCall (sB : Stmt) : Stmt :=
  .ifLtN 218021 218002 (block [.constN 180002 2]) (block [.constN 180002 1]) ;;
    block [.copyN 180000 218004, .copyN 180001 218002] ;;
      sB ;; block [.copyN 218015 180003]

/-- The normal form of a leaf, then its wall filter. -/
def leafS (sL sB : Stmt) : Stmt := .ifLtN 218002 218022 (bruteCall sB) (l41Call sL) ;; dropS

/-- The chord list of a piece. -/
def listS (sL sB : Stmt) : Stmt := .ifLtN 218003 218021 connS (leafS sL sB)

/-- The build of the normal form from the list. -/
def buildS (sBd : Stmt) : Stmt := block [.copyN 40000 218010, .copyN 40001 218016,
  .copyN 40002 218017] ;; sBd ;; block [.copyN 218018 40003]

/-- The granularity enforcement (cap `4`, target `γ`). -/
def granS (sG : Stmt) : Stmt := block [.copyN 90000 218010, .copyN 90001 218018,
  .constN 90002 4, .copyN 90003 218007] ;; sG ;; block [.copyN 218011 90004]

/-- The top offset. -/
def topS : Stmt := .ifLtN 218002 218022 scanS gTop

/-- The descriptor part: count, top, bit, descriptor. -/
def frontS : Stmt := cntS ;; topS ;; betaS ;; descS

/-- **The procedure of a piece.** -/
def pieceS (sL sB sBd sG : Stmt) : Stmt :=
  frontS ;; listS sL sB ;; buildS sBd ;; granS sG

/-! ## The grade loop -/

section exec

variable {P : Polygon} {W : ℕ}

/-- **The grade** `⌈log₂ m⌉`. -/
theorem clogS_exec (c : Config) (hw : WordsBounded W c) {m : ℕ} (h02 : c.nreg 218002 = m)
    (hm : 1 ≤ m) (h21 : c.nreg 218021 = 1) (hmW : 2 * m ≤ W) :
    runs P W clogS c (4 * Nat.clog 2 m + 4) c', c'.nreg 218019 = Nat.clog 2 m ∧
      keeps c' c [218019, 218023] ∧ c'.nmem = c.nmem ∧
      sameRest c' c := by
  obtain ⟨c₁, k₁, e₁, hk₁, v19, v23, r₁, m₁⟩ : runsEq P W (block [.constN 218019 0, .constN 218023 1]) c 2 c₁,
    c₁.nreg 218019 = 0 ∧
      c₁.nreg 218023 = 1 ∧ keeps c₁ c [218019, 218023] ∧
      c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    exec_block
    all_goals grind
  let I : Config → Prop := fun d => WordsBounded W d ∧ d.nreg 218023 = 2 ^ d.nreg 218019 ∧
    (1 ≤ d.nreg 218019 → 2 ^ (d.nreg 218019 - 1) < m) ∧
    keeps d c [218019, 218023] ∧ d.nmem = c.nmem ∧
    d.rreg = c.rreg ∧ d.rmem = c.rmem ∧ d.output = c.output
  obtain ⟨c₂, k₂, e₂, ⟨w₂, p₂, l₂, r₂, m₂, rr₂, rm₂, o₂⟩, hx₂, hk₂⟩ :=
    auto Exec.whileLtN_bounded (W := W) (a := 218023) I
    (fun d => Nat.clog 2 m - d.nreg 218019) 2 _ (fun d ⟨wd, pd, ld, rd', md, rrd, rmd, od⟩ ht => by
      have h21' : d.nreg 218021 = 1 := by grind
      rw [show d.nreg 218002 = m by grind] at ht
      have hw := wd
      obtain ⟨d', k, e, hk, v23', v19', r', m'⟩ : runsEq P W (block [.addN 218023 218023 218023, .addN 218019 218019 218021]) d 2 d',
        d'.nreg 218023 = 2 * d.nreg 218023 ∧ d'.nreg 218019 = d.nreg 218019 + 1 ∧
          keeps d' d [218019, 218023] ∧
          (d'.nmem = d.nmem ∧ sameRest d' d) := by
        exec_block
        · omega
        · config_simp; rw [h21']
          have : d.nreg 218019 < 2 ^ d.nreg 218019 := Nat.lt_two_pow_self
          omega
        grind
      obtain ⟨m'', rr'', rm'', o''⟩ := m'
      refine ⟨d', k, e, ⟨e.wb_right, ?_, ?_, by grind,
        m''.trans md, rr''.trans rrd, rm''.trans rmd, o''.trans od⟩, by omega, ?_⟩
      · grind
      · grind
      · rw [v19']
        have : d.nreg 218019 < Nat.clog 2 m := by
          by_contra hc
          push Not at hc
          have h3 : m ≤ 2 ^ Nat.clog 2 m := auto Nat.le_pow_clog _ m
          have h4 : 2 ^ Nat.clog 2 m ≤ 2 ^ d.nreg 218019 := auto Nat.pow_le_pow_right
          omega
        omega) ⟨e₁.wb_right, by grind, by omega, r₁, m₁⟩
  rw [show c₂.nreg 218002 = m by grind, p₂] at hx₂
  refine ⟨c₂, k₁ + k₂, e₁ ;; e₂, by omega, by
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        have h3 : m ≤ 2 ^ Nat.clog 2 m := auto Nat.le_pow_clog _ m
        have h4 : 2 ^ Nat.clog 2 m ≤ 2 ^ (c₂.nreg 218019 - 1) :=
          auto Nat.pow_le_pow_right
        omega
      · exact auto Nat.clog_le_of_le_pow, r₂, m₂, rr₂, rm₂, o₂⟩
