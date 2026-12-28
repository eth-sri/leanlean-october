module

public import Chazelle.Auto
public import Chazelle.Core.UpPhase3

/-!
# WP-J up phase, part 4: calling the packages

Wrappers that load the input registers of a package, run it, and copy its output to band
`bUp`: brute force (`bruteCall`), Lemma 4.1 (`l41Call`), and the oracle preprocessing
(`prepCall`).  Each exec lemma is the package's `Meets` read back in the up phase's registers.

Registers: `170016` start `s`, `170017` length, `170011` the granularity `γ'_g`, `170005` the
grade record, `170007` the grade `g`, `170030` the descriptor, `170031` the NF, `170032` the
oracle structure.
-/

namespace Chazelle.Core.Up

open Machine Machine.Stmt Programs Chazelle

@[expose] public section

variable {κB s len γ : ℕ}

/-- Brute force: `(s, len, γ) ↦ NF` in `170031`. -/
def bruteCall (sB : Stmt) : Stmt :=
  block [.copyN 180000 170016, .copyN 180001 170017, .copyN 180002 170011] ;;
    sB ;; block [.copyN 170031 180003]

/-- Lemma 4.1: `(h, s, len, g) ↦ NF` in `170031`. -/
def l41Call (sL : Stmt) : Stmt :=
  block [.copyN 160000 170005, .copyN 160001 170016, .copyN 160002 170017,
    .copyN 160003 170007] ;; sL ;; block [.copyN 170031 160004]

/-- The oracle preprocessing: `(desc, NF, γ) ↦` structure in `170032`. -/
def prepCall (sP : Stmt) : Stmt :=
  block [.copyN 110000 170030, .copyN 110001 170031, .copyN 110002 170011] ;;
    sP ;; block [.copyN 170032 110003]

section proofs

variable {P : Polygon} {W : ℕ}

/-- **Brute force, called from the up phase.** -/
theorem bruteCall_exec {sB : Stmt}
    (hB : BruteOn sB κB)
    (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) {c : Config} (hw : WordsBounded W c)
 (h16 : c.nreg 170016 = s) (h17 : c.nreg 170017 = len)
    (h11 : c.nreg 170011 = γ) (hl : 1 ≤ len) (hsl : s + len + 1 ≤ P.n) (hγ : 1 ≤ γ)
    (hlγ : len = 1 ∨ 2 ≤ γ) (hbud : c.nreg ALLOC + κB * (len + 1) ^ 3 ≤ W) :
    ∃ c' k, Exec P W (bruteCall sB) c c' k ∧ k ≤ κB * (len + 1) ^ 3 + 4 ∧
      WordsBounded W c' ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k ∧
      (∃ C : Chain, ∃ N, C.P = P.sheared ∧ C.s = s ∧ C.m = len ∧
        NFWithin c'.nmem (c'.nreg 170031) (c'.nreg ALLOC) N ∧
        IsCanonicalNF C.model P.sheared N γ 4) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output ∧
      (agreesOn r c' c, bandOf r ∉ bruteBands → r ≠ 170031 → r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ bruteBands → c'.rreg r = c.rreg r) := by
  obtain ⟨c1, k1, e1, hk1, hw1, i0, i1, i2, fr1, hm1⟩ : runsEq P W (block [.copyN 180000 170016, .copyN 180001 170017, .copyN 180002 170011]) c 3 c1,
    WordsBounded W c1 ∧ c1.nreg 180000 = s ∧ c1.nreg 180001 = len ∧
      c1.nreg 180002 = γ ∧ keeps c1 c [180000, 180001, 180002] ∧
      c1.nmem = c.nmem ∧ sameRest c1 c := by
    exec_block
    grind
  have hA1 : c1.nreg ALLOC = c.nreg ALLOC := by grind
  obtain ⟨c2, k2, e2, hk2, ⟨C, N, hCP, hCs, hCm, hNW, hc⟩, fr2⟩ :=
    hB P W c1 hw1 (by grind [rd])
      (by grind [rd])
  replace hk2 : k2 ≤ κB * (c1.nreg 180001 + 1) ^ 3 := hk2
  rw [i1] at hk2
  obtain ⟨fr2r, fr2rr⟩ := fr2
  have hw2 := e2.wb_right
  obtain ⟨c3, k3, e3, hk3, hw3, o31, fr3, hm3, hrr3⟩ : runsEq P W (block [.copyN 170031 180003]) c2 1 c3,
    WordsBounded W c3 ∧
      c3.nreg 170031 = c2.nreg 180003 ∧ keeps c3 c2 [170031] ∧
      c3.nmem = c2.nmem ∧ sameRest c3 c2 := by
    exec_block
    grind
  have hA3 : c3.nreg ALLOC = c2.nreg ALLOC := by grind
  refine ⟨c3, k1 + (k2 + k3), e1 ;; e2 ;; e3, by omega, hw3, by omega,
    by omega, ⟨C, N, hCP, by rwa [hCs], by rwa [hCm],
      by rwa [o31, hm3, hA3], by rwa [← i2]⟩,
    by grind,
    by grind,
    by grind, fun r h1 h2 h3 => ?_, by grind⟩
  rw [fr3 r h2, fr2r r h1 h3, auto fr1 r]
