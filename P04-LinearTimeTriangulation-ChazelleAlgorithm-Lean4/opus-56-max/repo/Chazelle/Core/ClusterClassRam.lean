module

public import Chazelle.Auto
public import Chazelle.Core.ClusterSplitMath
public import Chazelle.Core.ClusterPhase

/-!
# WP-I, part 28: the class test of a star dart on the RAM

`cpStmt`: for the star dart `X` (register `130630`) of the centroid face `f` (`130631`), compute
the parameters `mode`, `a`, `b` (registers `130637 … 130639`) of the class test
`ClassTest mode a b κ` (`mode = 1`: `a ≤ κ < b`; `mode = 2`: not so; `mode = 0`: never), which
is `inClass` of `ClusterSplitMath.lean` with root face `0` (`cpStmt_exec`).

Registers: static `130632` (`SOPP`), `130633` (`SFACE`), `130634` (`FPAR`), `130635` (`FPRE`),
`130636` (`FSZ`); scratch `130640 … 130642`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {c : Config} {K X f bSO bSF bFP bPR bSZ N : ℕ}

/-- The class test. -/
def ClassTest (mode a b κ : ℕ) : Prop :=
  (mode = 1 ∧ a ≤ κ ∧ κ < b) ∨ (2 ≤ mode ∧ ¬ (a ≤ κ ∧ κ < b))

/-- `if x = y then S`. -/
def eqThen (x y : ℕ) (S : Stmt) : Stmt := .ifLtN x y .skip (.ifLtN y x .skip S)

/-- The parameters of the down test. -/
def setDown : Stmt := block [.addN 130641 130635 130640, .loadN 130638 130641,
  .addN 130641 130636 130640, .loadN 130642 130641, .addN 130639 130638 130642,
  .constN 130637 1]

/-- The parameters of the up test. -/
def setUp : Stmt := block [.addN 130641 130635 130631, .loadN 130638 130641,
  .addN 130641 130636 130631, .loadN 130642 130641, .addN 130639 130638 130642,
  .constN 130637 2]

/-- The down test: the face `g` across `X` is not the root and `FPAR[g] = X`. -/
def downS : Stmt := .ifLtN 130009 130640
  (block [.addN 130641 130634 130640, .loadN 130641 130641] ;; eqThen 130641 130630 setDown)
  .skip

/-- The up test (only if the down test failed): `f` is not the root and `SOPP[FPAR[f]] = X`. -/
def upS : Stmt := .ifLtN 130009 130637 .skip (.ifLtN 130009 130631
  (block [.addN 130641 130634 130631, .loadN 130641 130641, .addN 130641 130632 130641,
    .loadN 130641 130641] ;; eqThen 130641 130630 setUp) .skip)

/-- **The class parameters of the star dart `X` of `f`.** -/
def cpStmt : Stmt := block [.addN 130641 130632 130630, .loadN 130641 130641,
    .addN 130641 130633 130641, .loadN 130640 130641, .constN 130637 0] ;;
  downS ;; upS

/-- The registers written by `cpStmt`. -/
def CpRG (r : ℕ) : Prop := (130637 ≤ r ∧ r ≤ 130642)

attribute [grind =] ClassTest CpRG

/-- The static memory of the class test. -/
structure CpMem (m : ℕ → ℕ) (W bSO bSF bFP bPR bSZ N : ℕ) : Prop where
  wSO : bSO + 3 * N ≤ W
  wSF : bSF + 3 * N ≤ W
  wFP : bFP + N ≤ W
  wPR : bPR + N ≤ W
  wSZ : bSZ + N ≤ W
  so_lt : ∀ x, x < 3 * N → m (bSO + x) < 3 * N
  sf_lt : ∀ x, x < 3 * N → m (bSF + x) < N
  fp_lt : ∀ g, g < N → m (bFP + g) < 3 * N
  prsz : ∀ g, g < N → m (bPR + g) + m (bSZ + g) ≤ W

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c)
include hw

/-- The equality test. -/
theorem eqThen_exec {S : Stmt} (x y : ℕ)
    {R : Config → Prop}
    (hS : c.nreg x = c.nreg y → runs P W S c K c', R c')
    (hne : c.nreg x ≠ c.nreg y → R c) :
    runs P W (eqThen x y S) c (K + 4) c', R c' := by
  unfold eqThen
  by_cases h1 : c.nreg x < c.nreg y
  · exact ⟨c, 0 + 1, .ifLtN_true h1 (.skip hw), by grind⟩
  · by_cases h2 : c.nreg y < c.nreg x
    · exact ⟨c, 0 + 1 + 2, .ifLtN_false h1 (.ifLtN_true h2 (.skip hw)), by grind⟩
    · obtain ⟨c', k, e, hk, hr⟩ := auto hS
      exact ⟨c', k + 2 + 2, .ifLtN_false h1 (.ifLtN_false h2 e), by omega, hr⟩

/-- **The class parameters.** -/
theorem cpStmt_exec (hzero : c.nreg 130009 = 0)
 (hX : c.nreg 130630 = X) (hf : c.nreg 130631 = f)
    (hSO : c.nreg 130632 = bSO) (hSF : c.nreg 130633 = bSF) (hFP : c.nreg 130634 = bFP)
    (hPR : c.nreg 130635 = bPR) (hSZ : c.nreg 130636 = bSZ)
    (hM : CpMem c.nmem W bSO bSF bFP bPR bSZ N) (hXN : X < 3 * N) (hfN : f < N) :
    runs P W cpStmt c 45 c', WordsBounded W c' ∧ c'.nmem = c.nmem ∧
      (agreesOn r c' c, ¬ CpRG r) ∧ c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧
      c'.output = c.output ∧
      ∀ κ, ClassTest (c'.nreg 130637) (c'.nreg 130638) (c'.nreg 130639) κ ↔
        inClass (fun x => c.nmem (bSO + x)) (fun x => c.nmem (bSF + x))
          (fun x => c.nmem (bFP + x)) (fun x => c.nmem (bPR + x)) (fun x => c.nmem (bSZ + x))
          0 X f κ := by
  set sO : ℕ → ℕ := fun x => c.nmem (bSO + x)
  set sF : ℕ → ℕ := fun x => c.nmem (bSF + x)
  set fp : ℕ → ℕ := fun x => c.nmem (bFP + x)
  set pr : ℕ → ℕ := fun x => c.nmem (bPR + x)
  set sz : ℕ → ℕ := fun x => c.nmem (bSZ + x)
  have hsoX := hM.so_lt X hXN
  set g := sF (sO X)
  have hgN : g < N := hM.sf_lt _ hsoX
  have := hM.wSO; have := hM.wSF; have := hM.wFP; have := hM.wPR; have := hM.wSZ
  -- common frame facts
  have fr : ∀ c1 : Config, (agreesOn r c1 c, ¬ CpRG r) →
      c1.nreg 130009 = 0 ∧ c1.nreg 130630 = X ∧ c1.nreg 130631 = f ∧ c1.nreg 130632 = bSO ∧
      c1.nreg 130633 = bSF ∧ c1.nreg 130634 = bFP ∧ c1.nreg 130635 = bPR ∧
      c1.nreg 130636 = bSZ := by grind
  -- the face across `X`
  obtain ⟨c1, k1, e1, hk1, hw1, h1g, h1m, h1r, hrr1, hrm1, ho1, hm1⟩ : runsEq P W (block [.addN 130641 130632 130630, .loadN 130641 130641, .addN 130641 130633 130641,
        .loadN 130640 130641, .constN 130637 0]) c 5 c1,
    WordsBounded W c1 ∧
      c1.nreg 130640 = g ∧ c1.nreg 130637 = 0 ∧ (agreesOn r c1 c, ¬ CpRG r) ∧
      c1.rreg = c.rreg ∧ c1.rmem = c.rmem ∧ c1.output = c.output ∧ c1.nmem = c.nmem := by
    exec_block
    all_goals grind
  obtain ⟨z1, x1⟩ := fr c1 h1r
  -- the down test
  obtain ⟨c2, k2, e2, hk2, hw2, h2r, h2m, hdown, hndown, hrr2, hrm2, ho2⟩ : runs P W downS c1 16 c2,
    WordsBounded W c2 ∧
      (agreesOn r c2 c, ¬ CpRG r) ∧ c2.nmem = c.nmem ∧
      ((g ≠ 0 ∧ fp g = X) → c2.nreg 130637 = 1 ∧ c2.nreg 130638 = pr g ∧
        c2.nreg 130639 = pr g + sz g) ∧
      (¬ (g ≠ 0 ∧ fp g = X) → c2.nreg 130637 = 0) ∧
      sameRest c2 c := by
    unfold downS
    by_cases hg0 : c1.nreg 130009 < c1.nreg 130640
    · rw [z1, h1g] at hg0
      obtain ⟨c3, k3, e3, hk3, hw3, h3p, h3r⟩ : runsEq P W (block [.addN 130641 130634 130640, .loadN 130641 130641]) c1 2 c3,
        WordsBounded W c3 ∧ c3.nreg 130641 = fp g ∧ keeps c3 c1 [130641] ∧
          c3.rreg = c1.rreg ∧ c3.rmem = c1.rmem ∧ c3.output = c1.output ∧ c3.nmem = c1.nmem := by
        exec_block
        all_goals grind
      have h3g : c3.nreg 130640 = g := by grind
      obtain ⟨c4, k4, e4, hk4, hR4⟩ := auto eqThen_exec (P := P) (S := setDown) hw3 130641 130630
        (R := fun c4 => WordsBounded W c4 ∧ (agreesOn r c4 c, ¬ CpRG r) ∧
          c4.nmem = c.nmem ∧ ((g ≠ 0 ∧ fp g = X) → c4.nreg 130637 = 1 ∧ c4.nreg 130638 = pr g ∧
            c4.nreg 130639 = pr g + sz g) ∧ (¬ (g ≠ 0 ∧ fp g = X) → c4.nreg 130637 = 0) ∧
          sameRest c4 c) (K := 6)
        fun heq => by
          rw [h3p, show c3.nreg 130630 = X by grind] at heq
          have h3pr : c3.nreg 130635 = bPR := by grind
          have h3sz : c3.nreg 130636 = bSZ := by grind
          have hpg := hM.prsz g hgN
          exec_block
          all_goals grind
      obtain ⟨hw4, h4r, h4m, hd4, hnd4, hrr4, hrm4, ho4⟩ := hR4
      refine ⟨c4, k3 + k4 + 1, auto .ifLtN_true _ (e3 ;; e4), by omega,
        hw4, h4r, h4m, hd4, hnd4, hrr4, hrm4, ho4⟩
    · refine ⟨c1, 0 + 2, auto .ifLtN_false _ (.skip hw1), by omega, hw1,
        h1r, hm1, by omega, fun _ => h1m, hrr1, hrm1, ho1⟩
  obtain ⟨z2, x2, f2, so2⟩ := fr c2 h2r
  -- the up test
  obtain ⟨c5, k5, e5, hk5, hw5, h5r, h5m, h5test, hrr5, hrm5, ho5⟩ : runs P W upS c2 20 c5,
    WordsBounded W c5 ∧
      (agreesOn r c5 c, ¬ CpRG r) ∧ c5.nmem = c.nmem ∧
      (∀ κ, ClassTest (c5.nreg 130637) (c5.nreg 130638) (c5.nreg 130639) κ ↔
        inClass sO sF fp pr sz 0 X f κ) ∧
      sameRest c5 c := by
    unfold upS
    by_cases hd : g ≠ 0 ∧ fp g = X
    · -- the down test succeeded
      obtain ⟨m1, -⟩ := hdown hd
      refine ⟨c2, 0 + 1, auto .ifLtN_true _ (.skip hw2), by omega, hw2, h2r, h2m,
        fun κ => ?_, hrr2, hrm2, ho2⟩
      grind [inClass]
    · have m0 := hndown hd
      have hni : ∀ κ, inClass sO sF fp pr sz 0 X f κ ↔
          (f ≠ 0 ∧ sO (fp f) = X) ∧ ¬ (pr f ≤ κ ∧ κ < pr f + sz f) := by
        grind [inClass]
      by_cases hf0 : c2.nreg 130009 < c2.nreg 130631
      · rw [z2, f2] at hf0
        have hfpf := hM.fp_lt f hfN
        obtain ⟨c3, k3, e3, hk3, hw3, h3q⟩ : runsEq P W (block [.addN 130641 130634 130631, .loadN 130641 130641, .addN 130641 130632 130641,
              .loadN 130641 130641]) c2 4 c3,
          WordsBounded W c3 ∧
            c3.nreg 130641 = sO (fp f) ∧ keeps c3 c2 [130641] ∧
            c3.rreg = c2.rreg ∧ c3.rmem = c2.rmem ∧ c3.output = c2.output ∧
            c3.nmem = c2.nmem := by
          exec_block
          all_goals grind
        have h3x : c3.nreg 130630 = X := by grind
        obtain ⟨c4, k4, e4, hk4, hR4⟩ := auto eqThen_exec (P := P) (S := setUp) hw3 130641 130630
          (R := fun c4 => WordsBounded W c4 ∧ (agreesOn r c4 c, ¬ CpRG r) ∧
            c4.nmem = c.nmem ∧ (∀ κ, ClassTest (c4.nreg 130637) (c4.nreg 130638)
              (c4.nreg 130639) κ ↔ inClass sO sF fp pr sz 0 X f κ) ∧
            sameRest c4 c) (K := 6)
          fun heq => by
            have hpf := hM.prsz f hfN
            exec_block
            all_goals grind
        obtain ⟨hw4, h4r, h4m, h4t, hrr4, hrm4, ho4⟩ := hR4
        refine ⟨c4, _, auto .ifLtN_false _
          (auto .ifLtN_true _ (e3 ;; e4)), by omega, hw4, h4r, h4m, h4t,
          hrr4, hrm4, ho4⟩
      · rw [z2, f2] at hf0
        refine ⟨c2, 0 + 2 + 2, auto .ifLtN_false _
          (auto .ifLtN_false _
            (.skip hw2)), by omega, hw2, h2r, h2m,
          fun κ => ?_, hrr2, hrm2, ho2⟩
        grind
  refine ⟨c5, k1 + (k2 + k5), e1 ;; e2 ;; e5, by omega, hw5, h5m, h5r, hrr5, hrm5, ho5,
    h5test⟩
