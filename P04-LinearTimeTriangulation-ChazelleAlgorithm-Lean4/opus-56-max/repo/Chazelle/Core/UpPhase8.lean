module

public import Chazelle.Auto
public import Chazelle.Core.UpPhase7

/-!
# WP-J up phase, part 8: the normal form of a chain

`nfU`: grade `g < 7`: brute force; `2^(g-1) < len`: Lemma 4.1; otherwise (a short last chain of
grade `g ≥ 7`): coarsen the child's normal form (the entry `2i` of the row of grade `g - 1`).
One exec lemma per case (`nfU_brute`, `nfU_l41`, `nfU_gran`).

Constants: `170037 = 7`; `170019 = 2^(g-1)`.
-/

namespace Chazelle.Core.Up

open Machine Machine.Stmt Programs Chazelle

@[expose] public section

variable {r κB s len γ g κL h MD B F γ0 hp R q : ℕ} {sB sL sG : Stmt} {c : Config}

/-- The child's NF, then coarsening. -/
def granU (sG : Stmt) : Stmt := block [.addN 170034 170014 170035,
  .addN 170034 170034 170020, .loadN 170031 170034] ;; granCall sG

/-- **The normal form of chain `(g, i)`.** -/
def nfU (sB sL sG : Stmt) : Stmt :=
  .ifLtN 170007 170037 (bruteCall sB) (.ifLtN 170019 170017 (l41Call sL) (granU sG))

/-- The bands written by the three packages. -/
def pkgBands : Finset ℕ := bruteBands ∪ l41Bands

attribute [grind =] pkgBands

theorem not_gran_of (h : bandOf r ∉ pkgBands) : bandOf r ∉ granBands := by grind

section proofs

variable {P : Polygon} {W : ℕ}

/-- **Grades below `7`: brute force.** -/
theorem nfU_brute
    (hB : BruteOn sB κB)
    (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hw : WordsBounded W c)
 (h07 : c.nreg 170007 = g) (h37 : c.nreg 170037 = 7) (hg : g < 7)
    (h16 : c.nreg 170016 = s) (h17 : c.nreg 170017 = len)
    (h11 : c.nreg 170011 = γ) (hl : 1 ≤ len) (hsl : s + len + 1 ≤ P.n) (hγ : 1 ≤ γ)
    (hlγ : len = 1 ∨ 2 ≤ γ) (hbud : c.nreg ALLOC + κB * (len + 1) ^ 3 ≤ W) :
    ∃ c' k, Exec P W (nfU sB sL sG) c c' k ∧ k ≤ κB * (len + 1) ^ 3 + 5 ∧
      WordsBounded W c' ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k ∧
      (∃ C : Chain, ∃ N, C.P = P.sheared ∧ C.s = s ∧ C.m = len ∧
        NFWithin c'.nmem (c'.nreg 170031) (c'.nreg ALLOC) N ∧
        IsCanonicalNF C.model P.sheared N γ 4) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output ∧
      (agreesOn r c' c, bandOf r ∉ pkgBands → ¬ MdRG r → r ≠ 170031 → r ≠ 170034 → r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ pkgBands → c'.rreg r = c.rreg r) := by
  obtain ⟨c', k, e, hk, hw', a1, a2, hpost, m1, m2, o, fr⟩ :=
    auto bruteCall_exec
  exact ⟨c', k + 1, auto .ifLtN_true, by omega, hw', a1, by omega,
    hpost, m1, m2, o, by grind⟩

/-- **Full chains of grade `≥ 7`: Lemma 4.1.** -/
theorem nfU_l41 {O : OracleIface}
    (hL : Lemma41On O sL κL)
    (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hw : WordsBounded W c)
 (h07 : c.nreg 170007 = g) (h37 : c.nreg 170037 = 7) (h7 : 7 ≤ g)
    (h19 : c.nreg 170019 = 2 ^ (g - 1)) (h05 : c.nreg 170005 = h) (h16 : c.nreg 170016 = s)
    (h17 : c.nreg 170017 = len)
    (hX : O.gradeCtx.holds P c.nmem h (c.nreg ALLOC)) (hgΛ : g ≤ c.nmem h)
    (hsl : s + len + 1 ≤ P.n) (hl1 : 2 ^ (g - 1) < len) (hl2 : len ≤ 2 ^ g)
    (hbud : c.nreg ALLOC + κL * (lemma41Nat g + 1) ≤ W) :
    ∃ c' k, Exec P W (nfU sB sL sG) c c' k ∧ k ≤ κL * (lemma41Nat g + 1) + 8 ∧
      WordsBounded W c' ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k ∧
      (∃ C : Chain, ∃ N, C.P = P.sheared ∧ C.s = s ∧ C.m = len ∧
        NFWithin c'.nmem (c'.nreg 170031) (c'.nreg ALLOC) N ∧
        IsCanonicalNF C.model P.sheared N (gradeGran g) 4) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output ∧
      (agreesOn r c' c, bandOf r ∉ pkgBands → ¬ MdRG r → r ≠ 170031 → r ≠ 170034 → r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ pkgBands → c'.rreg r = c.rreg r) := by
  obtain ⟨c', k, e, hk, hw', a1, a2, hpost, m1, m2, o, fr⟩ :=
    auto l41Call_exec
  exact ⟨c', k + 1 + 2, auto .ifLtN_false _
      (auto .ifLtN_true), by omega, hw', a1, by omega,
    hpost, m1, m2, o, by grind,
    by grind⟩

/-- **Short chains of grade `≥ 7`: coarsen the child's normal form.** The child's NF pointer is
the word `R + q + 1` of the row of grade `g - 1` (`R` in `170014`, `q = 6i` in `170035`). -/
theorem nfU_gran {κG : ℕ → ℕ}
    (hGr : GranularizeOn sG κG)
    (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hw : WordsBounded W c)
 {C : Chain} {N : NF}
    (h07 : c.nreg 170007 = g) (h37 : c.nreg 170037 = 7) (h7 : 7 ≤ g)
    (h19 : c.nreg 170019 = 2 ^ (g - 1)) (h17 : c.nreg 170017 = len) (hl : len ≤ 2 ^ (g - 1))
    (h14 : c.nreg 170014 = R) (h35 : c.nreg 170035 = q) (hRW : R + q + 1 < W)
    (hF : c.nmem (R + q + 1) = F)
    (hA : c.nreg ALLOC = MD) (h30 : c.nreg 170030 = B)
    (h11 : c.nreg 170011 = γ) (h20 : c.nreg 170020 = 1) (h25 : c.nreg 170025 = 4)
    (h26 : c.nreg 170026 = 6) (h29 : c.nreg 170029 = 0)
    (hd : ChainDescAt c.nmem B P.sheared (Host.whole P.n) C) (hBh : c.nmem B = hp)
    (hB5 : B + 5 ≤ MD) (hhp : hp + 7 ≤ MD) (hCP : C.P = P.sheared) (hCn : C.s + C.m + 1 ≤ P.n)
    (hNW : NFWithin c.nmem F MD N) (hc : IsCanonicalNF C.model P.sheared N γ0 4)
    (hγ : γ0 ≤ γ)
    (hbud : MD + 6 + κG 4 * (c.nmem F * (Nat.clog 2 (c.nmem F) + 1) + 1) ≤ W) :
    ∃ c' k, Exec P W (nfU sB sL sG) c c' k ∧
      k ≤ κG 4 * (c.nmem F * (Nat.clog 2 (c.nmem F) + 1) + 1) + 37 ∧
      WordsBounded W c' ∧ MD ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ MD + k ∧
      (∃ N', NFWithin c'.nmem (c'.nreg 170031) (c'.nreg ALLOC) N' ∧
        IsCanonicalNF C.model P.sheared N' γ 4) ∧
      sameBelow MD c'.nmem c.nmem ∧
      sameBelow MD c'.rmem c.rmem ∧ c'.output = c.output ∧
      (agreesOn r c' c, bandOf r ∉ pkgBands → ¬ MdRG r → r ≠ 170031 → r ≠ 170034 → r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ pkgBands → c'.rreg r = c.rreg r) := by
  obtain ⟨c1, k1, e1, hk1, hw1, l34, l31, fr1, hm1, hrr1⟩ : runsEq P W (block [.addN 170034 170014 170035, .addN 170034 170034 170020, .loadN 170031 170034]) c 3 c1,
    WordsBounded W c1 ∧ c1.nreg 170034 = R + q + 1 ∧
      c1.nreg 170031 = F ∧ keeps c1 c [170034, 170031] ∧
      c1.nmem = c.nmem ∧ sameRest c1 c := by
    exec_block
    all_goals grind
  obtain ⟨c', k, e, hk, hw', a1, a2, hpost, m1, m2, o, fr, frr⟩ :=
    auto granCall_exec hGr hG hWh hw1
      _
      _ l31
      _
      _
      _
      _
      _
      (by rwa [hm1]) _ hB5 hhp hCP hCn
      _ hc hγ
  rw [hm1] at hk
  refine ⟨c', (k1 + k) + 2 + 2, auto .ifLtN_false _
      (auto .ifLtN_false _ (e1 ;; e)), by omega, hw', a1, by omega,
    hpost, by grind, by grind, by grind,
    fun r h1 h2 h3 h4 h5 => ?_, by grind⟩
  rw [auto fr r (not_gran_of h1), fr1 r h4 h3]
