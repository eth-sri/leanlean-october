module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.UpPhase4

/-!
# WP-J up phase, part 5: calling Lemma 4.1 and the oracle preprocessing

`l41Call_exec` and `prepCall_exec`: the contracts `Lemma41Spec O` and `O.Valid` (preprocessing)
read back in the up phase's registers.
-/

namespace Chazelle.Core.Up

open Machine Machine.Stmt Programs Chazelle

@[expose] public section

section proofs

variable {O : OracleIface} {κL h s len g B F γ : ℕ} {c : Config}

variable {P : Polygon} {W : ℕ}

/-- **Lemma 4.1, called from the up phase.** -/
theorem l41Call_exec {sL : Stmt}
    (hL : Lemma41On O sL κL)
    (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hw : WordsBounded W c)
 (h05 : c.nreg 170005 = h) (h16 : c.nreg 170016 = s)
    (h17 : c.nreg 170017 = len) (h07 : c.nreg 170007 = g)
    (hX : O.gradeCtx.holds P c.nmem h (c.nreg ALLOC)) (hgΛ : g ≤ c.nmem h) (h7 : 7 ≤ g)
    (hsl : s + len + 1 ≤ P.n) (hl1 : 2 ^ (g - 1) < len) (hl2 : len ≤ 2 ^ g)
    (hbud : c.nreg ALLOC + κL * (lemma41Nat g + 1) ≤ W) :
    ∃ c' k, Exec P W (l41Call sL) c c' k ∧ k ≤ κL * (lemma41Nat g + 1) + 5 ∧
      WordsBounded W c' ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k ∧
      (∃ C : Chain, ∃ N, C.P = P.sheared ∧ C.s = s ∧ C.m = len ∧
        NFWithin c'.nmem (c'.nreg 170031) (c'.nreg ALLOC) N ∧
        IsCanonicalNF C.model P.sheared N (gradeGran g) 4) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output ∧
      (agreesOn r c' c, bandOf r ∉ l41Bands → r ≠ 170031 → r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ l41Bands → c'.rreg r = c.rreg r) := by
  have_hAl
  obtain ⟨c1, k1, e1, hk1, hw1, i0, i1, i2, i3, fr1, hm1⟩ : runsEq P W (block [.copyN 160000 170005, .copyN 160001 170016, .copyN 160002 170017,
        .copyN 160003 170007]) c 4 c1,
    WordsBounded W c1 ∧ c1.nreg 160000 = h ∧ c1.nreg 160001 = s ∧
      c1.nreg 160002 = len ∧ c1.nreg 160003 = g ∧
      keeps c1 c [160000, 160001, 160002, 160003] ∧
      c1.nmem = c.nmem ∧ sameRest c1 c := by
    exec_block
    grind
  have hA1 : c1.nreg ALLOC = c.nreg ALLOC := auto fr1
  obtain ⟨c2, k2, e2, hk2, ⟨C, N, hCP, hCs, hCm, hNW, hc⟩, fr2⟩ :=
    hL P W c1 hw1 ⟨hG, hWh, by
      grind [rd],
      by show c1.nreg 160003 ≤ c1.nmem (c1.nreg 160000); grind,
      by show lemma41Start ≤ c1.nreg 160003; grind,
      by show c1.nreg 160001 + c1.nreg 160002 + 1 ≤ P.n; omega,
      by show 2 ^ (c1.nreg 160003 - 1) < c1.nreg 160002; grind,
      by show c1.nreg 160002 ≤ 2 ^ c1.nreg 160003; grind⟩
      (by show c1.nreg ALLOC + κL * (lemma41Nat (c1.nreg 160003) + 1) ≤ W
          grind)
  replace hk2 : k2 ≤ κL * (lemma41Nat (c1.nreg 160003) + 1) := hk2
  rw [i3] at hk2
  obtain ⟨fr2r, fr2rr⟩ := fr2
  have hw2 := e2.wb_right
  obtain ⟨c3, k3, e3, hk3, hw3, o31, fr3, hm3, hrr3⟩ : runsEq P W (block [.copyN 170031 160004]) c2 1 c3,
    WordsBounded W c3 ∧
      c3.nreg 170031 = c2.nreg 160004 ∧ keeps c3 c2 [170031] ∧
      c3.nmem = c2.nmem ∧ sameRest c3 c2 := by
    exec_block
    grind
  have hA3 : c3.nreg ALLOC = c2.nreg ALLOC := by grind
  refine ⟨c3, k1 + (k2 + k3), e1 ;; e2 ;; e3, by omega, hw3, by omega,
    by omega, ⟨C, N, hCP, by rwa [hCs], by rwa [hCm],
      by rwa [o31, hm3, hA3], by rwa [← i3]⟩,
    by grind,
    by grind,
    by grind, fun r h1 h2 h3 => ?_, by grind⟩
  rw [fr3 r h2, fr2r r h1 h3, auto fr1 r]

/-- **The oracle preprocessing, called from the up phase.** -/
theorem prepCall_exec (hV : O.Valid) (hG : P.GoodEnv)
    (hWh : hostWords P.n ≤ W) (hw : WordsBounded W c) {H : Host}
    {C : Chain} {N : NF} (h30 : c.nreg 170030 = B) (h31 : c.nreg 170031 = F)
    (h11 : c.nreg 170011 = γ) (hwf : ChainWF P (c.nreg ALLOC) c.nmem B)
    (hd : ChainDescAt c.nmem B P.sheared H C) (hCP : C.P = P.sheared)
    (hNW : NFWithin c.nmem F (c.nreg ALLOC) N) (hc : IsCanonicalNF C.model P.sheared N γ 4)
    (hbud : c.nreg ALLOC + O.κ * (c.nmem F * (Nat.clog 2 (c.nmem (B + 2)) + 1) + 1) ≤ W) :
    ∃ c' k, Exec P W (prepCall O.prep) c c' k ∧
      k ≤ O.κ * (c.nmem F * (Nat.clog 2 (c.nmem (B + 2)) + 1) + 1) + 4 ∧
      WordsBounded W c' ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k ∧
      c.nreg ALLOC ≤ c'.nreg 170032 ∧ c'.nreg 170032 + 3 ≤ c'.nreg ALLOC ∧
      c'.nmem (c'.nreg 170032) = B ∧ c'.nmem (c'.nreg 170032 + 1) = F ∧
      c'.nmem (c'.nreg 170032 + 2) = γ ∧
      (∀ m', (sameBelow (c'.nreg ALLOC) m' c'.nmem) → O.At P m' (c'.nreg 170032)) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands ∪ {bOPrep} → r ≠ 170032 → r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ oracleBands ∪ {bOPrep} → c'.rreg r = c.rreg r) := by
  have_hAl
  obtain ⟨hVb, hVp, -⟩ := hV
  obtain ⟨c1, k1, e1, hk1, hw1, i0, i1, i2, fr1, hm1, hrr1⟩ : runsEq P W (block [.copyN 110000 170030, .copyN 110001 170031, .copyN 110002 170011]) c 3 c1,
    WordsBounded W c1 ∧ c1.nreg 110000 = B ∧ c1.nreg 110001 = F ∧
      c1.nreg 110002 = γ ∧ keeps c1 c [110000, 110001, 110002] ∧
      c1.nmem = c.nmem ∧ sameRest c1 c := by
    exec_block
    grind
  have hA1 : c1.nreg ALLOC = c.nreg ALLOC := auto fr1
  have hwf1 : ChainWF P (c1.nreg ALLOC) c1.nmem (rd c1 bOPrep 0) := by
    show ChainWF P (c1.nreg ALLOC) c1.nmem (c1.nreg 110000)
    grind
  have hd1 : ChainDescAt c1.nmem (rd c1 bOPrep 0) P.sheared H C := by
    show ChainDescAt c1.nmem (c1.nreg 110000) P.sheared H C
    rwa [i0, hm1]
  have hN1 : NFWithin c1.nmem (rd c1 bOPrep 1) (c1.nreg ALLOC) N := by
    show NFWithin c1.nmem (c1.nreg 110001) (c1.nreg ALLOC) N
    grind
  have hc1 : IsCanonicalNF C.model P.sheared N (rd c1 bOPrep 2) 4 := by
    show IsCanonicalNF C.model P.sheared N (c1.nreg 110002) 4
    grind
  obtain ⟨c2, k2, e2, hk2, ⟨q0, q0', q1, q2, q3, q4⟩, fr2⟩ :=
    auto hVp P W c1 hw1 _
      (by grind [rd])
  replace hk2 : k2 ≤ O.κ * (c1.nmem (c1.nreg 110001) *
    (Nat.clog 2 (c1.nmem (c1.nreg 110000 + 2)) + 1) + 1) := hk2
  rw [i0, i1, hm1] at hk2
  obtain ⟨fr2r, fr2rr⟩ := fr2
  have hw2 := e2.wb_right
  obtain ⟨c3, k3, e3, hk3, hw3, o32, fr3, hm3, hrr3⟩ : runsEq P W (block [.copyN 170032 110003]) c2 1 c3,
    WordsBounded W c3 ∧
      c3.nreg 170032 = c2.nreg 110003 ∧ keeps c3 c2 [170032] ∧
      c3.nmem = c2.nmem ∧ sameRest c3 c2 := by
    exec_block
    grind
  have hA3 : c3.nreg ALLOC = c2.nreg ALLOC := by grind
  refine ⟨c3, k1 + (k2 + k3), e1 ;; e2 ;; e3, by omega, hw3, by omega,
    by omega, by rwa [o32, ← hA1], by rwa [o32, hA3],
    by rw [o32, hm3]; exact q1.trans i0, by rw [o32, hm3]; exact q2.trans i1,
    by rw [o32, hm3]; exact q3.trans i2,
    fun m' hm' => by rw [o32]; exact auto q4 m',
    by grind,
    by grind,
    by grind, fun r h1 h2 h3 => ?_,
    by grind⟩
  rw [fr3 r h2, fr2r r ((show ∀ r, bandOf r ∉ oracleBands ∪ {bOPrep} → bandOf r ∉ O.bands by grind) r h1) h3, auto fr1 r]
