module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Main

/-!
# WP-J, part 26a: the prologue of Lemma 4.1, executed

`l41A_exec`: the constants, the table reads, `Gλ` and the whole host (`l41A`), with the
register values the cover loop and the merge tree need, the frame outside band `bL41`, and
the memory below the entry allocator kept.
-/

namespace Chazelle.Core.L41

open Machine Programs Chazelle

@[expose] public section

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 16000000 in
/-- **The prologue on the RAM.** -/
theorem l41A_exec {O : OracleIface} (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    {c : Config} (hw : WordsBounded W c) {A h a L lam : ℕ}
    (hA : c.nreg ALLOC = A) (r0 : c.nreg 160000 = h) (r1 : c.nreg 160001 = a)
    (r2 : c.nreg 160002 = L) (r3 : c.nreg 160003 = lam)
    (hR : Robust A c.nmem fun m' => GradeRaw O P m' h A) (hlΛ : lam ≤ c.nmem h) (h7 : 7 ≤ lam)
    (han : a + L + 1 ≤ P.n) (hL1 : 2 ^ (lam - 1) < L)
    (hbud : A + 20 * lam + 100 ≤ W) :
    ∃ c5 k, Exec P W l41A c c5 k ∧ k ≤ 9 * lam + 70 ∧ 9 ≤ k ∧ WordsBounded W c5 ∧
      c5.nreg ALLOC = A + 7 ∧ HostAt c5.nmem A (Host.whole P.n) ∧
      sameBelow A c5.nmem c.nmem ∧ c5.rreg = c.rreg ∧ c5.rmem = c.rmem ∧
      c5.output = c.output ∧
      (agreesOn r c5 c, (r < 160000 ∨ 170000 ≤ r) → r ≠ ALLOC) ∧
      c5.nreg 160000 = h ∧ c5.nreg 160010 = a ∧ c5.nreg 160011 = a + L ∧
      c5.nreg 160014 = 0 ∧ c5.nreg 160015 = A + 7 ∧ c5.nreg 160020 = c.nmem (h + 3) ∧
      c5.nreg 160021 = c.nmem (h + 1) + 2 ∧ c5.nreg 160022 = c.nmem (h + 2) ∧
      c5.nreg 160024 = 1 ∧ c5.nreg 160026 = lam ∧ c5.nreg 160027 = A ∧
      c5.nreg 160032 = gradeGran lam ∧ c5.nreg 160033 = gradeGran (lam - 1) ∧
      c5.nreg 160080 = 2 ∧ c5.nreg 160081 = 5 ∧ c5.nreg 160082 = 6 ∧ c5.nreg 160083 = 3 ∧
      c5.nreg 160084 = 4 ∧ c5.nreg 160087 = 8 := by
  have_hAl
  have hΛtg := hR.holds.1
  obtain ⟨t0, t1, t2, t3, tS0, tS1, tS1lt, tpow, thalf, tent⟩ := auto tab_lt
  obtain ⟨S, hS⟩ : ∃ S, c.nmem (h + 1) = S := by grind
  obtain ⟨T, hT⟩ : ∃ T, c.nmem (h + 2) = T := by grind
  rw [hS] at tS0 tS1 tS1lt tpow
  rw [hT] at tent
  have hcb := Cost.ceilBeta_le lam
  have hpowl := auto tpow lam
  obtain ⟨e0T, e0O, e0G, e0G'⟩ := auto tent (lam - 1) 0 _ (Nat.succ_pos _)
  have eTl : T + lam - 1 = T + (lam - 1) := by omega
  have hGcap := gradeGran_cap h7
  have hcl : Nat.clog 2 lam ≤ lam := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  clear tent thalf
  -- 1. constants
  obtain ⟨c1, k1, e1, hk1, hw1, q24, q80, q81, q82, q83, q84, q86, q87, q29, fr1, hm1, hrr1⟩ := auto proC_exec (P := P)
  -- 2. the table reads
  obtain ⟨c2, k2, e2, hk2, hw2, p10, p11, p26, p20, p101, p21, p22, p33, p102, p103, p32, p14, fr2,
      hm2, hrr2⟩ :=
    auto proL_exec (P := P) hw1 (h := h) (a := a) (L := L) (lam := lam)
  rw [hm1] at p20; rw [hm1, hS] at p21; rw [hm1] at p22
  rw [hm1, hT, eTl, e0G] at p33
  rw [hm1, hS, tS1, hpowl.2.1, (auto tpow (Cost.ceilBeta lam)).1] at p32
  rw [hm1] at hm2
  have c2_03 : c2.nreg 160003 = lam := by
    grind
  obtain ⟨c3, k3, e3, hk3, hw3, s04, fr3, hm3, hrr3⟩ :=
    auto clogS_exec (P := P)
  -- 4. Gλ
  obtain ⟨c4, k4, e4, hk4, hw4, s32, fr4, hm4, hrr4⟩ :=
    auto mulS_exec (P := P) hw3 (lam := lam) (G2 := 2 ^ Cost.ceilBeta lam)
  rw [show 2 ^ Cost.ceilBeta lam + lam * (Nat.clog 2 lam + 2) = gradeGran lam by
      grind] at s32
  have c41 : agreesOn r c4 c1, ¬ ProRG r → r ≠ 160104 → r ≠ 160105 → r ≠ 160106 → r ≠ 160107 →
      r ≠ 160108 := fun r a1 a2 a3 a4 a5 a6 => by
    unfold ProRG at a1
    rw [auto (show ∀ r, r ≠ 160032 → r ≠ 160106 → r ≠ 160107 → r ≠ 160108 → r ≠ 160104 →
      r ≠ 160105 → r ≠ 160031 → c4.nreg r = c2.nreg r by grind) r]
    exact fr2 r (by unfold ProRG; omega)
  -- 5. the host
  have c4c : agreesOn r c4 c1, 160024 ≤ r → r ≤ 160029 ∨ (160080 ≤ r ∧ r ≤ 160087) → r ≠ 160026 →
      r ≠ 160025 := fun r a1 a2 a3 a4 =>
    auto c41 r (by unfold ProRG; omega)
  obtain ⟨c5, k5, e5, hk5, hw5, h5A, h527, h515, hhost, hm54, fr5, hrr5⟩ :=
    auto proH_exec (P := P) hw4 (show c4.nreg ALLOC = A by
      grind)
  have c52 : keeps c5 c2 [160032, 160106, 160107, 160108, 160104, 160105, 160031, 160027, 160028, 160030, 160015, ALLOC] := fun r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    grind
  have c5c : agreesOn r c5 c1, 160024 ≤ r → r ≤ 160029 ∨ (160080 ≤ r ∧ r ≤ 160087) → r ≠ 160026 →
      r ≠ 160025 → r ≠ 160027 → r ≠ 160028 := fun r a1 a2 a3 a4 a5 a6 => by
    rwd [fr5]; exact auto c4c r
  have p52 : agreesOn r c5 c2, (r = 160010 ∨ r = 160011 ∨ r = 160014 ∨ r = 160020 ∨ r = 160021 ∨
      r = 160022 ∨ r = 160026 ∨ r = 160033) := fun r hr =>
    auto c52 r
  refine ⟨c5, k1 + (k2 + (k3 + (k4 + k5))), e1 ;; e2 ;; e3 ;; e4 ;; e5, by omega,
    by omega, hw5, h5A, hhost, fun x hx => by rw [hm54 x (Or.inl hx), hm4, hm3, hm2],
    by grind, by grind,
    by grind, fun r hr hra => ?_, ?_, by rw [auto p52]; omega,
    by rw [auto p52]; omega, by rw [auto p52]; omega, h515,
    by rw [auto p52]; omega, by rwd [p52, p21, hS],
    by rw [auto p52]; omega,
    by rw [auto c5c]; omega,
    by rw [auto p52]; omega, h527,
    by rw [auto fr5]; omega,
    by rw [auto p52]; omega,
    by rw [auto c5c]; omega,
    by rw [auto c5c]; omega,
    by rw [auto c5c]; omega,
    by rw [auto c5c]; omega,
    by rw [auto c5c]; omega,
    by rw [auto c5c]; omega⟩
  · rwd [fr5,
      auto c41 r (by unfold ProRG; omega)]
    grind
  · rw [auto c52,
      fr2 _ (by unfold ProRG; decide), auto fr1]
    omega
