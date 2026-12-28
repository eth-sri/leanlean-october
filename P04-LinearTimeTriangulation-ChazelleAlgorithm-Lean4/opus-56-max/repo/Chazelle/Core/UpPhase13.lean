module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.UpPhase12

/-!
# WP-J up phase, part 13: one chain

`chainS = lenS; descU; nfU; prepCall; cellB` and `chainS_exec`: from the chain-loop invariant
`ChainMem` for chain `i` to the invariant for chain `i + 1`, at cost `stepB g`.
-/

namespace Chazelle.Core.Up

open Machine Programs Chazelle Chazelle.Core.L41

@[expose] public section

variable {κB κL hp h g i R x A : ℕ}

/-- **One chain of the current grade.** -/
def chainS (sB sL sG sP : Stmt) : Stmt :=
  lenS ;; descU ;; nfU sB sL sG ;; prepCall sP ;; cellB

/-- A bound on the chord count of a normal form of grade `g`. -/
noncomputable def NB (g : ℕ) : ℕ := l23c 4 * (2 ^ (g + 1) + 8) / (gradeGran g + 1)

attribute [grind =] NB

/-- **The cost bound of one chain of grade `g`.** -/
noncomputable def stepB (κB κL : ℕ) (κG : ℕ → ℕ) (κO g : ℕ) : ℕ :=
  nfB κB κL κG g + κO * (NB g * (g + 1) + 1) + 1924

/-- **The memory invariant of the chain loop**: the grade record at `h` (grade `g` in progress,
the row of grade `g - 1` at `R`) and the cells of chains `< i`. -/
def ChainMem (O : OracleIface) (P : Polygon) (m : ℕ → ℕ) (h hp g R x i A : ℕ) : Prop :=
  UpTab O P m h hp A ∧ m h = g ∧ (1 ≤ g → m (m (h + 2) + (g - 1)) = R) ∧
    Cells O P m A hp g x i

section proofs

variable {O : OracleIface} {P : Polygon} {W : ℕ}

set_option maxHeartbeats 64000000 in
/-- **One chain.** -/
theorem chainS_exec {sB sL sG : Stmt} {κG : ℕ → ℕ}
    (hB : BruteOn sB κB)
    (hL : Lemma41On O sL κL)
    (hGr : GranularizeOn sG κG)
    (hV : O.Valid) (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hn : 2 ≤ P.n) {c : Config}
    (hw : WordsBounded W c)
    (hu : URegs c P.n hp h g (gradeCount P.n g) (gradeGran g) (gradeCount P.n (g - 1)) R)
    (hA : c.nreg ALLOC = A) (h15 : c.nreg 170015 = i) (h16 : c.nreg 170016 = gradeStart g i)
    (h18 : c.nreg 170018 = x) (h35 : c.nreg 170035 = 6 * i) (h36 : c.nreg 170036 = 2 * i + 1)
    (hi : i < gradeCount P.n g) (h2g : 2 ^ g ≤ 2 * P.n)
    (hM : Robust A c.nmem fun m => ChainMem O P m h hp g R x i A)
    (hW : A + stepB κB κL κG O.κ g + 6 ≤ W) :
    ∃ c' k, Exec P W (chainS sB sL sG O.prep) c c' k ∧ k ≤ stepB κB κL κG O.κ g ∧
      WordsBounded W c' ∧ A ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ A + k ∧
      URegs c' P.n hp h g (gradeCount P.n g) (gradeGran g) (gradeCount P.n (g - 1)) R ∧
      c'.nreg 170015 = i + 1 ∧ c'.nreg 170016 = gradeStart g (i + 1) ∧
      c'.nreg 170035 = 6 * (i + 1) ∧ c'.nreg 170036 = 2 * (i + 1) + 1 ∧
      Robust (c'.nreg ALLOC) c'.nmem
        (fun m => ChainMem O P m h hp g R (c'.nreg 170018) (i + 1) (c'.nreg ALLOC)) ∧
      sameBelow A c'.nmem c.nmem ∧ sameBelow A c'.rmem c.rmem ∧
      c'.output = c.output ∧
      (agreesOn r c' c, Kept r → r ≠ 170015 → r ≠ 170016 → r ≠ 170017 → r ≠ 170018 → r ≠ 170035 →
        r ≠ 170036) ∧
      (∀ r, OutB (bandOf r) → c'.rreg r = c.rreg r) := by
  have_hAl
  have_hWn_2
  have hfit := gradeLen_fit hn hi
  have hl2 := gradeLen_le P.n g i
  have hcnt : gradeCount P.n g ≤ P.n := by
    unfold gradeCount; have := Nat.div_le_self (P.n - 2) (2 ^ g); omega
  unfold stepB at hW
  obtain ⟨hT0, -⟩ := hM.holds
  obtain ⟨-, -, -, hH, hhp, -⟩ := hT0
  -- `lenS`
  obtain ⟨c1, k1, e1, hk1, hw1, l17, fr1, hm1, hrr1, hrm1, ho1⟩ :=
    lenS_exec (P := P) hw hu.r28 h16 hu.r10
  have hu1 := hu.of_frame fun r hr => auto fr1 r
  have hA1 : c1.nreg ALLOC = A := by rw [auto fr1]; omega
  have hM1 : Robust A c1.nmem fun m => ChainMem O P m h hp g R x i A := by grind
  obtain ⟨c2, k2, e2, hk2, hw2, a21, a22, d5, dh, hdesc, hm2, fr2, frr2, hrm2, ho2⟩ :=
    auto descU_exec hG hWn hn hw1 hu1 hA1 _
      _
      _ hi hM1.holds.1 hM1.holds.2.1
      hM1.holds.2.2.1
  obtain ⟨d, hd⟩ : ∃ d, c2.nreg 170030 = d := by grind
  rw [hd] at d5 dh hdesc
  have hu2 := hu1.of_kept fr2
  obtain ⟨c3, k3, e3, hk3, hw3, a31, a32, hnf, m31, m32, o3, fr3, frr3⟩ :=
    auto nfU_exec hB hL hGr hG hWh hn hw2 hu2 rfl
      _
      _
      _ hi (robust_of (hM.transport (by grind)) a21 fun m' h' => ⟨h'.1.mono a21, h'.2.1, h'.2.2.1⟩)
  obtain ⟨f, hf⟩ : ∃ f, c3.nreg 170031 = f := by grind
  rw [hf] at hnf
  have hu3 := hu2.of_kept fun r hr => fr3 r (Or.inl hr)
  let C0 := gChain P g i hn hi
  obtain ⟨N, hNW, hc⟩ := hnf C0 rfl rfl rfl
  have h30' : c3.nreg 170030 = d := by grind
  have hd3 :=
    auto chainDescAt_agree (hdesc C0 rfl rfl rfl)
  have dh3 : c3.nmem d = hp := by grind
  have hcnt3 := nChords_mul_le ((shearInvariance P.epsOf P).1 hG.1) hc
  have hlog : Nat.clog 2 (c3.nmem (d + 2)) ≤ g := by
    rw [hd3.2.2.2.1]; exact Nat.clog_le_of_le_pow hl2
  have hpc : O.κ * (c3.nmem f * (Nat.clog 2 (c3.nmem (d + 2)) + 1) + 1) ≤
      O.κ * (NB g * (g + 1) + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (auto Nat.mul_le_mul (by
      rw [hNW.holds.1]
      unfold NB
      rwd [Nat.le_div_iff_mul_le]
      grind [NF.nChords, gChain])) 1)
  -- `prepCall`
  obtain ⟨c4, k4, e4, hk4, hw4, a41, a42, o1, o2, t0, t1, t2, hAt, m41, m42, o4, fr4, frr4⟩ :=
    auto prepCall_exec hV hG hWh hw3 h30' hf hu3.r11 (auto chainWF_of_node _ ⟨hd3, rfl, dh3, by omega, by omega, hfit, N, hNW, hc⟩ (auto L41.hostAt_agree (A := A) hH rfl)) hd3 rfl
  obtain ⟨o, hoo⟩ : ∃ o, c4.nreg 170032 = o := by grind
  rw [hoo] at o1 o2 t0 t1 t2 hAt
  have kk4 : agreesOn r c4 c3, Kept r := fun r hr =>
    fr4 r (hr.not_mem (by decide) (by decide) (by decide)) (by have := hr.range; omega)
      hr.ne_alloc
  have hu4 := hu3.of_kept kk4
  obtain ⟨c5, k5, e5, hk5, hw5, A5e, x5, i5, s5, q5, t5, w0, w1, w2, w3, mw, fr5, hrr5, hrm5,
      ho5⟩ :=
    cellB_exec (P := P) (d := d) (f := f) (o := o) (x := x) (i := i) (s := gradeStart g i)
      (q := 6 * i) (t := 2 * i + 1) hw4 rfl
      (by rw [auto fr4 170030]; omega)
      (by rw [auto fr4 170031]; omega) hoo
      (by grind) (by grind)
      (by grind) hu4.r10 (by grind)
      (by grind) hu4.r20 hu4.r21 hu4.r25 hu4.r26
      (by omega) (by omega) (by grind) (by grind) (by grind)
  have mc5 : sameBelow A c5.nmem c.nmem := by grind
  refine ⟨c5, k1 + (k2 + (k3 + (k4 + k5))), e1 ;; e2 ;; e3 ;; e4 ;; e5,
    by unfold stepB; omega, hw5, by omega, by omega,
    hu4.of_frame fun r hr => auto fr5 r,
    i5, by grind, by omega, by omega, ?_, mc5,
    fun a ha => by rwd [hrm5, m42, m32, hrm2, hrm1], by
      grind, fun r hr a1 a2 a3 a4 a5 a6 => ?_, fun r hr => by
      rw [hrr5, frr4 r (hr.not_mem (by decide)), frr3 r hr, frr2 r hr, hrr1]⟩
  · rw [x5, A5e]
    intro m hm
    have hm3 : sameBelow (c3.nreg ALLOC) m c3.nmem := fun a ha =>
      (auto hm a).trans ((show ∀ a, a < c3.nreg ALLOC → c5.nmem a = c3.nmem a by grind) a ha)
    obtain ⟨hT, hmh, hR, hCl⟩ := hM m fun a ha => (auto hm a).trans (mc5 a ha)
    refine ⟨auto hT.mono, hmh, hR, ?_⟩
    show _ ∧ _ ∧ _
    rw [(hm _ (by omega)).trans w0, (hm _ (by omega)).trans w1, (hm _ (by omega)).trans w2, (hm _ (by omega)).trans w3]
    refine ⟨by omega, ⟨fun C a b f' => ?_, auto hAt m, by grind,
      by grind,
      by grind⟩,
      auto hCl.mono⟩
    have : C0 = C := chain_eq a.symm b.symm f'.symm
    subst this
    exact ⟨auto chainDescAt_agree, rfl,
      by grind, by omega, by omega, hfit, N,
      fun m'' hm'' => hNW m'' fun a ha => (auto hm'' a).trans (hm3 a ha), hc⟩
  · rw [fr5 r (by have := hr.range; omega) a4 a1 a2 a5 a6 hr.ne_alloc, kk4 r hr, fr3 r (Or.inl hr), fr2 r hr,
      fr1 r a3 (by have := hr.range; omega)]
