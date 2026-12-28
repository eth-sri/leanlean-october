module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.UpPhase1
public import Chazelle.Core.BruteRam3

/-!
# WP-J up phase, part 2: the descriptor of a grade-0 chain

`desc0S`: for the edge `v_s v_{s+1}` of `Q` (register `170016 = s`), write at the allocator the
descriptor `[host, s, 1, top, bit]`: the top index by one height test (`kbit`), the orientation
bit by WP-K's `bitS` (`desc0S_exec`).

Registers: `170004` the host, `170001` `n`, `170016` `s`, `170050 … 170060` scratch
(`170060` the descriptor address); constants `170020 = 1`, `170023 = 5`.
-/

namespace Chazelle.Core.Up

open Machine Machine.Stmt Programs Chazelle Chazelle.Core.L41 SweepPrim WalkKey Chazelle.Core.Brute

@[expose] public section

variable {c : Config} {s TD hp t b : ℕ}

/-- The top index of a one-edge chain. -/
theorem topIdx_one {C : Chain} (h1 : C.m = 1) :
    C.topIdx = if (C.vertex 0).2 < (C.vertex 1).2 then 1 else 0 := by
  have ht := C.topIdx_le
  have hspec := C.topIdx_spec.2
  split_ifs with h
  · grind
  · have := auto C.topIdx_min (j := 0)
    omega

/-- The points of the height test. -/
def d0PtsB : Stmt := block [.constN 170050 0, .copyN 170051 170016, .constN 170053 0,
  .addN 170054 170016 170020, .constN 170056 0, .constN 170057 0]

/-- The registers of `bitS`. -/
def d0BitB : Stmt := block [.copyN 180000 170016, .copyN 180010 170001, .constN 180011 1,
  .copyN 180013 170059, .constN 180028 0]

/-- The descriptor words. -/
def d0StoreB : Stmt := block [.copyN 170060 9999, .addN 9999 9999 170023,
  .storeN 170060 170004, .addN 170058 170060 170020, .storeN 170058 170016,
  .addN 170058 170058 170020, .storeN 170058 170020, .addN 170058 170058 170020,
  .storeN 170058 170059, .addN 170058 170058 170020, .storeN 170058 180014]

/-- **The descriptor of a grade-0 chain.** -/
def desc0S : Stmt := d0PtsB ;; kbit 170050 170053 170056 1 170059 ;;
  d0BitB ;; bitS ;; d0StoreB

/-- The registers of band `bUp` written by `desc0S`. -/
def D0RG (r : ℕ) : Prop := 170050 ≤ r ∧ r ≤ 170060

attribute [grind =] D0RG

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c)
include hw

theorem d0PtsB_exec
    (h16 : c.nreg 170016 = s) (h20 : c.nreg 170020 = 1) (hW : s + 1 ≤ W) :
    runsEq P W d0PtsB c 6 c', WordsBounded W c' ∧
      c'.SymPtIn 170050 (.vtx s) ∧ c'.SymPtIn 170053 (.vtx (s + 1)) ∧
      c'.SymPtIn 170056 (.vtx 0) ∧
      (agreesOn r c' c, ¬ D0RG r) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals grind [Config.SymPtIn]

theorem d0BitB_exec (hW : 1 ≤ W) :
    runsEq P W d0BitB c 5 c', WordsBounded W c' ∧
      c'.nreg 180000 = c.nreg 170016 ∧ c'.nreg 180010 = c.nreg 170001 ∧ c'.nreg 180011 = 1 ∧
      c'.nreg 180013 = c.nreg 170059 ∧ c'.nreg 180028 = 0 ∧
      keeps c' c [180000, 180010, 180011, 180013, 180028] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals grind [WordsBounded]

theorem d0StoreB_exec
    (hA : c.nreg ALLOC = TD) (h04 : c.nreg 170004 = hp) (h16 : c.nreg 170016 = s)
    (h59 : c.nreg 170059 = t) (h14 : c.nreg 180014 = b) (h20 : c.nreg 170020 = 1)
    (h23 : c.nreg 170023 = 5) (hW : TD + 5 ≤ W) :
    runsEq P W d0StoreB c 11 c', WordsBounded W c' ∧
      c'.nreg ALLOC = TD + 5 ∧ c'.nreg 170060 = TD ∧
      c'.nmem TD = hp ∧ c'.nmem (TD + 1) = s ∧ c'.nmem (TD + 2) = 1 ∧ c'.nmem (TD + 3) = t ∧
      c'.nmem (TD + 4) = b ∧ (∀ a, (a < TD ∨ TD + 5 ≤ a) → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, ¬ D0RG r → r ≠ ALLOC) ∧
      sameRest c' c := by
  rw_ALLOC
  exec_block
  all_goals try (config_simp; (try simp only [hA, h20, h23]); omega)
  refine ⟨rfl, ‹_›, by grind, by grind, by grind, ?_, ?_, ?_, ?_, by grind, by grind, rfl, rfl, rfl⟩
  all_goals grind

end

set_option maxHeartbeats 16000000 in
/-- **The descriptor of a grade-0 chain on the RAM.** -/
theorem desc0S_exec (hG : P.GoodEnv) (hWn : P.n + 3 ≤ W) (hw : WordsBounded W c)
 (hA : c.nreg ALLOC = TD) (h04 : c.nreg 170004 = hp) (h16 : c.nreg 170016 = s)
    (h01 : c.nreg 170001 = P.n) (h20 : c.nreg 170020 = 1) (h23 : c.nreg 170023 = 5)
    (hs : s + 2 ≤ P.n) (hW : TD + 5 ≤ W) (hW8 : 8 ≤ W) :
    runs P W desc0S c 1900 c', WordsBounded W c' ∧
      c'.nreg ALLOC = TD + 5 ∧ c'.nreg 170060 = TD ∧ c'.nmem TD = hp ∧
      (∀ C : Chain, C.P = P.sheared → C.s = s → C.m = 1 → HostAt c'.nmem hp (Host.whole P.n) →
        ChainDescAt c'.nmem TD P.sheared (Host.whole P.n) C) ∧
      (∀ a, (a < TD ∨ TD + 5 ≤ a) → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, ¬ D0RG r → bandOf r ≠ bBrute → Bk r = false → r ≠ ALLOC) ∧
      (∀ r, Bk r = false → bandOf r ≠ bUp → bandOf r ≠ bBrute → c'.rreg r = c.rreg r) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  have_hQn
  have hn : 1 ≤ P.n := by omega
  -- the points
  obtain ⟨c1, k1, e1, hk1, hw1, p1, p2, p3, fr1⟩ :=
    auto d0PtsB_exec (P := P)
  -- the height test
  obtain ⟨c2, k2, e2, hk2, fb2, hf2⟩ := auto kbit_exec hG hWn c1 hw1 (op := 1) (dst := 170059) _ _
    _ _ _ (sa := .vtx s) (sb := .vtx (s + 1)) (sd := .vtx 0)
    (show s < P.n by omega) (show s + 1 < P.n by omega) (show 0 < P.n by omega) p1 p2 p3
  obtain ⟨fr2⟩ := fb2
  have bk : ∀ r, 160000 ≤ r → Bk r = false := by grind
  -- the bit registers
  obtain ⟨c3, k3, e3, hk3, hw3, b00, b10, b11, b13, b28, fr3⟩ :=
    auto d0BitB_exec (P := P) e2.wb_right
  -- the bit
  set t := c2.nreg 170059 with ht
  have hsn : ∀ C : Chain, C.P = P.sheared → C.s = s → C.m = 1 → C.topIdx = t := by
    intro C hCP hCs hCm
    rw [topIdx_one hCm]
    have e0 : C.vertex 0 = P.sheared.vtx s := by
      unfold Chain.vertex Chain.edgeIdx; rwd [hCP, hQn, hCs, Nat.add_zero,
        Nat.mod_eq_of_lt]
    have e1 : C.vertex 1 = P.sheared.vtx (s + 1) := by
      unfold Chain.vertex Chain.edgeIdx; rwd [hCP, hQn, hCs, Nat.mod_eq_of_lt]
    grind [SignTest, SymPt.eval]
  have c3_00 : c3.nreg 180000 = s := by
    grind
  obtain ⟨C0, hC0P, hC0s⟩ : ∃ C0 : Chain, C0.P = P.sheared ∧ C0.s = s ∧ C0.m = 1 :=
    ⟨⟨P.sheared, s, 1, le_rfl, by omega⟩, rfl, rfl, rfl⟩
  obtain ⟨c4, k4, e4, hk4, fb4, hb4⟩ := auto bitS_exec hG hWn hW8 hC0P
    _ c3
  obtain ⟨fr4⟩ := fb4
  have bb : ∀ r, 160000 ≤ r → r < 170061 → Bbit r = false := by grind
  -- the stores
  obtain ⟨c5, k5, e5, hk5, hw5, h5A, h560, w0, w1⟩ :=
    auto d0StoreB_exec (P := P) e4.wb_right (hp := hp) (s := s) (t := t)
      _
      _ _
      _
      rfl _
      _ hW
  refine ⟨c5, k1 + (k2 + (k3 + (k4 + k5))), e1 ;; e2 ;; e3 ;; e4 ;; e5,
    by omega, hw5, h5A, h560, w0, fun C hCP hCs hCm hH => ?_, by grind,
    fun r h1 h2 h3 h4 => ?_, fun r h1 h2 h3 => ?_, by grind⟩
  · have hC : C = C0 := auto chain_eq
    subst hC
    refine ⟨by grind, ?_, by grind⟩
    rw [hCP]; have := auto L41.poly_whole P.sheared; grind
  all_goals grind
