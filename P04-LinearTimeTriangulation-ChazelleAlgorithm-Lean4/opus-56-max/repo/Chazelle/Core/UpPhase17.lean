module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.UpPhase16

/-!
# WP-J up phase, part 17: the registers of the next grade

`recB_exec` (the new row pointer, the counters and the chain count of the next grade) and
`gamS_exec` (`γ'_{g}` from the setup tables).
-/

namespace Chazelle.Core.Up

open Machine Machine.Stmt Programs Chazelle Chazelle.Core.L41

@[expose] public section

variable {c : Config} {Al T' g R' h' cnt pg D Q g1 S p cb G2 : ℕ}

/-- The registers written by `recB` (besides the allocator). -/
def RecBRG (r : ℕ) : Prop :=
  r = 170055 ∨ r = 170053 ∨ r = 170005 ∨ r = 170012 ∨ r = 170014 ∨ r = 170019 ∨ r = 170010 ∨
    r = 170009 ∨ r = 170008 ∨ r = 170007 ∨ r = 170015 ∨ r = 170016 ∨ r = 170035 ∨ r = 170036

attribute [grind =] RecBRG

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c)
include hw

set_option maxHeartbeats 16000000 in
theorem recB_exec
    (hA : c.nreg ALLOC = Al) (h56 : c.nreg 170056 = T') (h07 : c.nreg 170007 = g)
    (h44 : c.nreg 170044 = R') (h51 : c.nreg 170051 = h') (h08 : c.nreg 170008 = cnt)
    (h10 : c.nreg 170010 = pg) (h03 : c.nreg 170003 = D) (h09 : c.nreg 170009 = Q)
    (h52 : c.nreg 170052 = g1) (h20 : c.nreg 170020 = 1) (hDQ : D + Q < T')
    (hWT : T' + g ≤ W) (hWA : Al + 1 ≤ W) (hWp : pg + pg ≤ W) (hWD : D + Q ≤ W)
    (hWQ : c.nmem (D + Q) + 1 ≤ W) :
    runsEq P W recB c 16 c', WordsBounded W c' ∧
      c'.nmem (T' + g) = R' ∧ c'.nreg ALLOC = Al + 1 ∧ c'.nreg 170005 = h' ∧
      c'.nreg 170012 = cnt ∧ c'.nreg 170014 = R' ∧ c'.nreg 170019 = pg ∧
      c'.nreg 170010 = pg + pg ∧ c'.nreg 170009 = c.nmem (D + Q) ∧
      c'.nreg 170008 = c.nmem (D + Q) + 1 ∧ c'.nreg 170007 = g1 ∧ c'.nreg 170015 = 0 ∧
      c'.nreg 170016 = 0 ∧ c'.nreg 170035 = 0 ∧ c'.nreg 170036 = 1 ∧
      (∀ a, a ≠ T' + g → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, ¬ RecBRG r → r ≠ ALLOC) ∧
      sameRest c' c := by
  obtain ⟨c1, k1, e1, hk1, hw1, w1, A1, i05, i12, i14, i19, i10, i09, i07, i15, i16, i35, i36,
      m1, fr1, hrr1⟩ : runsEq P W recB1 c 15 c1, WordsBounded W c1 ∧
      c1.nmem (T' + g) = R' ∧ c1.nreg ALLOC = Al + 1 ∧ c1.nreg 170005 = h' ∧
      c1.nreg 170012 = cnt ∧ c1.nreg 170014 = R' ∧ c1.nreg 170019 = pg ∧
      c1.nreg 170010 = pg + pg ∧ c1.nreg 170009 = c.nmem (D + Q) ∧ c1.nreg 170007 = g1 ∧
      c1.nreg 170015 = 0 ∧ c1.nreg 170016 = 0 ∧ c1.nreg 170035 = 0 ∧ c1.nreg 170036 = 1 ∧
      (∀ a, a ≠ T' + g → c1.nmem a = c.nmem a) ∧
      (agreesOn r c1 c, ¬ RecBRG r → r ≠ ALLOC) ∧
      sameRest c1 c := by
    rw_ALLOC
    exec_block
    all_goals
      try (config_simp; (try simp only [hA, h56, h07, h44, h51, h08, h10, h03, h09, h52, h20]); omega)
    refine ⟨rfl, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by grind, fun r h1 h2 => ?_, rfl, rfl, rfl⟩
    all_goals try (config_simp <;> (try simp only [hA, h56, h07, h44, h51, h08, h10, h03, h09,
      h52, h20, Machine.upd_apply]) <;> (try split_ifs) <;> first | omega | rfl)
    unfold RecBRG at h1
    simp only
    repeat (rw [auto Machine.upd_other])
  obtain ⟨c2, k2, e2, hk2, hw2, j08, fr2, hm2⟩ : runsEq P W (block [.addN 170008 170009 170020]) c1 1 c2,
    WordsBounded W c2 ∧
      c2.nreg 170008 = c.nmem (D + Q) + 1 ∧ keeps c2 c1 [170008] ∧
      c2.nmem = c1.nmem ∧ sameRest c2 c1 := by
    exec_block
    all_goals grind
  refine ⟨c2, k1 + k2, e1 ;; e2, by omega, hw2, by grind,
    by grind, by grind,
    by grind, by grind,
    by grind, by grind,
    by grind, j08, by grind,
    by grind, by grind,
    by grind, by grind,
    by grind, fun r h1 h2 => ?_, by grind⟩
  rw [fr2 r fun e => h1 (by unfold RecBRG; omega), fr1 r h1 h2]

theorem gamA_exec
    (h00 : c.nreg 170000 = S) (h02 : c.nreg 170002 = p) (h07 : c.nreg 170007 = g1)
    (h21 : c.nreg 170021 = 2) (h25 : c.nreg 170025 = 4)
    (hcb : c.nmem (S + p + 4 + g1) = cb) (hG2 : c.nmem (S + 2 + cb) = G2)
    (hW1 : S + p + 4 + g1 ≤ W) (hW2 : S + 2 + cb ≤ W) (hW8 : 8 ≤ W) :
    runsEq P W gamA c 10 c', WordsBounded W c' ∧
      c'.nreg 160024 = 1 ∧ c'.nreg 160080 = 2 ∧ c'.nreg 160021 = S + 2 ∧
      c'.nreg 160003 = g1 ∧ c'.nreg 160032 = G2 ∧
      keeps c' c [160024, 160080, 160021, 160003, 170053, 170054, 160032] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals try (config_simp; (try simp only [h00, h02, h07, h21, h25, hcb]); omega)
  refine (by grind)
  all_goals grind

/-- **`γ'_{g}`** for the grade in `170007`. -/
theorem gamS_exec
    (h00 : c.nreg 170000 = S) (h02 : c.nreg 170002 = p) (h07 : c.nreg 170007 = g1)
    (h21 : c.nreg 170021 = 2) (h25 : c.nreg 170025 = 4) (hg1 : 1 ≤ g1) (hgp : g1 ≤ p + 1)
    (hS : ∀ i, i ≤ p + 1 → c.nmem (S + 2 + i) = 2 ^ i ∧ c.nmem (S + p + 4 + i) = Cost.ceilBeta i)
    (hWS : S + 2 * p + 6 ≤ W) (hWγ : gradeGran g1 + g1 + 2 ≤ W) (hW8 : 8 ≤ W) :
    runs P W gamS c (9 * g1 + 24) c', WordsBounded W c' ∧
      c'.nreg 170011 = gradeGran g1 ∧
      (agreesOn r c' c, (r < 160000 ∨ 170000 ≤ r) → r ≠ 170053 → r ≠ 170054 → r ≠ 170011) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  have hcbl := Cost.ceilBeta_le g1
  obtain ⟨c1, k1, e1, hk1, hw1, i24, i80, i21, i03, i32, fr1, hm1, hrr1, hrm1, ho1⟩ :=
    auto gamA_exec (P := P) hw h00 h02 h07 h21 h25 ((hS g1 hgp).2) ((auto hS (Cost.ceilBeta g1)).1)
  obtain ⟨c2, k2, e2, hk2, hw2, j04, fr2, hm2, hrr2, hrm2, ho2⟩ :=
    auto clogS_exec (P := P)
  have hcl : Nat.clog 2 g1 ≤ g1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hgg : gradeGran g1 = 2 ^ Cost.ceilBeta g1 + g1 * (Nat.clog 2 g1 + 2) := by
    grind
  obtain ⟨c3, k3, e3, hk3, hw3, j32, fr3, hm3, hrr3, hrm3, ho3⟩ :=
    auto mulS_exec (P := P) (lam := g1) (G2 := 2 ^ Cost.ceilBeta g1) hw2 j04 _
      (by rwa [auto fr2])
  obtain ⟨c4, k4, e4, hk4, hw4, j11, fr4, hm4, hrr4, hrm4, ho4⟩ : runsEq P W (block [.copyN 170011 160032]) c3 1 c4,
    WordsBounded W c4 ∧
      c4.nreg 170011 = c3.nreg 160032 ∧ keeps c4 c3 [170011] ∧
      c4.nmem = c3.nmem ∧ sameRest c4 c3 := by
    exec_block
    grind
  refine ⟨c4, k1 + (k2 + (k3 + k4)), e1 ;; e2 ;; e3 ;; e4, by omega, hw4,
    by omega, fun r h1 h2 h3 h4 => ?_, by grind⟩
  grind
