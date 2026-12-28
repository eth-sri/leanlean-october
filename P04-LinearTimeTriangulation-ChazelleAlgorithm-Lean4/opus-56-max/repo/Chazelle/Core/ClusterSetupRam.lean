module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterSetup
public import Mathlib.Tactic.IntervalCases

/-!
# WP-I, part 43: the setup program

`setupStmt` computes the global values of `GV` in the global registers (see
`ClusterSetup.lean`) without touching memory; `setupStmt_exec`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {c : Config} {j a mu x L U A0 : ℕ}

/-- Copy the inputs, the constants, `N`, the bases of the input arrays and the allocator. -/
def setupA : Stmt := block [.copyN 130010 130000, .copyN 130011 130001, .copyN 130012 130002,
  .copyN 130013 130003, .constN 130001 1, .constN 130009 0, .addN 130014 130012 130012,
  .loadN 130021 130010, .addN 130090 130010 130001, .loadN 130022 130090,
  .addN 130090 130090 130001, .loadN 130023 130090, .copyN 130020 9999]

/-- `k' := min k μ`. -/
def kminS : Stmt := .ifLtN 130013 130011 (.instr (.copyN 130015 130013))
  (.instr (.copyN 130015 130011))

/-- One step of `s := min (k' k') μ`. -/
def sBody : Stmt := .instr (.addN 130016 130016 130015) ;;
  .ifLtN 130011 130016 (.instr (.copyN 130016 130011)) .skip ;;
    .instr (.addN 130091 130091 130001)

/-- `s := min (k' k') μ` by clamped additions. -/
def sS : Stmt := block [.constN 130016 0, .constN 130091 0] ;; .whileLtN 130091 130015 sBody

/-- One doubling. -/
def LBody : Stmt := block [.addN 130018 130018 130018, .addN 130017 130017 130001]

/-- `L := clog₂ (N + μ + 1)`, `P := 2 ^ L`. -/
def LS : Stmt := block [.constN 130017 0, .constN 130018 1, .addN 130092 130014 130011,
  .addN 130092 130092 130001] ;; .whileLtN 130018 130092 LBody

/-- `U := N + μ + P + 3`. -/
def UB : Stmt := block [.addN 130019 130014 130011, .addN 130019 130019 130018,
  .constN 130093 3, .addN 130019 130019 130093]

/-- The slot bases. -/
def basesB : Stmt := block [
  .copyN 130030 130020,
  .addN 130031 130030 130019,
  .addN 130032 130031 130019,
  .addN 130033 130032 130019,
  .addN 130034 130033 130019,
  .addN 130035 130034 130019,
  .addN 130036 130035 130019,
  .addN 130037 130036 130019,
  .addN 130038 130037 130019,
  .addN 130039 130038 130019,
  .addN 130040 130039 130019,
  .addN 130041 130040 130019,
  .addN 130042 130041 130019,
  .addN 130043 130042 130019,
  .addN 130044 130043 130019,
  .addN 130045 130044 130019,
  .addN 130046 130045 130019,
  .addN 130047 130046 130019,
  .addN 130048 130047 130019,
  .addN 130049 130048 130019,
  .addN 130050 130049 130019,
  .addN 130051 130050 130019,
  .addN 130052 130051 130019,
  .addN 130053 130052 130019,
  .addN 130054 130053 130019,
  .addN 130055 130054 130019,
  .addN 130056 130055 130019,
  .addN 130057 130056 130019,
  .addN 130058 130057 130019,
  .addN 130059 130058 130019,
  .addN 130060 130059 130019,
  .addN 130061 130060 130019,
  .addN 130062 130061 130019,
  .addN 130063 130062 130019,
  .addN 130064 130063 130019,
  .addN 130065 130064 130019,
  .addN 130066 130065 130019,
  .addN 130067 130066 130019,
  .addN 130068 130067 130019,
  .addN 130069 130068 130019,
  .addN 130070 130069 130019,
  .addN 130071 130070 130019,
  .addN 130072 130071 130019,
  .addN 130073 130072 130019,
  .addN 130074 130073 130019,
  .addN 130075 130074 130019,
  .addN 130076 130075 130019,
  .addN 130077 130076 130019,
  .addN 130078 130077 130019,
  .addN 130079 130078 130019,
  .addN 130080 130079 130019,
  .addN 130081 130080 130019,
  .addN 130082 130081 130019,
  .addN 130083 130082 130019,
  .addN 130084 130083 130019]

/-- One step of `L U`. -/
def LUBody : Stmt := block [.addN 130026 130026 130019, .addN 130094 130094 130001]

/-- `L U` by repeated addition. -/
def LUS : Stmt := block [.constN 130026 0, .constN 130094 0] ;; .whileLtN 130094 130017 LUBody

/-- The tables. -/
def endB : Stmt := block [.addN 130085 130084 130026, .addN 130086 130085 130026]

/-- **The setup.** -/
def setupStmt : Stmt := setupA ;; kminS ;; sS ;; LS ;; UB ;; basesB ;;
  LUS ;; endB

/-- The registers written by the setup. -/
def SetRG (r : ℕ) : Prop := r = 130001 ∨ r = 130009 ∨ (130010 ≤ r ∧ r ≤ 130099)

attribute [grind =] SetRG

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c)
include hw

theorem setupA_exec (hB2 : c.nreg 130000 + 2 ≤ W)
    (hE : c.nreg 130002 + c.nreg 130002 ≤ W) (hW1 : 1 ≤ W) :
    runsEq P W setupA c 13 c', WordsBounded W c' ∧ c'.nmem = c.nmem ∧
      c'.nreg 130010 = c.nreg 130000 ∧ c'.nreg 130011 = c.nreg 130001 ∧
      c'.nreg 130012 = c.nreg 130002 ∧ c'.nreg 130013 = c.nreg 130003 ∧
      c'.nreg 130001 = 1 ∧ c'.nreg 130009 = 0 ∧
      c'.nreg 130014 = 2 * c.nreg 130002 ∧ c'.nreg 130020 = c.nreg 9999 ∧
      c'.nreg 130021 = c.nmem (c.nreg 130000) ∧ c'.nreg 130022 = c.nmem (c.nreg 130000 + 1) ∧
      c'.nreg 130023 = c.nmem (c.nreg 130000 + 2) ∧
      (agreesOn r c' c, ¬ SetRG r) ∧ sameRest c' c := by
  exec_block_script
  refine ⟨rfl, ‹_›, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl,
    rfl⟩
  all_goals try (config_simp; done)
  all_goals try (config_simp; omega)
  unfold SetRG at hr
  simp only
  repeat (rw [auto Machine.upd_other])

theorem kminS_exec :
    runs P W kminS c 3 c', WordsBounded W c' ∧ c'.nmem = c.nmem ∧
      c'.nreg 130015 = min (c.nreg 130013) (c.nreg 130011) ∧
      keeps c' c [130015] ∧ sameRest c' c := by
  unfold kminS
  by_cases h : c.nreg 130013 < c.nreg 130011
  · have e := Exec.copyN (P := P) hw 130015 130013
    refine ⟨_, 1 + 1, .ifLtN_true h e, by omega, e.wb_right, rfl, ?_, by grind, rfl, rfl,
      rfl⟩
    all_goals grind
  · have e := Exec.copyN (P := P) hw 130015 130011
    refine ⟨_, 1 + 2, .ifLtN_false h e, by omega, e.wb_right, rfl, ?_, by grind, rfl, rfl,
      rfl⟩
    all_goals grind

/-- One clamped addition. -/
theorem sBody_exec (hone : c.nreg 130001 = 1)
 (hj : c.nreg 130091 = j) (hacc : c.nreg 130016 = min (j * a) mu)
    (ha : c.nreg 130015 = a) (hmu : c.nreg 130011 = mu) (hW : mu + a ≤ W) (hjW : j + 1 ≤ W) :
    runs P W sBody c 5 c', WordsBounded W c' ∧ c'.nmem = c.nmem ∧
      c'.nreg 130091 = j + 1 ∧ c'.nreg 130016 = min ((j + 1) * a) mu ∧
      keeps c' c [130016, 130091] ∧ sameRest c' c := by
  have hm : min (j * a) mu + a ≤ W := by omega
  have e1 := auto Exec.addN (P := P) hw 130016 130016 130015
  set c1 := { c with nreg := upd c.nreg 130016 (c.nreg 130016 + c.nreg 130015) }
  by_cases h : c1.nreg 130011 < c1.nreg 130016
  · have e2 := Exec.copyN (P := P) e1.wb_right 130016 130011
    set c2 := { c1 with nreg := upd c1.nreg 130016 (c1.nreg 130011) }
    have e3 := auto Exec.addN (P := P) e2.wb_right 130091 130091 130001
    refine ⟨_, 1 + ((1 + 1) + 1), e1 ;; .ifLtN_true h e2 ;; e3, by omega, e3.wb_right,
      rfl, ?_, ?_, by grind, rfl, rfl, rfl⟩
    all_goals grind
  · have e3 := auto Exec.addN (P := P) e1.wb_right 130091 130091 130001
    refine ⟨_, 1 + ((0 + 2) + 1), e1 ;; .ifLtN_false h (.skip e1.wb_right) ;; e3,
      by omega, e3.wb_right, rfl, ?_, ?_, by grind, rfl, rfl, rfl⟩
    all_goals grind

/-- `s := min (a a) μ`. -/
theorem sS_exec (hone : c.nreg 130001 = 1)
    (ha : c.nreg 130015 = a) (hmu : c.nreg 130011 = mu) (hW : mu + a + 1 ≤ W) :
    runs P W sS c (7 * a + 4) c', WordsBounded W c' ∧ c'.nmem = c.nmem ∧
      c'.nreg 130016 = min (a * a) mu ∧
      keeps c' c [130016, 130091] ∧ sameRest c' c := by
  unfold sS
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, h16, h91, hr1, hrr1, hrm1, ho1⟩ :
      runsEq P W (block [.constN 130016 0, .constN 130091 0]) c 2 c1,
        WordsBounded W c1 ∧ c1.nmem = c.nmem ∧ c1.nreg 130016 = 0 ∧ c1.nreg 130091 = 0 ∧
        keeps c1 c [130016, 130091] ∧ sameRest c1 c := by
    exec_block
    all_goals grind
  obtain ⟨c', k, e, hk, hw', hi', hn', h16', hfr', hm', hrr', hrm', ho'⟩ := auto forN (P := P) (W := W)
    (ri := 130091) (rn := 130015) (body := sBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130091 = j ∧ c'.nreg 130015 = a ∧
      c'.nreg 130016 = min (j * a) mu ∧
      keeps c' c [130016, 130091] ∧ c'.nmem = c.nmem ∧
      sameRest c' c)
    a 5 _
    (fun j c2 hj ⟨hw2, hi2, ha2, hacc2, hfr2, hm2, hrr2, hrm2, ho2⟩ => by
      obtain ⟨c3⟩ :=
        auto sBody_exec (P := P)
      grind) ⟨hw1, h91, by rwa [auto hr1], by rw [h16]; simp,
      hr1, hm1, hrr1, hrm1, ho1⟩ (Nat.zero_le _)
  exact ⟨c', k1 + k, e1 ;; e, by omega, hw', hm', h16', hfr', hrr', hrm', ho'⟩

/-- `L := clog₂ x`, `P := 2 ^ L` for `x = N + μ + 1`. -/
theorem LS_exec (hone : c.nreg 130001 = 1)
    (hx : c.nreg 130014 + c.nreg 130011 + 1 = x) (hW : 2 * x ≤ W) :
    runs P W LS c (4 * Nat.clog 2 x + 6) c', WordsBounded W c' ∧
      c'.nmem = c.nmem ∧ c'.nreg 130017 = Nat.clog 2 x ∧ c'.nreg 130018 = 2 ^ Nat.clog 2 x ∧
      keeps c' c [130017, 130018, 130092] ∧ sameRest c' c := by
  unfold LS
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, h17, h18, h92, hr1, hrr1, hrm1, ho1⟩ :
      runsEq P W (block [.constN 130017 0, .constN 130018 1, .addN 130092 130014 130011,
        .addN 130092 130092 130001]) c 4 c1,
        WordsBounded W c1 ∧ c1.nmem = c.nmem ∧ c1.nreg 130017 = 0 ∧ c1.nreg 130018 = 1 ∧
        c1.nreg 130092 = x ∧
        keeps c1 c [130017, 130018, 130092] ∧ sameRest c1 c := by
    exec_block
    all_goals grind
  obtain ⟨c', k, e, ⟨hw', j, hj, hp', hjx, hfr', hm', hrr', hrm', ho'⟩, htest, hk⟩ :=
    auto Exec.whileLtN_potential (P := P) (W := W) (b := 130092) (body := LBody)
    (fun c' => WordsBounded W c' ∧ ∃ j, c'.nreg 130017 = j ∧ c'.nreg 130018 = 2 ^ j ∧
      j ≤ Nat.clog 2 x ∧
      keeps c' c1 [130017, 130018] ∧ c'.nmem = c.nmem ∧
      sameRest c' c)
    (fun c' => 4 * (Nat.clog 2 x - c'.nreg 130017)) _
    (fun c2 ⟨hw2, j, hj2, hp2, hjx2, hfr2, hm2, hrr2, hrm2, ho2⟩ htest => by
      have hx2 : c2.nreg 130092 = x := by grind
      rw [hp2, hx2] at htest
      have hjc := (Nat.lt_clog_iff_pow_lt (by omega)).mpr htest
      have hj2p : j < 2 ^ j := Nat.lt_two_pow_self
      exec_block
      all_goals grind)
    ⟨hw1, 0, h17, by rw [h18]; rfl, Nat.zero_le _, fun _ _ _ => rfl, hm1, hrr1, hrm1, ho1⟩
  have hx' : c'.nreg 130092 = x := by grind
  rw [hp', hx'] at htest
  have hjeq := le_antisymm hjx (auto (Nat.clog_le_iff_le_pow (by omega)).mpr)
  subst hjeq
  refine ⟨c', k1 + k, e1 ;; e, ?_, hw', hm', hj, hp', by grind, hrr', hrm', ho'⟩
  all_goals grind

/-- `U`. -/
theorem UB_exec
    (hW : c.nreg 130014 + c.nreg 130011 + c.nreg 130018 + 3 ≤ W) :
    runsEq P W UB c 4 c', WordsBounded W c' ∧ c'.nmem = c.nmem ∧
      c'.nreg 130019 = c.nreg 130014 + c.nreg 130011 + c.nreg 130018 + 3 ∧
      keeps c' c [130019, 130093] ∧ sameRest c' c := by
  exec_block
  all_goals grind

/-- `L U`. -/
theorem LUS_exec (hone : c.nreg 130001 = 1)
    (hL : c.nreg 130017 = L) (hU : c.nreg 130019 = U) (hW : L * U + L + 1 ≤ W) :
    runs P W LUS c (4 * L + 4) c', WordsBounded W c' ∧ c'.nmem = c.nmem ∧
      c'.nreg 130026 = L * U ∧
      keeps c' c [130026, 130094] ∧ sameRest c' c := by
  unfold LUS
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, h26, h94, hr1, hrr1, hrm1, ho1⟩ :
      runsEq P W (block [.constN 130026 0, .constN 130094 0]) c 2 c1,
        WordsBounded W c1 ∧ c1.nmem = c.nmem ∧ c1.nreg 130026 = 0 ∧ c1.nreg 130094 = 0 ∧
        keeps c1 c [130026, 130094] ∧ sameRest c1 c := by
    exec_block
    all_goals grind
  obtain ⟨c', k, e, hk, hw', hi', hn', h26', hfr', hm', hrr', hrm', ho'⟩ := auto forN (P := P) (W := W)
    (ri := 130094) (rn := 130017) (body := LUBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130094 = j ∧ c'.nreg 130017 = L ∧
      c'.nreg 130026 = j * U ∧
      keeps c' c [130026, 130094] ∧ c'.nmem = c.nmem ∧
      sameRest c' c)
    L 2 _
    (fun j c2 hj ⟨hw2, hi2, hL2, hacc2, hfr2, hm2, hrr2, hrm2, ho2⟩ => by
      have hjU : (j + 1) * U ≤ L * U := auto Nat.mul_le_mul_right
      exec_block
      all_goals grind) ⟨hw1, h94, by rwa [auto hr1], by rw [h26]; simp,
      hr1, hm1, hrr1, hrm1, ho1⟩ (Nat.zero_le _)
  exact ⟨c', k1 + k, e1 ;; e, by omega, hw', hm', h26', hfr', hrr', hrm', ho'⟩

/-- The table bases. -/
theorem endB_exec
    (hW : c.nreg 130084 + c.nreg 130026 + c.nreg 130026 ≤ W) :
    runsEq P W endB c 2 c', WordsBounded W c' ∧ c'.nmem = c.nmem ∧
      c'.nreg 130085 = c.nreg 130084 + c.nreg 130026 ∧
      c'.nreg 130086 = c.nreg 130084 + c.nreg 130026 + c.nreg 130026 ∧
      keeps c' c [130085, 130086] ∧ sameRest c' c := by
  exec_block
  all_goals grind

set_option maxHeartbeats 8000000 in
/-- The slot bases. -/
theorem basesB_exec (hA : c.nreg 130020 = A0)
    (hU : c.nreg 130019 = U) (hW : A0 + 54 * U ≤ W) :
    runsEq P W basesB c 55 c', WordsBounded W c' ∧ c'.nmem = c.nmem ∧
      (∀ j, j ≤ 54 → c'.nreg (130030 + j) = A0 + j * U) ∧
      (agreesOn r c' c, ¬ (130030 ≤ r ∧ r ≤ 130084)) ∧ sameRest c' c := by
  unfold basesB
  exec_block_script
  refine ⟨rfl, ‹_›, rfl, fun j hj => ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · interval_cases j <;> (config_simp; omega)
  · simp only
    repeat (rw [auto Machine.upd_other])

end

/-- The global values read from the entry configuration. -/
def gOf (c : Config) : GV := ⟨c.nreg 130000, c.nreg 130001, c.nreg 130002, c.nreg 130003,
  c.nreg 9999, c.nmem (c.nreg 130000), c.nmem (c.nreg 130000 + 1), c.nmem (c.nreg 130000 + 2)⟩

section
variable (g : GV)

theorem GV.two_pow_L : g.N + g.μ + 1 ≤ 2 ^ g.L :=
  auto Nat.le_pow_clog

theorem GV.U_ge : g.N + g.μ + 3 ≤ g.U := by
  grind [U]

theorem GV.P_le_U : 2 ^ g.L ≤ g.U := by
  grind [U]

theorem GV.END_eq : g.END = g.A0 + 54 * g.U + 2 * (g.L * g.U) := rfl

theorem GV.base_eq (j : ℕ) : g.base j = g.A0 + j * g.U := rfl

theorem GV.L_le_U : g.L ≤ g.U := by
  have := Nat.lt_two_pow_self (n := g.L)
  unfold GV.U; omega

end

/-- **The setup.** -/
theorem setupStmt_exec (hw : WordsBounded W c) (hB2 : c.nreg 130000 + 2 ≤ W)
    (hEND : (gOf c).END ≤ W) :
    runs P W setupStmt c (7 * (gOf c).μ + 8 * (gOf c).L + 100) c',
      WordsBounded W c' ∧ c'.nmem = c.nmem ∧ GR (gOf c) c' ∧
      (agreesOn r c' c, ¬ SetRG r) ∧ sameRest c' c := by
  set g := gOf c with hg
  have hLU := g.L_le_U
  have hEND' : g.A0 + 54 * g.U + 2 * (g.L * g.U) ≤ W := hEND
  have hUdef : g.U = g.N + g.μ + 2 ^ g.L + 3 := rfl
  have hNdef : g.N = 2 * g.E := rfl
  have hk'def : g.k' = min g.k g.μ := rfl
  have hsdef : g.s = min (g.k' * g.k') g.μ := rfl
  have e0 : g.B = c.nreg 130000 := rfl
  have e1 : g.μ = c.nreg 130001 := rfl
  have e2 : g.E = c.nreg 130002 := rfl
  have e3 : g.k = c.nreg 130003 := rfl
  have e4 : g.A0 = c.nreg 9999 := rfl
  -- inputs
  obtain ⟨c1, k1, x1, hk1, hw1, hm1⟩ := auto setupA_exec (P := P)
  -- k'
  obtain ⟨c2, k2, x2, hk2, hw2, hm2⟩ := kminS_exec (P := P) hw1
  obtain ⟨c3, k3, x3, hk3, hw3, hm3⟩ := auto sS_exec (P := P) hw2
    _ (a := g.k') (mu := g.μ)
  -- L
  obtain ⟨c4, k4, x4, hk4, hw4, hm4, r17, r18, hf4⟩ := auto LS_exec (P := P) hw3
    _ (x := g.N + g.μ + 1)
  rw [← show g.L = Nat.clog 2 (g.N + g.μ + 1) from rfl] at r17 r18 hk4
  -- U
  obtain ⟨c5, k5, x5, hk5, hw5, hm5⟩ := auto UB_exec (P := P)
  have hU5 : c5.nreg 130019 = g.U := by
    grind
  -- the bases
  obtain ⟨c6, k6, x6, hk6, hw6, hm6⟩ := auto basesB_exec (P := P) hw5 (show c5.nreg 130020 = g.A0 by
      grind)
  -- L U
  obtain ⟨c7, k7, x7, hk7, hw7, hm7⟩ := auto LUS_exec (P := P) hw6
    (L := g.L) (U := g.U)
  obtain ⟨c8, k8, x8, hk8, hw8, hm8⟩ := auto endB_exec (P := P)
  -- the registers at the end
  refine ⟨c8, k1 + (k2 + (k3 + (k4 + (k5 + (k6 + (k7 + k8)))))),
    x1 ;; x2 ;; x3 ;; x4 ;; x5 ;; x6 ;; x7 ;; x8, ?_, hw8, ?_, ?_,
    fun r hr => ?_, ?_, ?_, ?_⟩
  · omega
  · grind
  · refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind [gOf], ?_, ?_, ?_, fun j hj => ?_,
      ?_, ?_⟩
    all_goals grind [GV.base, gOf, GV.END]
  all_goals grind
