module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Tab

/-!
# WP-J, part 23: the prologue of Lemma 4.1

* `proC`: the constants;
* `proL`: the registers of the cover loop (from the grade record: halving table, powers, row
  table), the bound `G₀ = γ'_{λ-1}` of the leaves (from the oracle record of chain `(λ-1, 0)`) and
  `2^⌈βλ⌉` (from the setup tables);
* `clogS`: `⌈log₂ λ⌉` by scanning the powers; `mulS`: `Gλ = γ'_λ = 2^⌈βλ⌉ + λ (⌈log₂ λ⌉ + 2)`;
* `proH`: the whole host `[run 0 (n-1)]` at the allocator (seven words reserved), the record
  pointer `R₀` just above it.
-/

namespace Chazelle.Core.L41

open Machine Machine.Stmt Programs Chazelle

@[expose] public section

variable {c : Config} {h a L lam PW cl G2 A : ℕ}

/-- The constants. -/
def proC : Stmt := block [.constN 160024 1, .constN 160080 2, .constN 160081 5, .constN 160082 6,
  .constN 160083 3, .constN 160084 4, .constN 160086 7, .constN 160087 8, .constN 160029 0]

/-- The registers of the cover and the table reads. -/
def proL : Stmt := block [.copyN 160010 160001, .addN 160011 160001 160002,
  .copyN 160026 160003,
  .addN 160031 160000 160083, .loadN 160020 160031,
  .addN 160031 160000 160024, .loadN 160101 160031,
  .addN 160021 160101 160080,
  .addN 160031 160000 160080, .loadN 160022 160031,
  .addN 160031 160022 160003, .subN 160031 160031 160024, .loadN 160031 160031,
  .addN 160031 160031 160080, .loadN 160031 160031, .addN 160031 160031 160080,
  .loadN 160033 160031,
  .addN 160031 160101 160024, .loadN 160102 160031, .addN 160031 160101 160102,
  .addN 160031 160031 160084, .addN 160031 160031 160003, .loadN 160103 160031,
  .addN 160031 160021 160103, .loadN 160032 160031, .constN 160014 0]

/-- `⌈log₂ λ⌉` in `160104`, by scanning the powers of two. -/
def clogS : Stmt := block [.constN 160104 0, .loadN 160105 160021] ;;
  .whileLtN 160105 160003 (block [.addN 160104 160104 160024, .addN 160031 160021 160104,
    .loadN 160105 160031])

/-- `Gλ = 2^⌈βλ⌉ + λ (⌈log₂ λ⌉ + 2)` in `160032`. -/
def mulS : Stmt := block [.addN 160106 160104 160080, .constN 160107 0, .constN 160108 0] ;;
  .whileLtN 160108 160003 (block [.addN 160107 160107 160106, .addN 160108 160108 160024]) ;;
    block [.addN 160032 160032 160107]

/-- The whole host at the allocator; the record pointer above it. -/
def proH : Stmt := block [.copyN 160027 9999, .inputSize 160028, .subN 160028 160028 160024,
  .storeN 160027 160024, .addN 160030 160027 160024, .storeN 160030 160029,
  .addN 160030 160030 160024, .storeN 160030 160029, .addN 160030 160030 160024,
  .storeN 160030 160028, .addN 9999 9999 160086, .copyN 160015 9999]

/-- The registers written by `proL`. -/
def ProRG (r : ℕ) : Prop :=
  r = 160010 ∨ r = 160011 ∨ r = 160014 ∨ r = 160020 ∨ r = 160021 ∨ r = 160022 ∨
    r = 160026 ∨ (160031 ≤ r ∧ r ≤ 160033) ∨ (160101 ≤ r ∧ r ≤ 160103)

attribute [grind =] ProRG

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c)
include hw

theorem proC_exec (hW : 8 ≤ W) :
    runsEq P W proC c 9 c', WordsBounded W c' ∧
      c'.nreg 160024 = 1 ∧ c'.nreg 160080 = 2 ∧ c'.nreg 160081 = 5 ∧ c'.nreg 160082 = 6 ∧
      c'.nreg 160083 = 3 ∧ c'.nreg 160084 = 4 ∧ c'.nreg 160086 = 7 ∧ c'.nreg 160087 = 8 ∧
      c'.nreg 160029 = 0 ∧
      (agreesOn r c' c, (r < 160024 ∨ (160029 < r ∧ r < 160080) ∨ 160087 < r ∨
        (160024 < r ∧ r < 160029) ∨ r = 160085)) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals try omega
  refine ⟨rfl, ‹_›, by config_simp, by config_simp, by config_simp, by config_simp, by config_simp,
    by config_simp, by config_simp, by config_simp, by config_simp, fun r hr => ?_, rfl, rfl, rfl,
    rfl⟩
  simp only
  repeat (rw [auto Machine.upd_other])

theorem proL_exec
    (h00 : c.nreg 160000 = h) (h01 : c.nreg 160001 = a) (h02 : c.nreg 160002 = L)
    (h03 : c.nreg 160003 = lam) (h24 : c.nreg 160024 = 1) (h80 : c.nreg 160080 = 2)
    (h83 : c.nreg 160083 = 3) (h84 : c.nreg 160084 = 4) (hl : 1 ≤ lam)
    (hW1 : h + 3 ≤ W) (hW2 : a + L ≤ W) (hW3 : c.nmem (h + 1) + 2 ≤ W)
    (hW4 : c.nmem (h + 2) + lam ≤ W)
    (hW5 : c.nmem (c.nmem (h + 2) + lam - 1) + 2 ≤ W)
    (hW6 : c.nmem (c.nmem (c.nmem (h + 2) + lam - 1) + 2) + 2 ≤ W)
    (hW7 : c.nmem (h + 1) + c.nmem (c.nmem (h + 1) + 1) + 4 + lam ≤ W)
    (hW8 : c.nmem (h + 1) + 2 + c.nmem (c.nmem (h + 1) + c.nmem (c.nmem (h + 1) + 1) + 4 + lam)
      ≤ W) :
    runsEq P W proL c 26 c', WordsBounded W c' ∧
      c'.nreg 160010 = a ∧ c'.nreg 160011 = a + L ∧ c'.nreg 160026 = lam ∧
      c'.nreg 160020 = c.nmem (h + 3) ∧ c'.nreg 160101 = c.nmem (h + 1) ∧
      c'.nreg 160021 = c.nmem (h + 1) + 2 ∧ c'.nreg 160022 = c.nmem (h + 2) ∧
      c'.nreg 160033 = c.nmem (c.nmem (c.nmem (c.nmem (h + 2) + lam - 1) + 2) + 2) ∧
      c'.nreg 160102 = c.nmem (c.nmem (h + 1) + 1) ∧
      c'.nreg 160103 = c.nmem (c.nmem (h + 1) + c.nmem (c.nmem (h + 1) + 1) + 4 + lam) ∧
      c'.nreg 160032 = c.nmem (c.nmem (h + 1) + 2 +
        c.nmem (c.nmem (h + 1) + c.nmem (c.nmem (h + 1) + 1) + 4 + lam)) ∧
      c'.nreg 160014 = 0 ∧
      (agreesOn r c' c, ¬ ProRG r) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals try (config_simp; (try simp only [h00, h01, h02, h03, h24, h80, h83, h84]); omega)
  refine ⟨rfl, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl,
    rfl⟩
  · config_simp; omega
  · config_simp; omega
  · config_simp; omega
  · config_simp; grind
  · config_simp; grind
  · config_simp; grind
  · config_simp; grind
  · grind
  · grind
  · grind
  · grind
  · config_simp
  · unfold ProRG at hr
    simp only
    repeat (rw [auto Machine.upd_other])

end

/-- `⌈log₂ λ⌉` is the first `c` with `λ ≤ 2^c`. -/
theorem clog_eq_of {c : ℕ} (h1 : lam ≤ 2 ^ c) (h2 : c ≤ Nat.clog 2 lam) :
    c = Nat.clog 2 lam := le_antisymm h2 (Nat.clog_le_of_le_pow h1)

section
variable (hw : WordsBounded W c)
include hw

theorem clogS_exec
    (h21 : c.nreg 160021 = PW) (h03 : c.nreg 160003 = lam) (h24 : c.nreg 160024 = 1)
    (hpow : ∀ i, i ≤ lam → c.nmem (PW + i) = 2 ^ i) (hl : 1 ≤ lam) (hW : PW + lam ≤ W) :
    runs P W clogS c (5 * lam + 4) c', WordsBounded W c' ∧
      c'.nreg 160104 = Nat.clog 2 lam ∧
      keeps c' c [160104, 160105, 160031] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  have hcl : Nat.clog 2 lam ≤ lam := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  obtain ⟨c1, k1, e1, hk1, hw1, i04, i05, fr1, hm1, hrr1, hrm1, ho1⟩ : runsEq P W (block [.constN 160104 0, .loadN 160105 160021]) c 2 c1,
    WordsBounded W c1 ∧
      c1.nreg 160104 = 0 ∧ c1.nreg 160105 = 2 ^ 0 ∧
      keeps c1 c [160104, 160105] ∧ c1.nmem = c.nmem ∧
      sameRest c1 c := by
    exec_block_script
    refine ⟨rfl, ‹_›, by config_simp, ?_, fun r a1 a2 => ?_, rfl, rfl, rfl, rfl⟩
    · config_simp; rw [h21]; have := auto hpow 0; omega
    · simp only
      repeat (rw [auto Machine.upd_other])
  let I : Config → Prop := fun c' => WordsBounded W c' ∧ ∃ i, i ≤ Nat.clog 2 lam ∧
    c'.nreg 160104 = i ∧ c'.nreg 160105 = 2 ^ i ∧
    keeps c' c [160104, 160105, 160031] ∧ c'.nmem = c.nmem ∧
    c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧ c'.output = c.output
  obtain ⟨c', k, e, ⟨hw', i, hi, h04, h05, fr', hm', hrr', hrm', ho'⟩, htest, hk⟩ :=
    auto Exec.whileLtN_potential (W := W) (b := 160003) I (fun c' => 5 * (Nat.clog 2 lam - c'.nreg 160104))
      _
      (fun c2 ⟨hw2, i, hi, h04, h05, fr2, hm2, hrr2, hrm2, ho2⟩ htest => by
        have c03 : c2.nreg 160003 = lam := by grind
        have c21 : c2.nreg 160021 = PW := by grind
        have c24 : c2.nreg 160024 = 1 := by grind
        rw [h05, c03] at htest
        have hil : i < Nat.clog 2 lam := by
          by_contra hc
          have := auto Nat.le_pow_clog (b := 2) _ lam
          grind
        obtain ⟨c3, k3, e3, hk3⟩ : runsEq P W (block [.addN 160104 160104 160024, .addN 160031 160021 160104, .loadN 160105 160031]) c2 3 c3,
          WordsBounded W c3 ∧ c3.nreg 160104 = i + 1 ∧
            c3.nreg 160105 = 2 ^ (i + 1) ∧
            keeps c3 c2 [160104, 160105, 160031] ∧
            c3.nmem = c2.nmem ∧ sameRest c3 c2 := by
          exec_block
          all_goals try (config_simp; (try simp only [h04, c21, c24]); omega)
          refine ⟨rfl, ‹_›, by grind, ?_, by grind, rfl,
            rfl, rfl, rfl⟩
          all_goals grind
        refine ⟨c3, k3, e3, by grind, ?_⟩
        omega)
      ⟨hw1, 0, Nat.zero_le _, i04, i05, by grind, hm1, hrr1, hrm1, ho1⟩
  have c03 : c'.nreg 160003 = lam := by grind
  rw [h05, c03] at htest
  have hk' : k ≤ 5 * Nat.clog 2 lam + 2 := by
    omega
  refine ⟨c', k1 + k, e1 ;; e, by omega, hw', ?_, fr', hm', hrr', hrm', ho'⟩
  grind [clog_eq_of]

theorem mulS_exec
    (h04 : c.nreg 160104 = cl) (h03 : c.nreg 160003 = lam) (h32 : c.nreg 160032 = G2)
    (h24 : c.nreg 160024 = 1) (h80 : c.nreg 160080 = 2)
    (hW : G2 + lam * (cl + 2) + cl + 2 ≤ W) :
    runs P W mulS c (4 * lam + 6) c', WordsBounded W c' ∧
      c'.nreg 160032 = G2 + lam * (cl + 2) ∧
      keeps c' c [160032, 160106, 160107, 160108] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  obtain ⟨c1, k1, e1, hk1, hw1, i06, i07, i08, fr1, hm1⟩ : runsEq P W (block [.addN 160106 160104 160080, .constN 160107 0, .constN 160108 0]) c 3 c1,
    WordsBounded W c1 ∧ c1.nreg 160106 = cl + 2 ∧ c1.nreg 160107 = 0 ∧ c1.nreg 160108 = 0 ∧
      keeps c1 c [160106, 160107, 160108] ∧ c1.nmem = c.nmem ∧
      sameRest c1 c := by
    exec_block
    all_goals grind
  obtain ⟨c2, k2, e2, hk2, hw2, -, -, h07, fr2, hm2⟩ :=
    auto forN (P := P) (W := W) (ri := 160108) (rn := 160003)
      (body := block [.addN 160107 160107 160106, .addN 160108 160108 160024])
      (fun i c' => WordsBounded W c' ∧ c'.nreg 160108 = i ∧ c'.nreg 160003 = lam ∧
        c'.nreg 160107 = i * (cl + 2) ∧
        keeps c' c1 [160107, 160108] ∧ c'.nmem = c1.nmem ∧
        sameRest c' c1)
      lam 2 _
      (fun i c2 hi ⟨hw2, h08, c03, h07, fr2, hm2, hrr2, hrm2, ho2⟩ => by
        have hbound : (i + 1) * (cl + 2) ≤ lam * (cl + 2) := auto Nat.mul_le_mul_right
        exec_block
        all_goals grind) ⟨hw1, i08, by rwa [auto fr1],
        by rw [i07]; ring, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩ (Nat.zero_le _)
  obtain ⟨c3, k3, e3, hk3, hw3, q32, fr3, hm3⟩ : runsEq P W (block [.addN 160032 160032 160107]) c2 1 c3,
    WordsBounded W c3 ∧
      c3.nreg 160032 = G2 + lam * (cl + 2) ∧ keeps c3 c2 [160032] ∧
      c3.nmem = c2.nmem ∧ sameRest c3 c2 := by
    exec_block
    all_goals grind
  refine ⟨c3, k1 + (k2 + k3), e1 ;; e2 ;; e3, by omega, hw3, q32,
    fun r a1 a2 a3 a4 => ?_, by grind⟩
  rw [fr3 r a1, fr2 r a3 a4, auto fr1 r]

theorem proH_exec
    (hA : c.nreg ALLOC = A) (h24 : c.nreg 160024 = 1) (h29 : c.nreg 160029 = 0)
    (h86 : c.nreg 160086 = 7) (hn : 1 ≤ P.n) (hW : A + 7 ≤ W) (hWn : P.n ≤ W) :
    runsEq P W proH c 12 c', WordsBounded W c' ∧
      c'.nreg ALLOC = A + 7 ∧ c'.nreg 160027 = A ∧ c'.nreg 160015 = A + 7 ∧
      HostAt c'.nmem A (Host.whole P.n) ∧
      (∀ a, (a < A ∨ A + 4 ≤ a) → c'.nmem a = c.nmem a) ∧
      keeps c' c [160027, 160028, 160030, 160015, ALLOC] ∧
      sameRest c' c := by
  rw_ALLOC
  exec_block
  all_goals try (config_simp; (try simp only [hA, h24, h29, h86]); omega)
  refine ⟨rfl, ‹_›, by grind, ?_, ?_, ⟨?_, fun i hi => ?_⟩, by grind,
    by grind, rfl, rfl, rfl⟩
  all_goals grind [Host.whole]
