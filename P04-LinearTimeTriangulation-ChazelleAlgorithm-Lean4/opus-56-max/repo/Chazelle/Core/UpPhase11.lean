module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.UpPhase10

/-!
# WP-J up phase, part 11: the descriptor of a chain from the grade record

`descU_exec`: both cases of `descU` (grade `0`, and the children of grade `g - 1` read from the
record `UpTab`) with a uniform result and the frame `Kept`.
-/

namespace Chazelle.Core.Up

open Machine Programs Chazelle Chazelle.Core.L41 WalkKey

@[expose] public section

section proofs

variable {n g i r hp h R A γ : ℕ}

variable {O : OracleIface} {P : Polygon} {W : ℕ}

/-- The children of chain `i` of grade `g ≥ 1` exist. -/
theorem two_mul_lt_gradeCount (hg : 1 ≤ g) (hi : i < gradeCount n g) :
    2 * i < gradeCount n (g - 1) := by
  have e := gradeCount_succ n (g - 1)
  grind

theorem Kept.not_desc (h : Kept r) : ¬ DescRG r := by
  grind

theorem Kept.bk (h : Kept r) : Bk r = false := by
  grind

theorem outB_bk (h : OutB (bandOf r)) : Bk r = false := by
  grind

set_option hygiene false

local macro "obtain_CR" : tactic => `(tactic| (
    obtain ⟨CR, e1, e2, e3⟩ : ∃ C : Chain, C.P = P.sheared ∧
        C.s = gradeStart (g - 1) (2 * i + 1) ∧ C.m = gradeLen P.n (g - 1) (2 * i + 1) :=
      ⟨gChain P (g - 1) (2 * i + 1) hn h2, rfl, rfl, rfl⟩))

/-- **The descriptor of chain `(g, i)`** from the grade record. -/
theorem descU_exec (hG : P.GoodEnv) (hWn : P.n + 3 ≤ W) (hn : 2 ≤ P.n) {c : Config}
    (hw : WordsBounded W c)
    (hu : URegs c P.n hp h g (gradeCount P.n g) γ (gradeCount P.n (g - 1)) R)
    (hA : c.nreg ALLOC = A) (h16 : c.nreg 170016 = gradeStart g i)
    (h35 : c.nreg 170035 = 6 * i) (h36 : c.nreg 170036 = 2 * i + 1)
    (hi : i < gradeCount P.n g) (hT : UpTab O P c.nmem h hp A) (hmh : c.nmem h = g)
    (hR : 1 ≤ g → c.nmem (c.nmem (h + 2) + (g - 1)) = R) (hW : A + 5 ≤ W) (hW8 : 8 ≤ W) :
    runs P W descU c 1902 c', WordsBounded W c' ∧
      A ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ A + 5 ∧ c'.nreg 170030 + 5 ≤ c'.nreg ALLOC ∧
      c'.nmem (c'.nreg 170030) = hp ∧
      (∀ C : Chain, C.P = P.sheared → C.s = gradeStart g i → C.m = gradeLen P.n g i →
        ChainDescAt c'.nmem (c'.nreg 170030) P.sheared (Host.whole P.n) C) ∧
      sameBelow A c'.nmem c.nmem ∧
      (agreesOn r c' c, Kept r) ∧
      (∀ r, OutB (bandOf r) → c'.rreg r = c.rreg r) ∧ c'.rmem = c.rmem ∧
      c'.output = c.output := by
  have_hAl
  obtain ⟨-, -, -, hH, hhp, -, -, hrow, hE⟩ := hT
  rcases Nat.eq_zero_or_pos g with hg0 | hg1
  · subst hg0
    have hfit := gradeLen_fit hn hi
    have hl1 : gradeLen P.n 0 i = 1 := by
      grind
    unfold gradeStart at h16 hfit; simp only [pow_zero, Nat.mul_one] at h16 hfit
    obtain ⟨c'⟩ :=
      auto descU_exec0 hG hWn hw hu.r07 hu.r20 hA hu.r04 h16 hu.r01 hu.r23
    grind
  · have h2i := two_mul_lt_gradeCount hg1 hi
    have_hrw
    obtain ⟨CL, hCLP, hCLs, hCLm⟩ : ∃ C : Chain, C.P = P.sheared ∧
        C.s = gradeStart (g - 1) (2 * i) ∧ C.m = gradeLen P.n (g - 1) (2 * i) :=
      ⟨gChain P (g - 1) (2 * i) hn h2i, rfl, rfl, rfl⟩
    obtain ⟨-, -, hLh, hL5, -⟩ := auto hNL CL
    have hRc : 2 * i + 1 < gradeCount P.n (g - 1) → ∀ C : Chain, C.P = P.sheared →
        C.s = gradeStart (g - 1) (2 * i + 1) → C.m = gradeLen P.n (g - 1) (2 * i + 1) →
        NodeOK P c.nmem A hp (c.nmem (R + 6 * i + 3)) (c.nmem (R + 6 * i + 3 + 1)) C
          (gradeGran (g - 1)) := by grind [UpEntry]
    obtain ⟨c', k, e, hk, hw', hA1, hA2, o30, w0, hdesc, hm, fr, frr, hrm, ho⟩ :=
      auto descU_execG hG hWn hw hu.r07 hg1 hu.r20 hA hu.r14 h35 h36
        hu.r12 hu.r22 hu.r23 rfl hi hn (fun C a b d => (auto hNL C).1) hLh hL5
        (fun h2 C a b d => (auto hRc h2 C).1)
        (fun h2 => by
          obtain_CR
          exact (auto hRc h2 CR).2.2.1)
        fun h2 => by
          obtain_CR
          exact (auto hRc h2 CR).2.2.2.1
    refine ⟨c', k, e, by omega, hw', hA1, hA2, o30, w0, hdesc, hm,
      fun r hr => fr r hr.not_desc hr.bk ?_ ?_ ?_ ?_ ?_ ?_ hr.ne_alloc,
      fun r hr => frr r (outB_bk hr) (by rintro rfl; grind), hrm,
      ho⟩ <;>
      (rintro rfl; have := hr.range; omega)
