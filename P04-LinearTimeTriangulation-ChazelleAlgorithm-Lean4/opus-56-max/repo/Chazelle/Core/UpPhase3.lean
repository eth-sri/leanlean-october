module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.UpPhase2

/-!
# WP-J up phase, part 3: the descriptor of a merged chain

`unionS`: reserve five words at the allocator and write there the descriptor of the union of the
two consecutive chains described at `160035` and `160036` (Lemma 4.1's `descS`) (`unionS_exec`).
-/

namespace Chazelle.Core.Up

open Machine Machine.Stmt Programs Chazelle Chazelle.Core.L41 WalkKey

@[expose] public section

variable {c : Config} {TD pl pr hp : ℕ}

/-- Reserve the descriptor. -/
def unionB : Stmt := block [.copyN 160037 9999, .addN 9999 9999 170023, .constN 160024 1]

/-- **The descriptor of the union of two consecutive chains.** -/
def unionS : Stmt := .seq unionB descS

section proofs

variable {P : Polygon} {W : ℕ}

theorem unionB_exec (hw : WordsBounded W c) (hA : c.nreg ALLOC = TD)
    (h23 : c.nreg 170023 = 5) (hW : TD + 5 ≤ W) :
    runsEq P W unionB c 3 c', WordsBounded W c' ∧
      c'.nreg 160037 = TD ∧ c'.nreg ALLOC = TD + 5 ∧ c'.nreg 160024 = 1 ∧
      keeps c' c [160037, 160024, ALLOC] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  rw_ALLOC
  exec_block
  all_goals try (config_simp; (try simp only [hA, h23]); omega)
  refine ⟨rfl, ‹_›, by grind, by grind,
    by config_simp, fun r a1 a2 a3 => ?_, rfl, rfl, rfl, rfl⟩
  simp only
  repeat (rw [auto Machine.upd_other])

/-- **The descriptor of the union on the RAM** (whole host). -/
theorem unionS_exec (hG : P.GoodEnv) (hWn : P.n + 3 ≤ W) (hw : WordsBounded W c)
 {C₁ C₂ : Chain} (hA : c.nreg ALLOC = TD)
    (h35 : c.nreg 160035 = pl) (h36 : c.nreg 160036 = pr) (h23 : c.nreg 170023 = 5)
    (hd1 : ChainDescAt c.nmem pl P.sheared (Host.whole P.n) C₁)
    (hd2 : ChainDescAt c.nmem pr P.sheared (Host.whole P.n) C₂)
    (hh1 : c.nmem pl = hp) (hh2 : c.nmem pr = hp) (hhp : hp + 7 ≤ TD)
    (hP1 : C₁.P = P.sheared) (hP2 : C₂.P = P.sheared) (hs : C₂.s = C₁.s + C₁.m)
    (hn : C₁.s + C₁.m + C₂.m + 1 ≤ P.n) (hlo : pl + 5 ≤ TD) (hlo' : pr + 5 ≤ TD)
    (hW : TD + 5 ≤ W) :
    runs P W unionS c 303 c', WordsBounded W c' ∧
      c'.nreg ALLOC = TD + 5 ∧ c'.nreg 160037 = TD ∧ c'.nmem TD = hp ∧
      (∀ C : Chain, C.P = P.sheared → C.s = C₁.s → C.m = C₁.m + C₂.m →
        ChainDescAt c'.nmem TD P.sheared (Host.whole P.n) C) ∧
      (∀ a, (a < TD ∨ TD + 5 ≤ a) → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, ¬ DescRG r → Bk r = false → r ≠ 160037 → r ≠ 160024 → r ≠ ALLOC) ∧
      (∀ r, Bk r = false → r ≠ 160049 → c'.rreg r = c.rreg r) ∧ c'.rmem = c.rmem ∧
      c'.output = c.output := by
  have_hAl
  obtain ⟨c1, k1, e1, hk1, hw1, u37, uA, u24, fr1, hm1, hrr1⟩ :=
    auto unionB_exec (P := P)
  obtain ⟨c2, k2, e2, hk2, hw2, -, t0, t1, t2, t3, t4⟩ :=
    auto descS_exec hG hWn hw1 _
      _ u37 u24 (by rwa [hm1]) (by rwa [hm1]) hP1 hP2 hs
      hn hlo hlo' hW
  have hlen : C₁.m + C₂.m + 1 ≤ C₁.P.n := by
    rw [hP1, show P.sheared.n = P.n from shear_n _ _]; omega
  have mem2 : sameBelow TD c2.nmem c1.nmem := by grind
  refine ⟨c2, k1 + k2, .seq e1 e2, by omega, hw2,
    by grind,
    by grind,
    by grind, fun C hCP hCs hCm => ?_,
    by grind⟩
  rw [show C = (jOf C₁ C₂ hlen).whole from chain_eq (by rw [hCP, jOf_whole_P, hP1]) (by rw [hCs, jOf_whole_s])
        (by rw [hCm, jOf_whole_m])]; exact (by
               refine descWhole hlen (by grind) hs (auto chainDescAt_agree (by rwa [hm1]) hlo _ hhp mem2) (auto chainDescAt_agree (by rwa [hm1]) hlo' _ hhp mem2) ?_ t1 t2 t3 ?_
               all_goals grind)
