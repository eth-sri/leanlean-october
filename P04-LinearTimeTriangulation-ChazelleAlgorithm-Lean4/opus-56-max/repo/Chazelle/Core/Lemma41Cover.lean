module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# WP-J, part 1: the greedy dyadic cover of Lemma 4.1

The portion `[x, b]` of the curve is cut greedily: at the current position `x`, take the largest
grade `g < λ` with `2^g ∣ x` and `x + 2^g ≤ b` (`nextG`), emit the piece `(g, x)`, continue at
`x + 2^g` (`cover`). The pieces are aligned full chains of grades `< λ` and tile `[x, b]`
(`cover_sum`, `mem_cover`). There are at most `2λ` of them when `b - x ≤ 2^λ` (`cover_length_le`).
-/

namespace Chazelle.Core.L41

@[expose] public section

variable {b x g g' lam : ℕ}

/-- The grade condition at `x`. -/
def GradeOK (b x g : ℕ) : Prop := 2 ^ g ∣ x ∧ x + 2 ^ g ≤ b

attribute [grind =] GradeOK

instance (b x g : ℕ) : Decidable (GradeOK b x g) := by unfold GradeOK; infer_instance

/-- **The greedy grade**: the largest `g ≤ λ - 1` with `2^g ∣ x` and `x + 2^g ≤ b`. -/
def nextG (lam b x : ℕ) : ℕ := Nat.findGreatest (GradeOK b x) (lam - 1)

attribute [grind =] nextG

theorem gradeOK_zero (h : x < b) : GradeOK b x 0 := by grind

theorem gradeOK_mono (h : GradeOK b x g) (hg : g' ≤ g) : GradeOK b x g' :=
  ⟨(Nat.pow_dvd_pow 2 hg).trans h.1, by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hg; grind⟩

theorem nextG_spec (h : x < b) : GradeOK b x (nextG lam b x) :=
  Nat.findGreatest_spec (P := GradeOK b x) (Nat.zero_le _) (gradeOK_zero h)

theorem nextG_le (lam b x : ℕ) : nextG lam b x ≤ lam - 1 := Nat.findGreatest_le _

theorem le_nextG (hg : g ≤ lam - 1) (h : GradeOK b x g) : g ≤ nextG lam b x :=
  Nat.le_findGreatest hg h

/-- The greedy grade is maximal. -/
theorem not_gradeOK_succ (hl : nextG lam b x + 1 ≤ lam - 1) :
    ¬ GradeOK b x (nextG lam b x + 1) := fun h => by
  have := le_nextG hl h; omega

/-- **The greedy cover** of `[x, b]` (pieces `(grade, start)`). -/
def cover (lam b x : ℕ) : List (ℕ × ℕ) :=
  if h : x < b then (nextG lam b x, x) :: cover lam b (x + 2 ^ nextG lam b x) else []
termination_by b - x
decreasing_by have := Nat.one_le_two_pow (n := nextG lam b x); omega

theorem cover_of_lt (h : x < b) :
    cover lam b x = (nextG lam b x, x) :: cover lam b (x + 2 ^ nextG lam b x) := by
  grind [cover]

theorem cover_of_ge (h : b ≤ x) : cover lam b x = [] := by
  grind [cover]

/-- Induction along the cover (on `b - x`). -/
theorem cover_ind {Pr : ℕ → Prop}
    (h : ∀ x, (∀ y, b - y < b - x → Pr y) → Pr x) (x : ℕ) : Pr x := by
  suffices H : ∀ d x, b - x = d → Pr x from H _ x rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih => grind

theorem step_lt (h : x < b) : b - (x + 2 ^ nextG lam b x) < b - x := by
  grind

/-- **The pieces are aligned full chains** inside `[x, b]`. -/
theorem mem_cover (x : ℕ) : ∀ q ∈ cover lam b x,
    q.1 ≤ lam - 1 ∧ 2 ^ q.1 ∣ q.2 ∧ x ≤ q.2 ∧ q.2 + 2 ^ q.1 ≤ b := by
  induction x using cover_ind (b := b) with
  | h x ih =>
    grind [cover_of_lt, cover_of_ge, nextG_spec, nextG_le]

/-- **The pieces tile `[x, b]`.** -/
theorem cover_sum (x : ℕ) :
    ((cover lam b x).map fun q => 2 ^ q.1).sum = b - x := by
  induction x using cover_ind (b := b) with
  | h x ih =>
    by_cases hx : x < b
    all_goals grind [cover_of_lt, cover_of_ge, nextG_spec]

/-- The descending phase: from a position aligned to `2^h` with less than `2^h` to go, at most
`h` pieces. -/
theorem cover_length_desc (h : ℕ) : ∀ x, h ≤ lam → 2 ^ h ∣ x → b - x < 2 ^ h →
    (cover lam b x).length ≤ h := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro x hl hd hb
    by_cases hx : x < b
    · rw [cover_of_lt hx, List.length_cons]
      set g := nextG lam b x with hg
      have_hs
      omega
    grind [cover_of_ge]

section
variable (hl : 1 ≤ lam)
include hl

/-- The ascending phase. -/
theorem cover_length_asc (x : ℕ) : ∀ h, h < lam → 2 ^ h ∣ x →
    b - x ≤ 2 ^ lam → (cover lam b x).length ≤ 2 * lam - h := by
  induction x using cover_ind with
  | h x ih =>
    intro h hh hd hb
    by_cases hx : x < b
    · rw [cover_of_lt hx, List.length_cons]
      set_g
      have hd' := Nat.dvd_add hs.1 dvd_rfl
      by_cases hA : b < x + 2 ^ (g + 1)
      · have := auto cover_length_desc (lam := lam) (b := b) g (x + 2 ^ g)
        omega
      · push Not at hA
        by_cases hB : g + 1 ≤ lam - 1
        · have hnd : ¬ 2 ^ (g + 1) ∣ x := fun hc => auto not_gradeOK_succ
          have hhg : h ≤ g := by
            by_contra hc
            exact hnd ((Nat.pow_dvd_pow 2 (by omega)).trans hd)
          obtain_k
          omega
        · by_cases hC : b - (x + 2 ^ g) < 2 ^ g
          · omega
          · rw [auto cover_of_lt]
            have hng : nextG lam b (x + 2 ^ g) = g := by
              have h1 := auto le_nextG _ (show GradeOK b (x + 2 ^ g) g by grind)
              grind [nextG_le]
            grind [cover_of_ge]
    grind [cover_of_ge]

/-- **At most `2λ` pieces.** -/
theorem cover_length_le (hb : b - x ≤ 2 ^ lam) :
    (cover lam b x).length ≤ 2 * lam := by
  have := auto cover_length_asc hl x 0 _ (by simp)
  omega
