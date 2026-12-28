module

public import Chazelle.Auto
public import Chazelle.Core.UpPhase19

/-!
# WP-J up phase, part 20: all grades

`gradesL = while g < p + 1 do gradeB` and `gradesL_exec`: from `GradeInv` at grade `0` to
`GradeInv` at grade `p + 1`, at cost `upT n + 2` (`upT n = Σ_{g ≤ p} gT g`).
-/

namespace Chazelle.Core.Up

open Machine Programs Chazelle Chazelle.Core.L41

@[expose] public section

variable {n g κB κL h hp R S D : ℕ}

/-- **All grades.** -/
def gradesL (sB sL sG sP : Stmt) : Stmt := .whileLtN 170007 170006 (gradeB sB sL sG sP)

/-- The budget of grade `g`. -/
noncomputable def gT (κB κL : ℕ) (κG : ℕ → ℕ) (κO n g : ℕ) : ℕ :=
  gradeC κB κL κG κO n g + stepB κB κL κG κO g + 10

/-- **The cost bound of all grades.** -/
noncomputable def upT (κB κL : ℕ) (κG : ℕ → ℕ) (κO n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (topGrade n + 1), gT κB κL κG κO n j

section proofs

variable {O : OracleIface} {P : Polygon} {W : ℕ}

theorem sq_le_two_pow (p : ℕ) : (p + 3) ^ 2 ≤ 16 * 2 ^ p := by
  induction p with
  | zero => norm_num
  | succ k ih =>
    grind

/-- `γ'_{g+1}` is small against the word bound. -/
theorem gradeGran_succ_le (hn : 2 ≤ n) (hg : g ≤ topGrade n) :
    gradeGran (g + 1) + g + 3 ≤ 128 * n := by
  have h2 := two_pow_le_of_le_top hn hg
  have hsq := sq_le_two_pow g
  have h3 : 2 ^ Cost.ceilBeta (g + 1) ≤ 2 ^ (g + 1) := auto Nat.pow_le_pow_right _ (Cost.ceilBeta_le _)
  have hcl : Nat.clog 2 (g + 1) ≤ g + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h4 : (g + 1) * (Nat.clog 2 (g + 1) + 2) ≤ (g + 3) ^ 2 := by nlinarith
  grind

/-- **All grades.** -/
theorem gradesL_exec {sB sL sG : Stmt} {κG : ℕ → ℕ} (hB : BruteM sB κB)
    (hL : L41M O sL κL) (hGr : GranM sG κG) (hV : O.Valid) (hG : P.GoodEnv)
    (hWh : hostWords P.n ≤ W) (hn : 2 ≤ P.n) {c : Config} (hw : WordsBounded W c)
 (hI : GradeInv O P c 0 h hp R S D)
    (hW : c.nreg ALLOC + upT κB κL κG O.κ P.n ≤ W) :
    ∃ c' k h' R', Exec P W (gradesL sB sL sG O.prep) c c' k ∧
      k ≤ upT κB κL κG O.κ P.n + 2 ∧ WordsBounded W c' ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k ∧
      GradeInv O P c' (topGrade P.n + 1) h' hp R' S D ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output ∧
      (agreesOn r c' c, GK r) ∧
      (∀ r, OutB (bandOf r) → c'.rreg r = c.rreg r) := by
  set p := topGrade P.n with hp_def
  set F := gT κB κL κG O.κ P.n with hF
  obtain ⟨A0, hA0⟩ : ∃ A0, c.nreg ALLOC = A0 := by grind
  rw [hA0] at hW ⊢
  let I : Config → Prop := fun c' => ∃ g h' R', g ≤ p + 1 ∧ WordsBounded W c' ∧
    GradeInv O P c' g h' hp R' S D ∧ A0 ≤ c'.nreg ALLOC ∧
    c'.nreg ALLOC ≤ A0 + ∑ j ∈ Finset.range g, F j ∧
    sameBelow A0 c'.nmem c.nmem ∧ sameBelow A0 c'.rmem c.rmem ∧
    c'.output = c.output ∧ (agreesOn r c' c, GK r) ∧
    (∀ r, OutB (bandOf r) → c'.rreg r = c.rreg r)
  have hI0 : I c := by grind
  have hsplit : ∀ g, g < p + 1 → ∑ j ∈ Finset.Ico g (p + 1), F j =
      F g + ∑ j ∈ Finset.Ico (g + 1) (p + 1), F j := fun g hg =>
    Finset.sum_eq_sum_Ico_succ_bot hg F
  have htot : ∀ g, g ≤ p + 1 → ∑ j ∈ Finset.range g, F j + ∑ j ∈ Finset.Ico g (p + 1), F j =
      upT κB κL κG O.κ P.n := fun g hg => by
    unfold upT; rwd [← hp_def, ← hF, Finset.range_eq_Ico, Finset.sum_Ico_consecutive,
      Finset.range_eq_Ico]
  obtain ⟨c', k, e, ⟨g, h', R', hgp, hw', hI', a1, a2, mm, mr, mo, fr, frr⟩, htest, hk, hψ⟩ :=
    auto whileLtN_potential_lb' (W := W) (b := 170006) I
      (fun c' => ∑ j ∈ Finset.Ico (c'.nreg 170007) (p + 1), F j)
      (fun c' => c'.nreg ALLOC) _
      fun c2 ⟨g, h2, R2, hgp, hw2, hI2, a1, a2, mm, mr, mo, fr, frr⟩ htest => by
        rw [hI2.1.r07, hI2.2.2.2.2.1] at htest
        have hg : g ≤ p := by omega
        have hFg : F g = gradeC κB κL κG O.κ P.n g + stepB κB κL κG O.κ g + 10 := rfl
        obtain ⟨c3, k3, h3, R3, e3, hk3, hw3, b1, b2, hI3, m3, r3, o3, f3, ff3⟩ :=
          auto gradeB_exec hB hL hGr hV hG hWh hn hw2 hI2 hg _
            (by have := gradeGran_succ_le hn hg; grind)
        refine ⟨c3, k3, e3, ⟨g + 1, h3, R3, by omega, hw3, hI3, by omega, ?_,
          fun a ha => by rwd [m3, mm a ha],
          fun a ha => by rwd [r3, mr a ha], by rw [o3, mo],
          fun r hr => by rw [f3 r hr, fr r hr], fun r hr => by rw [ff3 r hr, frr r hr]⟩, ?_,
          by omega⟩
        · rw [Finset.sum_range_succ]; omega
        · rw [hI3.1.r07, hI2.1.r07]; grind
  have hgp' : g = p + 1 := by rw [hI'.1.r07, hI'.2.2.2.2.1] at htest; omega
  subst hgp'
  refine ⟨c', k, h', R', e, ?_, hw', a1, by omega, hI', mm, mr, mo, fr, frr⟩
  have := auto htot 0
  rw [hI.1.r07] at hk
  omega
