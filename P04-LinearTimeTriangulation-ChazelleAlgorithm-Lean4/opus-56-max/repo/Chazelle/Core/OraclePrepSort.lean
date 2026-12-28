module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleZipMath

/-!
# Lemma 3.6 (WP-H), preprocessing part 1: sorting indices by two stored keys

`lexCmp` is a comparator for `SortR.sortStmt`: items `i < K` are compared by the pair of stored
keys `(K1[i], K2[i])` lexicographically (bases in `115000`, `115001`, the bound `K` in `115005`);
items `≥ K` come after, in their natural order.  `lexCmp_ok`: its contract `SortR.CmpOK`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {W A₀ B1 B2 K : ℕ}

/-- The lexicographic order of the stored key pairs. -/
def lexLe (m : ℕ → ℕ) (B1 B2 K a b : ℕ) : Bool :=
  if a < K then
    (if b < K then decide (m (B1 + a) < m (B1 + b) ∨ (m (B1 + a) = m (B1 + b) ∧
      m (B2 + a) ≤ m (B2 + b))) else true)
  else (if b < K then false else decide (a ≤ b))

attribute [grind =] lexLe

/-- **The comparator.** -/
def lexCmp : Stmt :=
  .ifLtN 30000 115005
    (.ifLtN 30001 115005
      (block [.addN 115002 115000 30000, .loadN 115003 115002, .addN 115002 115000 30001,
          .loadN 115004 115002] ;;
        .ifLtN 115003 115004 (.instr (.constN 30002 1))
          (.ifLtN 115004 115003 (.instr (.constN 30002 0))
            (block [.addN 115002 115001 30000, .loadN 115003 115002,
                .addN 115002 115001 30001, .loadN 115004 115002] ;;
              .ifLtN 115004 115003 (.instr (.constN 30002 0)) (.instr (.constN 30002 1)))))
      (.instr (.constN 30002 1)))
    (.ifLtN 30001 115005 (.instr (.constN 30002 0))
      (.ifLtN 30001 30000 (.instr (.constN 30002 0)) (.instr (.constN 30002 1))))

/-- The invariant of the comparator: the bases, the bound and the memory below `A₀`. -/
def LexJ (m₀ : ℕ → ℕ) (A₀ B1 B2 K : ℕ) (c : Config) : Prop :=
  c.nreg 115000 = B1 ∧ c.nreg 115001 = B2 ∧ c.nreg 115005 = K ∧ ∀ a, a < A₀ → c.nmem a = m₀ a

theorem lexJ_stable (m₀ : ℕ → ℕ) (A₀ B1 B2 K : ℕ) : SortR.JStable (LexJ m₀ A₀ B1 B2 K) A₀ := by
  grind [SortR.JStable, LexJ]

/-- **The contract of the comparator.** -/
theorem lexCmp_ok {P : Polygon} {m₀ : ℕ → ℕ}
    (hB1 : B1 + K ≤ A₀) (hB2 : B2 + K ≤ A₀) (hW : 1 ≤ W) (hAW : A₀ ≤ W) :
    SortR.CmpOK P W lexCmp {11} (LexJ m₀ A₀ B1 B2 K) (lexLe m₀ B1 B2 K) 20 := by
  intro c hw ⟨j1, j2, j3, j4⟩
  have hwr : wr (fun r => decide (r = 30002) || decide (115002 ≤ r ∧ r ≤ 115004)) lexCmp = true := by
    decide
  suffices H : ∃ c' k, Exec P W lexCmp c c' k ∧ k ≤ 20 ∧
      c'.nreg 30002 = (if lexLe m₀ B1 B2 K (c.nreg 30000) (c.nreg 30001) then 1 else 0) by
    obtain ⟨c', k, ex, hk⟩ := H
    have f := exec_frameB ex hwr
    have fr := WalkKey.exec_rframe ex (B := fun _ => false) (by decide)
    grind [LexJ]
  unfold lexCmp lexLe
  by_cases ha : c.nreg 30000 < K
  · refine spec_ifLtN_true (by omega) ?_
    by_cases hb : c.nreg 30001 < K
    · refine spec_ifLtN_true (by omega) ?_
      set a := c.nreg 30000
      set b := c.nreg 30001
      have ma2 : c.nmem (B2 + a) = m₀ (B2 + a) := by grind
      obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.addN 115002 115000 30000,
          .loadN 115003 115002, .addN 115002 115000 30001, .loadN 115004 115002]) c 4 c₁,
        c₁.nreg 115003 = m₀ (B1 + a) ∧ c₁.nreg 115004 = m₀ (B1 + b) ∧
          (agreesOn r c₁ c, r < 115002 ∨ 115004 < r) ∧ c₁.nmem = c.nmem := by
        exec_block
        all_goals grind
      have w₁ := e₁.wb_right
      refine_spec_seq_2
      by_cases hlt : m₀ (B1 + a) < m₀ (B1 + b)
      · refine_spec_ifLtN_true_4
        simp [ha, hb, hlt]
      refine spec_ifLtN_false (by omega) ?_
      by_cases hgt : m₀ (B1 + b) < m₀ (B1 + a)
      · refine spec_ifLtN_true (by omega) (spec_instr (Exec.constN w₁ 30002 0
          (Nat.zero_le _)) fun _ => ⟨by omega, ?_⟩)
        simp [ha, hb, hlt]; omega
      refine spec_ifLtN_false (by omega) ?_
      have heq : m₀ (B1 + a) = m₀ (B1 + b) := by omega
      obtain ⟨c₂, k₂, e₂, hk₂⟩ : runsEq P W (block [.addN 115002 115001 30000,
          .loadN 115003 115002, .addN 115002 115001 30001, .loadN 115004 115002]) c₁ 4 c₂,
        c₂.nreg 115003 = m₀ (B2 + a) ∧ c₂.nreg 115004 = m₀ (B2 + b) := by
        exec_block
        all_goals grind
      refine spec_seq ⟨c₂, k₂, e₂, ?_⟩
      by_cases h2 : m₀ (B2 + b) < m₀ (B2 + a)
      · refine spec_ifLtN_true (by omega) (spec_instr (Exec.constN e₂.wb_right 30002 0
          (Nat.zero_le _)) fun _ => ⟨by omega, ?_⟩)
        simp [ha, hb, heq]; omega
      · refine spec_ifLtN_false (by omega) (spec_instr (auto Exec.constN e₂.wb_right)
          fun _ => ⟨by omega, ?_⟩)
        simp [ha, hb, heq]; omega
    · refine spec_ifLtN_false (by omega) (spec_instr (auto Exec.constN) fun _ =>
        ⟨by omega, ?_⟩)
      simp [ha, hb]
  · refine spec_ifLtN_false (by omega) ?_
    by_cases hb : c.nreg 30001 < K
    · refine_spec_ifLtN_true_4
      simp [ha, hb]
    · refine spec_ifLtN_false (by omega) ?_
      by_cases hc : c.nreg 30001 < c.nreg 30000
      · refine spec_ifLtN_true hc (spec_instr (auto Exec.constN) fun _ =>
          ⟨by omega, ?_⟩)
        simp [ha, hb]; omega
      · refine spec_ifLtN_false hc (spec_instr (auto Exec.constN) fun _ => ⟨by omega, ?_⟩)
        simp [ha, hb]; omega
