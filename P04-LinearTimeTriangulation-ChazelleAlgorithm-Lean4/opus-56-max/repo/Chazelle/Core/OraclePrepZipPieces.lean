module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepZipMath

/-!
# Lemma 3.6 (WP-H), preprocessing part 9: the pieces of the zipper on the RAM

* `arcPosS`: the walk position of an end of the arc at spine position `p` (`110203`), offset
  `o` (`110204`: `1` the start, `3` the end), into `110100`, `110101`;
* `eqS`: the flag of two equal keys (walk edges `110212`, `110210`, codes `110103`, `110211`);
* `adjS d`: the arc before (`d`) or after (`¬ d`) the located arc `120170` when the flag is set;
* `normS`: the normalised pair of `110299` and `110214` and its flag.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleQ

@[expose] public section

variable {P : Polygon} {W AB SB A p o : ℕ} {c : Config}

/-- **The walk position of an end of the arc at a spine position.** -/
def arcPosS : Stmt :=
  block [.addN 110200 120046 110203, .loadN 110201 110200, .addN 110202 110201 110201,
    .addN 110202 110202 110202, .addN 110202 110202 110201, .addN 110202 110202 120044,
    .addN 110202 110202 110204, .loadN 110100 110202, .addN 110202 110202 120011,
    .loadN 110101 110202]

section
variable (hw : WordsBounded W c)
include hw

theorem arcPosS_exec
    (hAB : c.nreg 120044 = AB) (hSB : c.nreg 120046 = SB) (h1 : c.nreg 120011 = 1)
    (hp : c.nreg 110203 = p) (hpA : p < A) (ho : c.nreg 110204 = o) (ho3 : o ≤ 3)
    (hj : c.nmem (SB + p) < A) (hSW : SB + A ≤ W) (hAW : AB + 5 * A ≤ W) :
    runsEq P W arcPosS c 10 c',
      FrameB (fun r => decide (r = 110100 ∨ r = 110101 ∨ (110200 ≤ r ∧ r ≤ 110202))) c c' ∧
      c'.nreg 110100 = c.nmem (AB + 5 * c.nmem (SB + p) + o) ∧
      c'.nreg 110101 = c.nmem (AB + 5 * c.nmem (SB + p) + o + 1) := by
  obtain ⟨c', k, e, hk, v1, v2⟩ : runsEq P W arcPosS c 10 c',
    c'.nreg 110100 = c.nmem (AB + 5 * c.nmem (SB + p) + o) ∧
      c'.nreg 110101 = c.nmem (AB + 5 * c.nmem (SB + p) + o + 1) := by
    exec_block
    · omega
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · refine_rfl_3
      · config_simp; rw [hSB, hp, hAB, ho]; grind
      · config_simp; rw [hSB, hp, hAB, ho, h1]; grind
  exact ⟨c', k, e, hk, auto exec_frameB, v1, v2⟩

/-- The flag of equal keys into `110213`. -/
def eqS : Stmt :=
  ifEq 110212 110210 (ifEq 110103 110211 (.instr (.constN 110213 1)) (.instr (.constN 110213 0)))
    (.instr (.constN 110213 0))

theorem eqS_exec (hW : 1 ≤ W) :
    runs P W eqS c 9 c', FrameB (fun r => decide (r = 110213)) c c' ∧
      c'.nreg 110213 = (if c.nreg 110212 = c.nreg 110210 ∧ c.nreg 110103 = c.nreg 110211
        then 1 else 0) := by
  suffices H : ∃ c' k, Exec P W eqS c c' k ∧ k ≤ 9 ∧
      c'.nreg 110213 = (if c.nreg 110212 = c.nreg 110210 ∧ c.nreg 110103 = c.nreg 110211
        then 1 else 0) by
    obtain ⟨c', k, e, hk, v⟩ := H
    exact ⟨c', k, e, hk, exec_frameB e (by decide), v⟩
  unfold eqS
  by_cases h1 : c.nreg 110212 = c.nreg 110210
  · by_cases h2 : c.nreg 110103 = c.nreg 110211
    · exact ⟨_, _, ifEq_eq_exec h1 (ifEq_eq_exec h2 (Exec.constN hw 110213 1 hW)), by grind⟩
    · obtain ⟨k', e', hk'⟩ := ifEq_ne_exec (P := P) (S := .instr (.constN 110213 1)) h2
        (Exec.constN hw 110213 0 (Nat.zero_le _))
      exact ⟨_, _, ifEq_eq_exec h1 e', by grind⟩
  · obtain ⟨k'⟩ := ifEq_ne_exec (P := P)
      (S := ifEq 110103 110211 (.instr (.constN 110213 1)) (.instr (.constN 110213 0))) h1
      (Exec.constN hw 110213 0 (Nat.zero_le _))
    grind

/-- The arc before (`true`) or after (`false`) the located arc, when the flag is set, into
`110214`. -/
def adjS : Bool → Stmt
  | true => ifEq 110213 120011
      (.ifLtN 120012 120170 (.instr (.subN 110214 120170 120011))
        (.instr (.subN 110214 120030 120011)))
      (.instr (.copyN 110214 120170))
  | false => ifEq 110213 120011
      (.instr (.addN 110214 120170 120011) ;;
        .ifLtN 110214 120030 .skip (.instr (.constN 110214 0)))
      (.instr (.copyN 110214 120170))

/-- The adjusted arc. -/
def adjN (d : Bool) (A q e : ℕ) : ℕ :=
  if e = 1 then (if d then predP A q else succP A q) else q

theorem adjS_exec (d : Bool)
    (h1 : c.nreg 120011 = 1) (h0 : c.nreg 120012 = 0) (hA : c.nreg 120030 = A)
    (hq : c.nreg 120170 < A) (hW : A + 1 ≤ W) :
    runs P W (adjS d) c 12 c', FrameB (fun r => decide (r = 110214)) c c' ∧
      c'.nreg 110214 = adjN d A (c.nreg 120170) (c.nreg 110213) := by
  suffices H : ∃ c' k, Exec P W (adjS d) c c' k ∧ k ≤ 12 ∧
      c'.nreg 110214 = adjN d A (c.nreg 120170) (c.nreg 110213) by
    obtain ⟨c', k, e, hk, v⟩ := H
    exact ⟨c', k, e, hk, exec_frameB e (by cases d <;> decide), v⟩
  obtain ⟨q, hqd⟩ : ∃ q, c.nreg 120170 = q := by grind
  rw [hqd] at hq ⊢
  unfold adjN
  by_cases he : c.nreg 110213 = 1
  · have he' : c.nreg 110213 = c.nreg 120011 := by omega
    rw [ite_eq_left he]
    cases d
    · simp only [Bool.false_eq_true, ite_false]
      unfold adjS
      have e1 := auto Exec.addN (P := P) hw 110214 120170 120011
      unfold succP
      by_cases hs : q + 1 < A
      · exact ⟨_, _, ifEq_eq_exec he' (e1 ;; auto .ifLtN_true _ (.skip e1.wb_right)), by grind⟩
      · exact ⟨_, _, ifEq_eq_exec he' (e1 ;; auto .ifLtN_false _
          (Exec.constN e1.wb_right 110214 0 (Nat.zero_le _))), by grind⟩
    · simp only [ite_true]
      unfold adjS predP
      by_cases hz : q = 0
      · exact ⟨_, _, ifEq_eq_exec he' (auto .ifLtN_false _ (Exec.subN hw 110214 120030 120011)),
          by grind⟩
      · exact ⟨_, _, ifEq_eq_exec he' (auto .ifLtN_true _ (Exec.subN hw 110214 120170 120011)),
          by grind⟩
  · have he' : c.nreg 110213 ≠ c.nreg 120011 := by omega
    rw [ite_eq_right he]
    cases d <;>
    · unfold adjS
      obtain ⟨k', e', hk'⟩ := ifEq_ne_exec he' (Exec.copyN hw 110214 120170)
      exact ⟨_, _, e', by omega, by config_simp; exact hqd⟩

/-- The normalised pair of `110299` and `110214`: minimum `110291`, maximum `110292`, flag
`110290` (`1` iff the minimum plus two is at most the maximum). -/
def normS : Stmt :=
  .ifLtN 110299 110214 (block [.copyN 110291 110299, .copyN 110292 110214])
      (block [.copyN 110291 110214, .copyN 110292 110299]) ;;
    .instr (.addN 110215 110291 120011) ;;
      .ifLtN 110215 110292 (.instr (.constN 110290 1)) (.instr (.constN 110290 0))

theorem normS_exec
    (h1 : c.nreg 120011 = 1) (hW : c.nreg 110299 + 1 ≤ W) (hW' : c.nreg 110214 + 1 ≤ W) :
    runs P W normS c 12 c',
      FrameB (fun r => decide (110290 ≤ r ∧ r ≤ 110292) || decide (r = 110215)) c c' ∧
      (normP (c.nreg 110299) (c.nreg 110214) = none → c'.nreg 110290 = 0) ∧
      ∀ x, normP (c.nreg 110299) (c.nreg 110214) = some x →
        c'.nreg 110290 = 1 ∧ c'.nreg 110291 = x.1 ∧ c'.nreg 110292 = x.2 := by
  have hwr : wr (fun r => decide (110290 ≤ r ∧ r ≤ 110292) || decide (r = 110215)) normS = true := by
    decide
  obtain ⟨a, ha⟩ : ∃ a, c.nreg 110299 = a := by grind
  obtain ⟨b, hb⟩ : ∃ b, c.nreg 110214 = b := by grind
  rw [ha, hb]; rw [ha] at hW; rw [hb] at hW'
  -- the ordered pair
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runs P W (.ifLtN 110299 110214
      (block [.copyN 110291 110299, .copyN 110292 110214])
      (block [.copyN 110291 110214, .copyN 110292 110299])) c 4 c₁,
    c₁.nreg 110291 = min a b ∧ c₁.nreg 110292 = max a b ∧
      keeps c₁ c [110291, 110292] := by
    by_cases h : a < b
    · refine_spec_ifLtN_true
      grind
    · refine_spec_ifLtN_false_2
      grind
  have w₁ := e₁.wb_right
  have g1 : c₁.nreg 120011 = 1 := by grind
  have e₂ := auto Exec.addN (P := P) w₁ 110215 110291 120011
  have w₂ := e₂.wb_right
  set c₂ := { c₁ with nreg := upd c₁.nreg 110215 (c₁.nreg 110291 + c₁.nreg 120011) }
    with hc₂
  have x15 : c₂.nreg 110215 = min a b + 1 := by grind
  have x92 : c₂.nreg 110292 = max a b := by grind
  have x91 : c₂.nreg 110291 = min a b := by grind
  by_cases hf : min a b + 2 ≤ max a b
  · have ht : c₂.nreg 110215 < c₂.nreg 110292 := by omega
    have ex := Exec.seq e₁ (Exec.seq e₂ (Exec.ifLtN_true (e := .instr (.constN 110290 0)) ht
      (auto Exec.constN w₂ 110290 1)))
    refine ⟨_, _, ex, by omega, exec_frameB ex hwr, fun hn => ?_, fun x hx => ?_⟩
    · unfold normP at hn; grind
    · unfold normP at hx; grind
  · have ht : ¬ c₂.nreg 110215 < c₂.nreg 110292 := by omega
    have ex := Exec.seq e₁ (Exec.seq e₂ (Exec.ifLtN_false (t := .instr (.constN 110290 1)) ht
      (Exec.constN w₂ 110290 0 (Nat.zero_le _))))
    refine ⟨_, _, ex, by omega, exec_frameB ex hwr, by grind, fun x hx => ?_⟩
    unfold normP at hx; grind
