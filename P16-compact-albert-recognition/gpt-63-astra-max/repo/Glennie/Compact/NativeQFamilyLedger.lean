module
public import Glennie.Compact.AffineChart

@[expose] public section
noncomputable section
namespace Glennie.SubmissionR03
open Compact.Affine20

def probes (p : Fin 3 → Albert) : Option (Fin 2) → Albert
  | none => 1
  | some s => framePower p s

def same {I J K : Type} (p p' : I → Albert) (q q' : J → Albert) (r r' : K → Albert) :=
  ∀ i j k, inner (jordan (p i) (q j)) (r k) = inner (jordan (p' i) (q' j)) (r' k)

variable {p p' : Fin 3 → Albert} {I J : Type} {q q' : I → Albert} {r r' : J → Albert}

theorem cyclic : same p p' q q' r r' ↔ same q q' r r' p p' := by
  unfold same
  simp only [inner_jordan_associative, inner_comm (p _), inner_comm (p' _)]
  exact ⟨fun h _ _ _ => h _ _ _, fun h _ _ _ => h _ _ _⟩

/-- In any slot the three idempotents can be replaced by 1, X and X². -/
theorem change_slot (h : Frame p) (h' : Frame p') :
    same p p' q q' r r' ↔ same q q' r r' (probes p) (probes p') := by
  rw [cyclic]
  unfold same
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp [Option.forall, Fin.forall_fin_succ, probes, framePower, b0,
    h.square, h'.square]
  rw [← pair_sum h.sum_unit, ← pair_sum h'.sum_unit]
  simp only [encoder, inner_add_right, inner_sub_right]
  grind

private theorem trace_power (h : Frame p) (s) : trace (framePower p s) = if s = b0 then 0 else 2 := by
  unfold framePower
  split <;> simp [h.encoder_trace, h.square, h.trace_one]; norm_num

private theorem single (T : Triple) (v) (h : Frame (T v)) (s) :
    qSingle T v s = if s = b0 then 2 else 0 := by
  fin_cases s
  · exact h.encoder_norm
  · exact h.cubic

variable (T S : Triple) (hT : ∀ a, Frame (T a)) (hS : ∀ a, Frame (S a))
include hT hS

set_option maxHeartbeats 500000 in
theorem q26_eq_iff_fullLedger_eq :
    q26 T = q26 S ↔ fullLedger T = fullLedger S := by
  have hl : fullLedger T = fullLedger S ↔
      same (T f0) (S f0) (T f1) (S f1) (T f2) (S f2) := by
    refine ⟨fun h i j k => congrArg (fun L : Ledger54 => L.1 i j k) h,fun h => ?_⟩
    have e : (fullLedger T).1 = (fullLedger S).1 := by funext i j k; exact h i j k
    rw [← (consistent _ hT).2.2.2,← (consistent _ hS).2.2.2,e]
  rw [hl, change_slot (hT _) (hS _), change_slot (hT _) (hS _), change_slot (hT _) (hS _)]
  simp only [same, Option.forall, Fin.forall_fin_two, probes, jordan_unit_left,
    jordan_unit_right, show ∀ a b, inner (jordan a b) 1 = inner a b by simp [inner],
    inner_unit_right, show ∀ x, inner 1 x = trace x by simp [inner],
    trace_power (hT _), trace_power (hS _), inner_comm (framePower (T f0) _) (framePower (T f2) _),
    inner_comm (framePower (S f0) _) (framePower (S f2) _), q26, Matrix.vecCons_inj,
    single T _ (hT _), single S _ (hS _), qPair, qTriple, b0, b1, true_and, and_true]
  simp only [inner]
  grind only

theorem q20_eq_iff_fullLedger_eq :
    q20 T = q20 S ↔ fullLedger T = fullLedger S := by
  rw [← q26_eq_iff_fullLedger_eq T S hT hS]
  constructor
  · intro h
    unfold q26
    iterate 6 rw [Matrix.vecCons_inj, single T _ (hT _), single S _ (hS _), eq_self, true_and]
    exact h
  · exact fun h => funext fun i => congrFun h _

end Glennie.SubmissionR03
