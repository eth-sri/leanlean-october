/- The twenty coordinates are a chart on the affine space of consistent
marginals, independently of any positivity assumptions. -/
module
public import Glennie.Measurements

@[expose] public section
namespace Glennie.SubmissionR03
open Compact.Affine20
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

abbrev Chart := Fin 20 → ℝ

def Pair (p q : Fin 3 → Albert) (i j : Fin 3) := inner (p i) (q j)

def Doubly (M : Fin 3 → Fin 3 → ℝ) := ∀ i,
  M i 0 + M i 1 + M i 2 = 1 ∧ M 0 i + M 1 i + M 2 i = 1

def withPairs (c : Fin 3 → Fin 3 → Fin 3 → ℝ) : Ledger54 :=
  (c,fun i j => c i j 0 + c i j 1 + c i j 2,
     fun j k => c 0 j k + c 1 j k + c 2 j k,
     fun k i => c i 0 k + c i 1 k + c i 2 k)

def Consistent (L : Ledger54) := Doubly L.2.1 ∧ Doubly L.2.2.1 ∧ Doubly L.2.2.2 ∧
  withPairs L.1 = L

theorem pair_doubly {p q} (hp : Frame p) (hq : Frame q) : Doubly (Pair p q) := by
  intro i
  exact ⟨(pair_sum hq.sum_unit _).trans (hp.trace_one i), by
    unfold Pair
    simp only [inner_comm _ (q i), pair_sum hp.sum_unit,hq.trace_one]⟩

theorem summed (p q r) (h : r 0 + r 1 + r 2 = 1) (i j) :
    ledger p q r i j 0 + ledger p q r i j 1 + ledger p q r i j 2 = Pair p q i j :=
  pair_sum h _

theorem marginal (p q r : Fin 3 → Albert) (hp : p 0 + p 1 + p 2 = 1) (hq : q 0 + q 1 + q 2 = 1)
    (hr : r 0 + r 1 + r 2 = 1) :
    withPairs (ledger p q r) = (ledger p q r,Pair p q,Pair q r,Pair r p) := by
  unfold withPairs
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext i j
  · exact summed _ _ _ hr _ _
  · simp only [ledger_cyclic p]; exact summed _ _ _ hp _ _
  · simp only [ledger_cyclic p,ledger_cyclic q]; exact summed _ _ _ hq _ _

theorem consistent (T : Triple) (h : ∀ a, Frame (T a)) : Consistent (fullLedger T) :=
  ⟨pair_doubly (h f0) (h f1),pair_doubly (h f1) (h f2),pair_doubly (h f2) (h f0),
    marginal _ _ _ (h f0).sum_unit (h f1).sum_unit (h f2).sum_unit⟩

theorem consistent_decode (b) : Consistent (decode20 b) := by
  norm_num [Consistent,withPairs,Doubly,funext_iff,Fin.forall_fin_succ,decode20,decC,decP,decQ,decR,lift4,lift8,ext3]
  split_ands <;> ring

theorem encode_decode (b) : encode20 (decode20 b) = b := by
  funext i
  fin_cases i <;> norm_num [encode20,centred,decode20,decC,decP,decQ,decR,lift4,lift8,ext3,f0,f1] <;> ring

theorem decode_encode {L} (h : Consistent L) : decode20 (encode20 L) = L := by
  rcases L with ⟨c,p,q,r⟩
  simp [Consistent,withPairs,Doubly,funext_iff,Fin.forall_fin_succ] at h
  norm_num [funext_iff,Fin.forall_fin_succ,encode20,centred,decode20,decC,decP,decQ,decR,
    lift4,lift8,ext3,f0,f1]
  split_ands <;> linarith only [h]

@[fun_prop] theorem continuous_encode : Continuous encode20 := by
  unfold encode20 centred; fun_prop

@[fun_prop] theorem continuous_decode : Continuous decode20 := by
  unfold decode20 decC decP decQ decR lift4 lift8 ext3; fun_prop

end
end Glennie.SubmissionR03
