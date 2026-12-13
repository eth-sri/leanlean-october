module
public import Glennie.Theorems.Frames
public import Glennie.Compact.Affine20.Relabel
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module

@[expose] public section
namespace Glennie.Compact.NativeQFamilyLedger
open Glennie Glennie.Compact.Affine20
noncomputable section
set_option autoImplicit false

def framePower (p : Fin 3 → Albert) (s : Fin 2) : Albert :=
  if s = 0 then encoder p else jordan (encoder p) (encoder p)

def qSingle (T : Triple) (v : Fin 3) (s : Fin 2) : ℝ :=
  inner (framePower (T v) 0) (framePower (T v) s)

def qPair (T : Triple) (v w : Fin 3) (s t : Fin 2) : ℝ :=
  inner (framePower (T v) s) (framePower (T w) t)

def qTriple (T : Triple) (s t u : Fin 2) : ℝ :=
  trace (jordan (jordan (framePower (T 0) s) (framePower (T 1) t)) (framePower (T 2) u))

def q26 (T : Triple) : Fin 26 → ℝ := ![
  qSingle T 0 0, qSingle T 0 1, qSingle T 1 0, qSingle T 1 1,
  qSingle T 2 0, qSingle T 2 1,
  qPair T 0 1 0 0, qPair T 0 1 0 1, qPair T 0 1 1 0, qPair T 0 1 1 1,
  qPair T 1 2 0 0, qPair T 1 2 0 1, qPair T 1 2 1 0, qPair T 1 2 1 1,
  qPair T 2 0 0 0, qPair T 2 0 0 1, qPair T 2 0 1 0, qPair T 2 0 1 1,
  qTriple T 0 0 0, qTriple T 0 0 1, qTriple T 0 1 0, qTriple T 0 1 1,
  qTriple T 1 0 0, qTriple T 1 0 1, qTriple T 1 1 0, qTriple T 1 1 1]

theorem qSingle_frame (T : Triple) (hT : ∀ v, Frame (T v))
    (v : Fin 3) (s : Fin 2) : qSingle T v s = if s = 0 then 2 else 0 := by
  fin_cases s
  · simpa [qSingle, framePower] using frame_encoder_norm (T v) (hT v)
  · change trace (jordan (encoder (T v)) (jordan (encoder (T v)) (encoder (T v)))) = 0
    rw [frame_encoder_cube (T v) (hT v)]; exact frame_encoder_trace (T v) (hT v)

private theorem framePower_eq (p : Fin 3 → Albert) (hp : Frame p) (s : Fin 2) :
    framePower p s = if s = 0 then p 2 - p 0 else p 2 + p 0 := by
  fin_cases s
  · rfl
  · simpa [framePower] using frame_encoder_square p hp

private theorem atom_eq_moment (p : Fin 3 → Albert) (hp : Frame p) (i : Fin 3) :
    p i = match i with
      | 0 => (1 / 2 : ℝ) • (framePower p 1 - framePower p 0)
      | 1 => 1 - framePower p 1
      | 2 => (1 / 2 : ℝ) • (framePower p 1 + framePower p 0) := by
  have h1 : framePower p 1 = p 2 + p 0 := by simpa [framePower] using frame_encoder_square p hp
  have h0 : framePower p 0 = p 2 - p 0 := rfl
  have hs := hp.sum_unit
  match i with
  | 0 => rw [h1, h0]; module
  | 1 => rw [h1, ← hs]; abel
  | 2 => rw [h1, h0]; module

theorem q26_eq_of_ledger54_eq (T S : Triple)
    (hT : ∀ v, Frame (T v)) (hS : ∀ v, Frame (S v))
    (h : ledger54 T = ledger54 S) : q26 T = q26 S := by
  have hC : ∀ i j k, trace (jordan (jordan (T 0 i) (T 1 j)) (T 2 k)) =
      trace (jordan (jordan (S 0 i) (S 1 j)) (S 2 k)) := fun i j k =>
    congrFun (congrFun (congrFun (congrArg Prod.fst h) i) j) k
  have hP : ∀ i j, inner (T 0 i) (T 1 j) = inner (S 0 i) (S 1 j) := fun i j =>
    congrFun (congrFun (congrArg (fun L => L.2.1) h) i) j
  have hQ : ∀ j k, inner (T 1 j) (T 2 k) = inner (S 1 j) (S 2 k) := fun j k =>
    congrFun (congrFun (congrArg (fun L => L.2.2.1) h) j) k
  have hR : ∀ k i, inner (T 2 k) (T 0 i) = inner (S 2 k) (S 0 i) := fun k i =>
    congrFun (congrFun (congrArg (fun L => L.2.2.2) h) k) i
  have hpair (u v : Fin 3) (huv : ∀ i j, inner (T u i) (T v j) = inner (S u i) (S v j))
      (s t : Fin 2) : qPair T u v s t = qPair S u v s t := by
    simp only [qPair, framePower_eq _ (hT _), framePower_eq _ (hS _)]
    fin_cases s <;> fin_cases t <;>
      simp [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, huv]
  have htr (s t u : Fin 2) : qTriple T s t u = qTriple S s t u := by
    simp only [qTriple, framePower_eq _ (hT _), framePower_eq _ (hS _)]
    fin_cases s <;> fin_cases t <;> fin_cases u <;>
      simp [jordan_add_left, jordan_add_right, jordan_sub_left, jordan_sub_right,
        trace_add, trace_sub, hC]
  funext n
  fin_cases n <;> simp [q26, qSingle_frame T hT, qSingle_frame S hS,
    hpair 0 1 hP, hpair 1 2 hQ, hpair 2 0 hR, htr]

theorem ledger54_eq_of_q26_eq (T S : Triple)
    (hT : ∀ a, Frame (T a)) (hS : ∀ a, Frame (S a))
    (h : q26 T = q26 S) : ledger54 T = ledger54 S := by
  have ht0 (p : Fin 3 → Albert) (hp : Frame p) : trace (framePower p 0) = 0 :=
    frame_encoder_trace p hp
  have ht1 (p : Fin 3 → Albert) (hp : Frame p) : trace (framePower p 1) = 2 :=
    frame_encoder_norm p hp
  have hxy : ∀ s t : Fin 2, inner (framePower (T 0) s) (framePower (T 1) t) =
      inner (framePower (S 0) s) (framePower (S 1) t) := fun s t => by
    fin_cases s <;> fin_cases t
    · exact congrFun h (6 : Fin 26)
    · exact congrFun h (7 : Fin 26)
    · exact congrFun h (8 : Fin 26)
    · exact congrFun h (9 : Fin 26)
  have hyz : ∀ s t : Fin 2, inner (framePower (T 1) s) (framePower (T 2) t) =
      inner (framePower (S 1) s) (framePower (S 2) t) := fun s t => by
    fin_cases s <;> fin_cases t
    · exact congrFun h (10 : Fin 26)
    · exact congrFun h (11 : Fin 26)
    · exact congrFun h (12 : Fin 26)
    · exact congrFun h (13 : Fin 26)
  have hzx : ∀ s t : Fin 2, inner (framePower (T 2) s) (framePower (T 0) t) =
      inner (framePower (S 2) s) (framePower (S 0) t) := fun s t => by
    fin_cases s <;> fin_cases t
    · exact congrFun h (14 : Fin 26)
    · exact congrFun h (15 : Fin 26)
    · exact congrFun h (16 : Fin 26)
    · exact congrFun h (17 : Fin 26)
  have hxz : ∀ s t : Fin 2, inner (framePower (T 0) s) (framePower (T 2) t) =
      inner (framePower (S 0) s) (framePower (S 2) t) := fun s t => by
    rw [inner_comm, hzx t s, inner_comm]
  have hxyz : ∀ s t u : Fin 2,
      trace (jordan (jordan (framePower (T 0) s) (framePower (T 1) t)) (framePower (T 2) u)) =
      trace (jordan (jordan (framePower (S 0) s) (framePower (S 1) t)) (framePower (S 2) u)) :=
    fun s t u => by
      fin_cases s <;> fin_cases t <;> fin_cases u
      · exact congrFun h (18 : Fin 26)
      · exact congrFun h (19 : Fin 26)
      · exact congrFun h (20 : Fin 26)
      · exact congrFun h (21 : Fin 26)
      · exact congrFun h (22 : Fin 26)
      · exact congrFun h (23 : Fin 26)
      · exact congrFun h (24 : Fin 26)
      · exact congrFun h (25 : Fin 26)
  have hpair (u v : Fin 3)
      (huv : ∀ s t : Fin 2, inner (framePower (T u) s) (framePower (T v) t) =
        inner (framePower (S u) s) (framePower (S v) t)) (i j : Fin 3) :
      inner (T u i) (T v j) = inner (S u i) (S v j) := by
    rw [atom_eq_moment (T u) (hT u) i, atom_eq_moment (T v) (hT v) j,
      atom_eq_moment (S u) (hS u) i, atom_eq_moment (S v) (hS v) j]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_unit_left, inner_unit_right,
        trace_add, trace_sub, trace_smul,
        ht0 _ (hT _), ht1 _ (hT _), ht0 _ (hS _), ht1 _ (hS _), huv]
  refine Prod.ext (funext fun i => funext fun j => funext fun k => ?_)
    (Prod.ext (funext fun i => funext fun j => hpair 0 1 hxy i j)
      (Prod.ext (funext fun j => funext fun k => hpair 1 2 hyz j k)
        (funext fun k => funext fun i => hpair 2 0 hzx k i)))
  change trace (jordan (jordan (T 0 i) (T 1 j)) (T 2 k)) =
    trace (jordan (jordan (S 0 i) (S 1 j)) (S 2 k))
  rw [atom_eq_moment (T 0) (hT 0) i, atom_eq_moment (T 1) (hT 1) j, atom_eq_moment (T 2) (hT 2) k,
    atom_eq_moment (S 0) (hS 0) i, atom_eq_moment (S 1) (hS 1) j, atom_eq_moment (S 2) (hS 2) k]
  have hxy' : ∀ s t : Fin 2, trace (jordan (framePower (T 0) s) (framePower (T 1) t)) =
      trace (jordan (framePower (S 0) s) (framePower (S 1) t)) := hxy
  have hyz' : ∀ s t : Fin 2, trace (jordan (framePower (T 1) s) (framePower (T 2) t)) =
      trace (jordan (framePower (S 1) s) (framePower (S 2) t)) := hyz
  have hxz' : ∀ s t : Fin 2, trace (jordan (framePower (T 0) s) (framePower (T 2) t)) =
      trace (jordan (framePower (S 0) s) (framePower (S 2) t)) := hxz
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [jordan_add_left, jordan_add_right, jordan_sub_left, jordan_sub_right,
      jordan_smul_left, jordan_smul_right, jordan_unit_left, jordan_unit_right,
      trace_add, trace_sub, trace_smul,
      ht0 _ (hT _), ht1 _ (hT _), ht0 _ (hS _), ht1 _ (hS _), hxy', hyz', hxz', hxyz]

theorem q26_eq_iff_ledger54_eq (T S : Triple)
    (hT : ∀ a, Frame (T a)) (hS : ∀ a, Frame (S a)) :
    q26 T = q26 S ↔ ledger54 T = ledger54 S :=
  ⟨ledger54_eq_of_q26_eq T S hT hS, q26_eq_of_ledger54_eq T S hT hS⟩

end
end Glennie.Compact.NativeQFamilyLedger
