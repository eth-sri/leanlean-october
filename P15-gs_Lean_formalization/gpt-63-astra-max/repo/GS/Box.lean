module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # A cubical parity proof of Brouwer

Over `ZMod 2`, a coboundary is the sum of both faces in each direction.
For binary labels, integrate the cochain `d(a₁ d(a₂ ... d(aₙ)))` over a grid.
It vanishes on a cell if *any* of the labels is constant there (use `d² = 0`).
If the opposite boundary labels are 0 and 1, the sum telescopes to 1.
This avoids triangulations and counting preimages of almost-full label sets. -/
noncomputable section
open Finset Function
namespace GS.Box
variable {ι : Type} [DecidableEq ι]

abbrev Pt (ι : Type) := ι → ℕ
abbrev Co (ι : Type) := Finset ι → Pt ι → ZMod 2

def up (x : Pt ι) (i : ι) := update x i (x i + 1)

def d (w : Co ι) : Co ι := fun s x =>
  ∑ i ∈ s, (w (s.erase i) (up x i) - w (s.erase i) x)

lemma dd (w : Co ι) (s : Finset ι) (x : Pt ι) : d (d w) s x = 0 := by
  simp only [d, ← sum_sub_distrib]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_erase] at h
    simp [up,update_of_ne h.2.1,update_of_ne h.2.1.symm,update_comm h.2.1,erase_right_comm]
    grind
  all_goals grind

variable (a : ι → Pt ι → ZMod 2)

def idx : List ι → Co ι
  | [] => fun _ _ => 1
  | i::l => d (fun s x => a i x * idx l s x)

def cell (s : Finset ι) (x y : Pt ι) :=
  ∀ i, y i = x i ∨ i ∈ s ∧ y i = x i + 1

lemma vanish (l : List ι) {i : ι} (hi : i ∈ l) {s : Finset ι} {x : Pt ι} {v : ZMod 2}
    (h : ∀ y, cell s x y → a i y = v) : idx a l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at hi
  | cons j l ih =>
    have sub {k : ι} (hk : k ∈ s) {z} (e : z = x ∨ z = up x k) :
        ∀ y, cell (s.erase k) z y → a i y = v := by
      unfold up at e; rcases e with rfl|rfl <;> grind [cell,update_apply]
    rcases List.mem_cons.mp hi with rfl|hi
    · have c : d (idx a l) s x = 0 := by cases l; simp [idx,d]; exact dd ..
      have hz := congrArg (v * ·) c
      rw [mul_zero,d,mul_sum] at hz
      rw [idx,d,← hz]
      refine sum_congr rfl fun k hk => ?_
      simp only [mul_sub,h _ (fun m => Or.inl rfl),
        sub hk (Or.inr rfl) _ (fun m => Or.inl rfl)]
    · rw [idx,d]
      exact sum_eq_zero fun k hk => by simp [ih hi (sub hk (.inr rfl)),ih hi (sub hk (.inl rfl))]

variable [Fintype ι] (n : ℕ)

def grid (s : Finset ι) := Fintype.piFinset (fun i => if i ∈ s then range n else {n})

lemma mem {s : Finset ι} {x : Pt ι} : x ∈ grid n s ↔ ∀ i,
    (i ∈ s → x i < n) ∧ (i ∉ s → x i = n) := by
  rw [grid,Fintype.mem_piFinset]
  exact forall_congr' fun i => by split <;> simp_all

lemma telescope {s : Finset ι} {i : ι} (hi : i ∈ s) (f : Pt ι → ZMod 2) :
    ∑ x ∈ grid n s, (f (up x i) - f x) =
    ∑ x ∈ grid n (s.erase i), (f x - f (update x i 0)) := by
  have fix {x : Pt ι} (hx : x ∈ grid n (s.erase i)) : update x i n = x :=
    (mem n |>.mp hx i).2 (notMem_erase _ _) ▸ update_eq_self i x
  trans ∑ x ∈ grid n (s.erase i), ∑ k ∈ range n,
    (f (up (update x i k) i) - f (update x i k))
  · rw [← sum_product']
    symm
    refine sum_nbij' (fun p => update p.1 i p.2) (fun x => (update x i n,x i)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals grind [mem,update_apply,update_idem]
  · refine sum_congr rfl fun x hx => ?_
    simp only [up,update_self,update_idem]
    simpa only [fix hx] using sum_range_sub (fun k => f (update x i k)) n

lemma total (h₀ : ∀ i x, x i = 0 → a i x = 0) (h₁ : ∀ i x, x i = n → a i x = 1)
    (l : List ι) (hl : l.Nodup) : ∑ x ∈ grid n l.toFinset, idx a l l.toFinset x = 1 := by
  induction l with
  | nil =>
    have e : grid (ι := ι) n ∅ = {fun _ => n} := by ext x; simp [mem, funext_iff]
    simp [e,idx]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [← List.mem_toFinset] at hi
    simp only [List.toFinset_cons,idx,d]
    rw [sum_comm,sum_eq_single_of_mem i (mem_insert_self ..)]
    · rw [telescope n (mem_insert_self ..) (fun x => a i x * idx a l _ x),
        erase_insert hi, ← ih hl]
      refine sum_congr rfl fun x hx => ?_
      grind [mem,update_self]
    · intro j hj h
      rw [telescope n hj (fun x => a i x * idx a l _ x)]
      refine sum_eq_zero fun x hx => ?_
      have zero (z : Pt ι) (h : z j = 0 ∨ z j = n) :
          idx a l ((insert i l.toFinset).erase j) z = 0 := by
        apply vanish a l (i := j) (by grind [List.mem_toFinset]) (v := a j z)
        intro y hy; specialize hy j; grind
      grind [mem,update_self]

open Set Metric Filter
open scoped Topology

/-- Brouwer for a strict perturbation of the identity on a cube. -/
theorem hit {r : ℝ} (hr : 0 < r) (f : (ι → ℝ) → ι → ℝ) (cf : Continuous f)
    (hf : ∀ x ∈ closedBall 0 r, ‖x - f x‖ < r) : ∃ x ∈ closedBall 0 r, f x = 0 := by
  by_contra! bad
  let b (i : ι) (x : ι → ℝ) : ZMod 2 :=
    if x i < r ∧ (x i ≤ -r ∨ f x i < 0) then 0 else 1
  let U (p : ι × ZMod 2) := interior {x | b p.1 x = p.2}
  have cov : closedBall (0 : ι → ℝ) r ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨i,e⟩ := Function.ne_iff.mp (bad x hx)
    have c : ContinuousAt (fun y => f y i) x := by fun_prop
    have g : |x i - f x i| < r := (pi_norm_lt_iff hr).mp (hf x hx) i
    refine mem_iUnion.mpr ⟨(i,b i x),mem_interior_iff_mem_nhds.mpr ?_⟩
    have p : 0 < f x i * f x i := mul_self_pos.mpr e
    filter_upwards [((continuousAt_apply i x).sub c).abs.eventually (gt_mem_nhds g),
      (c.mul continuousAt_const).eventually (lt_mem_nhds p)] with y hy hz
    dsimp [b]; grind [Pi.sub_apply,Pi.mul_apply,abs_lt,mul_pos_iff]
  obtain ⟨δ,hδ,a⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall _ _)
    (c := U) (fun p => isOpen_interior) cov
  obtain ⟨n,hn⟩ := exists_nat_gt (2*r/δ)
  have np : (0 : ℝ) < n := lt_trans (by positivity) hn
  let t (x : Pt ι) (i : ι) := 2*r*(x i : ℝ)/n - r
  have odd := total (fun i x => b i (t x)) n
    (fun i x h => by simp [b,t,h,hr])
    (fun i x h => by simp [b,t,h,mul_div_cancel_right₀ _ np.ne',two_mul])
    (Finset.univ : Finset ι).toList (nodup_toList _)
  obtain ⟨x,hx,e⟩ := exists_ne_zero_of_sum_ne_zero (odd.trans_ne one_ne_zero)
  have ht : t x ∈ closedBall (0 : ι → ℝ) r := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr.le]
    intro i
    have u : (x i : ℝ) < n := by exact_mod_cast (mem n |>.mp hx i).1 (by simp)
    simp only [t,Real.norm_eq_abs,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,neg_add_cancel,← two_mul]
    exact ⟨by positivity,(div_le_iff₀ np).mpr (by gcongr)⟩
  obtain ⟨⟨i,v⟩,hiv⟩ := a (t x) ht
  refine e (vanish _ _ (i := i) (v := v) (by simp) ?_)
  intro y hy
  refine interior_subset (s := {x | b i x = v}) (hiv ?_)
  rw [mem_ball,dist_pi_lt_iff hδ]
  intro j
  rw [Real.dist_eq]
  rcases hy j with h|⟨_,h⟩
  · simpa [t,h] using hδ
  · rw [show t y j - t x j = 2*r/n by simp only [t,h,Nat.cast_add,Nat.cast_one]; ring,
      abs_of_pos (by positivity)]
    rwa [div_lt_iff₀ np,mul_comm δ,← div_lt_iff₀ hδ]
end GS.Box
