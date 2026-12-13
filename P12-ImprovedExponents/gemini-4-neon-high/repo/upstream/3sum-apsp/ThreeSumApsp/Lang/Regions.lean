module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace Light

abbrev Inside (a n b : ℕ) : Prop := a ≤ b ∧ b < a + n
abbrev Outside (a n b : ℕ) : Prop := b < a ∨ a + n ≤ b
abbrev Apart (a n a' n' : ℕ) : Prop := a + n ≤ a' ∨ a' + n' ≤ a

abbrev InOrder (top : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | [r] => r.1 + r.2 ≤ top
  | r :: r' :: rs => r.1 + r.2 ≤ r'.1 ∧ InOrder top (r' :: rs)

def SameOn (K : ℕ → Prop) (μ μ' : ℕ → ℤ) : Prop := ∀ b, K b → μ' b = μ b
abbrev SameOutside (μ μ' : ℕ → ℤ) (a n : ℕ) : Prop := SameOn (Outside a n) μ μ'
abbrev SameOutside2 (μ μ' : ℕ → ℤ) (a n b m : ℕ) : Prop :=
  SameOn (fun x => Outside a n x ∧ Outside b m x) μ μ'
abbrev SameOutside3 (μ μ' : ℕ → ℤ) (a n b m c k : ℕ) : Prop :=
  SameOn (fun x => Outside a n x ∧ Outside b m x ∧ Outside c k x) μ μ'
abbrev Kept (μ μ' : ℕ → ℤ) (fr : ℕ) : Prop := SameOn (· < fr) μ μ'
abbrev KeptBut (μ μ' : ℕ → ℤ) (fr out len : ℕ) : Prop :=
  SameOn (fun x => x < fr ∧ Outside out len x) μ μ'

variable {K K' K₁ K₂ : ℕ → Prop} {μ μ' μ'' : ℕ → ℤ} {b : ℕ}

theorem SameOn.cell (h : SameOn (· = b) μ μ') : μ' b = μ b := h b rfl
theorem SameOn.refl : SameOn K μ μ := fun _ _ => rfl
theorem SameOn.trans (h₁ : SameOn K μ μ') (h₂ : SameOn K μ' μ'') : SameOn K μ μ'' :=
  fun b hb => (h₂ b hb).trans (h₁ b hb)
theorem SameOn.mono (h : SameOn K μ μ') (hK : ∀ b, K' b → K b) : SameOn K' μ μ' :=
  fun b hb => h b (hK b hb)
theorem SameOn.then (h₁ : SameOn K₁ μ μ') (h₂ : SameOn K₂ μ' μ'') (hK : ∀ b, K b → K₁ b ∧ K₂ b) :
    SameOn K μ μ'' := fun b hb => (h₂ b (hK b hb).2).trans (h₁ b (hK b hb).1)
theorem SameOn.write (h : SameOn K μ μ') (hb : ¬ K b) (x : ℤ) :
    SameOn K μ (Function.update μ' b x) := fun c hc => by
  rw [Function.update_of_ne (by rintro rfl; exact hb hc)]; exact h c hc

variable {dst j : ℕ} {f : ℕ → ℤ}

def wrote (μ : ℕ → ℤ) (dst : ℕ) (f : ℕ → ℤ) (j : ℕ) : ℕ → ℤ :=
  fun a => if dst ≤ a ∧ a < dst + j then f (a - dst) else μ a

theorem wrote_zero : wrote μ dst f 0 = μ :=
  funext fun _ => by unfold wrote; rw [if_neg (by omega)]
theorem wrote_done {i : ℕ} (h : i < j) : wrote μ dst f j (dst + i) = f i := by
  unfold wrote; rw [if_pos (by omega), Nat.add_sub_cancel_left]
theorem wrote_rest {a : ℕ} (h : Outside dst j a) : wrote μ dst f j a = μ a := by
  unfold wrote; rw [if_neg (by omega)]

theorem wrote_succ : Function.update (wrote μ dst f j) (dst + j) (f j) = wrote μ dst f (j + 1) :=
  funext fun a => by
    by_cases h : a = dst + j
    · subst h; rw [Function.update_self, wrote_done (Nat.lt_succ_self j)]
    · rw [Function.update_of_ne h]; unfold wrote
      by_cases h' : dst ≤ a ∧ a < dst + j
      · rw [if_pos h', if_pos (by omega)]
      · rw [if_neg h', if_neg (by omega)]

theorem update_wrote {y : ℕ} (hy : Outside dst j y) (w : ℤ) :
    Function.update (wrote μ dst f j) y w = wrote (Function.update μ y w) dst f j :=
  funext fun a => by
    by_cases ha : a = y
    · subst ha; rw [Function.update_self, wrote_rest hy, Function.update_self]
    · simp only [wrote, Function.update_of_ne ha]

theorem sameOutside_wrote {n : ℕ} (h : j ≤ n) : SameOutside μ (wrote μ dst f j) dst n :=
  fun _ hb => wrote_rest (by omega)

macro "light_keep_steps" x:ident : tactic => `(tactic|
  (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h $x (by omega)); revert h)
   intros
   try simp only [Function.update_apply, wrote] at *))

macro "light_keep_core" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (try refine SameOn.cell ?_
   intro x hx
   first
     | (light_keep_steps x; omega)
     | (simp [$ts,*] at hx; light_keep_steps x; omega)
     | (light_keep_steps x; fail "cell may have changed")))

macro "light_keep" : tactic => `(tactic| light_keep_core [])
macro "light_keep" "[" hs:term,* "]" : tactic =>
  `(tactic| ($[try have := $hs];* ; light_keep_core [$[$hs:term],*]))
macro "light_order" : tactic => `(tactic| (simp only [InOrder]; omega))

end Light
