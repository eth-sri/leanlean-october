module

public import VaughtConjecture.Amalgamation

/-! # Models of the observation systems

A point of sort `A` determines a *chart*: for each projection out of `A`
there is a corresponding point. These points are distinct and the action
is functorial. Any two points are in a common chart. In particular a
matching pair of charts gives a partial isomorphism once their labels agree.

At stage `α` the label of a point is a history through `α` rounds, commuting
with all projections. The sole extension requirement `receive` concerns a
single projection and asks for proposed histories ending tightly over it. -/

@[expose] public noncomputable section
namespace Palomar
open Sys Hist

variable {A B : Sys} {α β : Ord}

/-- The one-state system. -/
def root : Sys where
  T := ⟨⟨Unit,inferInstance⟩,.unit,rfl⟩
  k _ := 0
  w s _ := s
  down _ := le_rfl
  zero _ := by simp [pad]

instance : Subsingleton root.S := inferInstanceAs (Subsingleton Unit)
instance : Subsingleton (Hist root α) := ⟨fun _ _ => Hist.ext (Subsingleton.elim ..)
  (Subsingleton.elim ..)⟩

/-- A change that can be read at any desired threshold. -/
def signal (n : ℕ) : Sys where
  T := ⟨⟨Bool,inferInstance⟩,.bool,rfl⟩
  k b := if b then n+1 else 0
  w _ _ := false
  down _ := Bool.false_le _
  zero s := by cases s <;> simp [pad]

def forget (n) : signal n ⟶ root where
  st _ := ()
  onto _ := ⟨false,rfl⟩
  mono := monotone_const
  rank _ := Nat.zero_le _
  valid _ := stay _
  lift _ _ _ := ⟨false,Bool.false_le _,rfl,rfl⟩
  fibre x h y l _ := by
    cases x <;> simp [signal,root] at *
    exact le_antisymm l (Bool.false_le y)

structure Diagram where
  X : Sys → Type 1
  act : ∀ {A B}, (A ⟶ B) → X A → X B
  comp : ∀ {A B C} (f : A ⟶ B) (g : B ⟶ C) (x : X A), act (f ≫ g) x = act g (act f x)
  inj : ∀ {A B} (x : X A), Function.Injective fun f : A ⟶ B => act f x
  point : Nonempty (X root)
  joint : ∀ {A B} (x : X A) (y : X B), ∃ C, ∃ z : X C, ∃ f g, act f z = x ∧ act g z = y

variable {F : Diagram}

@[ext] structure Level (F : Diagram) (α : Ord) where
  h : ∀ {A}, F.X A → Hist A α
  proj : ∀ {A B} (f : A ⟶ B) (x : F.X A), (h x).map f = h (F.act f x)
  receive : ∀ {A B} (f : A ⟶ B) (x : F.X B) (p : Hist A α),
    p.map f = h x → f.Tight p.last → ∃ y, F.act f y = x ∧ h y = p

namespace Level

variable (W : Level F α)

abbrev state (x : F.X A) := (W.h x).last
abbrev rank (x : F.X A) := A.k (W.state x)

theorem face (f : A ⟶ B) (x : F.X A) : f.st (W.state x) = W.state (F.act f x) :=
  congrArg Hist.last (W.proj f x)

theorem lower (f : A ⟶ B) (x : F.X A) : W.rank (F.act f x) ≤ W.rank x := by
  have := W.face f x; grind [Proj.rank]

def cut (l : β ≤ α) : Level F β where
  h x := (W.h x).cut l
  proj f x := congrArg (Hist.cut · l) (W.proj f x)
  receive f x p e t := by
    obtain ⟨r,h,m,g⟩ := p.prolong f (W.h x) l e t
    obtain ⟨y,hy,rfl⟩ := W.receive f x r m g
    exact ⟨y,hy,h⟩

/-- At the cost of one round we can also match non-tight requests. -/
theorem approx (f : A ⟶ B) (x : F.X B) (p : Hist A α) (e : p.map f = W.h x) (l : β < α) :
    ∃ y, F.act f y = x ∧ (W.h y).cut l.le = p.cut l.le := by
  let q := p.cut l.le
  have v := p.play l
  obtain ⟨w,y,h,b,t,m,_⟩ := f.lift_after v (f.play v) (fun _ _ => rfl)
  have k := q.map_push f h b (step β) (q:=(p.map f).cut (sl l)) rfl (funext m) rfl
  rw [e] at k
  obtain ⟨z,he,r⟩ := (W.cut (sl l)).receive f x _ k (by erw [push_last]; exact t)
  exact ⟨_,he,(congrArg past r).trans (push_cut ..)⟩

end Level
end Palomar
