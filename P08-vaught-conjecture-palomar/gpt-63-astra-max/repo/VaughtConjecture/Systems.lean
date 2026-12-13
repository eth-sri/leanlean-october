module

public import Mathlib.Data.Set.Countable
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.WellFoundedSet
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-! # Finite observation systems

A system has a finite set of ordered states. Each state specifies a
finite initial word. A play either stays put or starts with this word,
then descends. A projection is tight at a state when its rank is
preserved; there, all plays lift. -/

@[expose] public noncomputable section

namespace Palomar
open Set

/-! A countable stock of finite types, closed under pullbacks. This lets
us work directly with pairs rather than renumbering the states each time. -/

inductive Tree
  | unit | bool | node (a b : Tree) (n : ℕ)
  deriving Countable

abbrev FinTy := {S : Type // Finite S}
instance (X : FinTy) : Finite X.val := X.property

def code : Tree → FinTy
 | .unit => ⟨Unit,inferInstance⟩
 | .bool => ⟨Bool,inferInstance⟩
 | .node a b n => ⟨{x // (exists_surjective_nat ((code a).1 × (code b).1 → Prop)).choose n x},inferInstance⟩

abbrev Stock := range code

instance : Countable Stock := (countable_range _).to_subtype

theorem sub (A B : Stock) (p : A.val.val × B.val.val → Prop) :
    (⟨Subtype p,inferInstance⟩ : FinTy) ∈ Stock := by
  obtain ⟨_,a,rfl⟩ := A
  obtain ⟨_,b,rfl⟩ := B
  obtain ⟨n,rfl⟩ := (exists_surjective_nat _).choose_spec p
  exact ⟨.node a b n,rfl⟩

def Ends {X : Type} (u : ℕ → X) (x : X) := ∃ n, ∀ i ≥ n, u i = x

theorem Ends.unique {X : Type} {u : ℕ → X} {x y} (h : Ends u x) (g : Ends u y) : x = y := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := g
  have := hm (m+n); grind

def pad {X : Type} {n : ℕ} (u : Fin (n+1) → X) (i : ℕ) := u ⟨min i n,Nat.lt_succ_of_le (min_le_right ..)⟩

instance {X : Type} [Countable X] : Countable {u : ℕ → X // ∃ x, Ends u x} := by
  refine ((countable_range fun p : Σ n, Fin (n+1) → X => pad p.2).mono (s₁ := {u | ∃ x, Ends u x}) ?_).to_subtype
  rintro u ⟨x,n,h⟩
  exact ⟨⟨n,fun i => u i⟩,funext fun i => by dsimp [pad]; grind⟩

instance {X : Type} [Finite X] : Countable (PartialOrder X) :=
  Function.Injective.countable (f := fun o => o.le) fun _ _ h =>
    PartialOrder.ext fun _ _ => by dsimp at h; rw [h]

structure Sys where
  T : Stock
  [ord : PartialOrder T.val.val]
  k : T.val.val → ℕ
  w : ∀ s, Fin (k s+1) → T.val.val
  down : ∀ s, pad (w s) (k s) ≤ s
  zero : ∀ s, pad (w s) (k s) = s ↔ k s = 0
  deriving Countable

attribute [instance] Sys.ord

namespace Sys

abbrev S (A : Sys) := A.T.val.val
abbrev word (A : Sys) (s) := pad (A.w s)

variable {A B C : Sys} {s t : A.S} {u v : ℕ → A.S}

structure Play (s : A.S) (u : ℕ → A.S) : Prop where
  early : (∀ i ≤ A.k s, u i = s) ∨ (∀ i ≤ A.k s, u i = A.word s i)
  late : ∀ i j, A.k s ≤ i → i ≤ j → u j ≤ u i

theorem stay (s : A.S) : Play s (fun _ => s) :=
  ⟨Or.inl fun _ _ => rfl, fun _ _ _ _ => le_rfl⟩

theorem fire (s : A.S) : Play s (A.word s) :=
  ⟨Or.inr fun _ _ => rfl, by unfold word pad; grind⟩

theorem Play.at_le (p : Play s u) {i} (h : A.k s ≤ i) : u i ≤ s := by
  have := p.late _ _ le_rfl h
  grind [Play.early,Sys.down]

theorem Play.ends (p : Play s u) : ∃ x, Ends u x := by
  obtain ⟨x, ⟨i, hi, rfl⟩, h⟩ := exists_minimal_of_wellFoundedLT
    (fun x => ∃ i ≥ A.k s, u i = x) ⟨_, _, le_rfl, rfl⟩
  refine ⟨u i,i,fun j hj => ?_⟩
  have := h ⟨j,hi.trans hj,rfl⟩
  grind [Play.late]

theorem Play.down (p : Play s u) (e : Ends u t) {n} (hn : A.k s ≤ n) : t ≤ u n := by
  obtain ⟨i, hi⟩ := e
  have := p.late n (i+n) hn
  grind

theorem Play.zero (p : Play s u) (h : A.k s = 0) : u 0 = s := by
  grind [Play.early,Sys.zero]

theorem Play.reset (p : Play s u) {n} (hn : A.k s ≤ n) (h : u n = s) :
    ∀ i ≤ n, u i = s := by
  have := p.late _ _ le_rfl hn
  have := @p.at_le
  grind [Play.early,Play.late,Sys.zero]

theorem Play.flat (p : Play s u) (e : Ends u s) (i : ℕ) : u i = s := by
  obtain ⟨n, hn⟩ := e
  have := p.reset (n:=n+i+A.k s)
  grind

theorem Play.splice (p : Play s u) {n} (hn : A.k s ≤ n) (h : ∀ i ≤ n, v i = u i)
    (tail : ∀ i j, n ≤ i → i ≤ j → v j ≤ v i) : Play s v := by
  constructor <;> grind [Play.early,Play.late]

@[ext] structure Proj (A B : Sys) where
  st : A.S → B.S
  onto : Function.Surjective st
  mono : Monotone st
  rank : ∀ s, B.k (st s) ≤ A.k s
  valid : ∀ s, Play (st s) (st ∘ A.word s)
  lift : ∀ s t, t ≤ st s → ∃ x ≤ s, st x = t ∧ A.k x = B.k (st x)
  fibre : ∀ s, A.k s = B.k (st s) → ∀ ⦃z⦄, z ≤ s → st z = st s → z = s

scoped infixr:25 " ⟶ " => Proj

namespace Proj
variable (f : A ⟶ B)

instance : Finite (A ⟶ B) := Finite.of_injective st fun _ _ => Proj.ext

theorem play (p : Play s u) : Play (f.st s) (f.st ∘ u) := by
  have := f.rank s
  have := f.valid s
  have := p.late
  have := (f.valid s).late
  rcases p.early with a|a <;> constructor <;> grind only [Play.early,Monotone,Proj.mono]

abbrev Tight (s) := A.k s = B.k (f.st s)

def ident (A : Sys) : A ⟶ A :=
  ⟨id, Function.surjective_id, monotone_id, fun _ => le_rfl, fire,
    fun _ x h => ⟨x,h,rfl,rfl⟩,fun _ _ _ _ h => h⟩

def comp (g : B ⟶ C) : A ⟶ C where
  st := g.st ∘ f.st
  onto := g.onto.comp f.onto
  mono := g.mono.comp f.mono
  rank x := (g.rank _).trans (f.rank x)
  valid x := g.play (f.valid x)
  lift _ _ _ := by grind [Proj.lift]
  fibre _ _ _ _ _ := by grind [Proj.fibre,Proj.rank,Monotone,Proj.mono]

def Lift (s : A.S) (v : ℕ → B.S) :=
  ∃ w y, Play s w ∧ Ends w y ∧ f.Tight y ∧ (∀ i, f.st (w i) = v i) ∧ ∀ i, A.k s < i → f.Tight (w i)

theorem lift_after {u : ℕ → A.S} {v : ℕ → B.S} (p : Play s u) (q : Play (f.st s) v)
    (h : ∀ i ≤ A.k s, f.st (u i) = v i) : f.Lift s v := by
  let X (i) := {x // f.st x = v i ∧ (i ≤ A.k s → x = u i) ∧ (A.k s < i → f.Tight x)}
  have step i (x : X i) : ∃ y : X (i+1), A.k s ≤ i → y.val ≤ x.val := by
    rcases lt_or_ge i (A.k s) with l|l
    · exact ⟨⟨_,h _ l,by grind⟩,by grind⟩
    have := q.late i (i+1)
    obtain ⟨z,hz,e,t⟩ := f.lift x.val (v (i+1)) (by grind [Proj.rank])
    exact ⟨⟨z,e,by grind⟩,by grind⟩
  choose next hn using step
  let a : ∀ i, X i := Nat.rec ⟨_,h _ (Nat.zero_le _),by grind⟩ next
  let w i := (a i).val
  have play : Play s w := p.splice le_rfl (fun i => (a i).2.2.1) fun _ _ l r =>
    antitoneOn_nat_Ici_of_succ_le (fun i => hn i (a i)) l (l.trans r) r
  obtain ⟨y,n,e⟩ := play.ends
  have t (i) : A.k s < i → f.Tight (w i) := (a i).2.2.2
  exact ⟨w,y,play,⟨n,e⟩,e (A.k s+n+1) (by omega) ▸ t (A.k s+n+1) (by omega),fun i => (a i).2.1,t⟩

theorem lift_play (hs : f.Tight s) {v} (q : Play (f.st s) v) : f.Lift s v := by
  rcases q.early with h|h
  · exact f.lift_after (stay s) q (by grind)
  apply f.lift_after (fire s) q
  have := (f.valid s).early
  grind [Sys.zero,Proj.fibre,Sys.down]

end Proj
scoped infixr:75 " ≫ " => Proj.comp
end Sys
end Palomar
