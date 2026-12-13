module

public import VaughtConjecture.History

/-! # Coupling observations

The pullback combines two charts with a common projected history. Use
the prescribed plays at states where the history changes. We may lock
the final pair to force a particular play on the right chart. -/

@[expose] public noncomputable section
namespace Palomar.Sys

variable {A B C D : Sys} {α : Ord}

structure Tie (f : C ⟶ B) (g : D ⟶ B) (c : C.S) (d : D.S) (v : ℕ → D.S) : Prop where
  lt : D.k d < C.k c
  play : Play d v
  agree : ∀ i ≤ C.k c, f.st (C.word c i) = g.st (v i)

structure Span (B C D : Sys) (α : Ord) where
  f : C ⟶ B
  g : D ⟶ B
  p : Hist C α
  q : Hist D α
  eq : p.map f = q.map g
  v : ℕ → D.S

theorem Play.trunc {s : A.S} {u} (p : Play s u) {n} (h : A.k s ≤ n) :
    Play s (fun i => u (min i n)) := by
  apply p.splice h <;> grind

namespace Span
variable (J : Span B C D α)

abbrev P := {x : C.S × D.S // J.f.st x.1 = J.g.st x.2}

def loc {j} (i : j ≤ α) : J.P :=
  ⟨(J.p.pos i, J.q.pos i), congrArg (fun r => r.pos i) J.eq⟩

abbrev final := J.loc le_rfl

def obs {j} (i : j < α) (n : ℕ) : J.P :=
  ⟨(J.p.out i n, J.q.out i n), congrArg (fun r => r.out i n) J.eq⟩

def Locked (s : J.P) := Tie J.f J.g J.p.last J.q.last J.v ∧ s = J.final

open Classical in
def K (s : J.P) := if J.Locked s then C.k s.1.1 else C.k s.1.1 + D.k s.1.2 - B.k (J.g.st s.1.2)

theorem weights (s : J.P) : C.k s.1.1 ≤ J.K s ∧ D.k s.1.2 ≤ J.K s ∧
    (J.K s = C.k s.1.1 ↔ J.g.Tight s.1.2 ∨ J.Locked s) ∧
    (J.K s = D.k s.1.2 ↔ J.f.Tight s.1.1) := by
  grind [K,Locked,→ Tie.lt,loc,Proj.rank]

abbrev l (s) := (J.weights s).1
abbrev r (s) := (J.weights s).2.1
abbrev kl (s) := (J.weights s).2.2.1
abbrev kr (s) := (J.weights s).2.2.2

def Moves (s : J.P) (i : Set.Iio α) := J.loc i.2.le = s ∧ J.obs i.2 (J.K s) ≠ s

theorem bottom {i} (h : i ≤ α) : J.final ≤ J.loc h :=
  ⟨J.p.anti le_rfl h, J.q.anti le_rfl h⟩

theorem lower {i} (l : i < α) (n) (h : J.K (J.loc l.le) ≤ n) : J.loc (sl l) ≤ J.obs l n :=
  ⟨(J.p.play l).down (J.p.ends l) ((J.l _).trans h),
   (J.q.play l).down (J.q.ends l) ((J.r _).trans h)⟩

theorem latest {s i j} (h : J.Moves s i) (l : j ≤ α) (e : J.loc l = s) : j ≤ i.val := by
  obtain ⟨rfl,b⟩ := h
  by_contra! a
  apply b
  have d : J.loc l ≤ J.loc (sl i.2) := ⟨J.p.anti l (sl a),J.q.anti l (sl a)⟩
  refine le_antisymm ?_ (e.ge.trans (d.trans (J.lower i.2 _ le_rfl)))
  have := J.weights (J.loc i.2.le)
  constructor <;> grind [obs,loc,Hist.play,Play.at_le]

structure Spec (s : J.P) where
  u : ℕ → C.S
  v : ℕ → D.S
  left : Play s.1.1 u
  right : Play s.1.2 v
  eq : ∀ i ≤ J.K s, J.f.st (u i) = J.g.st (v i)
  active : u (J.K s) = s.1.1 → v (J.K s) = s.1.2 → J.K s = 0
  lock : J.Locked s → u (J.K s) ≠ s.1.1 ∧ v = J.v
  actual : ∀ i, J.Moves s i → u = J.p.out i.2 ∧ v = J.q.out i.2

def spec (s : J.P) : J.Spec s := by
  apply Classical.choice
  by_cases a : ∃ i, J.Moves s i
  · obtain ⟨i,h⟩ := a
    obtain rfl := h.1
    refine ⟨_,_,J.p.play i.2,J.q.play i.2,fun n _ => (J.obs i.2 n).2,
      fun e b => (h.2 (Subtype.ext (Prod.ext e b))).elim,
      fun b => (i.2.not_ge (J.latest h le_rfl b.2.symm)).elim,?_⟩
    intro j hj
    obtain rfl := Subtype.ext (le_antisymm (J.latest h _ hj.1) (J.latest hj _ h.1))
    exact ⟨rfl,rfl⟩
  by_cases b : J.Locked s
  · obtain ⟨h,rfl⟩ := b
    have := J.weights J.final
    refine ⟨_,_,fire _,h.play,?_,?_,?_,?_⟩ <;> grind [Sys.zero,loc,Locked,→ Tie.lt,→ Tie.agree]
  have := J.weights s
  by_cases g : J.g.Tight s.1.2
  · obtain ⟨v,_,hv,_,_,e,_⟩ := J.g.lift_play g (v := J.f.st ∘ C.word s.1.1)
      (by rw [← s.2]; exact J.f.valid _)
    refine ⟨_,v,fire _,hv,?_,?_,?_,?_⟩ <;> grind [Sys.zero]
  by_cases f : J.f.Tight s.1.1
  · obtain ⟨u,_,hu,_,_,e,_⟩ := J.f.lift_play f (v := J.g.st ∘ D.word s.1.2)
      (by rw [s.2]; exact J.g.valid _)
    refine ⟨u,_,hu,fire _,?_,?_,?_,?_⟩ <;> grind [Sys.zero]
  obtain ⟨u,_,hu,_,_,e,t⟩ := J.f.lift_after (stay s.1.1) (stay _) (fun _ _ => rfl)
  refine ⟨u,_,hu,stay _,?_,?_,?_,?_⟩ <;> grind

def W (s : J.P) (n : Fin (J.K s+1)) : J.P :=
  ⟨((J.spec s).u n,(J.spec s).v n),(J.spec s).eq _ (Nat.le_of_lt_succ n.isLt)⟩

def Under (x y : J.P) : Prop := x ≤ y ∧ (J.Locked y → x.1.1 = y.1.1 → x = y)

@[instance_reducible] def order : PartialOrder J.P where
  le := J.Under
  lt x y := J.Under x y ∧ ¬J.Under y x
  le_refl _ := by grind [Under]
  le_trans x y z h l := by
    have := h.1.1
    have := l.1.1
    grind [Under]
  le_antisymm _ _ h l := le_antisymm h.1 l.1

theorem finish (s : J.P) : J.Under (pad (J.W s) (J.K s)) s := by
  have := J.weights s
  refine ⟨⟨?_,?_⟩,?_⟩ <;> simp [W,pad] <;>
    grind [Spec.lock,Play.at_le,Spec.left,Spec.right]

theorem zero (s) : pad (J.W s) (J.K s) = s ↔ J.K s = 0 := by
  simp [W,pad,Subtype.ext_iff,Prod.ext_iff]
  have := J.weights s
  grind [Spec.active,Play.zero,Spec.left,Spec.right]

def joint : Sys :=
  @Sys.mk ⟨_,sub C.T D.T _⟩ J.order J.K J.W J.finish J.zero

def left : J.joint ⟶ C where
  st x := x.1.1
  onto c := by obtain ⟨d,h⟩ := J.g.onto (J.f.st c); exact ⟨⟨(c,d),h.symm⟩,rfl⟩
  mono _ _ h := h.1.1
  rank := J.l
  valid s := (J.spec s).left.trunc (J.l _)
  lift s c h := by
    by_cases b : J.Locked s ∧ c = s.1.1
    · obtain ⟨a,rfl⟩ := b
      exact ⟨s,le_rfl,rfl,(J.kl _).mpr (.inr a)⟩
    obtain ⟨d,hd,e,t⟩ := J.g.lift s.1.2 (J.f.st c) ((J.f.mono h).trans s.2.le)
    exact ⟨⟨(c,d),e.symm⟩,⟨⟨h,hd⟩,fun l a => (b ⟨l,a⟩).elim⟩,rfl,
      (J.kl _).mpr (.inl t)⟩
  fibre s k z h e := by
    have := (J.kl _).mp k
    have := h.1.2
    have := h.2
    exact Subtype.ext (Prod.ext e (by grind [Proj.fibre]))

def right : J.joint ⟶ D where
  st x := x.1.2
  onto d := by obtain ⟨c,h⟩ := J.f.onto (J.g.st d); exact ⟨⟨(c,d),h⟩,rfl⟩
  mono _ _ h := h.1.2
  rank := J.r
  valid s := (J.spec s).right.trunc (J.r _)
  lift s d h := by
    obtain ⟨x,hx,g,r⟩ := J.f.lift s.1.1 (J.g.st d) (by rw [s.2]; exact J.g.mono h)
    refine ⟨⟨(x,d),g⟩,⟨⟨hx,h⟩,?_⟩,rfl,(J.kr _).mpr r⟩
    rintro ⟨l,rfl⟩ rfl
    grind [Proj.rank,→ Tie.lt,loc]
  fibre s k z h e := by
    have := (J.kr _).mp k
    have := h.1.1
    exact Subtype.ext (Prod.ext (by grind [Proj.fibre]) e)

theorem allowed {x y} (h : x ≤ y) (b : J.final ≤ x) : J.Under x y := by
  grind [Under,Locked]

def history : Hist J.joint α where
  pos := J.loc
  out := J.obs
  play i := by
    refine ⟨?_,?_⟩
    · simp only [joint]
      by_cases h : J.obs i (J.K (J.loc i.le)) = J.loc i.le
      · have := J.weights (J.loc i.le)
        left; intro n l
        refine Subtype.ext (Prod.ext ?_ ?_) <;> grind only [obs,loc,Hist.play,Play.reset]
      right
      intro n l
      obtain ⟨a,b⟩ := (J.spec _).actual ⟨_,i⟩ ⟨rfl,h⟩
      simp [joint,W,pad,min_eq_left l,a,b,obs]
    intro n m h l
    apply J.allowed _ ((J.bottom _).trans (J.lower i m (h.trans l)))
    exact ⟨(J.p.play i).late _ _ ((J.l _).trans h) l,(J.q.play i).late _ _ ((J.r _).trans h) l⟩
  ends i := by
    obtain ⟨n,hn⟩ := J.p.ends i
    obtain ⟨m,hm⟩ := J.q.ends i
    exact ⟨n+m, fun j l => Subtype.ext (Prod.ext (hn _ (by omega)) (hm _ (by omega)))⟩
  prev l h := by
    obtain ⟨i,e,r,a,b⟩ := J.p.common J.q l h
    exact ⟨i,e,r,Subtype.ext (Prod.ext a b)⟩

theorem commute : J.left ≫ J.f = J.right ≫ J.g :=
  Proj.ext (funext fun x => (show J.P from x).2)

end Span
end Palomar.Sys
