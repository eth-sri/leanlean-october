module

public import VaughtConjecture.Forecast
public import VaughtConjecture.Sentence

/-! # Matching charts

An expansion has no extra *points*, just more history. The images of
all projections of a pair of points with equal histories match atomically.
One more round of history buys one more step of back-and-forth. At a
common starting chart in terminal models, steps are free. -/

@[expose] public noncomputable section
namespace Palomar
open PalomarChallenge Sys Set Level Hist

abbrev Codes := StructureSpace R
abbrev Table := Set (ℕ × ℕ)
variable {c d : Codes} {A B C D : Sys} {α β : Ord}

def Atomic (p : Codes × Codes) (r : Table) := ∀ i ∈ r, ∀ j ∈ r,
  (i.1 = j.1 ↔ i.2 = j.2) ∧
  ∀ A B (q : Hist A 0) (f : A ⟶ B), Link p.1 q f i.1 j.1 ↔ Link p.2 q f i.2 j.2

structure Expansion (c : Codes) (α : Ord) where
  F : Diagram
  W : Level F α
  P : Presentation c (W.cut zero_le)

namespace Expansion
variable (X : Expansion c α) (Y : Expansion d α)

abbrev val (x : X.F.X A) (f : A ⟶ B) := X.P.num (X.F.act f x)

variable {X Y} {x : X.F.X A} {y : Y.F.X A}

theorem same (f : A ⟶ B) (g : A ⟶ C) (h : X.val x f = X.val x g) :
    Y.val y f = Y.val y g := by
  obtain ⟨rfl,l⟩ := Sigma.mk.inj (X.P.e.injective h)
  rw [X.F.inj x (eq_of_heq l)]

theorem acts (e : X.W.h x = Y.W.h y) (f : A ⟶ B) (g : A ⟶ C) {E} {p : Hist D 0} {k : D ⟶ E}
    (h : Link c p k (X.val x f) (X.val x g)) : Link d p k (Y.val y f) (Y.val y g) := by
  obtain ⟨z,eq,l,rfl⟩ := (X.P.link ..).mp h
  cases X.P.e.injective eq
  refine (Y.P.link ..).mpr ⟨_,rfl,?_,?_⟩
  · rw [← Y.F.comp]; exact same (X:=X) (x:=x) _ _ (by simp [val,X.F.comp,l])
  simp [Level.cut,← X.W.proj,← Y.W.proj,e]

end Expansion

/-- A match good for `β` more rounds. Either we have `β` rounds
of history, or the two charts are starting charts of the same kind. -/
def Match (c d : Codes) (r : Table) (β : Ord) :=
  ∃ (α : Ord) (X : Expansion c α) (Y : Expansion d α) (A : Sys) (x : X.F.X A) (y : Y.F.X A),
    X.W.h x = Y.W.h y ∧ (β = α ∨ ∃ k, X.W.Start x k ∧ Y.W.Start y k) ∧
      ∀ i ∈ r, ∃ B, ∃ f : A ⟶ B, (X.val x f,Y.val y f) = i

namespace Match
open Expansion
variable {r : Table} (m : Match c d r α)

include m
theorem atomic : Atomic (c,d) r := by
  obtain ⟨γ,X,Y,A,x,y,e,_,h⟩ := m
  intro i hi j hj
  obtain ⟨_,f,rfl⟩ := h i hi
  obtain ⟨_,g,rfl⟩ := h j hj
  exact ⟨⟨same f g,same f g⟩, fun _ _ _ _ => ⟨acts e f g,acts e.symm f g⟩⟩

theorem swap : Match d c (Prod.swap ⁻¹' r) α := by
  obtain ⟨γ,X,Y,A,x,y,e,s,h⟩ := m
  refine ⟨_,Y,X,A,y,x,e.symm,by simpa [and_comm] using s,fun i hi => ?_⟩
  obtain ⟨B,f,l⟩ := h i.swap hi
  exact ⟨B,f,by grind⟩

theorem front (l : β < α) (i : ℕ) : ∃ j, Match c d (insert (i,j) r) β := by
  obtain ⟨γ,X,Y,A,x,y,e,s,h⟩ := m
  obtain ⟨B,t,rfl⟩ := X.P.surj i
  obtain ⟨C,z,f,g,rfl,rfl⟩ := X.F.joint x t
  rcases s with rfl|⟨k,sx,sy⟩
  case' inl =>
    obtain ⟨u,hu,a⟩ := Y.W.approx f y (X.W.h z) ((X.W.proj ..).trans e) l
    refine ⟨Y.val u g,β,⟨_,X.W.cut l.le,X.P⟩,⟨_,Y.W.cut l.le,Y.P⟩,C,z,u,a.symm,.inl rfl,?_⟩
  case' inr =>
    obtain ⟨u,hu,a,b⟩ := sy.extend sx e.symm rfl
    refine ⟨Y.val u g,γ,X,Y,C,z,u,a.symm,.inr ⟨k,b⟩,?_⟩
  all_goals
    rintro a (rfl|ha)
    · exact ⟨B,g,rfl⟩
    obtain ⟨D,t,rfl⟩ := h a ha
    exact ⟨D,f ≫ t,by simp only [val,hu,X.F.comp,Y.F.comp]⟩

end Match
/-! # The expansion hierarchy

The extra rounds are uniquely determined whenever they exist. An
isomorphism of the original codes transports any number of rounds, so
terminal stages must agree. At a limit we glue the unique earlier
expansions. -/

/-- The code has an expansion ending exactly at stage `α`. -/
def Finished (c : Codes) (α : Ord) := ∃ X : Expansion c α, X.W.Terminal

/-- Transport later labels using the bijection on points read from the
codes. All the action maps are determined already in the base language. -/
theorem Finished.separate (h : Finished c α) (Y : Expansion d β) (l : α < β) :
    ¬ Isomorphic R c d := by
  obtain ⟨X,ht⟩ := h
  rintro ⟨e,he⟩
  have link {A B} (x : X.F.X A) (f : A ⟶ B) : ∃ y : Y.F.X A,
      Y.P.num y = e (X.P.num x) ∧ Y.val y f = e (X.val x f) ∧
      (Y.W.h y).cut zero_le = (X.W.h x).cut zero_le := by
    apply (Y.P.link ..).mp
    unfold Link
    convert! (he _ _ _).symm.trans ((X.P.link _ f ..).mpr ⟨x,rfl,rfl,rfl⟩) using 3
    funext i; fin_cases i <;> rfl
  choose t eq _ lab using fun {A} (x : X.F.X A) => link x (Proj.ident A)
  have onto {A} (y : Y.F.X A) : ∃ x, t x = y := by
    obtain ⟨z,hz⟩ := e.surjective (Y.P.num y)
    obtain ⟨B,x,rfl⟩ := X.P.surj z
    cases Y.P.e.injective ((eq x).trans hz)
    exact ⟨x,rfl⟩
  have act {A B} (f : A ⟶ B) (x : X.F.X A) : t (X.F.act f x) = Y.F.act f (t x) := by
    obtain ⟨y,h,k,_⟩ := link x f
    grind only [Presentation.inj]
  let V : Level X.F β := {
    h x := Y.W.h (t x)
    proj f x := by rw [Y.W.proj,act]
    receive := by
      intro A B f x p a t'
      obtain ⟨y,h,k⟩ := Y.W.receive f (t x) p a t'
      obtain ⟨z,rfl⟩ := onto y
      exact ⟨z,X.P.inj (e.injective (by rw [← eq,act,h,eq])),k⟩ }
  apply ht
  refine ⟨V.cut (sl l),Level.unique ?_⟩
  ext1; funext A; exact funext lab

theorem stages (hc : Satisfies R sentence c)
    (h : ∀ i < α, ¬ Finished c i) : Nonempty (Expansion c α) := by
  obtain ⟨F,W,⟨P⟩⟩ := decode hc
  suffices ∃ V : Level F α, V.cut zero_le = W by
    obtain ⟨V,rfl⟩ := this
    exact ⟨F,V,P⟩
  induction α using Ordinal.limitRecOn with
  | zero => exact ⟨W,rfl⟩
  | add_one i ih =>
    obtain ⟨V,e⟩ := ih fun j hj => h j (hj.trans (Order.lt_succ i))
    obtain ⟨U,rfl⟩ := not_not.mp (show ¬ V.Terminal from fun t => h i (step i) ⟨⟨F,V,e.symm ▸ P⟩,t⟩)
    exact ⟨U,e⟩
  | limit a l ih =>
    choose H e using fun j : Iio a => ih _ j.2 fun i hi => h _ (hi.trans j.2)
    -- Earlier stages agree by uniqueness, so we can take limits pointwise.
    choose u hu using fun {A} (x : F.X A) => Hist.limit l (fun j => (H j).h x)
      (fun j k b => congrArg (fun w => w.h x)
        (show (H k).cut b = H j from Level.unique ((e k).trans (e j).symm)))
    have pr {A B} (f : A ⟶ B) (x : F.X A) : (u x).map f = u (F.act f x) := by
      have m j := (congrArg (Hist.map · f) (hu x j)).trans
        (((H j).proj f x).trans (hu _ j).symm)
      refine cut_ext (congrArg last (m ⟨0,l.bot_lt⟩)) fun {i} hi => ?_
      exact congrArg (@turn i _) (m ⟨_,l.succ_lt hi⟩)
    refine ⟨⟨u,pr,?_⟩,?_⟩
    · -- Realize the request just after its last active round. Tightness
      -- precludes any subsequent movement invisible to the projection.
      intro A B f x p g t
      obtain ⟨i,_,hi,d⟩ := p.prev le_rfl l.bot_lt
      let j : Iio a := ⟨i⁺,l.succ_lt hi⟩
      obtain ⟨y,rfl,b⟩ := (H j).receive f x (p.cut j.2.le)
        ((congrArg (Hist.cut · j.2.le) g).trans (hu x j)) (by simpa [last,Hist.cut] using d ▸ t)
      have k := (hu y j).trans b
      have := congrArg last k
      have := (u y).anti le_rfl (sl hi)
      have := congrArg last ((pr f y).trans g.symm)
      exact ⟨y,rfl,gap _ k (by grind only [Proj.fibre,Hist.map,Hist.cut]) d⟩
    apply Eq.trans _ (e ⟨0,l.bot_lt⟩)
    ext1; funext A x; exact hu x ⟨0,l.bot_lt⟩

end Palomar
