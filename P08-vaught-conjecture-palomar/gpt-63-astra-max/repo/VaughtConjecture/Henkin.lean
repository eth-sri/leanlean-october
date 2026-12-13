module

public import Mathlib.Logic.Equiv.Fintype
public import VaughtConjecture.Stages
public import Mathlib.Order.Ideal

/-! # Terminal models by Rasiowa–Sikorski

Conditions are charts ending at threshold zero. To distinguish projections,
assign distinct names to all subsets of states. A projection acts by
restriction to fewer names via the inverse image operation. -/

@[expose] public noncomputable section
namespace Palomar.Henkin
open Sys Set Order Function PalomarChallenge

variable {α : Ord} {A B : Sys}

@[ext] structure View (A : Sys) (α : Ord) [Countable (Iio α)] where
  name : Set A.S → ℕ
  inj : Injective name
  p : Hist A α
  zero : A.k p.last = 0
  deriving Countable

variable [Countable (Iio α)]

def View.map (x : View A α) (f : A ⟶ B) : View B α :=
  ⟨x.name ∘ preimage f.st,x.inj.comp f.onto.preimage_injective,x.p.map f,
    Nat.eq_zero_of_le_zero ((f.rank _).trans x.zero.le)⟩

abbrev Chart (α : Ord) [Countable (Iio α)] := Σ A, View A α

instance : Preorder (Chart α) where
  le x y := ∃ f, y.2.map f = x.2
  le_refl x := ⟨Proj.ident _,rfl⟩
  le_trans _ _ _ := by rintro ⟨f,e⟩ ⟨g,h⟩; exact ⟨g ≫ f,(congrArg (View.map · f) h).trans e⟩

structure Task (α : Ord) [Countable (Iio α)] where
  A : Sys
  B : Sys
  f : A ⟶ B
  x : View B α
  p : Hist A α
  eq : p.map f = x.p
  t : f.Tight p.last
  deriving Countable

def demand (t : Task α) : Cofinal (Chart α) where
  carrier := {z | ∀ w, z ≤ w → ⟨_,t.x⟩ ≤ w →
    ∃ y : View t.A α, ⟨_,y⟩ ≤ z ∧ y.map t.f = t.x ∧ y.p = t.p}
  isCofinal z := by
    by_cases h : ∃ w, z ≤ w ∧ (⟨_,t.x⟩ : Chart α) ≤ w
    · obtain ⟨w,l,g,e⟩ := h
      let J : Span t.B w.1 t.A α := ⟨g,t.f,w.2.p,t.p,
        (congrArg View.p e).trans t.eq.symm,fun _ => t.p.last⟩
      -- Rename the subsets so the old names are preserved.
      obtain ⟨v,hv⟩ := exists_injective_nat (Set J.joint.S)
      obtain ⟨σ,b⟩ := Equiv.Perm.exists_extending_pair _ _
        (hv.comp J.left.onto.preimage_injective) w.2.inj
      let r : View J.joint α := ⟨σ ∘ v,σ.injective.comp hv,J.history,((J.kl _).mpr (.inl t.t)).trans w.2.zero⟩
      have a : r.map J.left = w.2 := View.ext (funext b) rfl
      refine ⟨⟨_,r⟩,fun _ _ _ => ⟨r.map J.right,⟨_,rfl⟩,?_,rfl⟩,l.trans ⟨_,a⟩⟩
      exact (congrArg r.map J.commute.symm).trans ((congrArg (View.map · g) a).trans e)
    exact ⟨z,by grind,le_rfl⟩

theorem exists_model : ∃ m : NatModel R sentence, Finished m.val α := by
  classical
  let := Encodable.ofCountable (Task α)
  obtain ⟨u,hu⟩ := exists_injective_nat (Set root.S)
  let r : Chart α := ⟨root,u,hu,Hist.const α (),rfl⟩
  let I := idealOfCofinals r demand
  let F : Diagram := {
    X A := {x : View A α // ⟨A,x⟩ ∈ I}
    act f x := ⟨x.1.map f,I.lower ⟨f,rfl⟩ x.2⟩
    comp _ _ _ := rfl
    inj := by
      intro A B x f g h
      apply Proj.ext; funext a
      have e := x.1.inj (congrArg (fun z => z.val.name {g.st a}) h)
      exact Set.ext_iff.mp e a |>.mpr rfl
    point := ⟨r.2,mem_idealOfCofinals ..⟩
    joint x y := by
      obtain ⟨z,h,⟨f,l⟩,g,k⟩ := I.directed _ x.2 _ y.2
      exact ⟨_,⟨_,h⟩,f,g,Subtype.ext l,Subtype.ext k⟩ }
  let W : Level F α := {
    h x := x.1.p
    proj _ _ := rfl
    receive := by
      intro A B f x p e t
      obtain ⟨z,a,h⟩ := cofinal_meets_idealOfCofinals r demand ⟨A,B,f,x.1,p,e,t⟩
      obtain ⟨w,_,i,j⟩ := I.directed _ h _ x.2
      obtain ⟨y,l,b,c⟩ := a w i j
      exact ⟨⟨y,I.lower l h⟩,Subtype.ext b,c⟩ }
  -- Enumerate the ideal. Record only the links at stage zero.
  have : Countable (Σ A, F.X A) := by dsimp [F]; infer_instance
  have := W.infinite
  let e : (Σ A, F.X A) ≃ ℕ := nonempty_equiv_of_countable.some
  let c : Codes
    | ⟨⟨_,.link (A:=A) (B:=B) p f⟩,x⟩ => decide (∃ z, e ⟨A,z⟩ = x 0 ∧ e ⟨B,F.act f z⟩ = x 1 ∧ (W.cut zero_le).h z = p)
  let P : Presentation c (W.cut zero_le) := ⟨e,fun _ _ _ _ => decide_eq_true_iff⟩
  refine ⟨⟨c,P.satisfies⟩,⟨F,W,P⟩,?_⟩
  rintro ⟨V,h⟩
  obtain ⟨A,x,hx,_⟩ := V.detect 0
  rw [h] at hx
  exact hx.ne x.1.zero.symm

end Palomar.Henkin
