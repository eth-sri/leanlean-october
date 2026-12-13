/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Models
public import PalomarProof.Infinitary.Semantics
public import Mathlib.Topology.Perfect
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Order
public import Mathlib.Topology.Constructions

@[expose] public section

namespace PalomarChallenge

variable (R : ℕ → Type 1)

/-- A purely relational language, with no functions or constants. -/
def language : FirstOrder.Language := ⟨fun _ => Empty, R⟩

instance : (language R).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- A relation symbol together with a tuple of arguments. -/
abbrev RelQueryOn (M : Type) := Σ r : (Σ n, R n), (Fin r.1 → M)

/-- A Boolean relation truth table. -/
abbrev Code (M : Type) := RelQueryOn R M → Bool

/-- Codes for structures on the natural numbers. -/
abbrev StructureSpace := Code R ℕ

/-- Decode every relation coordinate. -/
@[instance_reducible]
def structureOfCode {M : Type} (c : Code R M) : (language R).Structure M where
  funMap := fun f => isEmptyElim f
  RelMap := fun {n} r xs => c ⟨⟨n, r⟩, xs⟩ = true

/-- Ordinary satisfaction in the decoded structure. -/
def Satisfies {M : Type} (φ : (language R).Sentenceω) (c : Code R M) : Prop :=
  letI := structureOfCode R c
  FirstOrder.Language.BoundedFormulaInf.Realize (M := M) φ Empty.elim Fin.elim0

/-- Isomorphism by a permutation preserving every relation truth value. -/
def Isomorphic (c d : Code R ℕ) : Prop :=
  ∃ e : ℕ ≃ ℕ, ∀ n (r : R n) (xs : Fin n → ℕ), c ⟨⟨n, r⟩, xs⟩ = d ⟨⟨n, r⟩, e ∘ xs⟩

/-- The genuine equivalence relation on codes. -/
theorem isomorphic_equivalence : Equivalence (Isomorphic R) := ⟨
    fun c => ⟨Equiv.refl ℕ, fun _ _ _ => rfl⟩,
    by
      rintro c d ⟨e, h⟩
      refine ⟨e.symm, fun n r xs => ?_⟩
      simpa [Function.comp_def] using (h n r (e.symm ∘ xs)).symm,
    by
      rintro c d f ⟨e, h⟩ ⟨e', h'⟩
      exact ⟨e.trans e', fun n r xs => (h n r xs).trans (h' n r (e ∘ xs))⟩⟩

/-- The genuine equivalence relation on codes. -/
def isoSetoid : Setoid (Code R ℕ) := ⟨Isomorphic R, isomorphic_equivalence R⟩

/-- Actual models, not arbitrary codes or chosen representatives. -/
abbrev NatModel (φ : (language R).Sentenceω) := {c : Code R ℕ // Satisfies R φ c}

/-- Isomorphism restricted to the models. -/
def modelSetoid (φ : (language R).Sentenceω) : Setoid (NatModel R φ) :=
  Setoid.comap Subtype.val (isoSetoid R)

/-- Isomorphism classes of models. -/
abbrev IsoClasses (φ : (language R).Sentenceω) := Quotient (modelSetoid R φ)

/-- No finite coded model, including on the empty carrier. -/
def NoFiniteModels (φ : (language R).Sentenceω) : Prop :=
  ∀ n (c : Code R (Fin n)), ¬ Satisfies R φ c

/-- Thinness in the ordinary product topology on Boolean relation coordinates. -/
def NoPerfectAntichain (φ : (language R).Sentenceω) : Prop :=
  ¬ ∃ P : Set (StructureSpace R), P.Nonempty ∧ Perfect P ∧
    (∀ c ∈ P, Satisfies R φ c) ∧
      ∀ c ∈ P, ∀ d ∈ P, c ≠ d → ¬ Isomorphic R c d

end PalomarChallenge

/-! # The sentence

One binary relation per projection and possible history of its source
at stage zero. Sorts and colors are read on the diagonal. No symbol
refers to later expansions. -/

noncomputable section
namespace Palomar
open PalomarChallenge FirstOrder.Language Sys

instance : Countable (Set.Iio (0 : Ord)) := by
  apply Set.countable_coe_iff.mp; simp

inductive R : ℕ → Type 1
  | link {A B} (p : Hist A 0) (f : A ⟶ B) : R 2
  deriving Countable

variable {M : Type} {A B : Sys}

def Link (c : Code R M) (p : Hist A 0) (f : A ⟶ B) (x y : M) := c ⟨⟨_,.link p f⟩,![x,y]⟩ = true

abbrev Form := (language R).BoundedFormulaω Empty

namespace Form
variable {n : ℕ}
open BoundedFormulaInf

def neg (a : Form n) := a.imp .falsum
def both (a b : Form n) := neg (a.imp (neg b))
def ex (a : Form (n+1)) := neg (neg a).all

open Classical in
def conj {I : Type*} [Countable I] (a : I → Form n) : Form n :=
  if _ : Nonempty I then .iInf fun m => a ((exists_surjective_nat I).choose m)
  else .imp .falsum .falsum

def cond (p : Prop) : Form n := conj fun _ : PLift (¬p) => .falsum

def disj {I : Type*} [Countable I] (a : I → Form n) := neg (conj fun i => neg (a i))

def v (i : Fin n) : (language R).Term (Empty ⊕ Fin n) := .var (.inr i)
def equal (i j : Fin n) : Form n := BoundedFormulaInf.equal (v i) (v j)
def link (p : Hist A 0) (f : A ⟶ B) (i j : Fin n) : Form n := .rel (.link p f) ![v i, v j]
def color (p : Hist A 0) (i : Fin n) := link p (Proj.ident _) i i

variable (c : Code R M) (x : Fin n → M)
local notation "Sat" => fun t => @Realize (language R) ℕ Empty M (structureOfCode R c) n t Empty.elim x

theorem conj_iff {I : Type*} [Countable I] (a : I → Form n) :
    Sat (conj a) ↔ ∀ i, Sat (a i) := by
  unfold conj; split
  · exact ((exists_surjective_nat I).choose_spec.forall
      (p := fun i => Sat (a i))).symm
  next h => simp [Realize, show IsEmpty I from not_nonempty_iff.mp h]

theorem link_iff (p : Hist A 0) (f : A ⟶ B) (i j) :
    Sat (link p f i j) ↔ Link c p f (x i) (x j) := by
  apply iff_of_eq
  apply congrArg (fun w => c ⟨⟨_,.link p f⟩,w⟩ = true)
  funext k; fin_cases k <;> rfl

def sort (A : Sys) (i : Fin n) := disj fun p : Hist A 0 => color p i

end Form

open Form
open BoundedFormulaInf (all)
local infixr:35 " ⇒ᶠ " => BoundedFormulaInf.imp
local infixr:40 " ⋏ᶠ " => both

/-- The diagram axioms, followed by the tight extension axiom. -/
def sentence : Form 0 :=
  ex (sort root 0) ⋏ᶠ
  all (disj fun A => sort A 0) ⋏ᶠ
  conj fun A => conj fun B =>
    all (all (sort A 0 ⇒ᶠ sort B 1 ⇒ᶠ disj fun C => disj fun p : Hist C 0 =>
      disj fun f : C ⟶ A => disj fun g : C ⟶ B => ex (link p f 2 0 ⋏ᶠ link p g 2 1))) ⋏ᶠ
    conj fun p : Hist A 0 =>
      (conj fun q : Hist B 0 => all (color p 0 ⇒ᶠ color q 0 ⇒ᶠ
        cond ((⟨A,p⟩ : Σ C, Hist C 0) = ⟨B,q⟩))) ⋏ᶠ
      conj fun f : A ⟶ B =>
        all (color p 0 ⇒ᶠ ex (link p f 0 1)) ⋏ᶠ
        all (all (link p f 0 1 ⇒ᶠ
          color p 0 ⋏ᶠ color (p.map f) 1 ⋏ᶠ
          all (link p f 0 2 ⇒ᶠ equal 1 2) ⋏ᶠ
          (conj fun g : A ⟶ B => link p g 0 1 ⇒ᶠ cond (f = g)) ⋏ᶠ
          conj fun C => conj fun g : B ⟶ C => all (link (p.map f) g 1 2 ⇒ᶠ link p (f ≫ g) 0 2))) ⋏ᶠ
        all (color (p.map f) 0 ⇒ᶠ cond (f.Tight p.last) ⇒ᶠ ex (link p f 1 0))

/-! # Interpreting the codes -/

open FirstOrder.Language.BoundedFormulaInf (Realize)
variable {F : Diagram} {c : Code R M}

/-- The carrier enumerates all points, without identifying different sorts. -/
structure Presentation (c : Code R M) (W : Level F 0) where
  e : (Σ A, F.X A) ≃ M
  link : ∀ {A B} (p : Hist A 0) (f : A ⟶ B) z w,
    Link c p f z w ↔ ∃ x, e ⟨A,x⟩ = z ∧ e ⟨B,F.act f x⟩ = w ∧ W.h x = p

theorem Diagram.id (x : F.X A) : F.act (Proj.ident _) x = x := by
  obtain ⟨_,z,f,_,rfl,_⟩ := F.joint x x
  exact (F.comp f (Proj.ident _) z).symm

/-- Unfold the list of axioms and evaluate in the truth table. -/
local macro "interpret" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [Satisfies,sentence,forall_and,disj,sort,ex,both,neg,Form.cond,conj_iff,PLift.forall,
    equal,v,color,link_iff,Realize,FirstOrder.Language.Term.realize,Sum.elim_inr,imp_false,not_imp,not_not,not_forall,not_exists,not_and] $[$loc]?)

theorem decode (h : Satisfies R sentence c) :
    ∃ F, ∃ W : Level F 0, Nonempty (Presentation c W) := by
  interpret at h
  simp [Fin.snoc,-forall_exists_index,-Sigma.mk.injEq] at h
  obtain ⟨⟨r,p,pt⟩,cov,joint,ty,total,⟨src,tgt,fn,inj,comp⟩,fc⟩ := h
  let X (A) := {x : Hist A 0 × M // Link c x.1 (Proj.ident _) x.2 x.2}
  choose a ha using fun {A B} (f : A ⟶ B) (x : X A) => total _ _ _ f _ x.2
  let act {A B} (f : A ⟶ B) (x : X A) : X B := ⟨(x.val.1.map f,a f x),tgt _ _ _ _ _ _ (ha f x)⟩
  let F : Diagram := {
    X := X
    act := act
    comp f g x := by
      have := ha g (act f x)
      simp [act] at this ⊢
      grind only
    inj x := by intro f g; simp [act]; grind only
    point := ⟨(p,r),pt⟩
    joint x y := by
      obtain ⟨C,q,f,g,z,l,t⟩ := joint _ _ _ _ ⟨_,x.2⟩ ⟨_,y.2⟩
      refine ⟨C,⟨(q,z),src _ _ _ _ _ _ l⟩,f,g,?_⟩
      simp [act]; grind only }
  let W : Level F 0 := {
    h x := x.val.1
    proj _ _ := rfl
    receive := by
      intro A B f x p e t
      obtain ⟨y,l⟩ := fc A B p f _ (e.symm ▸ x.2) t
      exact ⟨⟨(p,y),by grind only⟩,by simp [F,act]; grind only,rfl⟩ }
  let e : (Σ A, F.X A) ≃ M := Equiv.ofBijective (fun t => t.2.val.2) (by
    constructor
    · rintro ⟨A,⟨⟨p,x⟩,hx⟩⟩ ⟨B,⟨⟨q,y⟩,hy⟩⟩ (rfl : x = y)
      cases ty _ _ _ _ _ hx hy
      rfl
    simpa [Function.Surjective,X,F] using cov)
  refine ⟨F,W,⟨e,?_⟩⟩
  simp [e,Equiv.ofBijective,W,F,X,act]
  intros; grind only

namespace Presentation

variable {W : Level F 0} (P : Presentation c W)

abbrev num (x : F.X A) := P.e ⟨A,x⟩

theorem inj {x y : F.X A} (e : P.num x = P.num y) : x = y :=
  eq_of_heq (Sigma.mk.inj (P.e.injective e)).2

theorem surj (z : M) : ∃ A, ∃ x : F.X A, P.num x = z := by
  obtain ⟨⟨A,x⟩,h⟩ := P.e.surjective z
  exact ⟨A,x,h⟩

include P in
theorem satisfies : Satisfies R sentence c := by
  interpret
  simp [P.link,F.id,Fin.snoc,F.comp, F.point]
  repeat' apply And.intro
  all_goals intros; subst_vars; try simp_all [W.proj]
  · apply P.surj
  · rename_i A B x y
    obtain ⟨C,z,f,g,l⟩ := F.joint x y
    exact ⟨C,f,g,z,l⟩
  · grind only
  · exact F.inj _ (Eq.symm ‹_›)
  exact W.receive _ _ _ (Eq.symm ‹_›) ‹_›

end Presentation
end Palomar
