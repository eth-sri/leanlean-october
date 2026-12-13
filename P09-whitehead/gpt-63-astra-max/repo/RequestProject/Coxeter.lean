module

public import Mathlib

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.RACG

section
variable {V : Type u}

/-! ### Traces: words modulo commutation of letters -/

/-- Swapping two adjacent commuting letters of a word. -/
inductive Swap (Cm : V → V → Prop) : List V → List V → Prop
  /-- Swap the first two letters. -/
  | head {a b : V} (h : Cm a b) (q : List V) : Swap Cm (a :: b :: q) (b :: a :: q)
  /-- Swap further along the word. -/
  | cons (x : V) {l l' : List V} : Swap Cm l l' → Swap Cm (x :: l) (x :: l')

/-- Equality of traces: words modulo commutation of adjacent commuting letters. -/
def CEq (Cm : V → V → Prop) := Relation.ReflTransGen (Swap Cm)

variable {Cm : V → V → Prop}

theorem Swap.symm' (hs : ∀ {a b : V}, Cm a b → Cm b a) {l l' : List V} (h : Swap Cm l l') :
    Swap Cm l' l := by
  induction h with
  | head h q => exact Swap.head (hs h) q
  | cons x _ ih => exact Swap.cons x ih

theorem Swap.length_eq {l l' : List V} (h : Swap Cm l l') : l.length = l'.length := by
  induction h <;> simp_all

theorem CEq.refl l : CEq Cm l l := Relation.ReflTransGen.refl

theorem CEq.trans {l l' l'' : List V} (h : CEq Cm l l') (h' : CEq Cm l' l'') : CEq Cm l l'' :=
  Relation.ReflTransGen.trans h h'

theorem CEq.of_swap {l l' : List V} (h : Swap Cm l l') : CEq Cm l l' :=
  Relation.ReflTransGen.single h

theorem CEq.symm (hs : ∀ {a b : V}, Cm a b → Cm b a) {l l' : List V} (h : CEq Cm l l') :
    CEq Cm l' l := by
  induction h with
  | refl => exact CEq.refl _
  | tail _ hstep ih => exact CEq.trans (CEq.of_swap (hstep.symm' hs)) ih

theorem CEq.length_eq {l l' : List V} (h : CEq Cm l l') : l.length = l'.length := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.length_eq

theorem CEq.cons x {l l' : List V} (h : CEq Cm l l') : CEq Cm (x :: l) (x :: l') := by
  induction h with
  | refl => exact CEq.refl _
  | tail _ hstep ih => exact ih.tail (Swap.cons x hstep)

/-- `canStart Cm s l` : the letter `s` occurs in `l`, and all letters before its first
occurrence commute with `s`; equivalently `s` can be moved to the front of `l`. -/
def canStart (Cm : V → V → Prop) (s : V) : List V → Prop
  | [] => False
  | a :: t => a = s ∨ (Cm s a ∧ canStart Cm s t)

@[simp] theorem canStart_nil s : ¬ canStart Cm s [] := id

@[simp] theorem canStart_cons {s a : V} {t : List V} :
    canStart Cm s (a :: t) ↔ a = s ∨ (Cm s a ∧ canStart Cm s t) := Iff.rfl

/-- Delete the occurrence of `s` that `canStart` refers to. -/
def popStart [DecidableEq V] (s : V) : List V → List V
  | [] => []
  | a :: t => if a = s then t else a :: popStart s t

@[simp] theorem popStart_cons [DecidableEq V] (s a : V) t :
    popStart s (a :: t) = if a = s then t else a :: popStart s t := rfl

/-- A word is **reduced** when no letter can be moved to the front to meet an equal letter. -/
def IsRed (Cm : V → V → Prop) : List V → Prop
  | [] => True
  | a :: t => IsRed Cm t ∧ ¬ canStart Cm a t

@[simp] theorem isRed_nil : IsRed Cm [] := trivial

@[simp] theorem isRed_cons {a : V} {t : List V} :
    IsRed Cm (a :: t) ↔ IsRed Cm t ∧ ¬ canStart Cm a t := Iff.rfl

variable (hirr : ∀ a : V, ¬ Cm a a) (hsymm : ∀ {a b : V}, Cm a b → Cm b a)
include hirr hsymm

section

omit hirr

/-- `canStart` only depends on the trace. -/
theorem canStart_swap {s : V} {l l' : List V} (h : Swap Cm l l') :
    canStart Cm s l ↔ canStart Cm s l' := by
  induction h <;> aesop

theorem canStart_ceq {s : V} {l l' : List V} (h : CEq Cm l l') :
    canStart Cm s l ↔ canStart Cm s l' := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (canStart_swap hsymm hstep)

end

/-- Reducedness only depends on the trace. -/
theorem isRed_swap {l l' : List V} (h : Swap Cm l l') : IsRed Cm l ↔ IsRed Cm l' := by
  induction h with
  | @head a b hab q =>
      aesop
  | @cons x l₀ l₀' hstep ih =>
      grind [isRed_cons, canStart_swap]

theorem isRed_ceq {l l' : List V} (h : CEq Cm l l') : IsRed Cm l ↔ IsRed Cm l' := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (isRed_swap hirr hsymm hstep)

variable [DecidableEq V]

section

omit hirr

/-- If `s` can be moved to the front, the trace is `s` followed by the rest. -/
theorem ceq_popStart {s : V} {l : List V} (h : canStart Cm s l) :
    CEq Cm l (s :: popStart s l) := by
  induction l with
  | nil => exact absurd h (canStart_nil s)
  | cons a t ih =>
      by_cases hat : a = s
      · subst hat
        simpa using CEq.refl _
      · rcases h with h | ⟨hsa, ht⟩
        · exact absurd h hat
        · have h1 := CEq.cons a (ih ht)
          have h2 : Swap Cm (a :: s :: popStart s t) (s :: a :: popStart s t) :=
            Swap.head (hsymm hsa) _
          have h3 := h1.trans (CEq.of_swap h2)
          simp_all

theorem length_popStart {s : V} {l : List V} (h : canStart Cm s l) :
    (popStart s l).length + 1 = l.length := by
  have := (ceq_popStart hsymm h).length_eq
  exact this.symm

end

section

omit hsymm

/-- `popStart` respects traces. -/
theorem popStart_swap {s : V} {l l' : List V} (h : Swap Cm l l') :
    CEq Cm (popStart s l) (popStart s l') := by
  induction h with
  | @head a b hab q =>
      have hne : a ≠ b := by rintro rfl; exact hirr _ hab
      by_cases hs : a = s
      · subst hs
        have hbs : b ≠ a := fun h => hne h.symm
        simp only [popStart_cons, if_neg hbs]
        exact CEq.refl _
      · by_cases hbs : b = s
        · subst hbs
          simp only [popStart_cons, if_neg hs]
          exact CEq.refl _
        · simp only [popStart_cons, if_neg hs, if_neg hbs]
          exact CEq.of_swap (Swap.head hab _)
  | @cons x l₀ l₀' hstep ih =>
      by_cases hx : x = s
      · subst hx; simpa using CEq.of_swap hstep
      · simpa [hx] using CEq.cons x ih

theorem popStart_ceq {s : V} {l l' : List V} (h : CEq Cm l l') :
    CEq Cm (popStart s l) (popStart s l') := by
  induction h with
  | refl => exact CEq.refl _
  | tail _ hstep ih => exact ih.trans (popStart_swap hirr hstep)

/-- Traces are left cancellable. -/
theorem cancel_head {s : V} {l l' : List V} (h : CEq Cm (s :: l) (s :: l')) : CEq Cm l l' := by
  simpa using popStart_ceq (s := s) hirr h

end

/-- Deleting the front letter of a reduced word leaves a reduced word. -/
theorem isRed_popStart {s : V} {l : List V} (hl : IsRed Cm l) (h : canStart Cm s l) :
    IsRed Cm (popStart s l) :=
  ((isRed_ceq hirr hsymm (ceq_popStart hsymm h)).1 hl).1

/-- After deleting the front occurrence of `s` from a reduced word, `s` can no longer be moved
to the front. -/
theorem not_canStart_popStart {s : V} {l : List V} (hl : IsRed Cm l) (h : canStart Cm s l) :
    ¬ canStart Cm s (popStart s l) :=
  ((isRed_ceq hirr hsymm (ceq_popStart hsymm h)).1 hl).2

omit hirr in
/-- **The right-angled descent lemma.**  Two distinct letters that can both be moved to the front
of a word commute, and the second one can still be moved to the front after deleting the
first. -/
theorem canStart_two {s r : V} (hsr : s ≠ r) {l : List V}
    (hs : canStart Cm s l) (hr : canStart Cm r l) :
    Cm s r ∧ canStart Cm r (popStart s l) := by
  induction l <;> aesop

end

/-! ### Right-angled Coxeter groups through their reduced traces -/

/-- A **commutation graph**: a symmetric irreflexive relation on the alphabet `V`.  Two letters
related by `rel` are the generators of a `(s t)² = 1` relation of the right-angled Coxeter
group. -/
structure CommRel (V : Type u) where
  /-- The commutation relation. -/
  rel : V → V → Prop
  /-- It is symmetric. -/
  rel_symm : ∀ {a b : V}, rel a b → rel b a
  /-- No letter commutes with itself (letters are distinct generators). -/
  rel_irrefl : ∀ a : V, ¬ rel a a

variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-- Reduced words, with trace equality. -/
def redSetoid : Setoid {l : List V // IsRed A.rel l} where
  r a b := CEq A.rel a.1 b.1
  iseqv :=
    ⟨fun _ => CEq.refl _, fun h => CEq.symm A.rel_symm h, fun h h' => h.trans h'⟩

/-- The set of **reduced traces**: reduced words modulo commutation.  This is the vertex set of
the Cayley graph of the right-angled Coxeter group. -/
def Tr := Quotient (redSetoid A)

/-- The trace of a reduced word. -/
def mkTr l h := Quotient.mk (redSetoid A) ⟨l, h⟩

omit [DecidableEq V] in
theorem mkTr_eq_iff {l m : List V} hl hm :
    mkTr A l hl = mkTr A m hm ↔ CEq A.rel l m :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The empty trace: the identity element. -/
@[simp] def oneTr := mkTr A [] trivial

/-- The length of a reduced trace. -/
def trLen : Tr A → ℕ :=
  Quotient.lift (fun l : {l : List V // IsRed A.rel l} => l.1.length)
    fun _ _ h => CEq.length_eq h

omit [DecidableEq V] in
@[simp] theorem trLen_mkTr l h : trLen A (mkTr A l h) = l.length :=
  rfl

open Classical in
/-- The elementary move on reduced words: delete the letter `s` from the front if it can be
moved there, otherwise prepend it. -/
def actRep (s : V) (l : {l : List V // IsRed A.rel l}) :
    {l : List V // IsRed A.rel l} :=
  if h : canStart A.rel s l.1 then
    ⟨popStart s l.1, isRed_popStart A.rel_irrefl A.rel_symm l.2 h⟩
  else ⟨s :: l.1, ⟨l.2, h⟩⟩

theorem actRep_of_canStart {s : V} {l : {l : List V // IsRed A.rel l}}
    (h : canStart A.rel s l.1) : (actRep A s l).1 = popStart s l.1 := by
  simp_all [actRep]

theorem actRep_of_not_canStart {s : V} {l : {l : List V // IsRed A.rel l}}
    (h : ¬ canStart A.rel s l.1) : (actRep A s l).1 = s :: l.1 := by
  simp_all [actRep]

theorem actRep_respects {s : V} {a b : {l : List V // IsRed A.rel l}} (h : CEq A.rel a.1 b.1) :
    CEq A.rel (actRep A s a).1 (actRep A s b).1 := by
  by_cases ha : canStart A.rel s a.1
  · have hb := (canStart_ceq A.rel_symm h).1 ha
    rw [actRep_of_canStart A ha, actRep_of_canStart A hb]
    exact popStart_ceq A.rel_irrefl h
  · have hb := fun hb => ha ((canStart_ceq A.rel_symm h).2 hb)
    rw [actRep_of_not_canStart A ha, actRep_of_not_canStart A hb]
    exact CEq.cons s h

/-- The elementary move on reduced traces. -/
def act (s : V) : Tr A → Tr A :=
  Quotient.map (actRep A s) fun _ _ h => actRep_respects A h

theorem act_involutive s : Function.Involutive (act A s) := by
  intro t
  induction t using Quotient.inductionOn with
  | _ l =>
      by_cases h : canStart A.rel s l.1
      · have h1 := actRep_of_canStart A h
        have h2 : ¬ canStart A.rel s (actRep A s l).1 := by
          rw [h1]; exact not_canStart_popStart A.rel_irrefl A.rel_symm l.2 h
        have h3 : (actRep A s (actRep A s l)).1 = s :: popStart s l.1 := by
          simp_all [actRep_of_not_canStart]
        refine Quotient.sound ?_
        show CEq A.rel (actRep A s (actRep A s l)).1 l.1
        rw [h3]
        exact CEq.symm A.rel_symm (ceq_popStart A.rel_symm h)
      · have h1 := actRep_of_not_canStart A h
        have h2 : canStart A.rel s (actRep A s l).1 := by simp_all
        have h3 : (actRep A s (actRep A s l)).1 = l.1 := by
          simp_all [actRep_of_canStart]
        refine Quotient.sound ?_
        show CEq A.rel (actRep A s (actRep A s l)).1 l.1
        rw [h3]
        exact CEq.refl _

/-- The elementary move as a permutation of the set of reduced traces. -/
def actPerm s := (act_involutive A s).toPerm _

@[simp] theorem actPerm_apply s t : actPerm A s t = act A s t := rfl

theorem actPerm_inv s : (actPerm A s)⁻¹ = actPerm A s :=
  inv_eq_of_mul_eq_one_left (by ext t; exact act_involutive A s t)

theorem act_mkTr_of_canStart {s : V} {l : List V} hl
    h :
    act A s (mkTr A l hl) = mkTr A (popStart s l) (isRed_popStart A.rel_irrefl A.rel_symm hl h) :=
  Quotient.sound (by
    show CEq A.rel (actRep A s ⟨l, hl⟩).1 (popStart s l)
    rw [actRep_of_canStart A h]
    exact CEq.refl _)

theorem act_mkTr_of_not_canStart {s : V} {l : List V} hl
    h :
    act A s (mkTr A l hl) = mkTr A (s :: l) ⟨hl, h⟩ :=
  Quotient.sound (by
    show CEq A.rel (actRep A s ⟨l, hl⟩).1 (s :: l)
    rw [actRep_of_not_canStart A h]
    exact CEq.refl _)

/-- Commuting letters give commuting moves. -/
theorem act_comm {s r : V} (h : A.rel s r) t :
    act A s (act A r t) = act A r (act A s t) := by
  have hrs := A.rel_symm h
  have hsr : s ≠ r := by rintro rfl; exact A.rel_irrefl s h
  induction t using Quotient.inductionOn with
  | _ lp =>
    obtain ⟨l, hl⟩ := lp
    show act A s (act A r (mkTr A l hl)) = act A r (act A s (mkTr A l hl))
    by_cases hs : canStart A.rel s l
    · by_cases hr : canStart A.rel r l
      · -- both letters can be moved to the front
        obtain ⟨-, hrs'⟩ := canStart_two A.rel_symm hsr hs hr
        obtain ⟨-, hsr'⟩ := canStart_two A.rel_symm (Ne.symm hsr) hr hs
        rw [act_mkTr_of_canStart A hl hr, act_mkTr_of_canStart A _ hsr',
          act_mkTr_of_canStart A hl hs, act_mkTr_of_canStart A _ hrs']
        refine (mkTr_eq_iff A ..).2 ?_
        -- both sides are obtained from `l` by deleting one `s` and one `r`
        have e1 :=
          (ceq_popStart A.rel_symm hs).trans
            (CEq.cons s (ceq_popStart A.rel_symm hrs'))
        have e2 :=
          (ceq_popStart A.rel_symm hr).trans
            (CEq.cons r (ceq_popStart A.rel_symm hsr'))
        have e3 : CEq A.rel (s :: r :: popStart r (popStart s l))
            (r :: s :: popStart r (popStart s l)) := CEq.of_swap (Swap.head h _)
        have e4 :=
          (CEq.symm A.rel_symm (e1.trans e3)).trans e2
        exact CEq.symm A.rel_symm (cancel_head A.rel_irrefl (cancel_head A.rel_irrefl e4))
      · -- only `s` can
        have hr' : ¬ canStart A.rel r (popStart s l) := fun hc => hr ((canStart_ceq A.rel_symm (ceq_popStart A.rel_symm hs)).2
            (Or.inr ⟨hrs, hc⟩))
        have hs' : canStart A.rel s (r :: l) := Or.inr ⟨h, hs⟩
        rw [act_mkTr_of_not_canStart A hl hr, act_mkTr_of_canStart A _ hs',
          act_mkTr_of_canStart A hl hs, act_mkTr_of_not_canStart A _ hr']
        refine (mkTr_eq_iff A ..).2 ?_
        have : popStart s (r :: l) = r :: popStart s l := by
          simp_all [popStart, Ne.symm]
        rw [this]
        exact CEq.refl _
    · by_cases hr : canStart A.rel r l
      · -- only `r` can
        have hs' : ¬ canStart A.rel s (popStart r l) := fun hc => hs ((canStart_ceq A.rel_symm (ceq_popStart A.rel_symm hr)).2
            (Or.inr ⟨h, hc⟩))
        have hr' : canStart A.rel r (s :: l) := Or.inr ⟨hrs, hr⟩
        rw [act_mkTr_of_canStart A hl hr, act_mkTr_of_not_canStart A _ hs',
          act_mkTr_of_not_canStart A hl hs, act_mkTr_of_canStart A _ hr']
        refine (mkTr_eq_iff A ..).2 ?_
        have : popStart r (s :: l) = s :: popStart r l := by
          simp_all
        rw [this]
        exact CEq.refl _
      · -- neither can
        have hs' : ¬ canStart A.rel s (r :: l) := by
          aesop
        have hr' : ¬ canStart A.rel r (s :: l) := by
          simp_all
        rw [act_mkTr_of_not_canStart A hl hr, act_mkTr_of_not_canStart A _ hs',
          act_mkTr_of_not_canStart A hl hs, act_mkTr_of_not_canStart A _ hr']
        exact (mkTr_eq_iff A ..).2 (CEq.of_swap (Swap.head h l))

theorem actPerm_mul_comm {s r : V} (h : A.rel s r) :
    actPerm A s * actPerm A r = actPerm A r * actPerm A s := by
  ext t
  exact act_comm A h t

theorem actPerm_mul_self s : actPerm A s * actPerm A s = 1 := by
  ext t
  exact act_involutive A s t

/-- The permutation of reduced traces determined by a word. -/
def wordPerm (l : List V) := (l.map (actPerm A)).prod
 
@[simp] theorem wordPerm_nil : wordPerm A [] = 1 := rfl

@[simp] theorem wordPerm_cons s l :
    wordPerm A (s :: l) = actPerm A s * wordPerm A l := by
  simp [wordPerm]

theorem wordPerm_append l m :
    wordPerm A (l ++ m) = wordPerm A l * wordPerm A m := by
  induction l <;> simp_all [mul_assoc]

theorem wordPerm_reverse l : wordPerm A l.reverse = (wordPerm A l)⁻¹ := by
  induction l <;> simp_all [wordPerm_append, actPerm_inv]

theorem wordPerm_swap {l m : List V} (h : Swap A.rel l m) : wordPerm A l = wordPerm A m := by
  induction h with
  | @head a b hab q =>
      simp only [wordPerm_cons, ← mul_assoc]
      rw [actPerm_mul_comm A hab]
  | cons x _ ih => simpa

/-- Words with the same trace act in the same way. -/
theorem wordPerm_ceq {l m : List V} (h : CEq A.rel l m) : wordPerm A l = wordPerm A m := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (wordPerm_swap A hstep)

/-- Deleting a cancelling pair does not change the action. -/
theorem wordPerm_cancel s l :
    wordPerm A (s :: s :: l) = wordPerm A l := by
  simp only [wordPerm_cons, ← mul_assoc, actPerm_mul_self, one_mul]

/-- A reduced word acts on the empty trace by producing its own trace. -/
theorem wordPerm_apply_one : ∀ {l : List V} h,
    wordPerm A l (oneTr A) = mkTr A l h
  | [], _ => rfl
  | a :: t, h => by
      have ht := h.1
      have hna := h.2
      have : wordPerm A (a :: t) (oneTr A) = act A a (wordPerm A t (oneTr A)) := by
        simp [wordPerm_cons]
      rw [this, wordPerm_apply_one ht, act_mkTr_of_not_canStart A ht hna]

/-- A word that is not reduced can be shortened without changing its action. -/
theorem exists_shorter_of_not_isRed :
    ∀ {l : List V}, ¬ IsRed A.rel l →
      ∃ m : List V, m.length < l.length ∧ wordPerm A m = wordPerm A l
  | [], h => absurd isRed_nil h
  | a :: t, h => by
      by_cases hc : canStart A.rel a t
      · refine ⟨popStart a t, ?_, ?_⟩
        · have := length_popStart A.rel_symm hc
          simp only [List.length_cons]
          omega
        · have h1 :=
            wordPerm_ceq A (ceq_popStart A.rel_symm hc)
          calc wordPerm A (popStart a t)
              = wordPerm A (a :: a :: popStart a t) := (wordPerm_cancel A a _).symm
            _ = actPerm A a * wordPerm A (a :: popStart a t) := rfl
            _ = actPerm A a * wordPerm A t := by simp_all
            _ = wordPerm A (a :: t) := (wordPerm_cons A a t).symm
      · have ht := fun ht => h ⟨ht, hc⟩
        obtain ⟨m, hm, hm'⟩ := exists_shorter_of_not_isRed ht
        exact ⟨a :: m, by simpa using hm, by simpa⟩

/-- Every word can be shortened to a reduced word acting in the same way. -/
theorem exists_isRed_word l :
    ∃ m : List V, IsRed A.rel m ∧ m.length ≤ l.length ∧ wordPerm A m = wordPerm A l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
      subst hn
      by_cases hred : IsRed A.rel l
      · grind
      · obtain ⟨m, hlt, hperm⟩ := exists_shorter_of_not_isRed A hred
        grind

/-- The length of an element of the right-angled Coxeter group: the length of its reduced
trace. -/
def len (w : Equiv.Perm (Tr A)) := trLen A (w (oneTr A))

/-- The trace length changes by one under an elementary move. -/
theorem trLen_act s t :
    trLen A (act A s t) + 1 = trLen A t ∨ trLen A (act A s t) = trLen A t + 1 := by
  induction t using Quotient.inductionOn with
  | _ lp =>
      obtain ⟨l, hl⟩ := lp
      by_cases hc : canStart A.rel s l
      · left
        rw [show (Quotient.mk (redSetoid A) ⟨l, hl⟩) = mkTr A l hl from rfl,
          act_mkTr_of_canStart A hl hc]
        exact length_popStart A.rel_symm hc
      · right
        rw [show (Quotient.mk (redSetoid A) ⟨l, hl⟩) = mkTr A l hl from rfl,
          act_mkTr_of_not_canStart A hl hc]
        simp

theorem len_le_length l : len A (wordPerm A l) ≤ l.length := by
  induction l with
  | nil => simp [len]
  | cons a t ih =>
      have h1 : wordPerm A (a :: t) (oneTr A) = act A a (wordPerm A t (oneTr A)) := by
        simp [wordPerm_cons]
      have h2 := trLen_act A a (wordPerm A t (oneTr A))
      simp only [len, h1, List.length_cons] at *
      omega

/-! ### Length and descents in a right-angled Coxeter group -/

/-- The group of the right-angled Coxeter system, realised as permutations of the reduced
traces. -/
def CayGroup := Subgroup.closure (Set.range (actPerm A))

/-- A generator, as an element of the group. -/
def gen (s : V) : CayGroup A :=
  ⟨actPerm A s, Subgroup.subset_closure ⟨s, rfl⟩⟩

/-- The word length of an element of the group. -/
def clen (x : CayGroup A) := len A x

/-- The element of the group determined by a word. -/
def cword (l : List V) : CayGroup A :=
  ⟨wordPerm A l, by
    induction l with
    | nil => simp
    | cons a t ih =>
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, rfl⟩) ih⟩

@[simp] theorem cword_val l : (cword A l : CayGroup A)
    = wordPerm A l := rfl

@[simp] theorem cword_cons s l : cword A (s :: l) = gen A s * cword A l :=
  Subtype.ext (by simp [gen])

@[simp] theorem cword_nil : cword A [] = 1 := Subtype.ext (by simp)

theorem cword_ceq {l m : List V} (h : CEq A.rel l m) : cword A l = cword A m :=
  Subtype.ext (wordPerm_ceq A h)

theorem gen_mul_gen s : gen A s * gen A s = 1 :=
  Subtype.ext (actPerm_mul_self A s)

theorem cword_apply_one {l : List V} hl :
    ((cword A l : CayGroup A) : Equiv.Perm (Tr A)) (oneTr A) = mkTr A l hl :=
  wordPerm_apply_one A hl

theorem exists_cword x : ∃ l : List V, IsRed A.rel l ∧ cword A l = x := by
  obtain ⟨p, hp⟩ : ∃ l : List V, wordPerm A l = x := by
    refine Subgroup.closure_induction
      ?_ ?_ ?_ ?_ x.2
    · rintro g ⟨s, rfl⟩
      exact ⟨[s], by simp⟩
    · exact ⟨[], by simp⟩
    · rintro g h - - ⟨l, rfl⟩ ⟨m, rfl⟩
      exact ⟨l ++ m, by rw [wordPerm_append]⟩
    · rintro g - ⟨l, rfl⟩
      exact ⟨l.reverse, by rw [wordPerm_reverse]⟩
  obtain ⟨m, hm, -, hmp⟩ := exists_isRed_word A p
  grind [cword_val]

theorem clen_cword {l : List V} (hl : IsRed A.rel l) : clen A (cword A l) = l.length := by
  show trLen A (((cword A l : CayGroup A) : Equiv.Perm (Tr A)) (oneTr A)) = l.length
  rw [cword_apply_one A hl, trLen_mkTr]

theorem clen_eq_zero_iff {x : CayGroup A} : clen A x = 0 ↔ x = 1 := by
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := exists_cword A x
    simp_all [clen_cword]
  · simp_all [clen, len]

@[simp] theorem clen_one : clen A 1 = 0 := (clen_eq_zero_iff A).2 rfl

theorem clen_le_of_cword {l : List V} {x : CayGroup A} (h : cword A l = x) :
    clen A x ≤ l.length := by
  rw [← h]
  exact len_le_length A l

theorem clen_inv x : clen A x⁻¹ = clen A x := by
  have key : ∀ y : CayGroup A, clen A y⁻¹ ≤ clen A y := by
    intro y
    obtain ⟨l, hl, rfl⟩ := exists_cword A y
    have h1 : cword A l.reverse = (cword A l)⁻¹ :=
      Subtype.ext (wordPerm_reverse A l)
    have := clen_le_of_cword A h1
    simp_all [clen_cword]
  grind [inv_inv]

/-- `s` is a left descent of `x`: multiplying by `s` on the left shortens `x`. -/
def IsDesc x s := clen A (gen A s * x) < clen A x

/-- Descents are visible on any reduced word: `s` shortens `x` exactly when it can be moved to
the front of a reduced word for `x`. -/
theorem isDesc_iff_canStart {x : CayGroup A} {l : List V} (hl : IsRed A.rel l)
    (hx : cword A l = x) s : IsDesc A x s ↔ canStart A.rel s l := by
  subst hx
  by_cases hc : canStart A.rel s l
  · have hpop : gen A s * cword A l = cword A (popStart s l) := by
      have h1 :=
        cword_ceq A (ceq_popStart A.rel_symm hc)
      rw [h1, cword_cons, ← mul_assoc, gen_mul_gen, one_mul]
    have hred := isRed_popStart A.rel_irrefl A.rel_symm hl hc
    have hlen := length_popStart A.rel_symm hc
    simp only [IsDesc, hpop, clen_cword A hred, clen_cword A hl, hc, iff_true]
    omega
  · have hred : IsRed A.rel (s :: l) := ⟨hl, hc⟩
    have hcons := (cword_cons A s l).symm
    simp only [IsDesc, hcons, clen_cword A hred, clen_cword A hl, hc, iff_false,
      List.length_cons, not_lt]
    omega

theorem clen_gen_mul x s :
    clen A (gen A s * x) + 1 = clen A x ∨ clen A (gen A s * x) = clen A x + 1 := by
  obtain ⟨l, hl, rfl⟩ := exists_cword A x
  by_cases hc : canStart A.rel s l
  · left
    have hpop : gen A s * cword A l = cword A (popStart s l) := by
      have h1 :=
        cword_ceq A (ceq_popStart A.rel_symm hc)
      rw [h1, cword_cons, ← mul_assoc, gen_mul_gen, one_mul]
    have hred := isRed_popStart A.rel_irrefl A.rel_symm hl hc
    rw [hpop, clen_cword A hred, clen_cword A hl]
    exact length_popStart A.rel_symm hc
  · right
    have hred : IsRed A.rel (s :: l) := ⟨hl, hc⟩
    rw [← cword_cons, clen_cword A hred, clen_cword A hl]
    simp

theorem clen_gen_mul_of_not_desc {x : CayGroup A} {s : V} (h : ¬ IsDesc A x s) :
    clen A (gen A s * x) = clen A x + 1 := by
  have hlt : ¬ clen A (gen A s * x) < clen A x := h
  rcases clen_gen_mul A x s with h' | h'
  · omega
  · exact h'

theorem gen_mul_gen_mul x s : gen A s * (gen A s * x) = x := by
  rw [← mul_assoc, gen_mul_gen, one_mul]

theorem exists_desc {x : CayGroup A} (hx : x ≠ 1) : ∃ s : V, IsDesc A x s := by
  obtain ⟨l, hl, rfl⟩ := exists_cword A x
  match l, hl with
  | [], _ => simp_all
  | a :: t, hl =>
      exact ⟨a, (isDesc_iff_canStart A hl rfl a).2 (Or.inl rfl)⟩

/-- **The right-angled descent lemma.**  Two distinct left descents of an element commute, and
the second one is still a descent after the first has been removed. -/
theorem desc_two {x : CayGroup A} {s r : V} (hsr : s ≠ r) (hs : IsDesc A x s)
    (hr : IsDesc A x r) : A.rel s r ∧ IsDesc A (gen A s * x) r := by
  obtain ⟨l, hl, rfl⟩ := exists_cword A x
  have hcs := (isDesc_iff_canStart A hl rfl s).1 hs
  have hcr := (isDesc_iff_canStart A hl rfl r).1 hr
  obtain ⟨hrel, hpopr⟩ := canStart_two A.rel_symm hsr hcs hcr
  refine ⟨hrel, ?_⟩
  have hpop : gen A s * cword A l = cword A (popStart s l) := by
    have h1 :=
      cword_ceq A (ceq_popStart A.rel_symm hcs)
    rw [h1, cword_cons, ← mul_assoc, gen_mul_gen, one_mul]
  have hred := isRed_popStart A.rel_irrefl A.rel_symm hl hcs
  rw [hpop]
  exact (isDesc_iff_canStart A hred rfl r).2 hpopr

/-- The left descents of an element pairwise commute. -/
theorem desc_rel {x : CayGroup A} {s r : V} (hsr : s ≠ r) (hs : IsDesc A x s)
    (hr : IsDesc A x r) : A.rel s r := (desc_two A hsr hs hr).1

/-- A descent of a commuting letter survives prefixing. -/
theorem desc_gen_mul_of_rel {x : CayGroup A} {s r : V} (hrel : A.rel s r) (hs : IsDesc A x s) :
    IsDesc A (gen A r * x) s := by
  have hrs : s ≠ r := by rintro rfl; exact A.rel_irrefl s hrel
  obtain ⟨l, hl, rfl⟩ := exists_cword A x
  have hcs := (isDesc_iff_canStart A hl rfl s).1 hs
  by_cases hcr : canStart A.rel r l
  · obtain ⟨-, hpops⟩ := canStart_two A.rel_symm (Ne.symm hrs) hcr hcs
    have hpop : gen A r * cword A l = cword A (popStart r l) := by
      have h1 :=
        cword_ceq A (ceq_popStart A.rel_symm hcr)
      rw [h1, cword_cons, ← mul_assoc, gen_mul_gen, one_mul]
    have hred := isRed_popStart A.rel_irrefl A.rel_symm hl hcr
    rw [hpop]
    exact (isDesc_iff_canStart A hred rfl s).2 hpops
  · have hred : IsRed A.rel (r :: l) := ⟨hl, hcr⟩
    rw [← cword_cons]
    exact (isDesc_iff_canStart A hred rfl s).2 (Or.inr ⟨hrel, hcs⟩)

/-! ### The Cayley graph covers the one-skeleton of `C(L)` -/
/-! ### The parity of a word -/

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

/-- The indicator vector of a generator. -/
def eVec (s : V) : V → ZMod 2 := fun v => if v = s then 1 else 0

/-- The parity vector of a word: the number of occurrences of each letter, modulo two. -/
def parList (l : List V) := fun v => (l.count v : ZMod 2)

@[simp] theorem parList_nil : parList ([] : List V) = fun _ => 0 := rfl

@[simp] theorem parList_cons (s : V) l :
    parList (s :: l) = eVec s + parList l := by
  funext v
  by_cases h : v = s <;> simp_all [parList, eVec, add_comm, Ne.symm]

theorem parList_append (l m : List V) : parList (l ++ m) = parList l + parList m := by
  funext v
  simp [parList]

omit [DecidableEq V] in
/-- A commutation of adjacent letters permutes the word. -/
theorem Swap.perm {Cm : V → V → Prop} {l m : List V} (h : Swap Cm l m) : l.Perm m := by
  induction h <;> grind

theorem parList_ceq {l m : List V} (h : CEq A.rel l m) : parList l = parList m := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      refine ih.trans ?_
      funext v
      exact congrArg Nat.cast (Swap.perm hstep |>.count_eq v)

/-- The parity vector of a reduced trace. -/
def parTr : Tr A → V → ZMod 2 :=
  Quotient.lift (fun l : {l : List V // IsRed A.rel l} => parList l.1)
    fun _ _ h => parList_ceq A h

/-- An elementary move changes the parity vector by the corresponding generator. -/
theorem parTr_act s t : parTr A (act A s t) = eVec s + parTr A t := by
  induction t using Quotient.inductionOn with
  | _ l =>
      by_cases hc : canStart A.rel s l.1
      · have hpop := actRep_of_canStart A hc
        have hceq :=
          ceq_popStart A.rel_symm hc
        have h1 : parList l.1 = eVec s + parList (popStart s l.1) := by
          rw [parList_ceq A hceq, parList_cons]
        have h2 : parTr A (act A s (Quotient.mk (redSetoid A) l)) = parList (popStart s l.1) := by
          show parList (actRep A s l).1 = _
          rw [hpop]
        rw [h2]
        show parList (popStart s l.1) = eVec s + parList l.1
        rw [h1]
        funext v
        simp only [Pi.add_apply]
        have h0 : eVec s v + eVec s v = 0 := zmod2_add_self _
        linear_combination (norm := ring_nf) -h0
      · have hact := actRep_of_not_canStart A hc
        have h2 : parTr A (act A s (Quotient.mk (redSetoid A) l)) = parList (s :: l.1) := by
          show parList (actRep A s l).1 = _
          rw [hact]
        rw [h2, parList_cons]
        rfl

/-! ### The parity homomorphism of the group -/

/-- The parity homomorphism `W_L → (ℤ/2)^{L⁰}`: the abelianisation of the right-angled Coxeter
group, read on reduced traces. -/
def phi (x : CayGroup A) :=
  parTr A ((x : Equiv.Perm (Tr A)) (oneTr A))

theorem cword_append l m : cword A (l ++ m) = cword A l * cword A m :=
  Subtype.ext (wordPerm_append A l m)

theorem phi_cword l : phi A (cword A l) = parList l := by
  induction l with
  | nil =>
      rfl
  | cons s t ih =>
      have hval : ((cword A (s :: t) : CayGroup A) : Equiv.Perm (Tr A)) (oneTr A)
          = act A s (((cword A t : CayGroup A) : Equiv.Perm (Tr A)) (oneTr A)) := rfl
      show parTr A _ = _
      rw [hval, parTr_act, parList_cons]
      solve_by_elim

theorem phi_mul x y : phi A (x * y) = phi A x + phi A y := by
  obtain ⟨l, _, rfl⟩ := exists_cword A x
  obtain ⟨m, _, rfl⟩ := exists_cword A y
  rw [← cword_append, phi_cword, phi_cword, phi_cword, parList_append]

/-! ### The one-skeleton of `C(L)` and the covering property -/
/-! ### The deck transformations -/

@[simp] theorem phi_one : phi A 1 = 0 := rfl

theorem phi_inv x : phi A x⁻¹ = phi A x := by
  have h : phi A x + phi A x⁻¹ = 0 := by
    rw [← phi_mul, mul_inv_cancel, phi_one]
  funext v
  have hv : phi A x v + phi A x⁻¹ v = 0 := congrFun h v
  have h0 : phi A x v + phi A x v = 0 := zmod2_add_self _
  linear_combination (norm := ring_nf) hv - h0

/-! ### Medians in the Cayley graph of a right-angled Coxeter group -/

theorem gen_inv s : (gen A s)⁻¹ = gen A s :=
  inv_eq_of_mul_eq_one_left (gen_mul_gen A s)

/-! ### Right descents, special subgroups and the chamber intersection formula -/
/-! ### Right descents -/

/-- `s` is a **right descent** of `x`: multiplying by `s` on the right shortens `x`.  This is
the set `D(w) = {s : ℓ(ws) < ℓ(w)}` of the chamber argument. -/
def IsRDesc x s := clen A (x * gen A s) < clen A x

theorem clen_mul_gen x s :
    clen A (x * gen A s) = clen A (gen A s * x⁻¹) := by
  have h : (x * gen A s)⁻¹ = gen A s * x⁻¹ := rfl
  rw [← clen_inv, h]

/-- Right descents of `x` are the left descents of `x⁻¹`. -/
theorem isRDesc_iff_isDesc x s : IsRDesc A x s ↔ IsDesc A x⁻¹ s := by
  simp [IsRDesc, IsDesc, clen_mul_gen, clen_inv]

/-- **The descent set is a simplex of `L`**: two distinct right descents commute. -/
theorem rdesc_rel {x : CayGroup A} {s r : V} (hsr : s ≠ r) (hs : IsRDesc A x s)
    (hr : IsRDesc A x r) : A.rel s r :=
  desc_rel A hsr ((isRDesc_iff_isDesc A x s).1 hs) ((isRDesc_iff_isDesc A x r).1 hr)

/-- **The descent set is nonempty** for `x ≠ 1`. -/
theorem exists_rdesc {x : CayGroup A} (hx : x ≠ 1) : ∃ s : V, IsRDesc A x s := by
  obtain ⟨s, hs⟩ := exists_desc A (x := x⁻¹) (by simpa using hx)
  exact ⟨s, (isRDesc_iff_isDesc A x s).2 hs⟩

/-! ### Simplices of `L` and their special subgroups -/

/-- A set of generators spanning a simplex of the flag complex `L`: its elements pairwise
commute. -/
def Commuting (T : Set V) := ∀ ⦃s⦄, s ∈ T → ∀ ⦃r⦄, r ∈ T → s ≠ r → A.rel s r

/-- The special subgroup `W_T`, generated by the generators indexed by `T`. -/
def specialSub T :=
  Subgroup.closure (gen A '' T)

theorem gen_mem_specialSub {T : Set V} {s : V} (hs : s ∈ T) : gen A s ∈ specialSub A T :=
  Subgroup.subset_closure ⟨s, hs, rfl⟩

/-- Two commuting generators commute in the group. -/
theorem gen_comm {s r : V} (h : A.rel s r) : gen A s * gen A r = gen A r * gen A s := cword_ceq A (CEq.of_swap (Swap.head h []))

theorem cword_mem_specialSub {T : Set V} {l : List V} (hl : ∀ a ∈ l, a ∈ T) :
    cword A l ∈ specialSub A T := by
  induction l with
  | nil => simp
  | cons a t ih =>
      exact Subgroup.mul_mem _ (gen_mem_specialSub A (hl a (by simp))) (ih fun b hb => hl b (by simp [hb]))

/-- Every element of `W_T` is the product of a list of generators from `T`. -/
theorem exists_cword_of_mem_specialSub {T : Set V} {u : CayGroup A} (hu : u ∈ specialSub A T) :
    ∃ l : List V, (∀ a ∈ l, a ∈ T) ∧ cword A l = u := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
  · rintro v ⟨s, hs, rfl⟩
    exact ⟨[s], by simpa using hs, by simp⟩
  · exact ⟨[], by simp, by simp⟩
  · rintro v w _ _ ⟨l, hl, rfl⟩ ⟨m, hm, rfl⟩
    refine ⟨l ++ m, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with h | h
      exacts [hl a h, hm a h]
    · exact Subtype.ext (by simpa using wordPerm_append A l m)
  · rintro v _ ⟨l, hl, rfl⟩
    refine ⟨l.reverse, ?_, ?_⟩
    · intro a ha; exact hl a (List.mem_reverse.1 ha)
    · exact Subtype.ext (by simpa using wordPerm_reverse A l)

/-- Cancelling a generator inside a duplicate-free word of pairwise commuting letters. -/
theorem gen_mul_cword_erase {T : Set V} (hT : Commuting A T) {s : V} (hs : s ∈ T) :
    ∀ l : List V, (∀ a ∈ l, a ∈ T) → l.Nodup → s ∈ l →
      gen A s * cword A l = cword A (l.erase s) := by
  intro l
  induction l with
  | nil => intro _ _ h; exact absurd h (by simp)
  | cons a t ih =>
      intro hl hnd hmem
      by_cases hat : a = s
      · subst hat
        simp [cword_cons, ← mul_assoc, gen_mul_gen]
      · have hst : s ∈ t := by
          rcases List.mem_cons.1 hmem with h | h
          · exact absurd h.symm hat
          · exact h
        have hrel := hT hs (hl a (by simp)) fun h => hat h.symm
        have iht := ih (fun b hb => hl b (by simp [hb])) hnd.of_cons hst
        calc gen A s * cword A (a :: t)
            = (gen A s * gen A a) * cword A t := by rw [cword_cons, mul_assoc]
          _ = gen A a * (gen A s * cword A t) := by rw [gen_comm A hrel, mul_assoc]
          _ = gen A a * cword A (t.erase s) := by rw [iht]
          _ = cword A (a :: t.erase s) := (cword_cons A ..).symm
          _ = cword A ((a :: t).erase s) := by rw [List.erase_cons_tail (by simpa using hat)]

/-- **Normal form in `W_T ≅ (ℤ/2)^T`**: every element of the special subgroup of a simplex is
the product of a duplicate-free list of its generators. -/
theorem exists_nodup_cword {T : Set V} (hT : Commuting A T) {u : CayGroup A}
    (hu : u ∈ specialSub A T) :
    ∃ l : List V, (∀ a ∈ l, a ∈ T) ∧ l.Nodup ∧ cword A l = u := by
  obtain ⟨l, hl, rfl⟩ := exists_cword_of_mem_specialSub A hu
  clear hu
  induction l with
  | nil => exact ⟨[], by simp, by simp, rfl⟩
  | cons a t ih =>
      obtain ⟨m, hm, hnd, hmt⟩ := ih fun b hb => hl b (by simp [hb])
      have ha := hl a (by simp)
      by_cases hmem : a ∈ m
      · refine ⟨m.erase a, fun b hb => hm b (List.mem_of_mem_erase hb), hnd.erase a, ?_⟩
        rw [← gen_mul_cword_erase A hT ha m hm hnd hmem, hmt, cword_cons]
      · refine ⟨a :: m, ?_, by simpa using ⟨hmem, hnd⟩, by rw [cword_cons, hmt, cword_cons]⟩
        intro b hb
        rcases List.mem_cons.1 hb with h | h
        · exact h ▸ ha
        · exact hm b h

/-! ### Elements without descents in a simplex -/

/-- If no generator of the simplex `T` shortens `x` from the left, then no generator of `T`
missing from a word over `T` shortens the product from the left either. -/
theorem not_isDesc_cword_mul {T : Set V} (hT : Commuting A T) {x : CayGroup A}
    (hx : ∀ s ∈ T, ¬ IsDesc A x s) {s : V} (hs : s ∈ T) :
    ∀ l : List V, (∀ a ∈ l, a ∈ T) → s ∉ l → ¬ IsDesc A (cword A l * x) s := by
  intro l
  induction l with
  | nil => intro _ _; exact hx s hs
  | cons a t ih =>
      intro hl hsl
      have hat : a ≠ s := fun h => hsl (by simp [h])
      have hrel := hT hs (hl a (by simp)) fun h => hat h.symm
      have iht := ih (fun b hb => hl b (by simp [hb])) fun h => hsl (by simp [h])
      intro hcon
      rw [cword_cons, mul_assoc] at hcon
      exact iht (by simpa [gen_mul_gen_mul] using desc_gen_mul_of_rel A hrel hcon)

/-- **Lengths add**: if no generator of `T` shortens `x` from the left, then the length of
`u * x` is the sum of the lengths, for `u ∈ W_T` written as a duplicate-free word. -/
theorem clen_cword_mul {T : Set V} (hT : Commuting A T) {x : CayGroup A}
    (hx : ∀ s ∈ T, ¬ IsDesc A x s) :
    ∀ l : List V, (∀ a ∈ l, a ∈ T) → l.Nodup →
      clen A (cword A l * x) = l.length + clen A x := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a t ih =>
      intro hl hnd
      have iht := ih (fun b hb => hl b (by simp [hb])) hnd.of_cons
      have hnot :=
        not_isDesc_cword_mul A hT hx (hl a (by simp)) t
          (fun b hb => hl b (by simp [hb])) (by simpa using (List.nodup_cons.1 hnd).1)
      have hstep := clen_gen_mul_of_not_desc A hnot
      rw [cword_cons, mul_assoc, hstep, iht]
      simp [Nat.add_right_comm]

theorem clen_lt_of_mem_specialSub_left {T : Set V} (hT : Commuting A T) {x : CayGroup A}
    (hx : ∀ s ∈ T, ¬ IsDesc A x s) {u : CayGroup A} (hu : u ∈ specialSub A T) (hu1 : u ≠ 1) :
    clen A x < clen A (u * x) := by
  obtain ⟨l, hl, hnd, rfl⟩ := exists_nodup_cword A hT hu
  have hlen : l ≠ [] := by
    rintro rfl <;> simp_all
  have hsum := clen_cword_mul A hT hx l hl hnd
  have hpos := List.length_pos_iff.2 hlen
  omega

/-- The right-handed form: if no generator of the simplex `T` shortens `x` from the right, then
every nontrivial `u ∈ W_T` lengthens `x` on the right. -/
theorem clen_lt_of_mem_specialSub {T : Set V} (hT : Commuting A T) {x : CayGroup A}
    (hx : ∀ s ∈ T, ¬ IsRDesc A x s) {u : CayGroup A} (hu : u ∈ specialSub A T) (hu1 : u ≠ 1) :
    clen A x < clen A (x * u) := by
  have hx' := fun s hs hcon =>
    hx s hs ((isRDesc_iff_isDesc A x s).2 hcon)
  have hu' := Subgroup.inv_mem _ hu
  have hu1' := inv_ne_one.2 hu1
  have h := clen_lt_of_mem_specialSub_left A hT hx' hu' hu1'
  have heq : clen A (u⁻¹ * x⁻¹) = clen A (x * u) := by
    rw [← clen_inv A (x * u), mul_inv_rev]
  rwa [heq, clen_inv] at h

/-! ### The chamber intersection formula -/

/-- If some element `y ≠ x` of the coset `x W_T` is not longer than `x`, then `T` meets the
descent set `D(x)`. -/
theorem exists_rdesc_of_earlier {T : Set V} (hT : Commuting A T) {x y : CayGroup A}
    (hy : x⁻¹ * y ∈ specialSub A T) (hne : y ≠ x) (hle : clen A y ≤ clen A x) :
    ∃ s ∈ T, IsRDesc A x s := by
  by_contra hcon
  push_neg at hcon
  have hu1 := fun h => hne (inv_mul_eq_one.1 h).symm
  have hlt := clen_lt_of_mem_specialSub A hT hcon hy hu1
  rw [mul_inv_cancel_left] at hlt
  omega

/-- Conversely, a descent `s ∈ T ∩ D(x)` produces the strictly shorter element `x s` of the
coset `x W_T`. -/
theorem earlier_of_rdesc {T : Set V} {x : CayGroup A} {s : V} (hs : s ∈ T)
    (h : IsRDesc A x s) :
    x⁻¹ * (x * gen A s) ∈ specialSub A T ∧ x * gen A s ≠ x ∧
      clen A (x * gen A s) < clen A x := by
  have hlt : clen A (x * gen A s) < clen A x := h
  refine ⟨by simpa using gen_mem_specialSub A hs, ?_, hlt⟩
  intro hcon <;> simp_all

/-- **The chamber intersection formula.**  For a simplex `T` of `L`, the chamber `F_x` meets an
earlier chamber (one of length at most `ℓ(x)`, and different from `F_x`) in a point of mirror
type `T` exactly when `T` meets the descent set `D(x) = {s : ℓ(xs) < ℓ(x)}`. -/
theorem exists_rdesc_iff_exists_earlier {T : Set V} (hT : Commuting A T) x :
    (∃ y : CayGroup A, x⁻¹ * y ∈ specialSub A T ∧ y ≠ x ∧ clen A y ≤ clen A x) ↔
      ∃ s ∈ T, IsRDesc A x s := by
  constructor
  · rintro ⟨y, hy, hne, hle⟩
    exact exists_rdesc_of_earlier A hT hy hne hle
  · rintro ⟨s, hs, hsd⟩
    obtain ⟨h1, h2, h3⟩ := earlier_of_rdesc A hs hsd
    exact ⟨x * gen A s, h1, h2, le_of_lt h3⟩

/-! ### The shortest element of a coset -/

/-- **`x` is the shortest element of `x W_T` exactly when `T ∩ D(x) = ∅`.** -/
theorem shortest_iff_no_rdesc {T : Set V} (hT : Commuting A T) x :
    (∀ y : CayGroup A, x⁻¹ * y ∈ specialSub A T → clen A x ≤ clen A y) ↔
      ∀ s ∈ T, ¬ IsRDesc A x s := by
  constructor
  · intro h s hs hsd
    obtain ⟨h1, -, h3⟩ := earlier_of_rdesc A hs hsd
    exact absurd (h _ h1) (by omega)
  · intro h y hy
    by_cases hxy : y = x
    · simp [hxy]
    · have hu1 := fun hc => hxy (inv_mul_eq_one.1 hc).symm
      have hlt := clen_lt_of_mem_specialSub A hT h hy hu1
      rw [mul_inv_cancel_left] at hlt
      omega

/-- Membership in the coset `x W_T` only depends on the coset. -/
theorem mem_coset_congr {T : Set V} {x y : CayGroup A} (hxy : x⁻¹ * y ∈ specialSub A T)
    z : y⁻¹ * z ∈ specialSub A T ↔ x⁻¹ * z ∈ specialSub A T := by
  constructor
  · intro h
    simpa using Subgroup.mul_mem _ hxy h
  · intro h
    simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ hxy) h

/-- **Uniqueness of the shortest element of a coset.**  Every coset `x W_T` of the special
subgroup of a simplex contains exactly one element with no right descent in `T`. -/
theorem existsUnique_shortest_coset {T : Set V} (hT : Commuting A T) x :
    ∃! y : CayGroup A, x⁻¹ * y ∈ specialSub A T ∧ ∀ s ∈ T, ¬ IsRDesc A y s := by
  have hne : ∃ n : ℕ, ∃ y : CayGroup A, x⁻¹ * y ∈ specialSub A T ∧ clen A y = n :=
    ⟨clen A x, x, by rw [inv_mul_cancel]; exact Subgroup.one_mem _, rfl⟩
  obtain ⟨y, hyc, hymin⟩ :
      ∃ y : CayGroup A, x⁻¹ * y ∈ specialSub A T ∧
        ∀ z, x⁻¹ * z ∈ specialSub A T → clen A y ≤ clen A z := by
    obtain ⟨y, hy, hylen⟩ := Nat.find_spec hne
    refine ⟨y, hy, fun z hz => ?_⟩
    have hfind : Nat.find hne ≤ clen A z := Nat.find_le ⟨z, hz, rfl⟩
    omega
  have hyd :=
    (shortest_iff_no_rdesc A hT y).1
      fun z hz => hymin z ((mem_coset_congr A hyc z).1 hz)
  refine ⟨y, ⟨hyc, hyd⟩, ?_⟩
  rintro z ⟨hzc, hzd⟩
  have hyz := (mem_coset_congr A hyc z).2 hzc
  have hzy : z⁻¹ * y ∈ specialSub A T := by
    have := Subgroup.inv_mem _ hyz
    rwa [mul_inv_rev, inv_inv] at this
  by_contra hne'
  have h1 := fun hc => hne' (inv_mul_eq_one.1 hc).symm
  have h2 := fun hc => hne' (inv_mul_eq_one.1 hc)
  have hlt1 := clen_lt_of_mem_specialSub A hT hyd hyz h1
  have hlt2 := clen_lt_of_mem_specialSub A hT hzd hzy h2
  rw [mul_inv_cancel_left] at hlt1 hlt2
  omega

end FiniteChains.RACG

namespace FiniteChains.Mirror

variable {V : Type u} [DecidableEq V]
open RACG
variable [Fintype V] (A : CommRel V)

/-! ### The union of the descending mirrors is contractible -/
/-! ### The union of mirrors is the order complex of `𝒫_D` -/
/-! ### Contractibility -/
/-! ### The descent set of an element of a right-angled Coxeter group -/

/-- The descent set `D(x) = {s : ℓ(xs) < ℓ(x)}` as a finite set of generators. -/
def rdescFinset (x : CayGroup A) : Finset V := Finset.univ.filter fun s => IsRDesc A x s

theorem mem_rdescFinset {x : CayGroup A} {s : V} :
    s ∈ rdescFinset A x ↔ IsRDesc A x s := by
  simp [rdescFinset]

/-- The simplices of `L`: the cliques of the commutation graph. -/
def IsSimplex (σ : Finset V) := ∀ s ∈ σ, ∀ r ∈ σ, s ≠ r → A.rel s r

omit [DecidableEq V] [Fintype V] in
theorem isSimplex_subset {σ τ : Finset V} (hστ : σ ⊆ τ) (hτ : IsSimplex A τ) :
    IsSimplex A σ := fun s hs r hr hsr => hτ s (hστ hs) r (hστ hr) hsr

/-- **The descent set is a simplex of `L`**, in the form needed by the chamber argument. -/
theorem isSimplex_rdescFinset x : IsSimplex A (rdescFinset A x) := fun s hs r hr hsr => rdesc_rel A hsr ((mem_rdescFinset A).1 hs) ((mem_rdescFinset A).1 hr)

/-- **The descent set is nonempty** for `x ≠ 1`. -/
theorem rdescFinset_nonempty {x : CayGroup A} (hx : x ≠ 1) : (rdescFinset A x).Nonempty := by
  obtain ⟨s, hs⟩ := exists_rdesc A hx
  exact ⟨s, (mem_rdescFinset A).2 hs⟩

end FiniteChains.Mirror
