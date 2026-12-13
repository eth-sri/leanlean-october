/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Henkin
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.MetricSpace.Perfect

/-! # Spectrum and thinness

At each stage there are only countably many terminal classes. Every
countable stage occurs. The models that pass through all
countable stages are isomorphic. In fact even two *varying* models that
simultaneously reach unbounded stages in a closed set of pairs force an
isomorphic pair there. This rules out a perfect antichain. -/

@[expose] public noncomputable section
namespace Palomar
open PalomarChallenge Sys Set Cardinal Ordinal

local notation "Ω" => (Ordinal.omega 1 : Palomar.Ord)
variable {α : Palomar.Ord}

/-- Unbounded in the countable ordinals. -/
def Often (P : Palomar.Ord → Prop) : Prop := ∀ i < Ω, ∃ j, i ≤ j ∧ P j

theorem Often.pick {I : Type*} [Countable I] {P : I → Palomar.Ord → Prop}
    (h : Often fun j => ∃ n, P n j) : ∃ n, Often (P n) := by
  unfold Often
  by_contra! l
  choose b hb k using l
  obtain ⟨j,hj,n,p⟩ := h _ (Ordinal.iSup_lt_omega_one hb)
  exact k n j ((Ordinal.le_iSup b n).trans hj) p

theorem collide {E : Set (Codes × Codes)} (cl : IsClosed E)
    (start : Often fun j => ∃ p ∈ E, Match p.1 p.2 ∅ j) :
    ∃ p ∈ E, Isomorphic R p.1 p.2 := by
  let G r := Often fun j => ∃ p ∈ E, Match p.1 p.2 r j
  have step (n : ℕ) (r : {s // G s}) : ∃ k : ℕ × ℕ,
      G (insert (k.1,n) (insert (n,k.2) r.1)) := by
    apply Often.pick
    intro i hi
    have l := isSuccLimit_omega 1
    obtain ⟨j,hj,p,hp,m⟩ := r.2 _ (l.succ_lt (l.succ_lt hi))
    obtain ⟨s,f⟩ := m.front (Order.succ_le_iff.mp hj) n
    obtain ⟨t,h⟩ := f.swap.front (Order.lt_succ _) n
    refine ⟨i,le_rfl,(t,s),p,hp,?_⟩
    convert h.swap using 1
    ext ⟨a,b⟩; simp [and_comm]
  choose g hg using step
  let x : ℕ → {s // G s} := Nat.rec ⟨∅,start⟩ fun n r => ⟨_,hg n r⟩
  let r (n : ℕ) := (x n).1
  have m : Monotone r := monotone_nat_of_le_succ fun n =>
    (subset_insert ..).trans (subset_insert ..)
  let D (n : ℕ) := E ∩ {p | Atomic p (r n)}
  have hc (n) : IsClosed (D n) := by
    apply cl.inter
    simp only [Atomic,Link,← Bool.eq_iff_iff,setOf_forall,setOf_and]
    repeat' first | apply isClosed_iInter; intro _ | apply IsClosed.inter | exact isClosed_const
    all_goals apply isClosed_eq <;> fun_prop
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
    (fun n _ h => let l := m (Nat.le_succ n); ⟨h.1, fun _ i _ j => h.2 _ (l i) _ (l j)⟩)
    (by
      intro n
      obtain ⟨_,_,p,hp,m⟩ := (x n).2 _ (omega_pos 1)
      exact ⟨p,hp,m.atomic⟩) (hc 0).isCompact hc
  have h := mem_iInter.mp hp
  -- Each pair of entries eventually sits in the same table.
  have pair {i j a b} (l : a ∈ r (i+1)) (k : b ∈ r (j+1)) :=
    (h (max (i+1) (j+1))).2 _ (m (le_max_left ..) l) _ (m (le_max_right ..) k)
  let f n := (g n (x n)).2
  have hf n : (n,f n) ∈ r (n+1) := .inr (.inl rfl)
  have hb n : ((g n (x n)).1,n) ∈ r (n+1) := .inl rfl
  let e := Equiv.ofBijective f
    ⟨fun i j => (pair (hf i) (hf j)).1.mpr,fun j => ⟨_,(pair (hf _) (hb j)).1.mp rfl⟩⟩
  refine ⟨p,(h 0).1,e,?_⟩
  rintro _ ⟨q,u⟩ z
  convert Bool.eq_iff_iff.mpr ((pair (hf (z 0)) (hf (z 1))).2 _ _ q u) using 3 <;>
    funext i <;> fin_cases i <;> rfl

abbrev Model := NatModel R sentence
abbrev Classes := IsoClasses R sentence
abbrev cls : Model → Classes := Quotient.mk _

def loss (α : Palomar.Ord) : Set Classes := {q | ∃ c : Model, cls c = q ∧ Finished c.1 α}

theorem cls_eq {m n : Model} (h : Match m.val n.val ∅ Ω) : cls m = cls n := by
  obtain ⟨_,rfl,b⟩ := collide (E:={(m.val,n.val)}) isClosed_singleton fun _ l => ⟨_,l.le,_,rfl,h⟩
  exact Quotient.sound b

theorem count_loss (a : α < Ω) : (loss α).Countable := by
  have := (countable_Iio_of_lt_omega_one a).to_subtype
  let T (i : Bool × Σ A, Hist A α) : Set Classes := {q | ∃ m : Model, cls m = q ∧
      ∃ X : Expansion m.1 α, ∃ x : X.F.X i.2.1, X.W.h x = i.2.2 ∧ X.W.Start x i.1}
  have sub (i) : (T i).Subsingleton := by
    rintro _ ⟨m,rfl,X,x,h,s⟩ _ ⟨n,rfl,Y,y,k,u⟩
    exact cls_eq ⟨α,X,Y,_,x,y,h.trans k.symm,.inr ⟨_,s,u⟩,by simp⟩
  refine (countable_iUnion fun i => (sub i).countable).mono ?_
  rintro _ ⟨m,rfl,X,h⟩
  obtain ⟨k,A,x,s⟩ := X.W.start h
  exact mem_iUnion.mpr ⟨⟨k,A,X.W.h x⟩,m,rfl,X,x,rfl,s⟩

def early (α : Palomar.Ord) := ⋃ j ∈ Iio α, loss j

theorem escapes (m n : Model) (h : cls m ∉ early α) (k : cls n ∉ early α) :
    Match m.1 n.1 ∅ α := by
  have ex (c : Model) (l : cls c ∉ early α) :=
    stages c.2 (α:=α) fun i hi t => l (mem_iUnion₂.mpr ⟨i,hi,c,rfl,t⟩)
  obtain ⟨X⟩ := ex m h
  obtain ⟨Y⟩ := ex n k
  exact ⟨α,X,Y,root,X.F.point.some,Y.F.point.some,Subsingleton.elim ..,.inl rfl,by simp⟩

theorem core : (early Ω)ᶜ.Subsingleton := by
  intro x hx y hy
  induction x, y using Quotient.inductionOn₂ with
  | _ m n => exact cls_eq (escapes m n hx hy)

theorem spectrum : #Classes = aleph 1 := by
  have mk : #(Iio Ω) = aleph 1 := by simp [Cardinal.mk_Iio_ordinal]
  apply le_antisymm
  · have h := mk_union_le (early Ω) (early Ω)ᶜ
    rw [union_compl_self,mk_univ] at h
    apply h.trans
    have u := mk_biUnion_le_of_le_lift (o:=Ω) (by simp) (aleph0_le_aleph 1) loss
      fun _ l => ((countable_iff_lt_aleph_one _).mp (count_loss l)).le
    simpa [early,aleph_add_aleph] using add_le_add u
      ((countable_iff_lt_aleph_one _).mp core.countable).le
  have ex (i : Iio Ω) :=
    @Henkin.exists_model i (countable_Iio_of_lt_omega_one i.2).to_subtype
  choose m hm using ex
  have inj : Function.Injective (cls ∘ m) :=
    .of_lt_imp_ne fun i j h eq => (hm i).separate (hm j).choose
      h (Quotient.exact eq)
  exact mk.ge.trans (mk_le_of_injective inj)

theorem infinite : NoFiniteModels R sentence := by
  intro n c h
  obtain ⟨F,W,⟨P⟩⟩ := decode h
  have := Finite.of_injective _ P.e.injective
  exact W.infinite.false


/-- Split a perfect antichain into two disjoint perfect sets. Both
pieces contain models reaching arbitrarily high stages, so they must
contain isomorphic models. No definability of the stages is needed. -/
theorem thin : NoPerfectAntichain R sentence := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Codes
  rintro ⟨P,ne,hp,sat,anti⟩
  obtain ⟨C,D,⟨p,a,u⟩,⟨q,b,v⟩,d⟩ := hp.splitting ne
  suffices Often fun i => ∃ z ∈ C ×ˢ D, Match z.1 z.2 ∅ i by
    obtain ⟨_,⟨x,y⟩,h⟩ := collide (p.closed.prod q.closed) this
    exact anti _ (u x) _ (v y) (disjoint_iff_forall_ne.mp d x y) h
  intro i hi
  have r {S : Set Codes} (g : Perfect S) (n : S.Nonempty) (l : S ⊆ P) :
      ∃ m : Model, m.val ∈ S ∧ cls m ∉ early i := by
    obtain ⟨f,h,_,j⟩ := g.exists_nat_bool_injection n
    have e (x) := l (h (mem_range_self (f:=f) x))
    by_contra! k
    let m x : early i := ⟨cls ⟨f x,sat _ (e x)⟩,k _ (h ⟨x,rfl⟩)⟩
    have inj : Function.Injective m := fun x y h => j <|
      by_contra fun ne => anti _ (e x) _ (e y) ne (Quotient.exact (congrArg Subtype.val h))
    have a : (early i).Countable := (countable_Iio_of_lt_omega_one hi).biUnion
      fun _ l => count_loss (lt_trans l hi)
    have := a.to_subtype
    exact aleph0_lt_continuum.not_ge (by simpa using mk_le_aleph0_iff.mpr inj.countable)
  obtain ⟨x,h,k⟩ := r p a u
  obtain ⟨y,l,g⟩ := r q b v
  exact ⟨i,le_rfl,(x.val,y.val),⟨h,l⟩,escapes x y k g⟩

end Palomar
