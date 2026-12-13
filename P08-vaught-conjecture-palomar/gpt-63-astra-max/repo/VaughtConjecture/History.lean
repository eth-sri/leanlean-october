module

public import VaughtConjecture.Systems

/-! # Transfinite histories

A history records the state at each stage and the stream of each round.
-/

@[expose] public noncomputable section

namespace Palomar
open Set Sys

abbrev Ord := Ordinal.{0}
scoped postfix:max "⁺" => Order.succ

variable {α β γ i j : Ord}

theorem sl (h : i < j) : i⁺ ≤ j := Order.succ_le_iff.mpr h

@[ext] structure Hist (A : Sys) (α : Ord) where
  pos : ∀ {i}, i ≤ α → A.S
  out : ∀ {i}, i < α → ℕ → A.S
  play : ∀ {i} (h : i < α), Play (pos h.le) (out h)
  ends : ∀ {i} (h : i < α), Ends (out h) (pos (sl h))
  prev : ∀ {i j} (h : i ≤ α), j < i → ∃ l, j ≤ l ∧ ∃ e : l < i, pos (sl (e.trans_le h)) = pos h

namespace Hist
variable {A B : Sys} (p : Hist A α)

abbrev last := p.pos le_rfl

theorem anti (h : j ≤ α) (l : i ≤ j) : p.pos h ≤ p.pos (l.trans h) := by
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    rcases l.eq_or_lt with rfl|l
    · exact le_rfl
    obtain ⟨k,b,r,e⟩ := p.prev h l
    rw [← e]
    have v := p.play (r.trans_le h)
    exact (v.down (p.ends _) le_rfl).trans ((v.at_le le_rfl).trans (ih _ r _ b))

theorem common (q : Hist B α) (h : i ≤ α) (b : j < i) :
    ∃ l, j ≤ l ∧ ∃ e : l < i, p.pos (sl (e.trans_le h)) = p.pos h ∧
      q.pos (sl (e.trans_le h)) = q.pos h := by
  obtain ⟨a,ja,ai,e⟩ := p.prev h b
  obtain ⟨l,r,t,d⟩ := q.prev h ai
  exact ⟨l,ja.trans r,t,le_antisymm ((p.anti _ (Order.succ_le_succ r)).trans e.le)
    (p.anti h (sl t)),d⟩

def map (f : A ⟶ B) : Hist B α where
  pos h := f.st (p.pos h)
  out h := f.st ∘ p.out h
  play h := f.play (p.play h)
  ends h := by
    obtain ⟨n, e⟩ := p.ends h
    exact ⟨n, fun j hj => congrArg _ (e j hj)⟩
  prev h b := by
    obtain ⟨j,l,r,e⟩ := p.prev h b
    exact ⟨j,l,r,congrArg f.st e⟩

def const (α : Ord) (x : A.S) : Hist A α where
  pos _ := x
  out _ _ := x
  play _ := stay x
  ends _ := ⟨0, fun _ _ => rfl⟩
  prev _ h := ⟨_,le_rfl,h,rfl⟩

def cut (l : β ≤ α) : Hist A β where
  pos h := p.pos (h.trans l)
  out h := p.out (h.trans_le l)
  play _ := p.play _
  ends _ := p.ends _
  prev _ h := p.prev _ h

theorem cut_ext {p q : Hist A α} (he : p.pos zero_le = q.pos zero_le)
    (hu : ∀ {i} (h : i < α), p.out h = q.out h) : p = q := by
  refine Hist.ext ?_ (by funext i h; exact hu h)
  funext i l
  rcases eq_or_lt_of_le (zero_le (a:=i)) with rfl|hi
  · exact he
  obtain ⟨k,_,hk,a,b⟩ := p.common q l hi
  have := p.ends (hk.trans_le l)
  grind [Hist.ends,Ends.unique]

theorem agree {p q : Hist A α} (l : β ≤ α) (h : p.cut l = q.cut l)
    (e : ∀ {i} (b : i < α), β ≤ i → p.out b = q.out b) : p = q := by
  apply cut_ext
  · exact congrArg (·.pos zero_le) h
  intro i b
  exact (lt_or_ge i β).elim (fun a => congrArg (·.out a) h) (e b)

theorem gap {p q : Hist A α} (l : β ≤ α) (h : p.cut l = q.cut l)
    (a : p.pos l = p.last) (b : q.pos l = q.last) : p = q := by
  apply agree l h
  intro i t u; funext n
  have quiet (r : Hist A α) (hr : r.pos l = r.last) : r.out t n = r.pos l := by
    have := r.anti t.le u
    have := r.anti (sl t) (Order.le_succ _)
    have := r.anti le_rfl (sl t)
    have := (r.play t).flat
    grind only [Hist.ends]
  have := congrArg last h; grind only [cut]

section
variable {u : ℕ → A.S} {t : A.S}

def push (_ : α < β) (v : Play p.last u) (e : Ends u t) : Hist A β where
  pos {i} _ := if b : i ≤ α then p.pos b else t
  out {i} _ := if b : i < α then p.out b else if i = α then u else fun _ => t
  play {i} a := by
    have := stay t; grind [Hist.play]
  ends {i} a := by
    have : Ends (fun _ => t) t := ⟨0, fun _ _ => rfl⟩
    grind [Order.succ_le_iff,Hist.ends]
  prev {i j} l a := by
    by_cases b : i ≤ α
    · obtain ⟨k,c,d,e⟩ := p.prev b a
      exact ⟨k,c,d,by grind [Order.succ_le_iff]⟩
    exact ⟨max j α,le_max_left ..,max_lt a (lt_of_not_ge b),by simp [b]⟩

variable (h : α < β) (v : Play p.last u) (e : Ends u t)

@[simp] theorem push_last : (p.push h v e).last = t := dif_neg h.not_ge

@[simp] theorem push_out : (p.push h v e).out h = u := by simp [push]

@[simp] theorem push_cut : (p.push h v e).cut h.le = p := by
  ext <;> simp [cut,push, *]
end

abbrev step (α : Ord) := Order.lt_succ α
abbrev past (p : Hist A α⁺) := p.cut (Order.le_succ α)
abbrev turn (p : Hist A α⁺) := p.out (step α)

theorem ext_next {p q : Hist A α⁺} (h : p.past = q.past)
    (e : p.turn = q.turn) : p = q := by
  grind [agree,Order.lt_succ_iff]

instance {α : Ord} [hc : Countable (Iio α)] : Countable (Hist A α) := by
  revert hc
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro hc
    rcases eq_or_lt_of_le (zero_le (a:=α)) with rfl|ha
    · exact Function.Injective.countable (f := fun p : Hist A 0 => p.last) fun _ _ e => cut_ext e (by simp)
    have cnt (i : Iio α) : {p : Hist A α | p.pos (sl i.2) = p.last}.Countable := by
      have := @ih i i.2 ((countable_coe_iff.mp hc).mono (Iio_subset_Iio i.2.le)).to_subtype
      let lab (p : Hist A α) : {u : ℕ → A.S // ∃ x, Ends u x} := ⟨p.out i.2,_,p.ends _⟩
      apply countable_coe_iff.mp
      apply Function.Injective.countable (f := fun p => (p.1.cut i.2.le,lab p.1))
      rintro p q e
      simp [lab] at e
      exact Subtype.ext (gap _ (ext_next e.1 e.2) p.2 q.2)
    refine countable_univ_iff.mp ((countable_iUnion cnt).mono fun p _ => ?_)
    obtain ⟨i,_,l,e⟩ := p.prev le_rfl ha
    exact mem_iUnion.mpr ⟨⟨i,l⟩,e⟩

/-! # Lifting along projections

A tight point can lift any number of steps. -/

variable (f : A ⟶ B)

theorem map_push {u t} (v : Play p.last u) (e : Ends u t) {q : Hist B β} (h : α < β)
    (g : p.map f = q.cut h.le) (a : f.st ∘ u = q.out h) (b : q.pos (sl h) = q.last) :
    (p.push h v e).map f = q := by
  refine gap (sl h) (ext_next ?_ ?_) ?_ b
  · exact (congrArg (map · f) (p.push_cut h v e)).trans g
  · exact (congrArg (f.st ∘ ·) (p.push_out h v e)).trans a
  exact congrArg f.st (by simp [push,h.not_ge])

/-- Lift to `β` by stopping just before the last active round. -/
theorem prolong (q : Hist B β) (l : α ≤ β) (g : p.map f = q.cut l) (ht : f.Tight p.last) :
    ∃ r : Hist A β, r.cut l = p ∧ r.map f = q ∧ f.Tight r.last := by
  induction β using WellFoundedLT.induction with
  | _ β ih =>
    rcases l.eq_or_lt with rfl|h
    · exact ⟨p,rfl,g,ht⟩
    obtain ⟨i,b,a,e⟩ := q.prev le_rfl h
    obtain ⟨r,hr,hm,t⟩ := ih i a (q.cut a.le) b g
    have y : Play (r.map f).last (q.out a) := by rw [hm]; exact q.play a
    obtain ⟨w,y,hw,he,ty,fw,_⟩ := f.lift_play t y
    exact ⟨_,(congrArg (cut · b) (r.push_cut a hw he)).trans hr,
      r.map_push f hw he a hm (funext fw) e,by rwa [push_last]⟩

/-! A compatible cofinal family determines a unique history. The state at
the limit is the least of the states seen before, since the system is finite. -/
theorem limit (l : Order.IsSuccLimit γ) (H : ∀ j : Iio γ, Hist A j)
    (he : ∀ j k, ∀ h : j.val ≤ k.val, (H k).cut h = H j) :
    ∃ r : Hist A γ, ∀ j : Iio γ, r.cut j.2.le = H j := by
  obtain ⟨_,⟨k,rfl⟩,h⟩ := exists_minimal_of_wellFoundedLT
    (fun z => ∃ k, (H k).last = z) ⟨_,⟨0,l.bot_lt⟩,rfl⟩
  let r := (H k).push k.2 (stay _) (show Ends _ (H k).last from ⟨0,fun _ _ => rfl⟩)
  have u : r.cut k.2.le = H k := push_cut ..
  refine ⟨r,fun j => ?_⟩
  rcases le_or_gt j.val k.val with a|a
  · exact (congrArg (cut · a) u).trans (he _ _ a)
  refine gap a.le (u.trans (he _ _ a.le).symm) ?_ ?_
  · simp [r,cut,last,push,a.not_ge]
  have := (H j).anti le_rfl a.le
  have := h ⟨j,rfl⟩
  grind only [cut]

end Hist
end Palomar
