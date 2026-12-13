module

public import VaughtConjecture.Models
public import Mathlib.Order.SuccPred.Archimedean
public import Mathlib.Basic.Finite.Sigma

/-! # Reading the next round

A word at a larger chart, projected to a smaller one and observed up to the
smaller threshold, either agrees with its word or shows no motion. An
*anchor* is a point at which the second possibility is excluded throughout
the cone of larger charts. In the unbounded case an anchor determines the
next round at every point, one step at a time. -/

@[expose] public noncomputable section

namespace Palomar.Level
open Sys Hist

variable {A B C D : Sys} {α : Ord} {F G : Diagram} (W : Level F α)

abbrev word (x : F.X A) := A.word (W.state x)

def Growth := ∀ n, ∃ A, ∃ x : F.X A, n < W.rank x

def Anchor (x : F.X A) : Prop :=
  ∀ {C} (z : F.X C) (f : C ⟶ A), F.act f z = x →
    ¬ ∀ i ≤ W.rank x, f.st (W.word z i) = W.state x

def Anchored := ∃ A, ∃ x : F.X A, W.Anchor x

theorem valid (z : F.X C) (f : C ⟶ A) :
    Play (W.state (F.act f z)) (f.st ∘ W.word z) := by
  rw [← W.face]; exact f.valid _

theorem Anchor.up {W : Level F α} {x : F.X A} (h : W.Anchor x)
    {z : F.X C} {f : C ⟶ A} (e : F.act f z = x) : W.Anchor z := by
  rintro D y g rfl hs
  subst x
  exact h y (g ≫ f) (F.comp ..) fun i hi =>
    (congrArg f.st (hs i (hi.trans (W.lower f _)))).trans (W.face f _)

/-- The reading is shared by all large enough anchors over `x`. -/
def Reads (x : F.X A) (i : ℕ) (v : A.S) :=
  ∀ {C} (z : F.X C), W.Anchor z → ∀ f : C ⟶ A,
    F.act f z = x → i ≤ W.rank z → v = f.st (W.word z i)

/-- Realize the right chart exactly, forcing its forecast as well if we
are working above an anchor. This is used both to construct expansions
and to compare models that do not expand. -/
theorem force (x : F.X C) (f : C ⟶ B) (g : D ⟶ B)
    (p : Hist D α) (e : p.map g = W.h (F.act f x)) {v}
    (t : Tie f g (W.state x) p.last v) :
    ∃ y, F.act g y = F.act f x ∧ W.h y = p ∧
      (W.Anchor x → ∀ i ≤ W.rank x, ∀ l, W.Reads y i l → l = v i) := by
  let J : Span B C D α := ⟨f,g,W.h x,p,(W.proj f x).trans e.symm,v⟩
  obtain ⟨z, hz, he⟩ := W.receive J.left x J.history rfl ((J.kl _).mpr (.inr ⟨t,rfl⟩))
  refine ⟨F.act J.right z,?_, ?_,fun a i hi _ hu => ?_⟩
  · change F.act J.g _ = F.act J.f _
    rw [← F.comp, ← J.commute, F.comp, hz]
  · rw [← W.proj, he]; rfl
  have l : i ≤ W.rank z := by grind only [lower]
  refine (hu z (a.up hz) J.right rfl l).trans ?_
  unfold word rank state at *
  rw [he] at l ⊢
  exact (congrArg (J.spec _).v (min_eq_left l)).trans (congrFun ((J.spec _).lock ⟨t,rfl⟩).2 i)

/-- An anchor and unbounded thresholds suffice to play the next round. -/
theorem prolong (g : W.Growth) (a : W.Anchored) :
    ∃ V : Level F α⁺, V.cut (Order.le_succ α) = W := by
  -- Put a point and an anchor together, then increase the threshold.
  have cover {A} (x : F.X A) (n : ℕ) :
      ∃ C, ∃ z : F.X C, ∃ f, F.act f z = x ∧ W.Anchor z ∧ n < W.rank z := by
    obtain ⟨_,b,hb⟩ := a
    obtain ⟨_,u,hu⟩ := g n
    obtain ⟨_,y,r,s,rfl,rfl⟩ := F.joint x b
    obtain ⟨_,z,h,t,rfl,rfl⟩ := F.joint y u
    exact ⟨_,z,h ≫ r,F.comp ..,hb.up (f := h ≫ s) (F.comp ..),hu.trans_le (W.lower t z)⟩

  have get {A} (x : F.X A) i : ∃ v, W.Reads x i v := by
    obtain ⟨_,y,r,rfl,hy,hi⟩ := cover x i
    refine ⟨r.st (W.word y i), ?_⟩
    intro C z hz f e hl
    obtain ⟨_,u,h,t,rfl,rfl⟩ := F.joint y z
    have eq : t ≫ f = h ≫ r := F.inj u (by simp [F.comp,e])
    unfold word
    rw [← (W.valid u h).early.resolve_left (hy u h rfl) i hi.le,
      ← (W.valid u t).early.resolve_left (hz u t rfl) i hl]
    exact congrArg (fun j => j.st (W.word u i)) eq.symm
  choose U hu using @get
  have play {A} (x : F.X A) : Play (W.state x) (U x) := by
    obtain ⟨_,z,f,rfl,b,k⟩ := cover x (W.rank x)
    apply (W.valid z f).splice le_rfl (fun i l => hu _ i z b f rfl (l.trans k.le))
    intro i j hi hj
    obtain ⟨_,u,r,h,d,l⟩ := cover (F.act f z) j
    rw [hu _ i u d r h (hj.trans l.le),hu _ j u d r h l.le]
    rw [← h] at hi
    exact (W.valid u _).late _ _ hi hj
  have proj {A B} (f : A ⟶ B) (x : F.X A) : f.st ∘ U x = U (F.act f x) := by
    funext i
    obtain ⟨_,z,r,rfl,b,k⟩ := cover x i
    rw [Function.comp_apply,hu _ i z b r rfl k.le,← F.comp,hu _ i z b _ rfl k.le]
    rfl
  let H {A} (x : F.X A) := (W.h x).push (step α) (play x) (play x).ends.choose_spec
  have cut {A} (x : F.X A) : (H x).past = W.h x := Hist.push_cut ..
  have out {A} (x : F.X A) : (H x).turn = U x := Hist.push_out ..
  refine ⟨⟨H, ?_, ?_⟩, ?_⟩
  · intro A B f x
    exact (W.h x).map_push f (play x) _ (step α)
      ((W.proj f x).trans (cut _).symm) ((proj f x).trans (out _).symm) rfl
  · intro D B t x p hp ht
    obtain ⟨n,hn⟩ := p.ends (step α)
    have hp₀ := (congrArg past hp).trans (cut x)
    have hp₁ : t.st ∘ p.turn = U x := (congrArg turn hp).trans (out x)
    obtain ⟨C,z,f,rfl,hz,k⟩ := cover x (max n (D.k p.past.last))
    obtain ⟨kn,hd⟩ := max_lt_iff.mp k
    obtain ⟨y,hy,ey,r⟩ := W.force z f t p.past hp₀ (v := p.turn)
      ⟨hd,p.play _,fun i l => (hu _ i z hz f rfl l).symm.trans (congrFun hp₁.symm i)⟩
    refine ⟨y,hy,Hist.ext_next ((cut _).trans ey) ?_⟩
    rw [out]
    funext j
    have early i l := r hz i l _ (hu _ _)
    have := (play y).late (W.rank z) j
    have := congrFun (proj t y) j
    have := congrFun hp₁ j
    grind only [Proj.fibre]
  ext1; funext A x; exact cut x

/-- Even at stage zero the inert signal of each weight is required. -/
theorem infinite (W : Level F α) : Infinite (Σ A, F.X A) := by
  refine ⟨fun h => ?_⟩
  let k (x : Σ a : Σ A, F.X A, a.1.S) := x.1.1.k x.2
  obtain ⟨m,hm⟩ := (Set.finite_range k).bddAbove
  obtain ⟨x,_⟩ := W.receive (forget m) F.point.some (Hist.const α false) (Subsingleton.elim ..) rfl
  exact Nat.not_succ_le_self m (hm (Set.mem_range_self (f := k) ⟨⟨_,x⟩,true⟩))

abbrev prev (V : Level F α⁺) : Level F α := V.cut (Order.le_succ α)

/-- A high-rank moving signal forces the reading of step `n`
in every chart containing it. -/
theorem detect (V : Level F α⁺) (n : ℕ) :
    ∃ A, ∃ x : F.X A, n < V.prev.rank x ∧
      ∀ {C} (z : F.X C) (f : C ⟶ A), F.act f z = x →
        (V.h z).turn n = V.prev.word z n := by
  let s : (signal n).S := true
  let q := (Hist.const α s).push (step α) (fire s) (show Ends _ false from ⟨0,fun _ _ => rfl⟩)
  obtain ⟨x,_,hx⟩ := V.receive (forget _) F.point.some q (Subsingleton.elim ..)
    (by unfold q; erw [push_last]; rfl)
  have e : V.prev.state x = true := congrArg last ((congrArg past hx).trans (push_cut ..))
  have t : n < V.prev.rank x := by rw [rank,e]; simp [signal]
  refine ⟨_,x,t,?_⟩
  rintro C z f rfl
  have a := t.trans_le (V.prev.lower f z)
  have b : f.st ((V.h z).turn 0) = false := by
    rw [← V.proj] at hx
    simpa [q,turn,push] using! congrArg (·.turn 0) hx
  have := ((V.h z).play (step α)).early
  have := V.prev.face f z
  grind only [Level.cut,Hist.cut]

/-- Already the initial labels determine every later round. The two
signals and the point being read fit into a single chart. -/
theorem unique {V W : Level F α} (e : V.cut zero_le = W.cut zero_le) : V = W := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    ext1; funext A x
    refine Hist.cut_ext (congrArg (fun w => (w.h x).last) e) fun {i} l => ?_
    have h : V.cut l.le = W.cut l.le := ih _ l e
    funext n
    obtain ⟨_,a,_,ha⟩ := (V.cut (sl l)).detect n
    obtain ⟨_,b,_,hb⟩ := (W.cut (sl l)).detect n
    obtain ⟨_,z,f,g,rfl,rfl⟩ := F.joint a b
    obtain ⟨_,u,t,r,rfl,rfl⟩ := F.joint z x
    rw [← V.proj,← W.proj]
    exact congrArg r.st ((ha u (t ≫ f) (F.comp ..)).trans
      ((congrArg (fun w => w.word u n) h).trans (hb u (t ≫ g) (F.comp ..)).symm))

/-! # Terminal models have starting charts for back-and-forth

If thresholds are bounded, use a point of maximal threshold. Every
extension of that point is tight. Otherwise there is no anchor. Use
a chart suppressing motion up to an arbitrarily high threshold to
force the requested extension. -/

def Terminal := ¬ ∃ V : Level F α⁺, V.prev = W

def Start (x : F.X A) : Bool → Prop
  | true => ∀ {B} (y : F.X B), W.rank y ≤ W.rank x
  | false => W.Growth ∧ ¬ W.Anchored

theorem start (t : W.Terminal) : ∃ k A, ∃ x : F.X A, W.Start x k := by
  by_cases h : W.Growth
  · exact ⟨false,root,F.point.some,h,fun a => t (W.prolong h a)⟩
  have b : BddAbove {n | ∃ A, ∃ x : F.X A, W.rank x = n} := by
    obtain ⟨n,l⟩ := not_forall.mp h
    exact ⟨n,by simp [upperBounds]; grind⟩
  obtain ⟨_,⟨A,x,rfl⟩,e⟩ := b.exists_isGreatest_of_nonempty ⟨_,root,F.point.some,rfl⟩
  exact ⟨true,A,x,fun y => e ⟨_,y,rfl⟩⟩

variable {W} {V : Level G α} {x : F.X A} {y : G.X A} {k : Bool}

/-- Exact extension in either direction, for any common starting chart. -/
theorem Start.extend (s : W.Start x k) (t : V.Start y k) (e : W.h x = V.h y)
    {z : G.X D} {g : D ⟶ A} (h : G.act g z = y) :
    ∃ u, F.act g u = x ∧ W.h u = V.h z ∧ V.Start z k ∧ W.Start u k := by
  subst y
  have eq := (V.proj g z).trans e.symm
  cases k with
  | true =>
    have a : g.Tight (V.state z) := by have := t z; grind only [face,Proj.rank]
    obtain ⟨u,rfl,b⟩ := W.receive g x _ eq a
    refine ⟨_,rfl,b,?_⟩
    simp [Start] at *; grind [lower]
  | false =>
    obtain ⟨B,b,hb⟩ := s.1 (V.rank z)
    obtain ⟨E,w,r,p,rfl,rfl⟩ := F.joint x b
    have n := hb.trans_le (W.lower p w)
    have a := s.2
    simp [Anchored,Anchor] at a
    obtain ⟨C,c,f,rfl,hf⟩ := a E w
    rw [← F.comp] at eq
    have k : g.st (V.state z) = W.state (F.act (f ≫ r) c) := congrArg Hist.last eq
    have := W.face r (F.act f c)
    obtain ⟨v,_,p,_,_,e,_⟩ := g.lift_after (stay (V.state z)) (k.symm ▸ W.valid c (f ≫ r))
      (by rw [k,F.comp]; unfold Proj.comp; grind only)
    obtain ⟨u,hu,eu,_⟩ := W.force c _ g _ eq
      ⟨n.trans_le (W.lower f c),p,fun i _ => (e i).symm⟩
    exact ⟨u,hu.trans (F.comp _ _ _),eu,t,s⟩

end Palomar.Level
