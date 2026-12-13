module
public import ImprovedExponents.Power.Margin

/-! The representations of a band encoding and of one tile of answers. -/
@[expose] public section
namespace ImprovedExponents.Power
open Light

def onBlock (μ ν : Memory) (p w : ℕ) := ∀ i, p ≤ i → i < p+w → ν i = μ i

def Packed (s : Code) (c : ℕ) (b : Bool) : ℕ → Data → ℕ → Memory → Prop
  | 0,X,p,μ => μ p = X 0 0
  | k+1,X,p,μ => ∀ l < s.r, Packed s c b k (s.child b k l X) (ptr c p k l) μ

def Output (s : Code) (k : ℕ) (X Y : Data) (p : ℕ) (μ : Memory) :=
  ArrayAt (dot (s.d^k) X Y) μ p (s.a^k) (s.a^k)

def Ready (s : Code) (c : ℕ) : ℕ → ℕ → Data → Data → ℕ → Memory → Prop
  | 0,_,_,_,_,_ => True
  | k+1,r,X,Y,p,μ => (r = 0 → Output s (k+1) X Y p μ) ∧
      ∀ l < s.r, Ready s c k (r-s.deg l) (s.child false k l X) (s.child true k l Y) (ptr c p k l) μ

variable {s : Code} {c k p i j l r w : ℕ} {μ ν ν' : Memory} {X Y : Data} {b : Bool}
  (h : Big s c)

namespace Big
include h

theorem area {l} (hl : l < s.r) (e : onBlock μ ν p (V c (k+1))) :
    onBlock μ ν (ptr c p k l) (V c k) := by
  have := h.child_end hl p k
  intro i hi hi';exact e i (by unfold ptr at hi;omega) (by omega)

theorem keepPacked (hp : Packed s c b k X p μ) (e : onBlock μ ν p (V c k)) :
    Packed s c b k X p ν := by
  induction k generalizing X p with
  | zero =>
    have := h.fit 0
    rw [Packed,e p le_rfl (by omega)];exact hp
  | succ k ih =>
    rw [Packed] at hp ⊢
    exact fun l hl => ih (hp l hl) (h.area hl e)

theorem keepOutput (hp : Output s k X Y p μ) (e : onBlock μ ν p (V c k)) :
    Output s k X Y p ν :=
  ArrayAt.keep hp (fun i hi hj => e i hi (by have := h.fit k;omega))

theorem keepReady (hp : Ready s c k r X Y p μ) (e : onBlock μ ν p (V c k)) :
    Ready s c k r X Y p ν := by
  induction k generalizing X Y p r with
  | zero => trivial
  | succ k ih =>
    rw [Ready] at hp ⊢
    exact ⟨fun hr => h.keepOutput (hp.1 hr) e, fun l hl => ih (hp.2 l hl) (h.area hl e)⟩

theorem empty (hr : s.m*k < r) : Ready s c k r X Y p μ := by
  induction k generalizing X Y p r with
  | zero => trivial
  | succ k ih =>
    rw [Ready]
    refine ⟨by omega, fun l hl => ih ?_⟩
    rw [Nat.mul_succ] at hr;have := h.bounded _ hl;omega
end Big

/-- Progress through an array of subtrees. -/
structure Row (p w : ℕ) (G : ℕ → Memory → Prop) (μ : Memory) (j : ℕ) (ν : Memory) : Prop where
  same : SameOutside μ ν p (j*w)
  done : ∀ i < j, G i ν

namespace Row
variable {G : ℕ → Memory → Prop}

theorem start : Row p w G μ 0 μ := ⟨SameOn.refl,by simp⟩

theorem push (hr : Row p w G μ j ν) (r : SameOutside ν ν' (p+j*w) w) (g : G j ν')
    (e : ∀ i < j, G i ν → onBlock ν ν' (p+i*w) w → G i ν') : Row p w G μ (j+1) ν' := by
  constructor
  · intro i hi
    rw [Nat.succ_mul] at hi
    exact (r i (by omega)).trans (hr.same i (by omega))
  · intro i hi
    obtain hi|rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
    · refine e i hi (hr.done i hi) fun u _ hu => r _ ?_
      have := Nat.mul_add_le_mul hi (le_refl w)
      omega
    · exact g

theorem nest (hr : Row (p+V c k) (V c k) G μ s.r ν) (h : Big s c) :
    SameOutside μ ν p (V c (k+1)) := by
  have := h.base
  have := Nat.mul_le_mul_right (V c k) (show s.r+1 ≤ c by omega)
  rw [Nat.succ_mul] at this
  intro i hi;rw [V_step] at hi;exact hr.same i (by omega)
end Row

theorem ptr_eq (c p k l) : ptr c p k l = p+V c k + l*V c k := by unfold ptr;ring
end ImprovedExponents.Power
