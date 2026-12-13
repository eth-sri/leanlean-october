module
public import ThreeSumApsp.Sec2.Tiling
public import ThreeSumApsp.Util.Choose

/-! A fixed bilinear identity is our instruction set for thin matrix products.
Rows of both inputs run along the outside, so the product uses the *transpose*
of the second input. Each term has a degree, zero for the private terms. -/
@[expose] public section
namespace ImprovedExponents.Power
open Finset

abbrev Data := ℕ → ℕ → ℤ
structure Code where
  a : ℕ
  d : ℕ
  m : ℕ
  t : ℕ
  r : ℕ
  coef : Bool → ℕ → Data
  active : ℕ → ℕ → ℕ → Bool
  deg : ℕ → ℕ

def dot (d : ℕ) (X Y : Data) (i j : ℕ) := ∑ h ∈ range d, X i h * Y j h

namespace Code
variable (s : Code)

def linear (b : Bool) (l : ℕ) (X : Data) :=
  ∑ i ∈ range s.a, ∑ j ∈ range s.d, s.coef b l i j * X i j

def terms (i j : ℕ) := (range s.r).filter (s.active i j ·)

structure Sound : Prop where
  apos : 0 < s.a
  dpos : 0 < s.d
  bounded : ∀ l < s.r, s.deg l ≤ s.m
  identity : ∀ X Y : Data, ∀ i < s.a, ∀ j < s.a, dot s.d X Y i j =
    ∑ l ∈ s.terms i j, s.linear false l X * s.linear true l Y

def child (b : Bool) (k l : ℕ) (X : Data) : Data := fun u v =>
  s.linear b l (fun i h => X (i*s.a^k+u) (h*s.d^k+v))

theorem split_sum {A : Type} [AddCommMonoid A] (f : ℕ → A) (a b : ℕ) :
    ∑ i ∈ range (a*b), f i = ∑ i ∈ range a, ∑ j ∈ range b, f (i*b+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

variable {s}

theorem Sound.tensor (h : s.Sound) (X Y : Data) (k : ℕ) {i j} (hi : i < s.a) (hj : j < s.a) (u v : ℕ) :
    dot (s.d^(k+1)) X Y (i*s.a^k+u) (j*s.a^k+v) =
    ∑ l ∈ s.terms i j, dot (s.d^k) (s.child false k l X) (s.child true k l Y) u v := by
  unfold dot
  rw [pow_succ', split_sum, sum_comm, sum_comm (s := s.terms i j)]
  exact sum_congr rfl fun q _ => h.identity
    (fun i w => X (i*s.a^k+u) (w*s.d^k+q)) (fun j w => Y (j*s.a^k+v) (w*s.d^k+q)) i hi j hj
end Code
end ImprovedExponents.Power
