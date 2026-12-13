module
public import ImprovedExponents.Power.Encode

@[expose] public section
namespace ImprovedExponents.Power
open Light Finset

/-- A pair of encoded bands. The tile at `w` is private scratch. The signed
residual threshold `z` represents a zero cutoff as soon as it is nonpositive. -/
structure View (lim : Limits) (s : Code) (c k U p q w : ℕ) (z : ℤ) (X Y : Data) (μ : Memory) : Prop where
  big : Big s c
  size : Space lim c k U
  room : w + V c k ≤ lim.space
  res : |z| + ↑s.m*k ≤ lim.word
  xl : p + V c k ≤ w
  yl : q + V c k ≤ w
  x : Bounded s k U X
  y : Bounded s k U Y
  a : Packed s c false k X p μ
  b : Packed s c true k Y q μ

variable {lim : Limits} {s : Code} {c k U p q w l i j : ℕ} {z : ℤ} {X Y : Data} {μ ν : Memory}

namespace View

theorem keep (v : View lim s c k U p q w z X Y μ) (e : ∀ i < w, ν i = μ i) :
    View lim s c k U p q w z X Y ν :=
  { v with a := v.big.keepPacked v.a (fun i _ hi => e i (hi.trans_le v.xl)),
            b := v.big.keepPacked v.b (fun i _ hi => e i (hi.trans_le v.yl)) }

theorem sub (v : View lim s c (k+1) U p q w z X Y μ) (hl : l < s.r) :
    View lim s c k (c*U) (ptr c p k l) (ptr c q k l) (ptr c w k l) (z-s.deg l)
      (s.child false k l X) (s.child true k l Y) μ := by
  have h := v.big
  have := h.child_end hl w k
  refine ⟨h,v.size.down (by have := h.base;omega),this.trans v.room,?_,
    (h.child_end hl p k).trans (v.xl.trans (Nat.le_add_right ..)),
    (h.child_end hl q k).trans (v.yl.trans (Nat.le_add_right ..)),
    h.childBound _ hl v.x,h.childBound _ hl v.y,v.a l hl,v.b l hl⟩
  have := h.bounded l hl
  have he := v.res
  rw [Nat.cast_succ,mul_add,mul_one] at he
  have ht : 0 ≤ (s.deg l:ℤ) := by positivity
  have := abs_sub z (s.deg l:ℤ)
  rw [abs_of_nonneg ht] at this
  omega

theorem jumps (v : View lim s c (k+1) U p q w z X Y μ) (hl : l < s.r) :
    let u := ((l:ℤ)+1)*c^(k+1)
    0 ≤ u ∧ ↑p + u ≤ lim.word ∧ ↑q + u ≤ lim.word ∧ ↑w + u ≤ lim.word ∧
    -(lim.word) ≤ z-s.deg l ∧ z-s.deg l ≤ lim.word := by
  have h := v.sub hl
  have := h.xl
  have := h.yl
  have := h.room
  have := h.size.sp
  have hr := h.res
  have : (0:ℤ) ≤ ↑s.m*k := by positivity
  have hu : ((l:ℤ)+1)*c^(k+1) = ↑((l+1)*V c k:ℕ) := by simp [V]
  have := le_trans (le_add_of_nonneg_right this) hr
  rw [abs_le] at this
  dsimp only
  rw [hu]
  unfold ptr at *
  omega

theorem subsum (v : View lim s c (k+1) U p q w z X Y μ) (hi : i < s.a^k) (hj : j < s.a^k)
    (f : ℕ → ℤ) (hf : ∀ l < s.r, f l = 0 ∨
      f l = dot (s.d^k) (s.child false k l X) (s.child true k l Y) i j) :
    ∀ n ≤ s.r, |∑ l ∈ range n, f l| ≤ lim.word := by
  intro n hn
  have h := v.big
  let u := (V c k:ℤ)^2 * (↑(c*U:ℕ):ℤ)^2
  refine le_trans (abs_sum_le_sum_abs ..) (le_trans (sum_le_sum (g := fun _ => u) fun l hl => ?_) ?_)
  · have he := (mem_range.mp hl).trans_le hn
    rcases hf l he with hz|hz
    · rw [hz,abs_zero];unfold u;positivity
    rw [hz];exact h.dotBound (v.sub he).x (v.sub he).y hi hj
  · rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
    have := h.base
    exact le_trans (mul_le_mul_of_nonneg_left (by omega : (n:ℤ) ≤ c) (by unfold u; positivity))
      (v.size.down (by omega)).room
end View
end ImprovedExponents.Power
