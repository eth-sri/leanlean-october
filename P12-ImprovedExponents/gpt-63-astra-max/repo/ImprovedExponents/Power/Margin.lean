module
public import ImprovedExponents.Power.Tab

/-! Each recursive node owns a segment of `V c k` cells. Its initial array and
its children's segments are disjoint. The same constant controls coefficient
growth, so reducing the height by one pays for the growth of both encodings. -/
@[expose] public section
namespace ImprovedExponents.Power
open Light Finset

structure Big (s : Code) (c : ℕ) : Prop extends s.Sound where
  size : 1000 + s.a*s.a + s.a*s.d + s.r + s.m + s.t ≤ c
  coef : ∀ b l, l < s.r → ∑ i ∈ range s.a, ∑ j ∈ range s.d, |s.coef b l i j| ≤ c

def V (c k : ℕ) := c^(k+1)
def ptr (c p k l : ℕ) := p+(l+1)*V c k

structure Space (lim : Limits) (c k U : ℕ) : Prop where
  sp : lim.space ≤ lim.word
  up : 0 < U
  room : (↑(V c k):ℤ)^2 * U^2 * c ≤ lim.word

def Bounded (s : Code) (k U : ℕ) (X : Data) := ∀ i < s.a^k, ∀ j < s.d^k, |X i j| ≤ U

variable {s : Code} {c k p i j l u v U : ℕ} {lim : Limits} {X Y : Data}

theorem V_step (c k) : V c (k+1) = c * V c k := pow_succ' ..

theorem Space.down (r : Space lim c (k+1) U) (hc : 0 < c) : Space lim c k (c*U) := by
  refine ⟨r.sp,Nat.mul_pos hc r.up,?_⟩
  have h := r.room;rw [V_step,Nat.cast_mul] at h
  rw [Nat.cast_mul];linarith

namespace Big
variable (h : Big s c)
include h

theorem base : 2 ≤ c ∧ s.a ≤ c ∧ s.d ≤ c ∧ s.r+1 ≤ c ∧ s.m ≤ c := by
  have := h.size
  have := Nat.le_mul_of_pos_left s.d h.apos
  have := Nat.le_mul_of_pos_right s.a h.dpos
  omega

theorem powers (k : ℕ) : s.a^k*s.a^k ≤ c^k ∧ s.a^k*s.d^k ≤ c^k := by
  have := h.size
  rw [← mul_pow,← mul_pow];constructor <;> gcongr <;> omega

theorem fit (k : ℕ) : s.a^k*s.a^k ≤ V c k ∧ s.a^k*s.d^k ≤ V c k ∧
    s.d^k ≤ V c k ∧ k+1 ≤ V c k ∧ c ≤ V c k := by
  have := h.base
  have hc : c^k ≤ V c k := Nat.pow_le_pow_right (by omega) (by omega)
  have ht : k+1 ≤ 2^(k+1) := Nat.lt_two_pow_self.le
  exact ⟨(h.powers k).1.trans hc,(h.powers k).2.trans hc,
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos h.apos)).trans ((h.powers k).2.trans hc),
    ht.trans (Nat.pow_le_pow_left this.1 _),Nat.le_self_pow (by omega) _⟩

theorem child_end (hl : l < s.r) (p k : ℕ) : ptr c p k l + V c k ≤ p + V c (k+1) := by
  have := h.base
  have := Nat.mul_le_mul_right (V c k) (show l+1+1 ≤ c by omega)
  rw [V_step,ptr];rw [Nat.succ_mul] at this;omega

theorem region (r : Space lim c k U) : (V c k:ℤ) ≤ lim.word ∧ (c:ℤ)*U ≤ lim.word := by
  obtain ⟨_,_,_,_,hv⟩ := h.fit k
  have := r.up
  have := h.base
  have hc : (1:ℤ) ≤ c := by omega
  have hu : (1:ℤ) ≤ U := by omega
  have hm : (1:ℤ) ≤ V c k := by omega
  have hb : (V c k:ℤ)*U ≤ _ := le_trans ?_ r.room
  · exact ⟨le_trans (by nlinarith) hb,le_trans (by gcongr) hb⟩
  rw [← mul_pow]
  have hp : (1:ℤ) ≤ (V c k:ℤ)*U := one_le_mul_of_one_le_of_one_le hm hu
  exact le_trans (show (V c k:ℤ)*U ≤ (V c k*U)^2 by nlinarith) (le_mul_of_one_le_right (sq_nonneg _) hc)

theorem childBound (b : Bool) (hl : l < s.r) (hx : Bounded s (k+1) U X) :
    Bounded s k (c*U) (s.child b k l X) := by
  intro i hi j hj
  unfold Bounded at hx
  rw [pow_succ',pow_succ'] at hx
  rw [Code.child,Code.linear,Nat.cast_mul]
  refine le_trans (abs_sum_le_sum_abs ..) (le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.coef b l hl) (Nat.cast_nonneg U)))
  simp only [sum_mul]
  exact sum_le_sum fun g hg => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r hr => by
    rw [abs_mul]; gcongr; exact hx _ (Nat.mul_add_lt_mul (mem_range.mp hg) hi)
      _ (Nat.mul_add_lt_mul (mem_range.mp hr) hj))

theorem dotBound (hx : Bounded s k U X) (hy : Bounded s k U Y)
    (hi : i < s.a^k) (hj : j < s.a^k) :
    |dot (s.d^k) X Y i j| ≤ (V c k:ℤ)^2 * U^2 := by
  refine le_trans (abs_sum_le_sum_abs ..) (le_trans (sum_le_sum (g := fun _ => (U:ℤ)^2)
    fun q hq => ?_) ?_)
  · rw [abs_mul,sq];exact mul_le_mul (hx i hi _ (mem_range.mp hq)) (hy j hj _ (mem_range.mp hq))
      (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [sum_const,card_range,nsmul_eq_mul]
    have := (h.fit k).2.2.1
    have : (s.d^k:ℕ) ≤ (V c k)^2 := this.trans (Nat.le_self_pow (by decide) _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (sq_nonneg _)
end Big
end ImprovedExponents.Power
