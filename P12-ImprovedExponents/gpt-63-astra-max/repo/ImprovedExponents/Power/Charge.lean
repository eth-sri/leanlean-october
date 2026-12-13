module
public import ImprovedExponents.Power.Fill
public import ImprovedExponents.Power.Fit

/-! One polynomial overhead works for all three recurrences. A halted branch
costs at most 40; at any expanding node its potential is at least 1 and pays
for both the local work and the possible halts in the next layer. -/
@[expose] public section
namespace ImprovedExponents.Power
open Finset

def tax (s : Code) := 2000*(s.a+s.r+1)+s.r*linTime s
def poly (s : Code) (k : ℕ) := tax s*(k+1)^2

variable {s : Code} {k r m T R D : ℕ} {G : ℝ}

theorem amort (hg : 1 ≤ G) (hd : (D:ℝ) ≤ G)
    (ht : T ≤ tax s*(k+1)*D + R) (hr : (R:ℝ) ≤ 40*s.r + poly s k * G) :
    (T:ℝ) ≤ 40 + poly s (k+1)*G := by
  have hp : 40*(s.r:ℝ) ≤ tax s := by exact_mod_cast show 40*s.r ≤ tax s by unfold tax;omega
  have he : (T:ℝ) ≤ (tax s:ℝ)*(k+1)*G + R :=
    (Nat.cast_le.mpr ht).trans (by rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one];gcongr)
  have := le_trans hp (le_mul_of_one_le_right (Nat.cast_nonneg _) hg)
  simp only [poly,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] at hr ⊢
  linarith only [he,hr,this, show 0 ≤ (tax s:ℝ)*k*G by positivity]

theorem query_tax (s : Code) (k : ℕ) : 40+200*(k+s.a+s.r+1) ≤ tax s*(k+1)*1 := by
  unfold tax; ring_nf;omega

theorem peak_zero (s : Code) (k : ℕ) : calcT s k 0 ≤ 200*(k+s.a+s.r+1)+s.r*40 := by
  apply Nat.add_le_add_left
  refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
  have h (l : ℕ) : getT s k (0-s.deg l) = 40 := by cases k <;> simp [getT]
  simp only [h,sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans_eq (card_range _))

def square (s : Code) (k r : ℕ) := if r = 0 then (s.a^2)^(k+1) else 1

theorem dp_tax (s : Code) (k r : ℕ) (ha : 0 < s.a) :
    100*(k+1)+s.r*100+fillT s k r ≤ tax s*(k+1)*square s k r := by
  have hh := peak_zero s k
  unfold fillT square tax tabTime
  split
  · rw [← mul_pow,← sq]
    have he : 1 ≤ (s.a^2)^(k+1) := Nat.pow_pos (by positivity)
    have : 100*(k+1)+s.r*100+100*(k+1)+10 ≤
        (100*(k+1)+s.r*100+100*(k+1)+10)*(s.a^2)^(k+1) := Nat.le_mul_of_pos_right _ he
    have ht := Nat.mul_le_mul_left ((s.a^2)^(k+1)) hh
    ring_nf at this ht ⊢;omega
  · ring_nf;omega

theorem enc_tax (s : Code) (k : ℕ) (ha : 0 < s.a) (hd : 0 < s.d) :
    200*(k+1)+s.r*(tabTime (s.a^k) (s.d^k) (linTime s)+100) ≤ tax s*(k+1)*(s.a*s.d)^k := by
  unfold tabTime tax
  rw [← mul_pow]
  have he : 1 ≤ (s.a*s.d)^k := Nat.pow_pos (by positivity)
  have := Nat.le_mul_of_pos_right (200*(k+1)+s.r*110) he
  ring_nf at this ⊢;omega

theorem children {z A : ℝ} {f : ℕ → ℕ} {J : Finset ℕ}
    (ha : 0 ≤ A) (hj : J ⊆ range s.r) (hb : (∑ l ∈ J, z^s.deg l) ≤ G)
    (h : ∀ l ∈ J, (f l:ℝ) ≤ 40+poly s k*A*z^s.deg l) :
    (↑(∑ l ∈ J, f l):ℝ) ≤ 40*s.r + poly s k*A*G := by
  rw [Nat.cast_sum]
  refine (sum_le_sum h).trans ?_
  have hc : #J ≤ s.r := (card_le_card hj).trans_eq (card_range _)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm _ 40];gcongr
end ImprovedExponents.Power
