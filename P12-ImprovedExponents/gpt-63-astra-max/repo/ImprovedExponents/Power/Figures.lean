module
public import ImprovedExponents.Power.Weight

/-! Selection of a fixed block. The inequalities to which we apply strict
exponential domination are checked only at the *unscaled* integer parameters. -/
@[expose] public section
noncomputable section
namespace ImprovedExponents.Power
open ThreeSumApsp Finset

def N : ℕ := 2^4782
def S : ℕ := 2^142

def num (l m : ℕ) := l^l*9^(l-m)
def den (l m : ℕ) := m^m*(l-m)^(l-m)

def ratio (l m : ℕ) := (num l m:ℝ)/den l m

structure Figure where
  l : ℕ
  m : ℕ
  t : ℕ
  q : ℕ
  u : ℕ
  v : ℕ

def thick : Figure := ⟨2855,223,0,2^152,1,18⟩
def thin : Figure := ⟨2890,137,16,2^122,16,9*121⟩

namespace Figure
variable (z : Figure)
def x := (z.u:ℝ)/z.v

structure Good : Prop where
  tall : 10*z.m ≤ z.l
  cut : z.t < z.m
  qp : 1 ≤ z.q
  up : 0 < z.u
  uv : z.u ≤ z.v
  a : num z.l z.m ≤ den z.l z.m * N^2
  band : den z.l z.m * N^2 < num z.l z.m * z.q^2
  enc : num z.l z.m * S^2 < den z.l z.m * (N*z.q)^2
  tile : num z.l (z.m-z.t) * S * den z.l z.m < num z.l z.m * z.q * den z.l (z.m-z.t)
  ask : (z.v+9*z.u)^z.m * z.v^z.t ≤ z.q * z.u^z.t * z.v^z.m

set_option exponentiation.threshold 10000
theorem thick_ok : thick.Good := by constructor <;> decide +kernel
theorem thin_ok : thin.Good := by constructor <;> decide +kernel

end Figure

theorem den_pos (l m) : 0 < (den l m:ℝ) := by
  exact_mod_cast Nat.mul_pos (Nat.pow_self_pos (n := m)) (Nat.pow_self_pos (n := l-m))

theorem ratio_le {l m} (h : m ≤ l) : ratio l m ≤ ((l:ℝ)+1)*M l m := by
  have hh := Nat.pow_self_le_mul_choose_mul_pow_mul_pow h
  rw [ratio,div_le_iff₀ (den_pos ..)]
  unfold M K N0 num den
  exact_mod_cast show l^l*9^(l-m) ≤ (l+1) * (l.choose m * (3^(l-m))^2) * (m^m*(l-m)^(l-m)) by
    rw [← pow_mul,mul_comm (l-m) 2,pow_mul,show (3:ℕ)^2=9 by decide]
    linarith only [Nat.mul_le_mul_right (9^(l-m)) hh]

theorem M_le {l m} (h : m ≤ l) {z : ℝ} (hz : 0 < z) : (M l m:ℝ) ≤ F l m z := by
  rw [F,le_div_iff₀ (by positivity)]
  have hd : (l.choose m:ℝ)*(9*z)^(l-m) ≤ (1+9*z)^l := by
    rw [add_pow,mul_comm]
    simpa using single_le_sum (f := fun k => (1:ℝ)^k * (9*z)^(l-k) * l.choose k)
      (s := range (l+1)) (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le h))
  unfold M K N0
  push_cast
  rw [← pow_mul,mul_comm (l-m) 2,pow_mul,show (3:ℝ)^2=9 by norm_num]
  simpa [mul_pow,mul_assoc] using hd

def point (l m : ℕ) := (↑(l-m):ℝ)/(9*m)

theorem point_ge {l m} (hm : 0 < m) (hl : 10*m ≤ l) : 1 ≤ point l m := by
  rw [point,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast show 9*m ≤ l-m by omega

theorem at_point {l m} (hm : 0 < m) (hl : m < l) : F l m (point l m) = ratio l m := by
  have hn : 0 < l-m := by omega
  have e : 1+9*point l m = (l:ℝ)/m := by
    rw [point,Nat.cast_sub hl.le];field_simp;ring
  rw [F,e,point,ratio,num,den]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,mul_pow]
  have h : (m:ℝ)^l = (m:ℝ)^m * (m:ℝ)^(l-m) := by rw [← pow_add,Nat.add_sub_of_le hl.le]
  rw [h];field_simp
end ImprovedExponents.Power
