module
public import ImprovedExponents.Power.Setting
public import ImprovedExponents.Batch.Collision

/-! The two batches. Counting uses a wider middle piece to amortize trying
all moduli. The second batch retrieves witnesses by short scans. -/
@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch
open ThreeSumApsp Light Light.Sec3 Power

def radix := Power.N^fixed.e
def stage := Nat.log radix
def capacity := fixed.c
def modulus := Power.S^fixed.e
def saving := 2^(10*fixed.e)

theorem radix_gt : 1 < radix := (fixed.fit true).Npos
theorem cap_gt : 2 ≤ capacity := (fixed.big true).base.1
set_option exponentiation.threshold 5000 in
theorem mod_le : modulus ≤ radix := Nat.pow_le_pow_left (Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 142 ≤ 4782)) _

structure Design where
  mode : Bool
  k : ℕ

def dense := Design.mk true
def sparse := Design.mk false

namespace Design
variable (z : Design)

def s := fixed.s z.mode
def span := 2^((if z.mode then 304 else 132)*fixed.e)
def W := z.span^z.k
def S := modulus^z.k
def dim := z.s.d^z.k
def rate := (shape z.mode).q^fixed.e
def Q := z.rate^z.k
def G := saving^z.k
def R := if z.mode then z.S else 1
def H (n : ℕ) := n/z.W + 1
def panel (n f : ℕ) : Panel := ⟨z.s,capacity,z.k,n,f⟩
def build (n : ℕ) := (z.panel n 0).preT+20
def probe (n : ℕ) := (z.panel n 0).askT+20

def Fits (n : ℕ) := z.k = stage n ∧ 0 < n

@[simp] theorem s_pos : 0 < z.S := Nat.pow_pos (fixed.fit true).Spos
@[simp] theorem w_pos : 0 < z.W := Nat.pow_pos (Nat.pow_pos (by decide))
@[simp] theorem q_pos : 0 < z.Q := Nat.pow_pos (fixed.fit z.mode).qpos
@[simp] theorem d_pos : 0 < z.dim := Nat.pow_pos (fixed.big z.mode).dpos

theorem eqD : z.W*z.S = z.dim := by
  simp only [dim,s,fixed.width,D,show 4 = 2^2 by decide,W,S,span,modulus,Power.S,← pow_mul,← pow_add]
  cases z with | mk b k => cases b <;> simp only [shape,thick,thin,Bool.false_eq_true,if_false,if_true] <;> ring_nf

theorem eqG : z.G*z.R*z.Q = z.W := by
  rcases z with ⟨b,k⟩
  cases b <;> simp only [G,saving,R,S,Q,W,span,rate,shape,modulus,Power.S,thick,thin,Bool.false_eq_true,if_false,if_true,mul_one,
    ← pow_mul,← pow_add] <;> ring_nf

theorem sparse_size (k) : (sparse k).W * (sparse k).G = (sparse k).S := by
  simp only [Bool.false_eq_true,if_false,sparse,G,saving,S,W,span,modulus,Power.S,← pow_mul,← pow_add];ring_nf

theorem dim_le : z.s.d ≤ radix := by
  rw [s,fixed.width,D,show 4 = 2^2 by decide,← pow_mul,radix,Power.N,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rcases z with ⟨b,k⟩
  cases b <;> simp [shape,thick,thin] <;> omega

namespace Fits
variable {z} {n : ℕ} (h : z.Fits n)
include h

theorem size : radix^z.k ≤ n ∧ n < radix^(z.k+1) := by
  rw [h.1];exact ⟨Nat.pow_log_le_self _ h.2.ne',Nat.lt_pow_succ_log_self radix_gt n⟩

def range (f) : (z.panel n f).Range radix modulus z.rate :=
  ⟨fixed.fit _,h.size.1,h.size.2,mod_le⟩

theorem small : z.k ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left radix_gt _).trans h.size.1)

theorem dims : z.dim ≤ n ∧ z.S ≤ n ∧ z.W ≤ n ∧ z.G*z.R ≤ n := by
  have hd : z.dim ≤ n := (Nat.pow_le_pow_left z.dim_le _).trans h.size.1
  have hw := (Nat.le_mul_of_pos_right _ z.s_pos).trans (z.eqD.trans_le hd)
  exact ⟨hd,(Nat.le_mul_of_pos_left _ z.w_pos).trans (z.eqD.trans_le hd),hw,
    (Nat.le_mul_of_pos_right _ z.q_pos).trans (z.eqG.trans_le hw)⟩
end Fits
end Design
end ImprovedExponents.Batch
