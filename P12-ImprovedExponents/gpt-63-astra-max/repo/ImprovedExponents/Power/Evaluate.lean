module
public import ImprovedExponents.Power.Margin

@[expose] public section
namespace ImprovedExponents.Power
open Light Finset ThreeSumApsp

/-- Straight-line code for a fixed sum. -/
def addAll (f : ℕ → Expr) : ℕ → Expr
  | 0 => 0
  | n+1 => addAll f n +' f n

variable {lim : Limits} {σ : State} {P : Program} {f : ℕ → Expr} {d n p t : ℕ}

theorem addCost (h : ∀ i < n, (f i).cost ≤ t) :
    (addAll f n).cost ≤ n*(t+1)+1 := by
  induction n with
  | zero => simp [addAll]
  | succ n ih =>
    simp only [addAll,Expr.cost,Nat.succ_mul]
    have := h n (by omega); specialize ih (fun i hi => h i (by omega)); omega

theorem addGives {z : ℕ → ℤ} (hs : ∑ i ∈ range n, |z i| ≤ lim.word)
    (h : ∀ i < n, (f i).Gives lim σ (z i)) :
    (addAll f n).Gives lim σ (∑ i ∈ range n, z i) := by
  induction n with
  | zero => simpa [addAll] using hs
  | succ n ih =>
    have hs' := hs
    rw [sum_range_succ] at hs'
    obtain ⟨a,b⟩ := ih (by have := abs_nonneg (z n);omega) (fun i hi => h i (by omega))
    obtain ⟨c,e⟩ := h n (by omega)
    have ht := (abs_sum_le_sum_abs ..).trans hs
    rw [sum_range_succ] at ht
    simp [addAll,a,b,c,e,sum_range_succ,ht]

namespace LinCell
numbered_from 0 Letter Side Base A D Width I J

def entry (g h : ℕ) := M (Base +' ((Expr.const g *' A +' I) *' Width +' (Expr.const h *' D +' J)))

def scaled (z : ℤ) (x : Expr) := (Expr.const z.toNat -' Expr.const (-z).toNat) *' x

def eval (s : Code) (b : Bool) (l : ℕ) := addAll (fun g => addAll (fun h =>
    scaled (s.coef b l g h) (entry g h)) s.d) s.a

def body (s : Code) :=
  Stmt.ite (v Side =' 1) (casesOf Letter 1 (fun l => 0 ≔ eval s true l) s.r)
    (casesOf Letter 1 (fun l => 0 ≔ eval s false l) s.r)
end LinCell
open LinCell

def linArgs (s : Code) (b : Bool) (l k p : ℕ) : Args :=
  ⟨l,if b then 1 else 0,p,s.a^k,s.d^k,s.d^(k+1)⟩

variable {s : Code} {b : Bool} {l k c i j U : ℕ} {μ : Memory} {X : Data}

theorem eval_cost (s : Code) (b : Bool) (l : ℕ) : (eval s b l).cost ≤ s.a*(s.d*32+2)+1 := by
  refine addCost (t := s.d*32+1) (fun g _ => addCost (t := 31) fun h _ => ?_)
  simp [scaled,entry]

open LinCell in
theorem entry_get (h : Big s c) (hw : Space lim c (k+1) U) (hp : p+s.a^(k+1)*s.d^(k+1) ≤ lim.space)
    (ha : ArrayAt X μ p (s.a^(k+1)) (s.d^(k+1))) (l b) {g r}
    (hi : i < s.a^k) (hj : j < s.d^k) (hg : g < s.a) (hr : r < s.d) :
    (entry g r).Gives lim ⟨frame ((linArgs s b l k p).cell i j),μ⟩
      (X (g*s.a^k+i) (r*s.d^k+j)) := by
  have hs := hw.sp
  have hu : g*s.a^k+i < s.a^(k+1) := by rw [pow_succ'];exact Nat.mul_add_lt_mul hg hi
  have hv : r*s.d^k+j < s.d^(k+1) := by rw [pow_succ'];exact Nat.mul_add_lt_mul hr hj
  have hx := Nat.mul_add_lt_mul hu hv
  have hm := Nat.le_mul_of_pos_right (s.a^(k+1)) (Nat.pow_pos h.dpos (n := k+1))
  have := Nat.le_mul_of_pos_right g (Nat.pow_pos h.apos (n := k))
  have := Nat.le_mul_of_pos_right r (Nat.pow_pos h.dpos (n := k))
  have eq : ((g:ℤ)*s.a^k+i)*s.d^(k+1) = ↑((g*s.a^k+i)*s.d^(k+1):ℕ) := by push_cast; rfl
  have : (g:ℤ)*s.a^k = ↑(g*s.a^k:ℕ) := by push_cast; rfl
  have : (r:ℤ)*s.d^k = ↑(r*s.d^k:ℕ) := by push_cast; rfl
  have := Nat.le_mul_of_pos_left (s.d^(k+1)) (Nat.pow_pos h.apos (n := k+1))
  have get : μ (↑(p+((g*s.a^k+i)*s.d^(k+1)+(r*s.d^k+j)):ℕ):ℤ).toNat = X (g*s.a^k+i) (r*s.d^k+j) := by
    rw [Int.toNat_natCast];exact ha _ hu _ hv
  push_cast at get
  light_side [entry,Args.cell,linArgs,get]

end ImprovedExponents.Power
