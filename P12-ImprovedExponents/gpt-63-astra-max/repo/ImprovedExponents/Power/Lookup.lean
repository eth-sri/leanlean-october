module
public import ImprovedExponents.Power.View

/-! A product lookup either multiplies the two leaves, reads a cached answer,
or expands the fixed identity on the leading digits of the two row numbers.
`expand` (force expansion) doubles as the cell procedure when building the cache. -/
@[expose] public section
namespace ImprovedExponents.Power
open ThreeSumApsp Light Batch Finset

namespace Lookup
numbered_from 0 K Z P Q R Wide I J A W Temp Sum

def get (o : ℕ) := Stmt.ite (v K =' 0) (0 ≔ M P *' M Q)
  (.ite (v Z <' 1) (0 ≔ M (R +' (I *' Wide +' J)))
    (.call (o+4) [K,Z,P,Q,R,Wide,I,J] 0))

def step (s : Code) (o i j l : ℕ) := if s.active i j l then
  let b := Expr.const (l+1) *' W
  Stmt.call (o+3) [K -' 1,Z -' Expr.const (s.deg l),P +' b,Q +' b,R +' b,A,
    I -' Expr.const i *' A,J -' Expr.const j *' A] Temp ;;
  Sum ≔ Sum +' Temp
  else .skip

def expand (s : Code) (c o : ℕ) :=
  Stmt.call Sub.power [.const s.a,K -' 1] A ;;
  .call Sub.power [.const c,K] W ;;
  Temp ≔ 0 ;; Sum ≔ 0 ;;
  casesOf I A (fun i => casesOf J A (fun j => each (step s o i j) s.r) s.a) s.a ;;
  0 ≔ v Sum
end Lookup

def query (s : Code) (k p q w : ℕ) (z : ℤ) : Args := ⟨k,z,p,q,w,s.a^k⟩

def peak (s : Code) (t : ℕ → ℕ) :=
  (range s.a).sup fun i => (range s.a).sup fun j => ∑ l ∈ s.terms i j, t l

def calcCharge (s : Code) (k : ℕ) (t : ℕ → ℕ) := 200*(k+s.a+s.r+1)+peak s t

def getT (s : Code) : ℕ → ℕ → ℕ
  | 0,_ => 40
  | k+1,r => 40 + if r = 0 then 0 else calcCharge s k (fun l => getT s k (r-s.deg l))

def calcT (s : Code) (k r : ℕ) := calcCharge s k (fun l => getT s k (r-s.deg l))

structure Reader (P : Program) (s : Code) (c o : ℕ) : Prop where
  power : P[Sub.power]? = some powerBody
  get : P[o+3]? = some (Lookup.get o)
  expand : P[o+4]? = some (Lookup.expand s c o)

variable {lim : Limits} {P : Program} {s : Code} {o c k U p q w d i j u v : ℕ}
  {z : ℤ} {X Y : Data} {μ : Memory}

def Correct (lim : Limits) (P : Program) (s : Code) (o c k : ℕ) : Prop :=
  ∀ {U p q w z X Y μ d i j}, View lim s c k U p q w z X Y μ →
    Ready s c k z.toNat X Y w μ → d+2*k ≤ lim.depth → i < s.a^k → j < s.a^k →
    Meets lim P (o+3) d ((query s k p q w z).cell i j) μ (getT s k z.toNat)
      (Reads (dot (s.d^k) X Y i j) μ)

def Kids (s : Code) (c k w r : ℕ) (X Y : Data) (μ : Memory) :=
  ∀ l < s.r, Ready s c k (r-s.deg l) (s.child false k l X) (s.child true k l Y)
    (ptr c w k l) μ

theorem cut_down (z : ℤ) (n : ℕ) : (z-n).toNat = z.toNat - n := by omega

theorem offsets (h : Big s c) (r : Space lim c (k+1) U) (hi : i < s.a) (hu : u < s.a^k) :
    ↑i*s.a^k+(u:ℤ) < ↑s.a^(k+1) ∧ (s.a:ℤ)^(k+1) ≤ lim.word ∧
      0 ≤ (i:ℤ)*s.a^k := by
  have ht := h.child_width k
  have := (h.region (r.down (by have := h.base;omega))).1
  exact ⟨by rw [pow_succ'];exact_mod_cast Nat.mul_add_lt_mul hi hu,
    by rw [← Nat.cast_pow];omega,by positivity⟩
end ImprovedExponents.Power
