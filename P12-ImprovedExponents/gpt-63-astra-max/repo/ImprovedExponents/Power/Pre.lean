module
public import ImprovedExponents.Power.Tiles

@[expose] public section
namespace ImprovedExponents.Power
open Light Batch ThreeSumApsp

namespace Main
numbered_from 0 N K P X Y A W U Q Z I J

def widths (s : Code) (c : ℕ) :=
  Stmt.call Sub.power [.const s.a,K] A ;;
  .call Sub.power [.const c,K +' 1] W ;;
  .call Sub.bound [N,0,1,A] U ;;
  Q ≔ P +' U *' W ;; Z ≔ Q +' U *' W

def pre (s : Code) (c o : ℕ) := widths s c ;;
  .call Sub.power [.const s.d,K] I ;;
  .call (o+9) [0,K,A,I,W,N,U,X,P] J ;;
  .call (o+9) [1,K,A,I,W,N,U,Y,Q] J ;;
  .call (o+10) [K,Expr.const s.t *' K,W,U,P,Q,Z] J

def ask (s : Code) (c o : ℕ) := widths s c ;;
  .call Sub.bound [X,A,1,A] I ;; .call Sub.bound [Y,A,1,A] J ;;
  .call (o+3) [K,Expr.const s.t *' K,P +' I *' W,Q +' J *' W,
    Z +' (I *' U +' J) *' W,A,X -' I *' A,Y -' J *' A] 0
end Main

structure Library (P : Program) (s : Code) (c o : ℕ) : Prop extends Cache P s c o where
  toWriter : Writer P s c o
  bound : P[Sub.bound]? = some boundBody
  table : P[o+10]? = some (Table.body o)
  pre : P[o+11]? = some (Main.pre s c o)
  ask : P[o+12]? = some (Main.ask s c o)

def library (s : Code) (c o : ℕ) : Program :=
  [LinCell.body s,Tab.body o,Enc.body s c o,Lookup.get o,Lookup.expand s c o,Tab.body (o+4),
    Fill.body s c o,Pad.body,Tab.body (o+7),Layer.body o,Table.body o,Main.pre s c o,Main.ask s c o]

theorem parts {P : Program} {lim : Limits} {n a d : ℕ} {μ : Memory}
    (hp : P[Sub.bound]? = some boundBody) (ha : 0 < a) (hn : ↑(n+a:ℕ) ≤ lim.word) :
    Meets lim P Sub.bound d [n,0,1,a] μ ((n/a+1)*20+20) (Reads (n/a+1:ℕ) μ) := by
  have := Nat.div_le_self n a
  unfold Reads
  simpa using bound_meets (k := n/a+1) (d := d) (μ := μ) (n := n) (b := 1)
    hp (fun i => i*a) a (by simp [add_mul])
    (fun i hi => (Nat.le_div_iff_mul_le ha).mp (Nat.le_of_lt_succ hi))
    ((Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)) (by omega) (by omega) (by simpa)

namespace Panel
variable (m : Panel)

def overhead := 200*(m.k+m.bands+1)
def preT := m.overhead + 2*m.bandT + m.tileT
def askT := m.overhead + getT m.s m.k m.target

def args0 (x y : ℕ) : List ℤ := [m.n,m.k,m.base,x,y]
def args1 (x y : ℕ) : List ℤ := [m.n,m.k,m.base,x,y,m.a,m.w,m.bands,m.right,m.tiles]

variable {m} {P : Program} {lim : Limits} {o d x y i j : ℕ} {μ : Memory} {X Y : Data}
  (code : Library P m.s m.c o) (h : m.Ok lim)
include code h

theorem widths (hd : d < lim.depth) (x y : ℕ) :
    Ends lim P d (Main.widths m.s m.c) ⟨frame (m.args0 x y),μ⟩ (100*(m.k+m.bands+1))
      fun σ => σ = ⟨frame (m.args1 x y),μ⟩ := by
  have := h.limits
  have := h.small
  have := h.big.base
  refine Ends.seqSelf ?_
  have ha := power_meets (k := m.k) code.power h.big.apos (d := d+1) (μ := μ) (lim := lim)
    (by omega) (by change (m.a:ℤ) ≤ _;omega)
  change Meets _ _ _ _ _ _ _ (Reads m.a μ) at ha
  unfold args0
  light_call ha using bands with _ _ ⟨rfl,rfl⟩
  light_call (power_meets (k := m.k+1) (b := m.c) code.power (by omega) (by omega)
    (by change (m.w:ℤ) ≤ _;omega)) with _ _ ⟨rfl,rfl⟩
  have ht := parts code.bound (n := m.n) (d := d+1) (μ := ‹Memory›) (lim := lim) h.small.1 (by omega)
  change Meets _ _ _ _ _ _ (m.bands*20+20) (Reads m.bands _) at ht
  light_call ht with _ _ ⟨rfl,rfl⟩
  have : (m.bands:ℤ)*m.c^(m.k+1) = ↑(m.bands*m.w:ℕ) := by simp [w,V]
  light_set m.right using right,w,V
  light_set m.tiles using tiles,w,V
  simp [args1,w,V]

set_option maxHeartbeats 500000 in
theorem pre (hd : d+2*m.k+5 ≤ lim.depth) (hx : m.Input X) (hy : m.Input Y)
    (ax : ArrayAt X μ x m.n m.b) (ay : ArrayAt Y μ y m.n m.b)
    (px : x+m.n*m.b ≤ m.base) (py : y+m.n*m.b ≤ m.base) :
    Meets lim P (o+11) d (m.args0 x y) μ m.preT fun _ ν =>
      m.Done X Y ν ∧ SameOutside μ ν m.base (m.stop-m.base) := by
  have := h.limits
  have := h.small
  have := h.big.base
  have := h.big.size
  have he := h.target_le
  have ht : (m.s.t:ℤ)*m.k = m.target := by simp [target]
  refine .of_body code.pre ?_
  unfold Main.pre preT overhead
  light_piece (widths code h (by omega) x y) with _ rfl
  unfold args1
  light_call (power_meets (k := m.k) code.power h.big.dpos (by omega)
    (by change (m.b:ℤ) ≤ _;omega)) with _ _ ⟨rfl,rfl⟩
  light_call (layer code.toWriter h ax px hx (by omega) (by omega) false) using args,b
    with _ ν ⟨a,u⟩
  have ay' := ay.keep fun i _ _ => u i (by omega)
  light_call (layer code.toWriter h ay' (p := m.right) (by omega) hy (by omega) (by omega) true) using args,b
    with _ ν' ⟨b,v⟩
  have a' := h.keepIndex a (fun i _ _ => v i (by omega))
  light_call (tables h code.toCache code.table ⟨hx,hy,a',b⟩ (by omega)) using table,target
    with _ ν'' ⟨hr,t⟩
  refine ⟨hr,fun i hi => ?_⟩
  unfold stop at hi
  exact (t i (by omega)).trans ((v i (by omega)).trans (u i (by omega)))
end Panel
end ImprovedExponents.Power
