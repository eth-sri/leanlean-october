module
public import ImprovedExponents.Power.Panel

@[expose] public section
namespace ImprovedExponents.Power
open Light ThreeSumApsp Batch

namespace Pad
numbered_from 0 X N B Start V1 V2 I J G

def body := G ≔ Start +' I ;; .ite (v G <' N) (0 ≔ M (X +' (G *' B +' J))) (0 ≔ 0)
end Pad

namespace Layer
numbered_from 0 Side K A B W N U X P I G

def body (o : ℕ) := Stmt.for I U (
  .call (o+8) [P +' I *' W,A,B,X,N,B,I *' A,0,0] G ;;
  .call (o+2) [Side,K,P +' I *' W] G)
end Layer

structure Writer (P : Program) (s : Code) (c o : ℕ) : Prop extends Encoder P s c o where
  pad : P[o+7]? = some Pad.body
  save : P[o+8]? = some (Tab.body (o+7))
  layer : P[o+9]? = some (Layer.body o)

namespace Panel
variable (m : Panel)

def pad (x i : ℕ) : Args := ⟨x,m.n,m.b,i*m.a,0,0⟩
def args (b : Bool) (x p : ℕ) : List ℤ :=
  [if b then 1 else 0,m.k,m.a,m.b,m.w,m.n,m.bands,x,p]

def bandT := m.bands*(tabTime m.a m.b 40+encT m.s m.k+100)+10

variable {m} {P : Program} {lim : Limits} {o d x i j l p : ℕ} {μ : Memory} {X : Data}
  (code : Writer P m.s m.c o) (h : m.Ok lim)
include code h

theorem copy_cell (ha : ArrayAt X μ x m.n m.b) (hx : x+m.n*m.b ≤ lim.space)
    (hl : l < m.bands) (hi : i < m.a) (hj : j < m.b) :
    Meets lim P (o+7) d ((m.pad x l).cell i j) μ 40 (Reads (m.part X l i j) μ) := by
  have := h.limits
  have := Nat.mul_add_lt_mul hl hi
  have := Nat.mul_le_mul_left m.bands (show m.a ≤ m.w by have := h.small;omega)
  refine .of_body code.pad ?_
  unfold pad Args.cell
  light_set (l*m.a+i:ℕ)
  light_if e e : l*m.a+i < m.n
  · have := Nat.mul_add_lt_mul e hj
    have : ((l:ℤ)*m.a+i)*m.b = ↑((l*m.a+i)*m.b:ℕ) := by simp
    have hr : μ (↑(x+((l*m.a+i)*m.b+j):ℕ):ℤ).toNat = X (l*m.a+i) j := by
      rw [Int.toNat_natCast];exact ha _ e _ hj
    push_cast at hr
    light_set (X (l*m.a+i) j) using hr
    simp [Reads,part,e]
  · light_set 0
    simp [Reads,part,e]

set_option maxHeartbeats 600000 in
theorem layer (ha : ArrayAt X μ x m.n m.b) (hx : x+m.n*m.b ≤ p)
    (hb : m.Input X) (hd : d+m.k+3 ≤ lim.depth) (hp : p+m.bands*m.w ≤ lim.space) (b : Bool) :
    Meets lim P (o+9) d (m.args b x p) μ m.bandT fun _ ν =>
      m.Index p b X ν ∧ SameOutside μ ν p (m.bands*m.w) := by
  have := h.small
  have := h.limits
  have hw := h.size.sp
  refine .of_body code.layer ?_
  refine Ends.for (fun i σ => ∃ v ν, σ = ⟨frame (m.args b x p ++ [(i:ℤ),v]),ν⟩ ∧
    Row p m.w (m.Pack p b X) μ i ν) m.bands (tabTime m.a m.b 40+encT m.s m.k+80)
    ?_ ?_ ?_ ?_ (hT := by light_time [bandT])
  · refine ⟨0,μ,?_,Row.start⟩
    simp only [Nat.cast_zero,update_frame_setLocal]
    congr 1
    exact (frame_append_zeros (m.args b x p ++ [(0:ℤ)]) 1).symm
  · rintro l _ hl - ⟨v,ν,rfl,hr⟩
    have he := (Ok.band_end hl p).trans hp
    have hw := Nat.mul_le_mul_left l (show m.a ≤ m.w by omega)
    have t := tab_meets (μ := ν) (X := m.part X l) (r := m.pad x l) code.save
      (d := d+1) (by omega) h.size.sp (u := p+l*m.w) (n := m.a) (m := m.b)
      (by omega) (by omega) (by omega) (fun _ he _ hi _ hj => copy_cell code h
        (ha.keep fun i _ _ => (he i (by omega)).trans (hr.same i (by omega))) (by omega) hl hi hj)
    unfold args
    light_call t using pad,Args.tab with _ ν' ⟨ht,hν⟩
    light_call (encode code.toEncoder h.big h.size (by omega) he (Ok.partBound hb l) ht b)
      with y ν'' ⟨hg,hν'⟩
    refine ⟨by simp [args],y,ν'',by simp [args,update_frame_setLocal],hr.push ?_ hg
      fun _ _ hc e => h.big.keepPacked hc e⟩
    exact fun i hi => (hν' i hi).trans (hν i (by omega))
  · rintro _ - ⟨_,_,rfl,hr⟩;exact ⟨hr.done,hr.same⟩
  · rintro _ _ _ _ ⟨_,_,rfl,_⟩;light_side [args]
end Panel
end ImprovedExponents.Power
