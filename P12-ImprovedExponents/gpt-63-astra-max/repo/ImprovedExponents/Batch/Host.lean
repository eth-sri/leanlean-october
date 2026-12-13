module
public import ImprovedExponents.Batch.Prepare

/-! Search all moduli at the dense dimensions; retrieve all edge flags at
the sparse dimensions. A nonzero total also solves the decision problem. -/
@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch
open ThreeSumApsp Light Light.Sec3 AllEdges

namespace Host
numbered_from 0 N U Ab Bc Ac Fr Pm

def body :=
  .call Sub.prepare [N,Ab,Bc,Ac,Fr,1,.const (dense 0).span,0] Pm ;;
  .call Sub.prepare [N,Ab,Bc,Ac,Fr,0,.const (sparse 0).span,Pm] 0

def decision :=
  .call Sub.host [N,U,Ab,Bc,Ac,Fr] 0 ;;
  .ite (v 0 =' 0) (0 ≔ 0) (0 ≔ 1)

def all :=
  .call Sub.host [N,U,Ab,Bc,Ac,Pm] U ;;
  .call Sub.copy [Pm,Fr,N *' N] 0
end Host

def pairTime (n U : ℕ) := (dense (stage n)).selectTime n U +
  (sparse (stage n)).phaseTime n U false + 2100*(n+1)
def time (n U : ℕ) := pairTime n U + 100*(n*n+1)

variable {P : Program} {lim : Limits} {μ : Memory} {fr d : ℕ}

theorem room {x : TriInst} (hp : x.Pre μ fr) (h : (need x.n x.U).Ok lim fr d) : Room lim x fr := by
  refine ⟨⟨h.space,?_⟩,hp.n_pos,h.cells⟩
  have hc := h.cells; have := h.space
  unfold need budget at hc; simp only at hc; omega

set_option exponentiation.threshold 5000 in
theorem host_meets (w : Machine P) (h : P[Sub.host]? = some Host.body)
    {x : TriInst} (r : Room lim x fr) (hp : x.Pre μ fr) (hd : d+2*x.n+13 ≤ lim.depth) :
    Meets lim P Sub.host d [x.n,x.U,x.ab,x.bc,x.ac,fr] μ (pairTime x.n x.U) fun v ν =>
      Kept μ ν fr ∧ returns x fr v ν := by
  have hw := r.space_le
  have hf := r.full
  unfold budget at hf
  have : radix ≤ radix*(x.n+1) := Nat.le_mul_of_pos_right radix (Nat.succ_pos x.n)
  have span (z : Design) : z.span ≤ radix := by
    rw [Design.span,radix,Power.N,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    split <;> omega
  have := span (dense 0)
  have := span (sparse 0)
  have : (dense 0).span = (Design.mk true (stage x.n)).span := rfl
  have : (sparse 0).span = (Design.mk false (stage x.n)).span := rfl
  have hc := compute_meets w r hp (d := d+1) (p := 0) (z := dense (stage x.n))
    (by omega) ⟨rfl,r.pos⟩ (by simp)
  simp [Design.compute,given,dense] at hc
  refine .of_body h ?_
  unfold pairTime dense sparse
  light_call hc using bit with _ ν ⟨hk,p,rfl,g⟩
  have hn : p ≠ 0 := Nat.ne_of_gt g.1
  have hr := compute_meets w r (hp.keep hk) (d := d+1) (p := p) (z := sparse (stage x.n))
    (by omega) ⟨rfl,r.pos⟩ (fun _ => g)
  simp [Design.compute,if_neg hn,given,sparse] at hr
  light_call hr using bit with _ ν' ⟨hk',ret⟩
  exact ⟨hk.trans hk',ret⟩
end ImprovedExponents.Batch
