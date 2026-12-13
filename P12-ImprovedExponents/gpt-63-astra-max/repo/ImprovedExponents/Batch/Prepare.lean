module
public import ImprovedExponents.Batch.Select

@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch
open ThreeSumApsp Light Light.Sec3

namespace Prep
numbered_from 0 N Ab Bc Ac Fr Tag W Pm K S H Q

def args : List Expr := [N,Ab,Bc,Ac,Fr,K,Tag,W,S,H,W *' S,Q]

def body :=
  .call Sub.bound [N,.const radix,.const radix,0] K ;;
  .call Sub.power [W,K] W ;;
  .call Sub.power [.const modulus,K] S ;;
  .call Sub.bound [N,0,1,W] H ;;
  .call Sub.power [.const capacity,K +' 1] Q ;;
  Q ≔ 4 *' ((N +' 1) *' (N +' 1)) *' Q ;;
  .ite (Pm =' 0) (.call Sub.select args 0) (.call Sub.phase (args ++ [v Pm,0]) 0)
end Prep

def given (x : TriInst) (fr : ℕ) (z : Design) (p : ℕ) : List ℤ :=
  [x.n,x.ab,x.bc,x.ac,fr,bit z.mode,z.span,p]

def Design.compute (z : Design) (n U p : ℕ) :=
  (if p = 0 then z.selectTime n U else z.phaseTime n U false) + 1000*(n+1)

structure Machine (P : Program) : Prop extends Driver P where
  power : P[Sub.power]? = some powerBody
  bound : P[Sub.bound]? = some boundBody
  select : P[Sub.select]? = some Phase.selectBody
  prepare : P[Sub.prepare]? = some Prep.body

variable {lim : Limits} {P : Program} {x : TriInst} {μ : Memory} {d fr p : ℕ}
  (w : Machine P) (r : Room lim x fr)
include w r

set_option exponentiation.threshold 5000
theorem log_meets : Meets lim P Sub.bound d [x.n,radix,radix,0] μ (stage x.n*20+20)
    fun v ν => v = stage x.n ∧ ν = μ := by
  have hw := r.space_le
  have h := r.full
  unfold budget at h
  have hn : stage x.n ≤ x.n := Nat.log_le_self _ _
  have : x.n*radix ≤ radix*(x.n+1) := by rw [mul_comm];gcongr;omega
  simpa using bound_meets (k := stage x.n) (d := d) (μ := μ) (n := x.n) (b := radix)
    w.bound (fun i => radix^(i+1)) 0 (by simp [pow_succ])
    (fun _ hi => (Nat.pow_le_pow_right (le_of_lt radix_gt) hi).trans
      (Nat.pow_log_le_self radix (Nat.ne_of_gt r.pos))) (Nat.lt_pow_succ_log_self radix_gt _) (by omega)
      (by omega) (by omega)

set_option maxHeartbeats 500000 in
theorem compute_meets (hp : x.Pre μ fr) (hd : d+2*x.n+12 ≤ lim.depth) {z : Design}
    (h : z.Fits x.n) (good : p ≠ 0 → best x z.S p) :
    Meets lim P Sub.prepare d (given x fr z p) μ (z.compute x.n x.U p) fun v ν =>
      Kept μ ν fr ∧ (if p = 0 then ∃ b : ℕ, v = b ∧ best x z.S b else returns x fr v ν) := by
  have hw := r.space_le
  have hf := r.full
  unfold budget at hf
  have := cap_gt
  have := mod_le
  have : radix ≤ radix*(x.n+1) := Nat.le_mul_of_pos_right radix (Nat.succ_pos x.n)
  obtain ⟨hd',hs,hW,_⟩ := h.dims
  have hH : z.H x.n ≤ x.n+1 := Nat.succ_le_succ (Nat.div_le_self ..)
  have hL : z.k ≤ x.n := h.small.trans (Nat.log_le_self ..)
  have hS := Nat.le_mul_of_pos_left (stride x.n) (by positivity : 0 < (x.n+1)*(x.n+1))
  have hV : capacity ≤ Power.V capacity z.k := Nat.le_self_pow (by omega) _
  have ho : stride x.n = 4*((x.n+1)*(x.n+1))*Power.V capacity z.k := by rw [stride,sq,h.1]
  have hl := Nat.le_mul_of_pos_left (Power.V capacity z.k) (show 0 < 4*((x.n+1)*(x.n+1)) by positivity)
  have hl' := Nat.le_mul_of_pos_right (4*((x.n+1)*(x.n+1))) (by omega : 0 < Power.V capacity z.k)
  have hv : 4*(((x.n:ℤ)+1)*(x.n+1))*capacity^(z.k+1) = stride x.n := by rw [ho];simp [Power.V]
  have hw' : ((x.n:ℤ)+1)*(x.n+1) = ↑((x.n+1)*(x.n+1):ℕ) := by simp
  have hdS : (z.W:ℤ)*z.S = z.dim := by exact_mod_cast z.eqD
  have ht := log_meets (μ := μ) (d := d+1) w r
  rw [← h.1] at ht
  refine .of_body w.prepare ?_
  unfold given Design.compute
  light_call ht with _ _ ⟨rfl,rfl⟩
  light_call (power_meets (k := z.k) (b := z.span) w.power (by unfold Design.span;positivity)
    (by omega) (by change (z.W:ℤ) ≤ _;omega)) with _ _ ⟨rfl,rfl⟩
  light_call (power_meets (k := z.k) (b := modulus) w.power (Power.fixed.fit true).Spos
    (by omega) (by change (z.S:ℤ) ≤ _;omega)) with _ _ ⟨rfl,rfl⟩
  have := Nat.div_le_self x.n (z.span^z.k)
  have := Nat.div_le_self x.n z.W
  light_call (Power.parts (n := x.n) w.bound z.w_pos (by omega)) using Design.W with _ _ ⟨rfl,rfl⟩
  light_call (power_meets (k := z.k+1) (b := capacity) w.power (by omega) (by omega)
    (by change (Power.V capacity z.k:ℤ) ≤ _;omega)) using Design.H with _ _ ⟨rfl,rfl⟩
  light_set (stride x.n)
  unfold Prep.args
  rw [← show z.W = z.span^z.k from rfl,← show z.S = modulus^z.k from rfl]
  light_if hz hz : p = 0
  · simp [if_pos hz]
    light_call (select_meets w.toDriver w.select h r (by omega) hp) using params,Design.H
      with _ ν ⟨hb,hk⟩
    exact ⟨hk,hb⟩
  simp [if_neg hz]
  have g := good hz
  have V := Grid.Safe.mk' (a := ⟨x,z,p⟩) ⟨h,g.1,g.2.1⟩ r
  light_call (Grid.phase_meets w.toDriver V (by simp;omega) hp false (fun _ => g))
    using params,bit,Design.H with _ ν ⟨hk,_,ret⟩
  exact ⟨hk,ret rfl⟩
end ImprovedExponents.Batch
