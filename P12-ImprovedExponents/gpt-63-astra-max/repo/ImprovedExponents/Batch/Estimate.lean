module
public import ImprovedExponents.Batch.Host

/-! In each batch W = G R Q. Hence R rounds of preprocessing at relative
rate Q/S and lookup at rate Q per piece give the saving G. -/
@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch
open ThreeSumApsp Light

def logs (n U : ℕ) := bits n U * (Nat.log 2 n+1)^4

theorem logs_le (n U : ℕ) : 1 ≤ bits n U ∧ bits n U ≤ logs n U :=
  ⟨by unfold bits;omega,Nat.le_mul_of_pos_right _ (by positivity)⟩

namespace Design
variable {z : Design} {n U : ℕ}

def coeff (z : Design) := Power.factor z.s radix + 1000

theorem phase_le (h : z.Fits n) (count : Bool)
    (e : z.W*z.extra n U count*(z.G*z.R) ≤ 3*logs n U*n^3) :
    z.phaseTime n U count * (z.G*z.R) ≤ 5*(z.coeff*logs n U)*n^3 := by
  have ⟨hd,hs,hw,hg⟩ := h.dims
  have ⟨hbit,hlog⟩ := logs_le n U
  have ho := hbit.trans hlog
  have h2 : (z.k+1)^2 ≤ logs n U :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ h.small) 2).trans
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 4)).trans (Nat.le_mul_of_pos_left _ hbit))
  have hq := z.q_pos
  have hr := h.range 0
  let L := z.coeff*logs n U
  have hp : (n*(z.dim*(100*bits n U+200)+40)+z.build n+154)*z.S ≤ L*n^2*z.Q := by
    have hb : (z.panel n 0).preT*z.S ≤ Power.factor z.s radix*(z.k+1)^2*n^2*z.Q := hr.pre_le
    have hx : z.dim*z.S ≤ n*z.Q := hr.data_size
    have hk := Nat.mul_le_mul_right (n^2*z.Q) (Nat.mul_le_mul_left (Power.factor z.s radix) h2)
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left n hx) hlog
    have hD := Nat.le_mul_of_pos_left (n*z.S) z.d_pos
    have hn := Nat.le_mul_of_pos_left z.S h.2
    have h3 := Nat.le_mul_of_pos_right (n*(n*z.Q)) ho
    unfold L coeff build
    linarith only [hb,hk,h1,h3,hD,hn,Nat.mul_le_mul_left n hx]
  have hq' : z.probe n+200 ≤ L*z.Q := by
    have hb : (z.panel n 0).askT ≤ Power.factor z.s radix*(z.k+1)^2*z.Q := hr.ask_le
    unfold L coeff probe
    linarith only [hb,Nat.mul_le_mul_right z.Q (Nat.mul_le_mul_left (Power.factor z.s radix) h2),
      Nat.mul_le_mul ho hq]
  have hh : z.H n*z.W ≤ 2*n := by
    have := Nat.div_mul_le_self n z.W; rw [H,add_mul,one_mul];omega
  have work (x y : ℕ) (hx : x ≤ y*z.Q) : z.H n*x*(z.G*z.R) ≤ 2*n*y := by
    calc _ ≤ z.H n*(y*z.Q)*(z.G*z.R) := by gcongr
         _ = z.H n*z.W*y := by rw [← z.eqG];ring
         _ ≤ _ := Nat.mul_le_mul_right _ hh
  rw [mul_comm _ z.S] at hp
  have hP := work _ _ hp
  have hQ := work _ _ hq'
  have h3 : (n*n*(50*bits n U+120)+300)*(z.G*z.R) ≤ 470*(logs n U)*n^3 := by
    refine le_trans (Nat.mul_le_mul_left _ hg) ?_
    linarith only [Nat.mul_le_mul_left (n^3) hlog, Nat.mul_le_mul_left (n^3) ho,
      Nat.le_self_pow (by decide : 3 ≠ 0) n]
  unfold phaseTime
  have x : 1000*logs n U ≤ L := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  unfold L at *
  linarith only [Nat.zero_le (logs n U*n^3),hP,Nat.mul_le_mul_left (n*n) hQ,h3,e,Nat.mul_le_mul_right (n^3) x]
end Design
end ImprovedExponents.Batch
