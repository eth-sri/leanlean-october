module
public import ImprovedExponents.Batch.Probe

@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch.Grid
open ThreeSumApsp Light Light.Sec3 Finset

namespace Edge
numbered_from 0 N Ab Bc Ac K Code W S Base Stride H Pm Free Count I A B R J Acc

def body :=
  .call Sub.emod [M (Ab +' I), Pm, Free] R ;;
  Acc ≔ 0 ;;
  .for J H (.call Sub.group
    [N,Ab,Bc,Ac,K,Code,W,S,Base,Stride,A,B,R,J,Count,Acc] Acc) ;;
  0 ≔ Acc
end Edge

def fixed (a : Grid) (fr : ℕ) (count : Bool) : List ℤ :=
  [a.x.n,a.x.ab,a.x.bc,a.x.ac,a.z.k,bit a.z.mode,a.z.W,a.z.S,a.base fr,stride a.x.n,
    a.z.H a.x.n,a.p,a.work fr,bit count]

def edgeArgs (a : Grid) (fr : ℕ) (count : Bool) (i : ℕ) :=
  a.fixed fr count ++ [(i:ℤ),a.row i,a.col i]

def edgeTime (a : Grid) (count : Bool) (i : ℕ) :=
  duration a.x + a.z.H a.x.n*(a.z.probe a.x.n+200) + 24*a.z.W*a.bills count i + 40

variable {μ ν : Memory} {lim : Limits} {P : Program} {a : Grid} {d fr i : ℕ}

theorem Safe.slack (C : a.Safe fr lim) :
    fr + a.x.n * a.x.n < a.base fr ∧ a.x0 fr ≤ a.base fr ∧ a.base fr ≤ a.work fr ∧
    a.z.H a.x.n ≤ lim.space := by
  have := C.pos
  have := C.hn
  have := C.full
  unfold budget at this
  have : 0 < a.x.n * a.x.n := by positivity
  unfold work slot base y0 x0
  omega

theorem Safe.Full.keep {C : a.Safe fr lim} (h : C.Full μ)
    (he : ∀ u, a.base fr ≤ u → u < a.work fr → ν u = μ u) : C.Full ν := by
  apply Safe.Board.keep h
  have hslot : a.slot fr (a.z.H a.x.n*a.z.S) ≤ a.work fr :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ C.slots) _
  exact fun u hu hu' => he _ hu (by omega)

theorem edge_meets (w : Reader P) (hE : P[Sub.edge]? = some Edge.body)
    (C : a.Safe fr lim) (hd : d+2*a.z.k+4 ≤ lim.depth) (hp : a.x.Pre μ fr)
    (h : C.Full μ) (count : Bool) (hi : i < a.x.n*a.x.n) :
    Meets lim P Sub.edge d (a.edgeArgs fr count i) μ (a.edgeTime count i) fun v ν =>
      v = a.ans count i ∧ C.Full ν ∧ Kept μ ν (a.x0 fr) := by
  have hs := C.slack
  have hw := C.space_le
  have hf := C.full
  have hab := hp.belowAB
  have he := hp.segAB.getD (i := i) (by rw [hp.lenAB]; exact hi) 0
  have hv : |a.x.AB.getD i 0| ≤ (a.x.n+a.x.U : ℕ) :=
    (AbsLe.abs_getD_le (by positivity) hp.leAB i).trans (by omega)
  have hm := residue w.emod C hv (d := d+1) (μ := μ)
  rw [← Int.natCast_toNat_emod C.lo] at hm
  refine .of_body hE ?_
  unfold edgeTime edgeArgs fixed
  light_call hm using he with _ μ₀ ⟨rfl,h₀⟩
  light_set 0
  have htime : (∑ j ∈ range (a.z.H a.x.n), (a.tickTime count i j + 25)) + a.z.H a.x.n*8
      ≤ a.z.H a.x.n*(a.z.probe a.x.n+200) + 24*a.z.W*a.bills count i := by
    have hsum := Nat.mul_le_mul_left (24*a.z.W) (a.sum_bill count i)
    simp [tickTime, sum_add_distrib, ← mul_sum]
    linarith
  refine Ends.next _ (Ends.forSum (fun j σ => ∃ ν, σ = ⟨frame (a.edgeArgs fr count i ++
    [(a.res i:ℤ),j,a.acc count i j]),ν⟩ ∧ C.Full ν ∧ Kept μ ν (a.x0 fr)) (a.z.H a.x.n)
      (fun j => a.tickTime count i j + 25) ?init ?round ?done ?bound (hT := le_rfl)) ?time
  case init =>
    refine ⟨μ₀, ?_, h.keep (fun u _ hu => h₀ u hu), fun u hu => h₀ u (by omega)⟩
    rw [update_frame_setLocal, acc_zero, Nat.cast_zero]
    rfl
  case bound => rintro _ _ _ _ ⟨_,rfl,_⟩; simp [edgeArgs,fixed]
  case round =>
    rintro j _ hj - ⟨ν,rfl,hν,kept⟩
    have hp' := hp.keep (μ' := ν) fun u hu => kept _ (by unfold x0; omega)
    unfold edgeArgs fixed
    light_call (tick_meets w C hi hj hp' hν (by omega) count) using tickArgs
      with _ ν' ⟨rfl,hn,hk⟩
    exact ⟨by simp,ν',by simp [update_frame_setLocal],hn,kept.trans hk⟩
  case done =>
    rintro _ - ⟨ν,rfl,hν,hk⟩
    unfold edgeArgs fixed
    refine Ends.setTo (a.ans count i) ⟨rfl,hν,hk⟩ (by simp [ans]) ?_
    light_time
  case time => light_time
end ImprovedExponents.Batch.Grid
