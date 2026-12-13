module
public import ImprovedExponents.Batch.Edge

@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch.Grid
open ThreeSumApsp Light Light.Sec3 Finset

namespace Edge
-- In this frame R is the output base, J the running total and Acc the last answer.
def passBody : Stmt :=
  J ≔ 0 ;;
  .for I (N *' N) (
    .call Sub.edge [N,Ab,Bc,Ac,K,Code,W,S,Base,Stride,H,Pm,Free,Count,I,A,B] Acc ;;
    .store (R +' I) Acc ;;
    J ≔ J +' Acc ;;
    nextPair A B N) ;;
  0 ≔ J
end Edge

def passArgs (a : Grid) (fr : ℕ) (count : Bool) :=
  a.fixed fr count ++ [(0:ℤ),0,0,fr]

def state (a : Grid) (fr : ℕ) (count : Bool) (i : ℕ) (val : ℤ) (μ : Memory) : State :=
  ⟨frame (a.edgeArgs fr count i ++ [(fr:ℤ),a.total count i,val]), μ⟩

def passTime (a : Grid) (count : Bool) :=
  a.x.n*a.x.n * (duration a.x + a.z.H a.x.n*(a.z.probe a.x.n+200)+120)
    + 24*a.z.W*a.charge count + 20

structure Results (a : Grid) (fr : ℕ) (count : Bool) (μ : Memory) (i : ℕ) (ν : Memory) : Prop where
  kept : Kept μ ν fr
  values : ∀ t < i, ν (fr+t) = a.ans count t

variable {μ ν : Memory} {lim : Limits} {P : Program} {a : Grid} {d fr i : ℕ} {count : Bool}

theorem Results.step {μ' : Memory} (h : Results a fr count μ i ν) (hk : Kept ν μ' (a.x0 fr))
    (hi : i < a.x.n*a.x.n) :
    Results a fr count μ (i+1) (Function.update μ' (fr+i) (a.ans count i)) := by
  unfold x0 at hk
  constructor
  · exact fun u hu => (Function.update_of_ne (by omega : u ≠ fr+i) _ _).trans
      ((hk _ (by omega)).trans (h.kept _ hu))
  · intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h|rfl
    · rw [Function.update_of_ne (by omega), hk _ (by omega)]
      exact Results.values ‹Results ..› _ h
    · simp

theorem pass_meets (w : Reader P) (hE : P[Sub.edge]? = some Edge.body)
    (hP : P[Sub.pass]? = some Edge.passBody) (C : a.Safe fr lim) (hd : d+2*a.z.k+5 ≤ lim.depth)
    (hp : a.x.Pre μ fr) (h : C.Full μ) (count : Bool) :
    Meets lim P Sub.pass d (a.passArgs fr count) μ (a.passTime count) fun v ν =>
      v = a.total count (a.x.n*a.x.n) ∧ Results a fr count μ (a.x.n*a.x.n) ν := by
  have hw := C.space_le
  have hn := C.pos
  have hf := C.full
  unfold budget at hf
  have ht : (∑ i ∈ range (a.x.n*a.x.n), (a.edgeTime count i+60)) + (a.x.n*a.x.n)*10 + 20
      ≤ a.passTime count := by
    simp [edgeTime,passTime,sum_add_distrib,← mul_sum,sum_bills]
    ring_nf; omega
  refine .of_body hP ?_
  light_set 0
  refine Ends.next _ (Ends.forSum (fun i σ => ∃ v ν, σ = a.state fr count i v ν ∧ C.Full ν ∧
    Results a fr count μ i ν) (a.x.n*a.x.n) (fun i => a.edgeTime count i+60)
    ?init ?round ?done ?bound (hT := le_rfl)) (by light_time)
  case init =>
    refine ⟨0,μ,?_,h,SameOn.refl, by simp⟩
    simp only [update_frame_setLocal, state, edgeArgs, row, col, total, range_zero, sum_empty,
      Nat.zero_div, Nat.zero_mod, Nat.cast_zero]
    congr 1
    exact (frame_append_zeros (a.fixed fr count ++ [(0:ℤ),0,0] ++ [(fr:ℤ),0]) 1).symm
  case bound => rintro _ _ _ _ ⟨_,_,rfl,_⟩; light_side [state,edgeArgs,fixed]
  case round =>
    rintro i _ hi - ⟨val,ν,rfl,hν,out⟩
    have hsum : a.total count (i+1) = a.total count i + a.ans count i := sum_range_succ ..
    have hsize := a.total_le (m := i+1) count hi
    unfold state edgeArgs fixed
    light_call (edge_meets w hE C (by omega) (hp.keep out.kept) hν count hi) using edgeArgs,fixed
      with _ ν' ⟨rfl,hν',hk⟩
    light_store (fr+i) (a.ans count i)
    light_set (a.total count (i+1))
    refine Ends.nextPair (t := i) (n := a.x.n) ?_ hn (by omega) (by omega)
      (by simp [row]) (by simp [col]) (by simp)
    have := C.slack
    exact ⟨by simp, a.ans count i, _, by simp [state,edgeArgs,fixed,row,col,update_frame_setLocal],
      hν'.keep (fun u hu _ => Function.update_of_ne (by omega) _ _), out.step hk hi⟩
  case done =>
    rintro _ - ⟨val,ν,rfl,hν,out⟩
    unfold state edgeArgs fixed
    light_set (a.total count (a.x.n*a.x.n))
    exact ⟨rfl,out⟩
end ImprovedExponents.Batch.Grid
