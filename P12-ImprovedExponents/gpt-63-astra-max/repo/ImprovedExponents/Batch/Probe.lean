module
public import ImprovedExponents.Batch.Build
public import ImprovedExponents.Batch.Outcome

@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch.Grid
open ThreeSumApsp Light Light.Sec3

namespace Probe
numbered_from 0 N AB BC AC K Code W S Base Stride A B R J Mode Acc Tmp First Len

def probeBody : Stmt :=
  .call Sub.ask [N,K,Base +' (J *' S +' R) *' Stride,A,B,Code] Tmp

def scan : Stmt :=
  First ≔ J *' W ;;
  .ite (N <' First +' W) (Len ≔ N -' First) (Len ≔ W) ;;
  .call Sub.scan [AB,BC,AC,N,A,B,First,Len] 0

def tickBody : Stmt :=
  probeBody ;;
  .ite (Mode =' 1) (0 ≔ Acc +' Tmp)
    (.ite (Acc =' 0) (.ite (Tmp =' 0) (0 ≔ Acc) scan) (0 ≔ Acc))
end Probe
open Probe

def tickArgs (a : Grid) (fr i j : ℕ) (count : Bool) : List ℤ :=
  [a.x.n,a.x.ab,a.x.bc,a.x.ac,a.z.k,bit a.z.mode,a.z.W,a.z.S,a.base fr,stride a.x.n,a.row i,a.col i,
    a.res i,j,bit count,a.acc count i j]

def afterProbe (a : Grid) (fr i j : ℕ) (count : Bool) :=
  a.tickArgs fr i j count ++ [(a.part i j (test a.p):ℤ)]

def Safe.Full {a : Grid} {fr : ℕ} {lim : Limits} (C : a.Safe fr lim) (μ : Memory) :=
  C.Board μ (a.z.H a.x.n*a.z.S)

structure Reader (P : Program) : Prop where
  core : Banks P
  scan : P[Sub.scan]? = some scanBody
  tick : P[Sub.group]? = some tickBody
  emod : P[Sub.emod]? = some emodBody

variable {μ : Memory} {lim : Limits} {P : Program} {a : Grid} {d fr i j : ℕ}
  (w : Reader P) (C : a.Safe fr lim) (hi : i < a.x.n*a.x.n) (hj : j < a.z.H a.x.n)
  (hp : a.x.Pre μ fr) (h : C.Full μ)

include w hi hj h in
theorem probe_spec (hd : d+2*a.z.k+3 ≤ lim.depth) (count : Bool) :
    Ends lim P d probeBody ⟨frame (a.tickArgs fr i j count),μ⟩ (a.z.probe a.x.n+30) fun σ =>
      σ.loc = frame (a.afterProbe fr i j count) ∧ C.Full σ.mem ∧ Kept μ σ.mem (a.x0 fr) := by
  have := C.count_le
  have := C.space_le
  have := C.tail
  have hr := C.toValid.res_lt i
  have hk := Nat.mul_add_lt_mul hj hr
  have := C.limit hk
  have he : ((j:ℤ)*a.z.S+a.res i)*stride a.x.n = ↑((j*a.z.S+a.res i)*stride a.x.n) := by simp
  have hslot : a.slot fr (j*a.z.S+a.res i) =
      a.base fr + (j*a.z.S+a.res i)*stride a.x.n := rfl
  unfold tickArgs probeBody
  light_call (read w.core C (by omega) hi hj (h _ _ hj hr hk)) using ptr,slot with _ _ ⟨rfl,rfl⟩
  exact ⟨rfl,h,SameOn.refl⟩

include C hp hi hj w in
theorem scan_spec' (hd : d < lim.depth) (hv : a.acc false i j = 0)
    (ht : a.part i j (test a.p) ≠ 0) :
    Ends lim P d Probe.scan ⟨frame (a.afterProbe fr i j false),μ⟩
      (24*a.z.W*a.bill false i j+80) fun σ =>
      σ.loc 0 = a.acc false i (j+1) ∧ σ.mem = μ := by
  have hw := C.space_le
  have := C.full
  unfold budget at this
  have := C.wn
  have hstart : a.start j ≤ a.x.n := (Nat.le_div_iff_mul_le a.z.w_pos).mp (Nat.le_of_lt_succ hj)
  have hl : a.start j + a.len j ≤ a.x.n := by unfold len; omega
  have ha : a.row i < a.x.n := Nat.div_lt_of_lt_mul' hi
  have hc : a.col i < a.x.n := Nat.mod_lt _ C.pos
  have ⟨one,hit⟩ := a.acc_scan hj hv ht
  have hb : 24*a.len j ≤ 24*a.z.W*a.bill false i j :=
    (Nat.mul_le_mul_left 24 (min_le_left ..)).trans (Nat.le_mul_of_pos_right _ one)
  light_facts hp
  have hwts : Weights lim μ a.x.ab a.x.bc a.x.ac a.x.n a.x.U a.x.AB a.x.BC a.x.AC :=
    ⟨hw, by omega, ⟨hp.lenAB,hp.segAB,hp.leAB,by omega⟩, ⟨hp.lenBC,hp.segBC,hp.leBC,by omega⟩,
      ⟨hp.lenAC,hp.segAC,hp.leAC,by omega⟩⟩
  have hm := scan_meets w.scan hwts ha hc hl (d := d+1)
  rw [hit] at hm
  unfold afterProbe tickArgs
  have hs : j*a.z.W = a.start j := rfl
  light_set (a.start j) using start
  light_if h h : a.x.n < a.start j + a.z.W
  · have he : a.len j = a.x.n - a.start j := by unfold len; omega
    light_set (a.len j) using he
    light_call hm using tScan with _ _ ⟨rfl,rfl⟩
    simp
  · have he : a.len j = a.z.W := by unfold len; omega
    light_set (a.len j) using he
    light_call hm using tScan with _ _ ⟨rfl,rfl⟩
    simp

def tickTime (a : Grid) (count : Bool) (i j : ℕ) :=
  a.z.probe a.x.n + 150 + 24*a.z.W*a.bill count i j

include w C hi hj hp h in
theorem tick_meets (hd : d+2*a.z.k+3 ≤ lim.depth) (count : Bool) :
    Meets lim P Sub.group d (a.tickArgs fr i j count) μ (a.tickTime count i j) fun r ν =>
      r = a.acc count i (j+1) ∧ C.Full ν ∧ Kept μ ν (a.x0 fr) := by
  have := C.cap
  refine .of_body w.tick ?_
  unfold tickTime tickBody
  light_piece (probe_spec w C hi hj h hd count) with ⟨_,ν⟩ ⟨hl,hν,hk⟩
  subst_vars
  unfold afterProbe tickArgs
  light_if hc hc : count = true using bit
  · subst count
    have ha : a.acc true i (j+1) = a.acc true i j + a.part i j (test a.p) := by
      simp [acc, pref_succ _ hj]
    have := a.acc_le true i (j+1)
    light_set (a.acc true i (j+1))
    exact ⟨rfl,hν,hk⟩
  · obtain rfl : count = false := by simp_all
    light_if hv hv : a.acc false i j = 0
    · light_if hm hm : a.part i j (test a.p) = 0
      · light_set (a.acc false i j)
        exact ⟨Int.ofNat_inj.mpr (a.acc_miss i j hj (.inr hm)),hν,hk⟩
      · have hpr := hp.keep (μ' := ν) fun u hu => hk _ (by unfold x0; omega)
        have hs := scan_spec' w C hi hj hpr (by omega : d < lim.depth) hv hm
        light_piece hs using tickArgs with σ ⟨hr,he⟩
        light_skip
        exact ⟨hr, he.symm ▸ hν, he.symm ▸ hk⟩
    · light_set (a.acc false i j)
      exact ⟨Int.ofNat_inj.mpr (a.acc_miss i j hj (.inl hv)),hν,hk⟩
end ImprovedExponents.Batch.Grid
