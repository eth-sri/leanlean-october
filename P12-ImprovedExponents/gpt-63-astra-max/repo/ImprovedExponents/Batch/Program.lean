module
public import ImprovedExponents.Batch.Host
public import ThreeSumApsp.Lang.Lib.Copy

@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch
open ThreeSumApsp ThreeSumApsp.Spec Light Light.Sec3 AllEdges

open Grid in
def program : Program :=
  [powerBody,boundBody] ++ Power.library (Power.fixed.s true) capacity 2 ++
  Power.library (Power.fixed.s false) capacity 15 ++ [emodBody,router 11,router 12,
    markBody,cellBody,rowBody,matsBody,Build.indexBody,Probe.tickBody,buildBody,scanBody,
    Edge.body,Edge.passBody,Phase.body,Phase.selectBody,Prep.body,Host.body,copyBody,
    Host.all,Host.decision]

variable {lim : Limits} {d fr : ℕ} {μ : Memory}

theorem assembled : Machine program := by
  have banks : Banks program := by
    refine ⟨?_,rfl,rfl⟩
    intro b;cases b <;> exact ⟨⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  exact ⟨⟨⟨⟨rfl,rfl,rfl⟩,rfl,rfl,banks,rfl,rfl⟩,⟨banks,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem host {x : TriInst} (hp : x.Pre μ fr) (h : (need x.n x.U).Ok lim fr d) :
    Meets lim program Sub.host (d+1) [x.n,x.U,x.ab,x.bc,x.ac,fr] μ (pairTime x.n x.U) fun v ν =>
      Kept μ ν fr ∧ returns x fr v ν :=
  host_meets assembled rfl (room hp h) hp
    (by have := h.depth; simp [need] at this; omega)

theorem decision_spec {x : TriInst} (hp : x.Pre μ fr) (h : (need x.n x.U).Ok lim fr d) :
    Ends lim program d Host.decision ⟨frame [x.n,x.U,x.ab,x.bc,x.ac,fr],μ⟩ (time x.n x.U)
      fun σ => etTask.Post x μ fr (σ.loc 0) σ.mem := by
  have hd := h.depth
  have := (room hp h).const_le
  simp [need] at hd
  unfold time
  light_call (host hp h) with v ν ⟨hk,hv,_⟩
  light_if hz hz : v = 0
  · light_set 0
    exact ⟨(flag_of_not (mt hv.mpr (by simp [hz]))).symm,hk⟩
  · light_set 1
    exact ⟨(flag_of (hv.mp hz)).symm,hk⟩

theorem all_spec {x : AeInst} (hp : x.Pre μ fr) (h : (need x.n x.U).Ok lim fr d) :
    Ends lim program d Host.all ⟨frame [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr],μ⟩ (time x.n x.U)
      fun σ => aeTask.Post x μ fr (σ.loc 0) σ.mem := by
  have hd := h.depth
  have hs := h.cells
  have hw := h.space
  have hout := hp.belowOut
  simp [need,budget] at hd hs
  have core := host hp.tri h
  simp [AeInst.tri] at core
  unfold time
  light_call core with _ ν ⟨hk,_,seg⟩
  have hsp : fr + x.n*x.n ≤ lim.space := by omega
  have hsep : Apart fr (x.n*x.n) x.out (x.n*x.n) := Or.inr hout
  light_call (copy_meets rfl hw hsp (by omega) hsep) using copyTime with _ ν' ⟨hc,hs⟩
  refine ⟨fun i hi => ?_,fun c h => (hs c h.2).trans (hk c h.1)⟩
  exact (hc i (by simpa using hi)).trans (seg i hi)

theorem pair : SolvedIn aeTask (timeUpTo time) ∧ SolvedIn etTask (timeUpTo time) := by
  constructor
  · exact Solves.solvedIn (P := program) (p := Sub.all)
      ⟨Host.all,rfl,fun R _ _ _ _ _ hp h => (all_spec hp h).append R⟩ poly
  · exact Solves.solvedIn (P := program) (p := Sub.decision)
      ⟨Host.decision,rfl,fun R _ _ _ _ _ hp h => (decision_spec hp h).append R⟩ poly
end ImprovedExponents.Batch
