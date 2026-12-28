module

public import PottsDiscontinuity.SixVertex.InfinityEndpointOrder
public import PottsDiscontinuity.Torus.RibbonConnectivity

/-! The seam band is one connected cycle through the bottom and top rows.
It supplies a return chain outside the seam-closed cylinder's interior. -/

@[expose] public section

namespace PottsDiscontinuity.TorusExploration
open Torus
open PottsDiscontinuity.SixVertex
variable {N M : ℕ}

/-- Precisely the indexed seam edges, with every other edge closed. -/
def seamOnlyConfig (N M : ℕ) : RCConfig N M := fun e => decide (e.2.val=0)

/-- The seam boundary vertex in column i; bottom and top alternate. -/
def seamCycleVertex (hN : Even N) (hM : Even M) (hMp : 0 < M) (i : Fin N) :
    FaceVertex N M true :=
  if checker (i,⟨0,hMp⟩) then
    faceEndpoint hN hM true (i,⟨0,hMp⟩) false
  else faceEndpoint hN hM true (i,⟨0,hMp⟩) true

lemma seamCycleVertex_reachable_prv (hN : Even N) (hM : Even M) (hMp : 0 < M) (i : Fin N) :
    (diamondOpenGraph hN hM true (seamOnlyConfig N M)).Reachable
      (seamCycleVertex hN hM hMp i) (seamCycleVertex hN hM hMp (prv i)) := by
  have hh := diamond_endpoints_reachable hN hM (seamOnlyConfig N M) (i,⟨0,hMp⟩)
    (by simp [seamOnlyConfig])
  have hpc := checker_prv_x hN i ⟨0,hMp⟩
  cases hc : checker (i,⟨0,hMp⟩)
  · have hp : checker (prv i,⟨0,hMp⟩)=true := by grind
    simpa only [seamCycleVertex,hc,hp,faceEndpoint,faceEndpointRaw,Bool.false_eq_true,ite_true,ite_false] using hh.symm
  grind [seamCycleVertex, faceEndpoint, faceEndpointRaw]

lemma seamCycleVertex_reachable (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (i j : Fin N) :
    (diamondOpenGraph hN hM true (seamOnlyConfig N M)).Reachable
      (seamCycleVertex hN hM hMp i) (seamCycleVertex hN hM hMp j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNp.ne'
  have hroot (i : Fin _) :
      (diamondOpenGraph hN hM true (seamOnlyConfig _ M)).Reachable
        (seamCycleVertex hN hM hMp i) (seamCycleVertex hN hM hMp 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hp : prv i.succ=i.castSucc := by
        grind [prv_val_of_pos]
      have hs := seamCycleVertex_reachable_prv hN hM hMp i.succ
      rw [hp] at hs
      exact hs.trans ih
  exact (hroot i).trans (hroot j).symm

lemma seamCycleVertex_eq_bottom (hN : Even N) (hM : Even M) (hMp : 0 < M)
    (u : FaceVertex N M true) (hu : u.val.2.val=0) :
    seamCycleVertex hN hM hMp u.val.1=u := by
  grind [seamCycleVertex, faceEndpoint, faceEndpointRaw]

lemma seamCycleVertex_eq_top (hN : Even N) (hM : Even M) (hMp : 0 < M)
    (u : FaceVertex N M true) (hu : u.val.2.val+1=M) :
    seamCycleVertex hN hM hMp u.val.1=u := by
  grind [Fin.ext, prv_val_zero, checker_prv_y, seamCycleVertex, faceEndpoint, faceEndpointRaw]

/-- Every top vertex can return to any bottom vertex using only seam edges. -/
theorem top_bottom_seam_reachable (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (u v : FaceVertex N M true)
    (hu : u.val.2.val=0) (hv : v.val.2.val+1=M) :
    (diamondOpenGraph hN hM true (seamOnlyConfig N M)).Reachable v u := by
  simpa  [seamCycleVertex_eq_bottom hN hM hMp u hu,
    seamCycleVertex_eq_top hN hM hMp v hv] using
      seamCycleVertex_reachable hN hM hNp hMp v.val.1 u.val.1

end PottsDiscontinuity.TorusExploration
