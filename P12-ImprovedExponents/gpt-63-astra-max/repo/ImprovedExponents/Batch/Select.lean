module
public import ImprovedExponents.Batch.Phase

/-! Find a best modulus, starting with the trivial count n³ at modulus one. -/
@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch
open ThreeSumApsp Light Light.Sec3

namespace Phase
numbered_from 12 Best MinVal I Tmp'

def selectBody :=
  Best ≔ 1 ;; MinVal ≔ N *' N *' N ;;
  .for I S (
    .call Sub.phase (args ++ [I +' 1,1]) Tmp' ;;
    .ite (MinVal <' Tmp') .skip (Best ≔ I +' 1 ;; MinVal ≔ Tmp')) ;;
  0 ≔ Best
end Phase

def Design.selectTime (z : Design) (n U : ℕ) := z.S * (z.phaseTime n U true+64) + 30

def selection (x : TriInst) (fr : ℕ) (z : Design) (p i : ℕ) (val : ℤ) (μ : Memory) : State :=
  ⟨frame (params x fr z ++ [(p:ℤ),tally x (test p),i,val]),μ⟩

variable {lim : Limits} {P : Program} {x : TriInst} {μ : Memory} {d fr : ℕ} {z : Design}

theorem select_meets (w : Driver P) (hs : P[Sub.select]? = some Phase.selectBody)
    (fit : z.Fits x.n) (r : Room lim x fr) (hd : d+2*z.k+10 ≤ lim.depth) (hp : x.Pre μ fr) :
    Meets lim P Sub.select d (params x fr z) μ (z.selectTime x.n x.U) fun v ν =>
      (∃ p : ℕ, v = p ∧ best x z.S p) ∧ Kept μ ν fr := by
  have hw := r.space_le
  have hf := r.full
  unfold budget at hf
  have hs' := z.s_pos
  have hl : z.S ≤ x.n := (Grid.Safe.mk' (a := ⟨x,z,1⟩) ⟨fit,le_rfl,hs'⟩ r).sn
  have he : x.n*x.n*x.n = x.n^3 := by ring
  have : (x.n:ℤ)*x.n*x.n = ↑(x.n^3:ℕ) := by simp [pow_succ]
  have ht : tally x (test 1) = x.n^3 := by simp [tally,test,he]
  refine .of_body hs ?_
  unfold Design.selectTime
  light_set 1 using params
  light_set (tally x (test 1)) using params,ht,pow_succ
  refine Ends.next _ (Ends.for (fun i σ => ∃ p val ν, σ = selection x fr z p i val ν ∧
    best x (max i 1) p ∧ Kept μ ν fr) z.S (z.phaseTime x.n x.U true+48)
    ?init ?round ?done ?bound (hT := le_rfl)) (by light_time)
  case init =>
    refine ⟨1,0,μ,?_,by unfold best;grind,SameOn.refl⟩
    simp only [update_frame_setLocal, selection]
    congr 1
    exact (frame_append_zeros (params x fr z ++ [(1:ℤ),tally x (test 1),0]) 1).symm
  case bound => rintro _ _ _ _ ⟨_,_,_,rfl,_⟩; light_side [selection,params]
  case round =>
    rintro i _ hi - ⟨p,val,ν,rfl,hb,hk⟩
    have C := Grid.Safe.mk' (a := ⟨x,z,i+1⟩) ⟨fit,by simp,hi⟩ r
    have h := Grid.phase_meets w C (d := d+1) (by simp; omega) (hp.keep hk) true (by simp)
    unfold Phase.args
    unfold selection params
    light_call h using params,bit with _ ν' ⟨hk',eq,_⟩
    specialize eq rfl
    subst_vars
    light_if hlt hlt : tally x (test p) < tally x (test (i+1))
    · light_skip
      refine ⟨by simp,p,tally x (test (i+1)),ν',by simp [update_frame_setLocal],?_,hk.trans hk'⟩
      unfold best at *; grind
    · light_set (i+1)
      light_set (tally x (test (i+1)))
      refine ⟨by simp,i+1,tally x (test (i+1)),ν',by simp [update_frame_setLocal],?_,hk.trans hk'⟩
      unfold best at *; grind
  case done =>
    rintro _ - ⟨p,val,ν,rfl,hb,hk⟩
    unfold selection params
    light_set p
    exact ⟨⟨p,rfl,by rwa [max_eq_left hs'] at hb⟩,hk⟩
end ImprovedExponents.Batch
