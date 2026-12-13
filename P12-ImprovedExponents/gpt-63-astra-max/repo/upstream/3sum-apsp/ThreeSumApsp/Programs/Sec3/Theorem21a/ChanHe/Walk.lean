module
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Colors

@[expose] public section
namespace Light.Sec3.ChanHe
open ThreeSumApsp

/-! The four bounded existential quantifiers of `grouped` have identical implementations.
At entry the first four indices are the bound and the three previous bounds. -/
namespace Walk
numbered_from 0 Yes A B C P N X V Out Ctx F Aux I

def body (child : ℕ) : Stmt :=
  .for I A (
    .call child [0,I,A,B,C,N,X,V,Out,Ctx,F] Aux ;;
    .ite (Aux =' 1) (Yes ≔ 1) .skip)
end Walk

def walkTime n t := colors n * (t+50) + 10

variable {lim : Limits} {P : Program} {d n x V out cx f q w a b c p t : ℕ} {μ : Memory}

def Ask lim P μ (d n x V out cx f q a b c p t : ℕ) R :=
  ∀ ν, Kept μ ν out → Meets lim P q d [0,a,b,c,p,n,x,V,out,cx,f] ν t fun r ρ =>
    r = flag R ∧ Kept ν ρ out

theorem walk_spec (h : P[w]? = some (Walk.body q)) (hd : d < lim.depth)
    (hw : ((colors n + 1 : ℕ) : ℤ) ≤ lim.word) (ha : a ≤ colors n) (R : ℕ → Prop)
    (child : ∀ i < a, Ask lim P μ (d+1) n x V out cx f q i a b c t (R i)) :
    Ask lim P μ d n x V out cx f w a b c p (walkTime n t) (∃ i < a, R i) := by
  intro ν hν
  refine Meets.of_body h ?_
  refine Ends.for (fun j σ => ∃ (z : ℤ) (ρ : Memory),
    σ = ⟨frame [flag (∃ i < j, R i),a,b,c,p,n,x,V,out,cx,f,z,j],ρ⟩ ∧ Kept ν ρ out)
    a (t+36) ?start ?round ?done (by aesop)
    (hT := by simp [walkTime]; nlinarith)
  case start => exact ⟨0,ν,by simp [flag, update_frame_setLocal],.refl⟩
  case done => aesop
  case round =>
    rintro i _ hi _ ⟨z,ρ,rfl,hk⟩
    light_call (child i hi ρ (hν.trans hk)) with _ ρ' ⟨rfl,hk'⟩
    light_if ht ht : flag (R i) = 1
    · light_set 1
      have yes : ∃ j ≤ i, R j := ⟨i,by omega,flag_eq_one_iff.mp ht⟩
      exact ⟨rfl,flag (R i),_,by simp [update_frame_setLocal, flag_of yes],hk.trans hk'⟩
    · light_skip
      have eq : (∃ j ≤ i, R j) ↔ ∃ j < i, R j := by
        rw [flag_eq_one_iff] at ht
        grind
      exact ⟨rfl,flag (R i),_,by simp [update_frame_setLocal,eq],hk.trans hk'⟩

end Light.Sec3.ChanHe
