module
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Dispatch
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Parameters

@[expose] public section
namespace Light.Sec3.ChanHe
open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

variable {lim : Limits} {P : Program}

/-- Write the constant parameters once for the entire recursion. -/
def save : Stmt :=
  .store (v 0) (v 1) ;;
  .store (v 0 +' 1) (v 2) ;;
  .store (v 0 +' 2) (v 3) ;;
  .store (v 0 +' 3) (v 4) ;;
  .store (v 0 +' 4) (v 5) ;;
  .store (v 0 +' 5) (v 6)

theorem save_spec {p d} (h : P[p]? = some save) μ (b V m Λ np pr cnt : ℕ)
    (hc : b + 6 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [b,V,m,Λ,np,pr,cnt] μ 28 fun _ ν =>
      CtxAt ν b V m Λ np pr cnt ∧ SameOutside μ ν b 6 := by
  refine Meets.of_body h ?_
  light_store b V
  light_store (b+1) m
  light_store (b+2) Λ
  light_store (b+3) np
  light_store (b+4) pr
  light_store (b+5) cnt
  exact ⟨by simp [CtxAt,seg_cons],by intro i hi; grind⟩

namespace Start
numbered_from 0 N V X B Ign L Mx LamV F Pr Count Size Out Num

def body (params primes fill store walk : ℕ) : Stmt :=
  .call params [1,N,B] Ign ;;
  L ≔ M (B +' 1) +' 1 ;;
  .call params [N,V,B] Ign ;;
  Mx ≔ M (B +' 1) ;;
  LamV ≔ M B ;;
  F ≔ M (B +' 2) ;;
  Pr ≔ B +' 6 ;;
  Count ≔ Pr +' Mx ;;
  Size ≔ Mx *' Mx ;;
  Out ≔ Count +' Size ;;
  .call primes [Mx,Pr,Count] Num ;;
  .call fill [Count,Size,0] Ign ;;
  .call store [B,V,Mx,LamV,Num,Pr,Count] Ign ;;
  .call walk [0,L,0,0,0,N,X,V,Out,B,F] N
end Start

set_option maxHeartbeats 3000000 in
theorem core_spec {T} {r}
    {params primes fi st w₀ w₁ w₂ w₃ g z q d n V x b : ℕ} {X} {μ}
    (hP : ParamsSpec lim P params) (hPr : PrimesSpec lim P primes)
    (hf : P[fi]? = some fillBody) (hst : P[st]? = some save)
    (h₀ : P[w₀]? = some (Walk.body w₁)) (h₁ : P[w₁]? = some (Walk.body w₂))
    (h₂ : P[w₂]? = some (Walk.body w₃)) (h₃ : P[w₃]? = some (Walk.body q))
    (hq : P[q]? = some (Walk.dispatch g z)) (hG : GatherSpec lim P g) (hZ : NodesSpec lim P z T r)
    (hn : 1 ≤ n) (hv : 1 ≤ V) (hl : X.length = n) (hb : AbsLe X V) (hs : Seg μ x X)
    (hx : x+n ≤ b) (hok : (coreNeed r n V).Ok lim b d) :
    Ends lim P d (Start.body params primes fi st w₀) ⟨frame [n,V,x,b],μ⟩ (coreTime T n V)
      fun σ => σ.loc 0 = flag (ThreeSum (vecOf n X)) ∧ Kept μ σ.mem b := by
  let m := mPar n V
  have em : m = mPar n V := rfl
  have e₀ : colors n = mPar 1 n + 1 := rfl
  let pr := b+6
  let cnt := pr+m
  let out := cnt+m*m
  have hw := hok.space
  have hword := hok.word
  have hd := hok.depth
  have he := hok.cells
  simp only [coreNeed,← em] at hword hd he
  have sp : out+3*n+2*V+1 ≤ lim.space := by omega
  have hN : (nodesNeed r n V m (fuel n)).Ok lim (out+3*n) (d+6) :=
    ⟨by omega,by omega,hw,by omega⟩
  unfold Start.body coreTime tSetup
  rw [← em]
  light_call (hP (d+1) 1 n b μ (by omega) hw (by grind) (by omega))
    with _ ν ⟨s,k₀⟩
  simp [seg_cons] at s
  light_set (colors n) using colors
  light_call (hP (d+1) n V b ν (by omega) hw (by grind)
    (by omega)) with _ ν' ⟨s',k₁⟩
  simp [seg_cons, Nat.add_assoc] at s'
  have e2 : ((b : ℤ)+2).toNat = b+2 := by omega
  light_set m using m
  light_set (Lam V) using s'
  light_set (fuel n) using e2
  light_set pr
  light_set cnt
  light_set (m*m)
  light_set out
  have hpn : (primesNeed m).Ok lim cnt (d+1) := by
    have : m+1 ≤ (m+1)^2 := Nat.le_self_pow (by decide) _
    refine ⟨?_,?_,hw,?_⟩ <;> simp [primesNeed] <;> omega
  light_call (hPr (d+1) cnt m pr ν' (by omega) hpn) using m with _ α ⟨rfl,sP,k₂⟩
  light_call (fill_meets (μ := α) (dst := cnt) (n := m*m) (x := 0) hf hw (by omega)) using m
    with _ β ⟨sF,k₃⟩
  light_call (save_spec hst β b V m (Lam V) #(Nat.primesLE m) pr cnt (by omega) hw)
    with _ γ ⟨ctx,k₄⟩
  have := Nat.card_primesLE_le m
  have env : Env.Ok γ ⟨out,n,V,m,#(Nat.primesLE m),pr,cnt⟩ := by
    refine ⟨⟨rfl,sP.keep ?_⟩,?_,?_,?_,?_⟩
    · simp only [List.length_map,Finset.length_sort]; light_keep
    · intro i hi
      dsimp
      have h := sF i (by simp; assumption)
      rw [k₄ _ (by omega),h,List.getElem_replicate]
    all_goals dsimp; omega
  have wl : ((colors n + 1 : ℕ) : ℤ) ≤ lim.word := by omega
  have full : Ask lim P γ (d+1) n x V out b (fuel n) w₀ (colors n) 0 0 0
      (fourTime n (askTime T n V)) (ThreeSum (vecOf n X)) := by
    rw [← grouped]
    refine walk_spec h₀ (by omega) wl le_rfl _ fun p hp =>
      walk_spec h₁ (by omega) wl hp.le _ fun c hc =>
      walk_spec h₂ (by omega) wl (by omega) _ fun a ha =>
      walk_spec h₃ (by omega) wl (by omega) _ fun i hi => ?_
    exact dispatch_spec hq hG hZ rfl hn hv hl hb hs.keep hx (by omega) env (by omega) ctx hN sp
      (by omega) p c a i hp hc ha hi
  refine Ends.callTo (full γ .refl) ?_
  rintro _ ρ ⟨rfl,hk⟩
  exact ⟨rfl,by light_keep⟩

end Light.Sec3.ChanHe
