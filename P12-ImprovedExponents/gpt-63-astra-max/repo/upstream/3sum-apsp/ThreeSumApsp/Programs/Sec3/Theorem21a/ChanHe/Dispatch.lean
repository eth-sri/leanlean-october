module
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Gather
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Time

@[expose] public section
namespace Light.Sec3.ChanHe
open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

namespace Walk
numbered_from 11 S1 S2 S3

/-- The innermost call: materialize the three sets, then run the recursion. -/
def dispatch (g z : ℕ) : Stmt :=
  .call g [0,N,X,V,Out,P,A] S1 ;;
  .call g [0,N,X,V,Out +' N,P,B] S2 ;;
  .call g [0,N,X,V,Out +' 2 *' N,P,C] S3 ;;
  .call z [F,Out,S1,Out +' N,S2,Out +' 2 *' N,S3,Ctx,Out +' 3 *' N] Yes
end Walk

theorem calls_le Q Λ f A B C :
    treeCalls Q Λ f A B C ≤ 2 * 3 ^ f := by
  have := treeCalls_le Q Λ f A B C
  have := length_nodes_le Q Λ f A B C
  omega

set_option maxHeartbeats 1500000 in
theorem dispatch_spec {lim} {P} {μ} {T} {r}
    {g z q d n x V out cx pr cnt m} {X}
    (h : P[q]? = some (Walk.dispatch g z)) (hG : GatherSpec lim P g) (hZ : NodesSpec lim P z T r)
    (hm : m = mPar n V) (hn : 1 ≤ n) (hv : 1 ≤ V) (hl : X.length = n) (hb : AbsLe X V)
    (hs : Seg μ x X) (hx : x+n ≤ cx) (hc : cx+6 ≤ pr)
    (hEnv : Env.Ok μ ⟨out,n,V,m,#(Nat.primesLE m),pr,cnt⟩) (hp : pr + m ≤ cnt)
    (hCtx : CtxAt μ cx V m (Lam V) #(Nat.primesLE m) pr cnt)
    (hok : (nodesNeed r n V m (fuel n)).Ok lim (out+3*n) (d+1))
    (he : out + 3*n + 2*V + 1 ≤ lim.space) (hw : ((n * colors n + colors n : ℕ) : ℤ) ≤ lim.word)
    p c b a (h₀ : p < colors n) (h₁ : c < p) (h₂ : b < c) (h₃ : a < b) :
    Ask lim P μ d n x V out cx (fuel n) q a b c p (askTime T n V) (Query X n p a b c) := by
  intro ν hν
  have hspace := hok.space
  have hd := hok.depth
  have hc' : cnt + m*m ≤ out := hEnv.belowCnt
  let S u := bucket X n p u n
  have hsize (u) : #(bucket X n p u n) ≤ n := bucket_card ..
  have hbd (u) := bucket_bdd hl hb p u
  refine Meets.of_body h ?_
  unfold Walk.dispatch askTime
  light_call (hG (d+1) n x V out p a X ν hl hb hs.keep (by omega) (by omega) hspace (by omega) h₀ hw)
    with _ α ⟨rfl,sA,kA⟩
  light_call (hG (d+1) n x V (out+n) p b X α hl hb hs.keep (by omega) (by omega) hspace (by omega) h₀ hw)
    with _ β ⟨rfl,sB,kB⟩
  light_call (hG (d+1) n x V (out+2*n) p c X β hl hb hs.keep (by omega) (by omega) hspace h₁ h₀ hw)
    with _ γ ⟨rfl,sC,kC⟩
  have kept : Kept μ γ out := by light_keep
  have env := (hEnv.kept kept).push (len := 3*n) (μ' := γ) .refl
  let slot u i : Slot := ⟨i,#(S u),S u⟩
  let y : NodeArgs := ⟨⟨out+3*n,n,V,m,#(Nat.primesLE m),pr,cnt⟩,
    slot a out, slot b (out+n), slot c (out+2*n)⟩
  have hQ : 0 < #(Nat.primesLE m) := by
    rw [hm]
    exact lt_of_lt_of_le (by unfold wPar Lam; positivity) (wPar_le_card_primesLE ..)
  have pre : NodesPre lim r γ y (Lam V) cx (fuel n) (d+1) := by
    have := Nat.card_primesLE_le m
    have := hsize a
    have := hsize b
    have := hsize c
    refine ⟨⟨env, ⟨(sA.kept (by omega) kB).kept (by omega) kC,hsize a,hbd a,?_,?_⟩,
      ⟨sB.kept (by omega) kC,hsize b,hbd b,?_,?_⟩,⟨sC,hsize c,hbd c,?_,?_⟩⟩,
      hCtx.kept (by omega) kept,?_,?_,hv,?_,rfl,card_pos.mp hQ,hok⟩ <;>
      dsimp [y,slot,S] <;> omega
  have ht : y.calls (Lam V) (fuel n) ≤ callsB n := calls_le ..
  have yes : Query X n p a b c ↔ y.Yes (Lam V) (fuel n) := by
    dsimp [y, NodeArgs.Yes]
    rw [hm]
    exact reduction_correct_oneArray hn ⟨hsize a,hsize b,hsize c,hbd a,hbd b,hbd c⟩
  rw [← hm]
  refine Ends.callTo ((hZ _ _ _ _ _ _ pre).mono_time (Nat.mul_le_mul_right _ ht)) ?_
    (by light_side [y,slot,S]) (hT := by light_time [tNodes,y])
  rintro _ ρ ⟨rfl,hk⟩
  dsimp [y] at hk
  exact ⟨flag_congr yes.symm, by light_keep⟩

end Light.Sec3.ChanHe
