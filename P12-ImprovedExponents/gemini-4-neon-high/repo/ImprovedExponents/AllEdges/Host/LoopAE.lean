module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.Loop
public import ThreeSumApsp.Lang.Lib.Copy
public import ImprovedExponents.AllEdges.Host.ScanPairsAE
public import ImprovedExponents.AllEdges.Host.Flags

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec HostLocal

def hostLoopAEBody (pS pWriteX pWriteY pScanPairsAE pFill : ℕ) : Stmt :=
  .set Inst (k 0) ;; .set ChunkNo (k 0) ;; .set PieceStart (k 0) ;;
  .set Found (v SolverFree -' (v Size *' v Size)) ;;
  .call pFill [v Found, v Size *' v Size, k 0] Unused ;;
  .while (v Inst <' v NumInst)
    (hostParams ;;
     .call pWriteX [v MatX, v ResAC, v Size, v ParD, v ThePrime, v PieceStart, v Len, v Residue]
       Unused ;;
     .call pWriteY [v MatY, v ResBC, v Size, v ParD, v ThePrime, v PieceStart, v Len] Unused ;;
     .call pS [v Size, v ParD, v NumPairs, k 1, v MatX, v MatY, v Rows +' v Start, v Cols +' v Start,
       v AdrOut, v SolverFree] Unused ;;
     .call pScanPairsAE [v AdrOut, v Rows +' v Start, v Cols +' v Start, v NumPairs, v Found, v AdrAB,
       v AdrBC, v AdrAC, v Size, v PieceStart, v Len] Unused ;;
     hostNext) ;;
  .set 0 (v Found)

def tHostLoopAE (Tn : List ℕ → ℕ) (X : HostData) : ℕ :=
  (∑ t ∈ Finset.range X.m, (tWrites X.n X.D (X.len t) + Tn [X.n, X.D, X.w t] +
    tScanPairsAE (X.w t) (X.len t) (X.execsAE t))) + fillTime (X.n * X.n) + 40

theorem hostLoopAE_spec {lim : Limits} {d : ℕ}
    {P₀ R : Program} {pS pWriteX pWriteY pScanPairs pScan pScanPairsAE pFill : ℕ}
    {Tn : List ℕ → ℕ} {need : List ℕ → Need} {X : HostData} {U : ℕ} {A : HostAddr} {μ : ℕ → ℤ}
    {flg : ℕ}
    (C : HostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (hSP : (P₀ ++ R)[pScanPairsAE]? = some (scanPairsAEBody pScan))
    (hFill : (P₀ ++ R)[pFill]? = some fillBody)
    (hok : HostOk X U) (hmem : HostMem X A μ) (hlay : HostLay X A)
    (hlim : HostLim lim d X U A need)
    (hflg : flg + X.n * X.n = A.fr) (hx : A.x ≤ flg) (hout : ∀ t < X.m, A.out + X.w t ≤ flg) :
    Ends lim (P₀ ++ R) d (hostLoopAEBody pS pWriteX pWriteY pScanPairsAE pFill)
      ⟨frame (hostLoopArgs X A), μ⟩ (tHostLoopAE Tn X) fun σ' =>
      σ'.loc 0 = flg ∧ Seg σ'.mem flg (ImprovedExponents.AllEdges.aeFlags X.n X.AB X.BC X.AC) ∧
        Kept μ σ'.mem A.x := by
  have hw := hlim.space; have hfr := hlim.fr; have hdepth := hlim.depth
  let tRound : ℕ → ℕ := fun t =>
    tWriteX X.n X.D (X.len t) + tWriteY X.n X.D (X.len t) + Tn [X.n, X.D, X.w t] +
      tScanPairsAE (X.w t) (X.len t) (X.execsAE t) + 97
  let Inv : ℕ → State → Prop := fun t σ =>
    ∃ (len rho lo w res : ℤ) (μ' : ℕ → ℤ),
      σ = hostState X A t (t % X.chunkCount) (X.c0 t) flg len rho lo w res μ' ∧
      HostSetting lim d X U A need μ μ' ∧ Seg μ' flg (X.flagsAt t)
  have hT : ∑ t ∈ Finset.range X.m, (4 + tRound t)
      ≤ ∑ t ∈ Finset.range X.m, (tWrites X.n X.D (X.len t) + Tn [X.n, X.D, X.w t] +
        tScanPairsAE (X.w t) (X.len t) (X.execsAE t)) :=
    Finset.sum_le_sum fun t _ => by dsimp [tRound]; simp [tWrites]; omega
  have hflgZ : ((A.fr : ℕ) : ℤ) - (X.n : ℤ) * (X.n : ℤ) = (flg : ℕ) := by
    rw [← hflg]; push_cast; ring
  unfold hostLoopAEBody tHostLoopAE hostLoopArgs
  light_set (0 : ℕ); light_set (0 : ℕ); light_set (0 : ℕ); light_set (flg : ℕ) using hflgZ
  light_call (fill_meets (lim := lim) (d := d + 1) (x := (0 : ℤ)) hFill hw
    (by rw [hflg]; omega)) with r₀ μ₁ ⟨hzero, hsame⟩
  refine Ends.next _ (Ends.while Inv X.m tRound ?start ?round ?done)
    (by simp only [Cond.cost, Expr.cost, List.map, List.sum_cons, List.sum_nil, Nat.reduceAdd]; omega)
  case start =>
    refine ⟨0, 0, 0, 0, r₀, μ₁, ?_,
      ⟨hok, hmem, hlay, hlim, fun a ha => hsame a (Or.inl (by omega))⟩, hzero⟩
    rw [hostState]; simp only [HostData.c0, Nat.zero_div, Nat.zero_mul, Nat.cast_zero, Nat.zero_mod, setLocal]
  case round =>
    rintro t _ ht ⟨len, rho, lo, w, res, μ', rfl, S, hflags⟩
    refine ⟨⟨trivial, trivial⟩, by simpa using ht, ?_⟩
    have hplaces := S.places ht; have houtt := hout t ht; have hlen := X.length_flagsAt t
    dsimp only [tRound]
    light_piece (hostParams_spec S ht _ len rho lo w res) with _ rfl
    light_call (C.writeX_meets S ht) with r₁ μ₁ ⟨hX, hrest₁⟩
    have S₁ := S.next fun a ha => hrest₁ a (Or.inl ha)
    replace hflags := hflags.keep fun b hb => hrest₁ b (Or.inr (by rw [hlen] at hb; omega))
    light_call (C.writeY_meets S₁ ht) with r₂ μ₂ ⟨hY, hrest₂⟩
    have S₂ := S₁.next fun a ha => hrest₂ a (Or.inl (by omega))
    replace hX := hX.keep (by light_keep [X.length_matX t])
    replace hflags := hflags.keep fun b hb => hrest₂ b (Or.inr (by rw [hlen] at hb; omega))
    light_call (C.solver_meets S₂ ht hX hY) with r₃ μ₃ ⟨hans, hkept₃⟩
    have S₃ := S₂.next fun a ha => hkept₃ a (by omega)
    replace hflags := hflags.keep fun b hb => hkept₃ b (by rw [hlen] at hb; omega)
    have hcongr : ∀ i < X.w t, accOf (X.ans t) i = X.acc t i ∧
        hitOf X.n X.AB X.BC X.AC (X.WI t) (X.WJ t) (X.c0 t) (X.len t) i = X.hit t i ∧
        idxOf X.n (X.WI t) (X.WJ t) i = X.pairIdx t i :=
      fun i hi => ⟨rfl, rfl, (X.pairIdx_eq hi).symm⟩
    have hsp : Meets lim (P₀ ++ R) pScanPairsAE (d + 1)
        [(A.out : ℤ), (A.qi + X.lo t : ℕ), (A.qj + X.lo t : ℕ), X.w t, flg, A.ab, A.bc, A.ac, X.n,
          X.c0 t, X.len t] μ₃ (tScanPairsAE (X.w t) (X.len t) (X.execsAE t))
        fun _ μ₄ => Seg μ₄ flg (X.flagsAt (t + 1)) ∧ SameOutside μ₃ μ₄ flg (X.n * X.n) := by
      refine Meets.of_body hSP ((scanPairsAE_spec C.scan (S₃.weights ht) (S₃.answers ht hans)
        ⟨by omega, by omega, by omega, houtt, by omega, by omega⟩
        hlen hflags (by omega) (by omega) (S₃.ok.valid.piece_le ht)).mono
        (le_of_eq (by rw [aeExecs_congr (X.flagsAt t) hcongr]; rfl)) ?_)
      rintro _ ⟨hseg, hsame⟩
      exact ⟨by rw [HostData.flagsAt, HostData.flagsStep, ← aeStep_congr (X.flagsAt t) hcongr]; exact hseg, hsame⟩
    light_call hsp with r₄ μ₄ ⟨hflags', hsame⟩
    have S₄ := S₃.next fun a ha => hsame a (Or.inl (by omega))
    light_piece (hostNext_spec S₄ ht _ _ _ _ _ r₄) with _ rfl
    exact ⟨_, _, _, _, _, μ₄, rfl, S₄, hflags'⟩
  case done =>
    rintro _ ⟨len, rho, lo, w, res, μ', rfl, S, hflags⟩
    rw [X.flagsAt_m hok.valid] at hflags
    exact ⟨⟨trivial, trivial⟩, by simp, Ends.setTo (flg : ℕ) ⟨by simp, hflags, S.kept⟩
      (hT := by simp only [Cond.cost, Expr.cost, List.map, List.sum_cons, List.sum_nil, Nat.reduceAdd]; omega)⟩

end Light.Sec3
