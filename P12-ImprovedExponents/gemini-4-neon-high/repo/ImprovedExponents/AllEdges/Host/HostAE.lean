module

public import ImprovedExponents.AllEdges.Host.LoopAE
public import ImprovedExponents.AllEdges.Host.BruteAE
public import ImprovedExponents.HostMid.Defs
public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.Time

@[expose] public section

namespace ImprovedExponents.AllEdges

open Light Light.Sec3 ThreeSumApsp ThreeSumApsp.Spec HostMid

open Et17 in
def et17TablesAE (ν : Et17Nums) (pLoopAE : ℕ) : Stmt :=
  .call ν.pDbl [v Free, v ThePrime, v Bits] Small ;;
  .call ν.pResidues [v AdrAB, v ResAB, v SizeSq, v Free, v Bits] Small ;;
  .call ν.pResidues [v AdrBC, v ResBC, v SizeSq, v Free, v Bits] Small ;;
  .call ν.pResidues [v AdrAC, v ResAC, v SizeSq, v Free, v Bits] Small ;;
  .call ν.pClasses [v ResAB, v Size, v ThePrime, v Cls, v Cur, v Rows, v Cols] Small ;;
  .call ν.pChunks [v Cls, v ThePrime, v Cap, v TabR, v TabL, v TabW] NumChunks ;;
  .set NumInst (v NumPieces *' v NumChunks) ;;
  .call pLoopAE [v Size, v ParD, v ThePrime, v PieceLen, v NumChunks, v NumInst, v AdrAB, v AdrBC,
    v AdrAC, v ResAC, v ResBC, v Rows, v Cols, v TabR, v TabL, v TabW, v MatX, v MatY, v AdrOut,
    v SolverFree +' v SizeSq] 0

open Et17 in
def aeCoreBody (ν : Et17Nums) (pBruteAE pLoopAE : ℕ) : Stmt :=
  et17Params ν ;;
  .ite (v Small =' k 1)
    (.call pBruteAE [v Size, v Bound, v AdrAB, v AdrBC, v AdrAC, v Free] 0)
    (et17Sizes' ν ;; et17TablesAE ν pLoopAE)

def aeTopBody (pCore pCopy : ℕ) : Stmt :=
  .call pCore [v 0, v 1, v 2, v 3, v 4, v 6] 7 ;;
  .call pCopy [v 7, v 5, v 0 *' v 0] 7

noncomputable def hostLoopBoundAE (Tn : List ℕ → ℕ) (n U D g : ℕ) : ℕ :=
  4 * n * g *
      (tWrites n D (pieceSizeNat D g) + supTime Tn n (midSize D g) (queryCapNat n D)
        + tAnswersAE (queryCapNat n D))
    + tScanCallAE (pieceSizeNat D g) * (falsePositiveBound n U D + n * n) + fillTime (n * n) + 40

noncomputable def hostMainAE (Tn : List ℕ → ℕ) (n U D g : ℕ) : ℕ :=
  chooseTime n U D + tQueryCapNat n D + tCeilDiv (Nat.sqrt D) g + tCeilDiv n (pieceSizeNat D g)
    + tBitLen U + tDblTable (bitLen U) + 3 * tResidues (n * n) (bitLen U) + tClasses n (Nat.sqrt D)
    + tChunks (Nat.sqrt D) (4 * n * g) + hostLoopBoundAE Tn n U D g + 300

noncomputable def hostCoreTime (Dfun Gfun tD tG : ℕ → ℕ) (Tn : List ℕ → ℕ) (n U : ℕ) : ℕ :=
  hostSetup tD tG n (Dfun n) +
    if SmallCase n (Dfun n) (Gfun (Dfun n)) then tBruteAE n + 20
    else hostMainAE Tn n U (Dfun n) (Gfun (Dfun n))

noncomputable def hostTimeAE (Dfun Gfun tD tG : ℕ → ℕ) (Tn : List ℕ → ℕ) (n U : ℕ) : ℕ :=
  hostCoreTime Dfun Gfun tD tG Tn n U + copyTime (n * n) + 20

def hostNeedCoreAt (a b : ℕ) (need : List ℕ → Need) (n U D g : ℕ) : Need :=
  ⟨(hostNeedAt' a b need n U D g).word, (hostNeedAt' a b need n U D g).cells + n * n,
    (hostNeedAt' a b need n U D g).depth⟩

def hostNeedCore (Dfun Gfun wD wG : ℕ → ℕ) (need : List ℕ → Need) (n U : ℕ) : Need :=
  hostNeedCoreAt (wD n) (wG (Dfun n)) need n U (Dfun n) (Gfun (Dfun n))

def hostNeedAE (Dfun Gfun wD wG : ℕ → ℕ) (need : List ℕ → Need) (n U : ℕ) : Need :=
  ⟨(hostNeedCore Dfun Gfun wD wG need n U).word, (hostNeedCore Dfun Gfun wD wG need n U).cells,
    (hostNeedCore Dfun Gfun wD wG need n U).depth + 1⟩

def hostRunTimeAE (Tn : List ℕ → ℕ) (X : HostData) (U : ℕ) : ℕ :=
  tDblTable (bitLen U) + 3 * tResidues (X.n * X.n) (bitLen U) + tClasses X.n X.p
    + tChunks X.p X.chunkCount + tHostLoopAE Tn X + 80

structure AeCtx (P₀ R : Program) (ν : Et17Nums) (pScanPairsAE pFill pBruteAE pLoopAE : ℕ)
    (Tn : List ℕ → ℕ) (need : List ℕ → Need) (Dfun Gfun tD tG wD wG : ℕ → ℕ) : Prop where
  base : Et17Ctx P₀ R ν Tn need Dfun Gfun tD tG wD wG
  scanPairsAE : (P₀ ++ R)[pScanPairsAE]? = some (scanPairsAEBody ν.pScan)
  fill : (P₀ ++ R)[pFill]? = some fillBody
  bruteAE : (P₀ ++ R)[pBruteAE]? = some (bruteAEBody ν.pScan)
  loopAE : (P₀ ++ R)[pLoopAE]? =
    some (hostLoopAEBody ν.pS ν.pWriteX ν.pWriteY pScanPairsAE pFill)

open Et17 in
theorem et17TablesAE_spec {P₀ R : Program} {ν : Et17Nums} {pScanPairsAE pFill pBruteAE pLoopAE : ℕ}
    {Tn : List ℕ → ℕ} {need : List ℕ → Need} {Dfun Gfun tD tG wD wG : ℕ → ℕ} {lim : Limits} {d : ℕ}
    (C : AeCtx P₀ R ν pScanPairsAE pFill pBruteAE pLoopAE Tn need Dfun Gfun tD tG wD wG)
    (x : TriInst) (μ : ℕ → ℤ) (fr D g a b : ℕ) (hpre : x.Pre μ fr)
    (hbig : BigCase x.n D g) (hok : (hostNeedCoreAt a b need x.n x.U D g).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (et17TablesAE ν pLoopAE) ⟨frame (et17LocB' x fr D g), μ⟩
      (hostRunTimeAE Tn (hostData' x D g) x.U)
      fun σ' => ∃ flg : ℕ, fr ≤ flg ∧ flg + x.n * x.n ≤ lim.space ∧ σ'.loc 0 = flg ∧
        Seg σ'.mem flg (aeFlags x.n x.AB x.BC x.AC) ∧ Kept μ σ'.mem fr := by
  have hok' : (hostNeedAt' a b need x.n x.U D g).Ok lim fr d :=
    hok.mono le_rfl (by simp only [hostNeedCoreAt]; omega) (by simp only [hostNeedCoreAt]; omega)
  have hr := ready_of' hpre hbig hok'
  have hv := hostData'_valid hpre hbig
  have hdepth := hok.depth; have hcells := hok.cells
  simp only [hostNeedCoreAt, hostNeedAt'] at hdepth hcells
  have hlim : HostLim lim (d + 1) (hostData' x D g) x.U
      { hostAddr x (hostData' x D g) fr with
        fr := aFr (hostData' x D g) x.U fr + (hostData' x D g).n * (hostData' x D g).n }
      need := by
    have h := hostLim_of_ok' hbig hok'
    have hfr := aFr_le' (x := x) (g := g) hbig.sixteen_le fr
    refine { h with
      fr := by change aFr (hostData' x D g) x.U fr + x.n * x.n < _; omega
      depth := by omega
      solver := fun t ht => ?_ }
    have hs := h.solver t ht
    have hwc : (hostData' x D g).w t ≤ queryCapNat x.n D := (hostData' x D g).w_le_cap ht
    have hscells : (need [(hostData' x D g).n, (hostData' x D g).D, (hostData' x D g).w t]).cells ≤
        (supNeed need x.n (midSize D g) (queryCapNat x.n D)).cells :=
      Finset.le_sup (f := fun v => (need [x.n, midSize D g, v]).cells) (Finset.mem_range.2 (by omega))
    exact ⟨hs.word, by change aFr (hostData' x D g) x.U fr + x.n * x.n + _ ≤ _; omega, hs.space, hs.depth⟩
  unfold et17LocB'
  generalize hX : hostData' x D g = X at hr hlim hv ⊢
  have hn : X.n = x.n := by rw [← hX]; rfl
  have hplaces := host_places X x.U fr
  unfold et17TablesAE hostRunTimeAE
  refine resid_then C.base.hDbl C.base.hResid C.base.hResidues hr (fun r₁ μ₁ hresid => ?_) (by omega)
  refine classes_then C.base.hClasses C.base.hChunks hr hv.cap_pos hresid.rab
    (fun r₂ μ₂ hclass => ?_) (by omega)
  have hcount := hlim.count
  have hm : (X.m : ℤ) = (X.h : ℤ) * X.chunkCount := by rw [HostData.m]; push_cast; rfl
  have hpos : (0 : ℤ) ≤ (X.h : ℤ) * X.chunkCount := by positivity
  light_set (X.m : ℕ) using hm
  have hlay := hostLay_of hr (hr.chunkCount_le hv.cap_pos)
  have hfrS : aFr X x.U fr + X.n * X.n < lim.space := hlim.fr
  have hsw := hlim.space
  have hfrW : (aFr X x.U fr : ℤ) + (X.n : ℤ) * (X.n : ℤ) ≤ lim.word := by
    have : ((aFr X x.U fr + X.n * X.n : ℕ) : ℤ) ≤ lim.word := by
      exact_mod_cast (Nat.cast_lt.2 hfrS).le.trans hsw
    push_cast at this; exact this
  have hlay' : HostLay X { hostAddr x X fr with fr := aFr X x.U fr + X.n * X.n } :=
    { hlay with
      ofr := fun t ht => by
        have := hlay.ofr t ht
        change (hostAddr x X fr).out + X.w t ≤ (hostAddr x X fr).fr + X.n * X.n; omega }
  have hargs : ((aFr X x.U fr + X.n * X.n : ℕ) : ℤ) = (aFr X x.U fr : ℤ) + ((X.n * X.n : ℕ) : ℤ) := by
    push_cast; rfl
  light_call (Meets.of_body (Q := fun r μ' => r = aFr X x.U fr ∧
      Seg μ' (aFr X x.U fr) (aeFlags X.n X.AB X.BC X.AC) ∧ Kept μ₂ μ' (hostAddr x X fr).x)
    C.loopAE (hostLoopAE_spec (A := { hostAddr x X fr with fr := aFr X x.U fr + X.n * X.n })
      C.base.loop C.scanPairsAE C.fill ⟨hv, hr.leAB, hr.leBC, hr.leAC⟩
      { hostMem_of hr hresid hclass with } hlay' hlim rfl (by change aX X x.U fr ≤ _; omega) hlay.ofr))
    using hostLoopArgs, hostAddr, hargs with r μ₃ ⟨rfl, hflags, hkept⟩
  refine ⟨aFr X x.U fr, by omega, by rw [← hn]; omega, rfl, ?_, fun c hc => ?_⟩
  · have hAB : X.AB = x.AB := by rw [← hX]; rfl
    have hBC : X.BC = x.BC := by rw [← hX]; rfl
    have hAC : X.AC = x.AC := by rw [← hX]; rfl
    rwa [hn, hAB, hBC, hAC] at hflags
  · exact (hkept c (by change c < aX X x.U fr; omega)).trans
      ((hclass.same c (Or.inl (by omega))).trans (hresid.same c (Or.inl hc)))

theorem hostRunTimeAE_le {x : TriInst} {μ : ℕ → ℤ} {fr D g : ℕ}
    (hpre : x.Pre μ fr) (hbig : BigCase x.n D g) (Tn : List ℕ → ℕ) :
    hostRunTimeAE Tn (hostData' x D g) x.U
      ≤ tDblTable (bitLen x.U) + 3 * tResidues (x.n * x.n) (bitLen x.U)
        + tClasses x.n (Nat.sqrt D) + tChunks (Nat.sqrt D) (4 * x.n * g)
        + hostLoopBoundAE Tn x.n x.U D g + 80 := by
  have hv := hostData'_valid hpre hbig
  have hprime : (hostData' x D g).p ≤ Nat.sqrt D := chosenPrime_le_sqrt x.AB x.BC x.AC hbig.sixteen_le
  have hchunks := (chunkCount_le_m hv).trans (hostData_m_le hbig)
  have hloop : tHostLoopAE Tn (hostData' x D g) ≤ hostLoopBoundAE Tn x.n x.U D g := by
    refine Nat.add_le_add_right (Nat.add_le_add_right (sum_le_mul_add (fun t ht => ?_)
      (hostData_m_le hbig) (((hostData' x D g).sum_execsAE_le hv).trans
        (Nat.add_le_add_right ((HostData.sum_fails_le hv).trans (F_le_falsePositiveBound hpre hbig)) _))) _) _
    have hlen : (hostData' x D g).len t ≤ pieceSizeNat D g := Nat.min_le_left _ _
    have hwrites := tWrites_le x.n (midSize_le D g) hlen
    have hwc : (hostData' x D g).w t ≤ queryCapNat x.n D := (hostData' x D g).w_le_cap ht
    have hsolver : Tn [x.n, midSize D g, (hostData' x D g).w t] ≤ supTime Tn x.n (midSize D g) (queryCapNat x.n D) :=
      Finset.le_sup (f := fun w => Tn [x.n, midSize D g, w]) (Finset.mem_range.2 (by omega))
    have hanswers : tAnswersAE ((hostData' x D g).w t) ≤ tAnswersAE (queryCapNat x.n D) := by
      unfold tAnswersAE; gcongr
    have hscans : tScanCallAE ((hostData' x D g).len t) * (hostData' x D g).execsAE t ≤
        tScanCallAE (pieceSizeNat D g) * (hostData' x D g).execsAE t := by
      unfold tScanCallAE tScan; gcongr
    unfold tScanPairsAE; change tWrites x.n (midSize D g) _ + Tn [x.n, midSize D g, _] + _ ≤ _; omega
  have hn : (hostData' x D g).n = x.n := rfl
  unfold hostRunTimeAE tClasses tChunks; rw [hn]; omega

end ImprovedExponents.AllEdges
