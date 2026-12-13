module

public import ImprovedExponents.AllEdges.Host.HostAE
public import ImprovedExponents.HostMid.Defs

@[expose] public section

namespace ImprovedExponents.AllEdges

open Light Light.Sec3 ThreeSumApsp ThreeSumApsp.Spec HostMid

def aeProcs (pS pD pG o : ℕ) : Program :=
  et17Procs' pS pD pG o ++
    [scanPairsAEBody (o + 1), bruteAEBody (o + 1),
     hostLoopAEBody pS (o + 23) (o + 24) (o + 29) (o + 14),
     aeCoreBody (et17NumsAt pS pD pG o) (o + 30) (o + 31),
     aeTopBody (o + 32) (o + 34), copyBody]

theorem hostAE_of_paramProcs {Dfun Gfun tD tG wD wG : ℕ → ℕ} {procs : ℕ → Program} {i j : ℕ}
    (hD : ∀ Q R, ParamProc (Q ++ procs Q.length ++ R) (Q.length + i) Dfun tD wD)
    (hG : ∀ Q R, ParamProc (Q ++ procs Q.length ++ R) (Q.length + j) Gfun tG wG)
    (hpos : ∀ n, 1 ≤ n → 1 ≤ Dfun n)
    (hpolyD : PolyBounded fun n _ => Dfun n) (hpolyG : PolyBounded fun n _ => Gfun (Dfun n))
    (hpolyWD : PolyBounded fun n _ => wD n) (hpolyWG : PolyBounded fun n _ => wG (Dfun n)) :
    ∀ (Q : Program) (pS : ℕ) (Tn : List ℕ → ℕ) (r : List ℕ → Need), PolyNeedN r →
      SolvesN lopDetectTask Q pS Tn r →
      ∃ (R : Program) (p' : ℕ), Solves aeTask (Q ++ R) p' (hostTimeAE Dfun Gfun tD tG Tn)
        (hostNeedAE Dfun Gfun wD wG r) ∧ PolyNeed (hostNeedAE Dfun Gfun wD wG r) := by
  intro Q pS Tn need hr hs
  set P₀ := Q ++ procs Q.length; set pD := Q.length + i; set pG := Q.length + j
  have hsolves : Solves aeTask (P₀ ++ aeProcs pS pD pG P₀.length) (P₀.length + 33)
      (hostTimeAE Dfun Gfun tD tG Tn) (hostNeedAE Dfun Gfun wD wG need) := by
    refine ⟨aeTopBody (P₀.length + 32) (P₀.length + 34),
      by simpa using getElem?_append_append (P₀ := P₀) (B := aeProcs pS pD pG P₀.length) [] (i := 33) rfl,
      fun R lim d x μ fr hpre hok => ?_⟩
    dsimp only [aeTask] at hok ⊢
    rw [List.append_assoc]
    have L : ∀ {k : ℕ} {body : Stmt}, (aeProcs pS pD pG P₀.length)[k]? = some body →
        (P₀ ++ (aeProcs pS pD pG P₀.length ++ R))[P₀.length + k]? = some body :=
      fun h => getElem?_append_append R h
    have C : AeCtx P₀ (aeProcs pS pD pG P₀.length ++ R) (et17NumsAt pS pD pG P₀.length)
        (P₀.length + 29) (P₀.length + 14) (P₀.length + 30) (P₀.length + 31) Tn need Dfun Gfun
        tD tG wD wG := by
      have hbase := et17Ctx_assembled' (hs.append _) (hD Q) (hG Q) hpos
        ([scanPairsAEBody (P₀.length + 1), bruteAEBody (P₀.length + 1),
          hostLoopAEBody pS (P₀.length + 23) (P₀.length + 24) (P₀.length + 29) (P₀.length + 14),
          aeCoreBody (et17NumsAt pS pD pG P₀.length) (P₀.length + 30) (P₀.length + 31),
          aeTopBody (P₀.length + 32) (P₀.length + 34), copyBody] ++ R)
      rw [aeProcs, List.append_assoc]
      exact ⟨hbase, L (k := 29) rfl, L (k := 14) rfl, L (k := 30) rfl, L (k := 31) rfl⟩
    have hdepth := hok.depth; have hcells := hok.cells; have hw := hok.space
    simp only [hostNeedAE, hostNeedCore, hostNeedCoreAt, hostNeedAt'] at hdepth hcells
    have hok₁ : (hostNeedCore Dfun Gfun wD wG need x.n x.U).Ok lim fr (d + 1) :=
      hok.mono le_rfl le_rfl (by simp only [hostNeedAE]; omega)
    have hlay : 3 * (x.n * x.n) ≤ hostLayout x.n x.U (Dfun x.n) := by unfold hostLayout; omega
    have hout := hpre.belowOut
    have hcore : Ends lim (P₀ ++ (aeProcs pS pD pG P₀.length ++ R)) (d + 1)
        (aeCoreBody (et17NumsAt pS pD pG P₀.length) (P₀.length + 30) (P₀.length + 31))
        ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, fr], μ⟩ (hostCoreTime Dfun Gfun tD tG Tn x.n x.U)
        fun σ' => ∃ flg : ℕ, fr ≤ flg ∧ flg + x.n * x.n ≤ lim.space ∧ σ'.loc 0 = flg ∧
          Seg σ'.mem flg (aeFlags x.n x.AB x.BC x.AC) ∧ Kept μ σ'.mem fr := by
      have hok' : (hostNeed' Dfun Gfun wD wG need x.n x.U).Ok lim fr (d + 1) :=
        hok₁.mono le_rfl (by simp only [hostNeed', hostNeedCore, hostNeedCoreAt]; omega)
          (by simp only [hostNeed', hostNeedCore, hostNeedCoreAt]; omega)
      have hparams := et17Params_spec' C.base x.tri μ fr { hpre with } hok'
      dsimp only [AeInst.tri] at hparams
      have hone : (1 : ℤ) ≤ lim.word := by
        have := hok₁.word; simp only [hostNeedCore, hostNeedCoreAt, hostNeedAt', hostWord] at this; omega
      rw [← frame_append_zeros [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr] 29]
      unfold hostNeedCore at hok₁; unfold aeCoreBody hostCoreTime hostSetup
      generalize Dfun x.n = D at *; generalize Gfun D = g at *
      refine Ends.next _ (hparams.mono le_rfl ?_) (by omega); rintro _ rfl
      by_cases hs' : SmallCase x.n D g
      · rw [ite_eq_left hs']
        refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp [et17LocA, hs']) h) (by simp; omega)
        have hok'' : (hostNeedAt' (wD x.n) (wG D) need x.n x.U D g).Ok lim fr (d + 1) :=
          hok₁.mono le_rfl (by simp only [hostNeedCoreAt]; omega) (by simp only [hostNeedCoreAt]; omega)
        have hbrute : (bruteNeed x.n x.U).Ok lim fr (d + 2) :=
          hok''.mono (by simp only [bruteNeed, hostNeedAt', hostWord]; omega)
            (by simp only [bruteNeed]; omega) (by simp only [bruteNeed, hostNeedAt']; omega)
        have hc₁ := hok₁.cells; simp only [hostNeedCoreAt, hostNeedAt'] at hc₁
        exact Ends.callTo (bruteAE_meets C.bruteAE C.base.loop.scan x.tri μ fr { hpre with }
          hbrute (by dsimp only [AeInst.tri]; omega))
          (by rintro _ _ ⟨rfl, hseg, hkept⟩; exact ⟨fr, le_rfl, by omega,
            by simp [et17LocA], hseg, hkept⟩)
          (by simp [et17LocA, AeInst.tri]) (hT := by simp [AeInst.tri]; omega)
      · rw [ite_eq_right hs']
        refine Ends.iteLast (fun h => absurd h (by simp [et17LocA, hs'])) (fun _ => ?_) (by simp; omega)
        have hbig := not_smallCase_iff.1 hs'
        have htime := hostRunTimeAE_le (x := x.tri) { hpre with } hbig Tn
        have hok'' : (hostNeedAt' (wD x.n) (wG D) need x.n x.U D g).Ok lim fr (d + 1) :=
          hok₁.mono le_rfl (by simp only [hostNeedCoreAt]; omega) (by simp only [hostNeedCoreAt]; omega)
        refine Ends.next _ ((et17Sizes_spec' C.base x.tri μ fr D g _ _ { hpre with } hbig hok'').mono
          le_rfl ?_) (by unfold hostMainAE; simp [AeInst.tri]; omega)
        rintro _ ⟨μ', rfl, hk⟩
        refine (et17TablesAE_spec C x.tri μ' fr D g _ _ (TriInst.Pre.keep { hpre with } hk) hbig hok₁).mono
          (by unfold hostMainAE; simp [AeInst.tri] at htime ⊢; omega) ?_
        rintro _ ⟨flg, hfr, hsp, hres, hseg, hk'⟩
        exact ⟨flg, hfr, hsp, hres, hseg, fun a ha => (hk' a ha).trans (hk a ha)⟩
    unfold aeTopBody hostTimeAE
    light_call (Meets.of_body (Q := fun r μ' => ∃ flg : ℕ, fr ≤ flg ∧ flg + x.n * x.n ≤ lim.space ∧
        r = flg ∧ Seg μ' flg (aeFlags x.n x.AB x.BC x.AC) ∧ Kept μ μ' fr) (L (k := 32) rfl) hcore)
      with r μ₁ ⟨flg, hfr, hsp, rfl, hseg, hkept⟩
    have hn : ((x.n * x.n : ℕ) : ℤ) = (x.n : ℤ) * (x.n : ℤ) := by push_cast; rfl
    refine Ends.callTo (copy_meets (L (k := 34) rfl) hw hsp (by omega)
        (show Apart flg (x.n * x.n) x.out (x.n * x.n) from Or.inr (by omega)))
      ?_ (by light_side [hn])
    rintro _ μ₂ ⟨hcopy, hsame⟩
    refine ⟨fun k hk => ?_, fun c hc => (hsame c hc.2).trans (hkept c hc.1)⟩
    rw [length_aeFlags] at hk; change μ₂ (x.out + k) = _
    rw [hcopy k hk]; exact hseg k (by rw [length_aeFlags]; exact hk)
  rw [List.append_assoc] at hsolves
  have hpoly : PolyNeed (hostNeedAE Dfun Gfun wD wG need) := by
    have hb := hostNeed_poly' hpolyD hpolyG hpolyWD hpolyWG hr
    have hW := hb.word PolyBounded.fst PolyBounded.snd
    have hC := hb.cells PolyBounded.fst PolyBounded.snd
    have hD' := hb.depth PolyBounded.fst PolyBounded.snd
    dsimp only [hostNeed'] at hW hC hD'
    unfold hostNeedAE hostNeedCore hostNeedCoreAt
    poly_need [hW, hC, hD']
  exact ⟨_, _, hsolves, hpoly⟩

end ImprovedExponents.AllEdges
