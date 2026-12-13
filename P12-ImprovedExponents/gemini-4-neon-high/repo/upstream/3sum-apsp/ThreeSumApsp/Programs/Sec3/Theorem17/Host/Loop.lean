module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.InstanceFacts
public import ThreeSumApsp.Programs.Sec3.Theorem17.Instances.WriteMatrices

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

namespace HostLocal
abbrev Size : ℕ := 0
abbrev ParD : ℕ := 1
abbrev ThePrime : ℕ := 2
abbrev PieceLen : ℕ := 3
abbrev NumChunks : ℕ := 4
abbrev NumInst : ℕ := 5
abbrev AdrAB : ℕ := 6
abbrev AdrBC : ℕ := 7
abbrev AdrAC : ℕ := 8
abbrev ResAC : ℕ := 9
abbrev ResBC : ℕ := 10
abbrev Rows : ℕ := 11
abbrev Cols : ℕ := 12
abbrev TabR : ℕ := 13
abbrev TabL : ℕ := 14
abbrev TabW : ℕ := 15
abbrev MatX : ℕ := 16
abbrev MatY : ℕ := 17
abbrev AdrOut : ℕ := 18
abbrev SolverFree : ℕ := 19
abbrev Inst : ℕ := 20
abbrev ChunkNo : ℕ := 21
abbrev PieceStart : ℕ := 22
abbrev Found : ℕ := 23
abbrev Len : ℕ := 24
abbrev Residue : ℕ := 25
abbrev Start : ℕ := 26
abbrev NumPairs : ℕ := 27
abbrev Unused : ℕ := 28
end HostLocal

open HostLocal

def hostNext : Stmt :=
  .set ChunkNo (v ChunkNo +' k 1) ;;
  .ite (v ChunkNo =' v NumChunks) (.set ChunkNo (k 0) ;; .set PieceStart (v PieceStart +' v PieceLen)) .skip ;;
  .set Inst (v Inst +' k 1)

def hostParams : Stmt :=
  .set Len (v PieceLen) ;;
  .ite (v Size -' v PieceStart <' v PieceLen) (.set Len (v Size -' v PieceStart)) .skip ;;
  .set Residue (M (v TabR +' v ChunkNo)) ;;
  .set Start (M (v TabL +' v ChunkNo)) ;;
  .set NumPairs (M (v TabW +' v ChunkNo))

def tWrites (n D len : ℕ) : ℕ := 101 + tWriteX n D len + tWriteY n D len

structure HostOk (X : HostData) (U : ℕ) : Prop where
  valid : X.Valid
  leAB : AbsLe X.AB U
  leBC : AbsLe X.BC U
  leAC : AbsLe X.AC U

structure HostAddr : Type where
  (ab bc ac rac rbc qi qj cr cl cw x y out fr : ℕ)

structure HostMem (X : HostData) (A : HostAddr) (μ : ℕ → ℤ) : Prop where
  segAB : Seg μ A.ab X.AB
  segBC : Seg μ A.bc X.BC
  segAC : Seg μ A.ac X.AC
  segRAC : SegN μ A.rac X.RAC
  segRBC : SegN μ A.rbc X.RBC
  segQI : SegN μ A.qi X.QI
  segQJ : SegN μ A.qj X.QJ
  segCR : SegN μ A.cr (X.CT.map fun c => c.residue)
  segCL : SegN μ A.cl (X.CT.map fun c => c.start)
  segCW : SegN μ A.cw (X.CT.map fun c => c.len)

structure HostLay (X : HostData) (A : HostAddr) : Prop where
  bAB : A.ab + X.n * X.n ≤ A.x
  bBC : A.bc + X.n * X.n ≤ A.x
  bAC : A.ac + X.n * X.n ≤ A.x
  bRAC : A.rac + X.n * X.n ≤ A.x
  bRBC : A.rbc + X.n * X.n ≤ A.x
  bQI : A.qi + X.n * X.n ≤ A.x
  bQJ : A.qj + X.n * X.n ≤ A.x
  bCR : A.cr + X.chunkCount ≤ A.x
  bCL : A.cl + X.chunkCount ≤ A.x
  bCW : A.cw + X.chunkCount ≤ A.x
  xy : A.x + X.n * X.D ≤ A.y
  yo : A.y + X.D * X.n ≤ A.out
  ofr : ∀ t < X.m, A.out + X.w t ≤ A.fr

structure HostLim (lim : Limits) (d : ℕ) (X : HostData) (U : ℕ) (A : HostAddr) (need : List ℕ → Need) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  fr : A.fr < lim.space
  prime : 2 * X.p < lim.space
  count : (X.m : ℤ) ≤ lim.word
  step : ((X.n + X.q : ℕ) : ℤ) ≤ lim.word
  weights : ((3 * U + 1 : ℕ) : ℤ) ≤ lim.word
  depth : d + 2 ≤ lim.depth
  solver : ∀ t < X.m, (need [X.n, X.D, X.w t]).Ok lim A.fr (d + 1)

structure HostCtx (P₀ R : Program) (pS pWriteX pWriteY pScanPairs pScan : ℕ) (Tn : List ℕ → ℕ)
    (need : List ℕ → Need) : Prop where
  sol : SolvesN lopDetectTask P₀ pS Tn need
  writeX : (P₀ ++ R)[pWriteX]? = some writeXBody
  writeY : (P₀ ++ R)[pWriteY]? = some writeYBody
  scan : (P₀ ++ R)[pScan]? = some scanBody

def hostLoopArgs (X : HostData) (A : HostAddr) : List ℤ :=
  [X.n, X.D, X.p, X.q, X.chunkCount, X.m, A.ab, A.bc, A.ac, A.rac, A.rbc, A.qi, A.qj, A.cr, A.cl,
    A.cw, A.x, A.y, A.out, A.fr]

structure HostSetting (lim : Limits) (d : ℕ) (X : HostData) (U : ℕ) (A : HostAddr)
    (need : List ℕ → Need) (μ μ' : ℕ → ℤ) : Prop where
  ok : HostOk X U
  mem : HostMem X A μ
  lay : HostLay X A
  fits : HostLim lim d X U A need
  kept : Kept μ μ' A.x

namespace HostSetting

variable {X : HostData} {U : ℕ} {A : HostAddr} {need : List ℕ → Need} {μ μ' μ'' : ℕ → ℤ} {t : ℕ}

theorem places (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) :
    A.ab + X.n * X.n ≤ A.x ∧ A.bc + X.n * X.n ≤ A.x ∧ A.ac + X.n * X.n ≤ A.x ∧
      A.rac + X.n * X.n ≤ A.x ∧ A.rbc + X.n * X.n ≤ A.x ∧ A.qi + X.n * X.n ≤ A.x ∧
      A.qj + X.n * X.n ≤ A.x ∧ A.cr + X.chunkCount ≤ A.x ∧ A.cl + X.chunkCount ≤ A.x ∧
      A.cw + X.chunkCount ≤ A.x ∧ A.x + X.n * X.D ≤ A.y ∧ A.y + X.D * X.n ≤ A.out ∧
      A.out + X.w t ≤ A.fr ∧ (lim.space : ℤ) ≤ lim.word ∧ A.fr < lim.space ∧ 2 * X.p < lim.space ∧
      (X.m : ℤ) ≤ lim.word ∧ ((X.n + X.q : ℕ) : ℤ) ≤ lim.word ∧ d + 2 ≤ lim.depth ∧
      X.c0 t + X.len t ≤ X.n ∧ X.lo t + X.w t ≤ X.n * X.n ∧ t % X.chunkCount < X.chunkCount :=
  ⟨S.lay.bAB, S.lay.bBC, S.lay.bAC, S.lay.bRAC, S.lay.bRBC, S.lay.bQI, S.lay.bQJ, S.lay.bCR,
    S.lay.bCL, S.lay.bCW, S.lay.xy, S.lay.yo, S.lay.ofr t ht, S.fits.space, S.fits.fr, S.fits.prime,
    S.fits.count, S.fits.step, S.fits.depth, S.ok.valid.piece_le ht, S.ok.valid.lo_add_le ht,
    HostData.mod_chunkCount_lt ht⟩

theorem next (S : HostSetting lim d X U A need μ μ') (h : ∀ a < A.x, μ'' a = μ' a) :
    HostSetting lim d X U A need μ μ'' := { S with kept := fun a ha => (h a ha).trans (S.kept a ha) }

theorem mem' (S : HostSetting lim d X U A need μ μ') : HostMem X A μ' := by
  light_facts S S.lay S.ok.valid
  have : X.RAC.length = X.n * X.n := by simp [HostData.RAC, residList, S.ok.valid.lenAC]
  have : X.RBC.length = X.n * X.n := by simp [HostData.RBC, residList, S.ok.valid.lenBC]
  have := S.ok.valid.length_QI; have := S.ok.valid.length_QJ; have : X.CT.length = X.chunkCount := rfl
  have h := S.mem
  exact ⟨h.segAB.keep, h.segBC.keep, h.segAC.keep, h.segRAC.keep, h.segRBC.keep, h.segQI.keep,
    h.segQJ.keep, h.segCR.keep, h.segCL.keep, h.segCW.keep⟩

def inst (X : HostData) (A : HostAddr) (t : ℕ) : ThinInst :=
  ⟨X.n, X.D, X.w t, 1, A.x, A.y, A.qi + X.lo t, A.qj + X.lo t, A.out, X.matX t, X.matY t, X.WI t, X.WJ t⟩

theorem weights (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) :
    Weights lim μ' A.ab A.bc A.ac X.n U X.AB X.BC X.AC := by
  have := S.places ht; have hm := S.mem'; have hv := S.ok.valid
  exact ⟨S.fits.space, by exact_mod_cast S.fits.weights, { len := hv.lenAB, seg := hm.segAB, bound := S.ok.leAB },
    { len := hv.lenBC, seg := hm.segBC, bound := S.ok.leBC }, { len := hv.lenAC, seg := hm.segAC, bound := S.ok.leAC }⟩

theorem answers (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) (hans : Seg μ' A.out (X.ans t)) :
    Answers lim μ' A.out (A.qi + X.lo t) (A.qj + X.lo t) (X.w t) X.n (X.ans t) (X.WI t) (X.WJ t) := by
  have := S.places ht; have hv := S.ok.valid
  exact ⟨{ len := by simp [HostData.ans, thinOut, hv.length_WI ht, hv.length_WJ ht], seg := hans },
    { len := hv.length_WI ht, seg := SegN.drop_take S.mem'.segQI _ _, lt := fun _ => HostData.lt_of_mem_WI },
    { len := hv.length_WJ ht, seg := SegN.drop_take S.mem'.segQJ _ _, lt := fun _ => HostData.lt_of_mem_WJ }, by omega⟩

end HostSetting

variable {P₀ R : Program} {pS pWriteX pWriteY pScanPairs pScan : ℕ} {Tn : List ℕ → ℕ}
  {need : List ℕ → Need} {X : HostData} {U : ℕ} {A : HostAddr} {μ μ' : ℕ → ℤ} {t : ℕ}

abbrev hostState (X : HostData) (A : HostAddr) (t ch c0 : ℕ) (fnd len rho lo w res : ℤ) (μ' : ℕ → ℤ) : State :=
  ⟨frame [X.n, X.D, X.p, X.q, X.chunkCount, X.m, A.ab, A.bc, A.ac, A.rac, A.rbc, A.qi, A.qj, A.cr,
    A.cl, A.cw, A.x, A.y, A.out, A.fr, t, ch, c0, fnd, len, rho, lo, w, res], μ'⟩

theorem hostParams_spec {P : Program} (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) (fnd len rho lo w res : ℤ) :
    Ends lim P d hostParams (hostState X A t (t % X.chunkCount) (X.c0 t) fnd len rho lo w res μ') 27
      (· = hostState X A t (t % X.chunkCount) (X.c0 t) fnd (X.len t) (X.rho t) (X.lo t) (X.w t) res μ') := by
  have := S.places ht
  have htab : ∀ {a : ℕ} (f : Chunk → ℕ), SegN μ' a (X.CT.map f) → μ' (a + t % X.chunkCount) = (f (X.CT.getD (t % X.chunkCount) ⟨0, 0, 0⟩) : ℤ) :=
    fun f h => by have hi : t % X.chunkCount < X.CT.length := HostData.mod_chunkCount_lt ht; rw [h _ (by simpa using hi), List.getD_eq_getElem _ _ hi]; simp
  have hrho : μ' (A.cr + t % X.chunkCount) = (X.rho t : ℤ) := htab (·.residue) S.mem'.segCR
  have hlo : μ' (A.cl + t % X.chunkCount) = (X.lo t : ℤ) := htab (·.start) S.mem'.segCL
  have hw : μ' (A.cw + t % X.chunkCount) = (X.w t : ℤ) := htab (·.len) S.mem'.segCW
  have hlen : X.len t = min X.q (X.n - X.c0 t) := rfl
  generalize t % X.chunkCount = ch at *
  have htail : ∀ len' : ℤ, len' = X.len t → Ends lim P d
      (.set Residue (M (v TabR +' v ChunkNo)) ;; .set Start (M (v TabL +' v ChunkNo)) ;; .set NumPairs (M (v TabW +' v ChunkNo)))
      (hostState X A t ch (X.c0 t) fnd len' rho lo w res μ') 15
      (· = hostState X A t ch (X.c0 t) fnd (X.len t) (X.rho t) (X.lo t) (X.w t) res μ') := by
    rintro _ rfl
    exact Ends.setToThen (X.rho t : ℤ) (Ends.setToThen (X.lo t : ℤ) (Ends.setTo (X.w t : ℤ) rfl (by light_side [hw])) (by light_side [hlo])) (by light_side [hrho])
  unfold hostParams
  light_set X.q
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
  · have : (X.n : ℤ) - X.c0 t < X.q := by simpa using hc
    exact Ends.setToThen (X.len t : ℤ) ((htail _ rfl).mono (by light_time) fun _ h => h)
  · have : ¬ (X.n : ℤ) - X.c0 t < X.q := by simpa using hc
    exact Ends.next 0 (Ends.skip ((htail _ (by omega)).mono (by light_time) fun _ h => h))

theorem HostCtx.writeX_meets (C : HostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) :
    Meets lim (P₀ ++ R) pWriteX (d + 1) [(A.x : ℤ), A.rac, X.n, X.D, X.p, X.c0 t, X.len t, X.rho t] μ'
      (tWriteX X.n X.D (X.len t)) fun _ μ₁ => Seg μ₁ A.x (X.matX t) ∧ SameOutside μ' μ₁ A.x (X.n * X.D) := by
  have := S.places ht
  exact Meets.of_body C.writeX (writeX_spec ⟨S.fits.space, S.mem'.segRAC, by simp [HostData.RAC, residList, S.ok.valid.lenAC],
    fun _ hx => let ⟨z, _, h⟩ := List.mem_map.1 hx; h ▸ resid_lt S.ok.valid.p_ne z,
    S.ok.valid.len_mul_le t, S.ok.valid.piece_le ht, Nat.mul_comm _ _, by omega, by omega, S.fits.prime, Or.inr (by omega)⟩ (S.ok.valid.rho_lt ht))

theorem HostCtx.writeY_meets (C : HostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) :
    Meets lim (P₀ ++ R) pWriteY (d + 1) [(A.y : ℤ), A.rbc, X.n, X.D, X.p, X.c0 t, X.len t] μ'
      (tWriteY X.n X.D (X.len t)) fun _ μ₁ => Seg μ₁ A.y (X.matY t) ∧ SameOutside μ' μ₁ A.y (X.D * X.n) := by
  have := S.places ht
  exact Meets.of_body C.writeY (writeY_spec ⟨S.fits.space, S.mem'.segRBC, by simp [HostData.RBC, residList, S.ok.valid.lenBC],
    fun _ hx => let ⟨z, _, h⟩ := List.mem_map.1 hx; h ▸ resid_lt S.ok.valid.p_ne z,
    S.ok.valid.len_mul_le t, S.ok.valid.piece_le ht, rfl, by omega, by omega, S.fits.prime, Or.inr (by omega)⟩)

theorem HostCtx.solver_meets (C : HostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) (hX : Seg μ' A.x (X.matX t)) (hY : Seg μ' A.y (X.matY t)) :
    Meets lim (P₀ ++ R) pS (d + 1)
      [(X.n : ℤ), X.D, X.w t, (1 : ℕ), A.x, A.y, (A.qi + X.lo t : ℕ), (A.qj + X.lo t : ℕ), A.out, A.fr] μ'
      (Tn [X.n, X.D, X.w t]) fun _ μ₁ => Seg μ₁ A.out (X.ans t) ∧ KeptBut μ' μ₁ A.fr A.out (X.w t) := by
  have := S.places ht; have hv := S.ok.valid
  have h01 : ∀ {L : List ℤ}, (∀ e ∈ L, e = 0 ∨ e = 1) → AbsLe L ((1 : ℕ) : ℤ) :=
    fun h e he => by rcases h e he with rfl | rfl <;> simp
  exact C.sol.meets R (HostSetting.inst X A t) ⟨⟨hv.n_pos, le_trans (Nat.mul_pos hv.q_pos hv.p_pos) hv.qp_le, le_rfl,
    X.length_matX t, X.length_matY t, hv.length_WI ht, hv.length_WJ ht, hX, hY,
    SegN.drop_take S.mem'.segQI _ _, SegN.drop_take S.mem'.segQJ _ _,
    h01 (X.matX_zero_or_one t), h01 (X.matY_zero_or_one t), fun _ => HostData.lt_of_mem_WI,
    fun _ => HostData.lt_of_mem_WJ, X.nodup_zip t, by simp [HostSetting.inst]; omega, by simp [HostSetting.inst]; omega,
    by simp [HostSetting.inst]; omega, by simp [HostSetting.inst]; omega, by simp [HostSetting.inst]; omega,
    by simp [HostSetting.inst]; omega, by simp [HostSetting.inst]; omega, by simp [HostSetting.inst]; omega,
    by simp [HostSetting.inst]; omega⟩, ⟨X.matX_zero_or_one t, X.matY_zero_or_one t⟩, rfl⟩ (S.fits.solver t ht)

theorem hostNext_spec {P : Program} (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) (fnd len rho lo w res : ℤ) :
    Ends lim P d hostNext (hostState X A t (t % X.chunkCount) (X.c0 t) fnd len rho lo w res μ') 18
      (· = hostState X A (t + 1) ((t + 1) % X.chunkCount) (X.c0 (t + 1)) fnd len rho lo w res μ') := by
  have := S.places ht
  have hlast := Nat.succ_div_mod_of_eq (n := X.chunkCount) (i := t)
  have hinner := Nat.succ_div_mod_of_ne (n := X.chunkCount) (i := t) (by omega)
  have hc0 : X.c0 t = t / X.chunkCount * X.q := rfl; have hc0' : X.c0 (t + 1) = (t + 1) / X.chunkCount * X.q := rfl
  generalize t % X.chunkCount = ch at *; generalize (t + 1) % X.chunkCount = ch' at *
  have htail : Ends lim P d (.set Inst (v Inst +' k 1))
      (hostState X A t ch' (X.c0 (t + 1)) fnd len rho lo w res μ') 4
      (· = hostState X A (t + 1) ch' (X.c0 (t + 1)) fnd len rho lo w res μ') := Ends.setTo (t + 1 : ℕ) rfl
  unfold hostNext; light_set (ch + 1 : ℕ)
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
  · obtain ⟨hdiv, rfl⟩ := hlast (by exact_mod_cast (by simpa using hc : ((ch + 1 : ℕ) : ℤ) = X.chunkCount))
    have hstep : X.c0 (t + 1) = X.c0 t + X.q := by rw [hc0', hc0, hdiv, Nat.succ_mul]
    exact Ends.next 6 ((Ends.setToThen ((0 : ℕ) : ℤ) (Ends.setTo (X.c0 (t + 1) : ℕ) rfl (by light_side [hstep]))).mono le_rfl
      fun _ h => h ▸ htail.mono (by light_time) fun _ h => h)
  · obtain ⟨hdiv, rfl⟩ := hinner (fun h => hc (by simp; exact_mod_cast h))
    exact Ends.next 0 (Ends.skip (by rw [← show X.c0 (t + 1) = X.c0 t by rw [hc0', hc0, hdiv]]; exact htail.mono (by light_time) fun _ h => h))

end Light.Sec3
