module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.Need
public import ThreeSumApsp.Spec.Sec3.Theorem17.ClassStarts

@[expose] public section

open ThreeSumApsp.Spec

namespace Light.Sec3

open ThreeSumApsp

namespace Et17

theorem setLocal_res (x : TriInst) (X : HostData) (fr : ℕ) (g s nch res r : ℤ) :
    setLocal (locals x X fr g s nch res) Small r = locals x X fr g s nch r := rfl

structure Ready (lim : Limits) (d : ℕ) (x : TriInst) (X : HostData) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  depth : d + 2 ≤ lim.depth
  prime : 1 ≤ X.p
  word : ((X.p * 2 ^ (bitLen x.U + 1) : ℕ) : ℤ) ≤ lim.word
  top : aFr X x.U fr < lim.space
  segAB : Seg μ x.ab X.AB
  segBC : Seg μ x.bc X.BC
  segAC : Seg μ x.ac X.AC
  lenAB : X.AB.length = X.n * X.n
  lenBC : X.BC.length = X.n * X.n
  lenAC : X.AC.length = X.n * X.n
  leAB : AbsLe X.AB x.U
  leBC : AbsLe X.BC x.U
  leAC : AbsLe X.AC x.U
  belowAB : x.ab + X.n * X.n ≤ fr
  belowBC : x.bc + X.n * X.n ≤ fr
  belowAC : x.ac + X.n * X.n ≤ fr

variable {lim : Limits} {P : Program} {d : ℕ} {x : TriInst} {X : HostData} {μ : ℕ → ℤ} {fr : ℕ}

structure ResidMem (x : TriInst) (X : HostData) (fr : ℕ) (μ μ' : ℕ → ℤ) : Prop where
  rab : SegN μ' (aRab X x.U fr) X.RAB
  rbc : SegN μ' (aRbc X x.U fr) X.RBC
  rac : SegN μ' (aRac X x.U fr) X.RAC
  same : SameOn (fun c => c < fr ∨ aCls X x.U fr ≤ c) μ μ'

structure ClassMem (x : TriInst) (X : HostData) (fr : ℕ) (μ μ' : ℕ → ℤ) : Prop where
  qi : SegN μ' (aQi X x.U fr) X.QI
  qj : SegN μ' (aQj X x.U fr) X.QJ
  cr : SegN μ' (aCr X x.U fr) (X.CT.map fun c => c.residue)
  cl : SegN μ' (aCl X x.U fr) (X.CT.map fun c => c.start)
  cw : SegN μ' (aCw X x.U fr) (X.CT.map fun c => c.len)
  same : SameOn (fun c => c < aCls X x.U fr ∨ aX X x.U fr ≤ c) μ μ'

theorem Ready.residuesPre (h : Ready lim d x X μ fr) {μ' : ℕ → ℤ} {src dst : ℕ} {l : List ℤ}
    (hdbl : Seg μ' fr (dblList X.p (bitLen x.U))) (hsrc : Seg μ' src l)
    (hlen : l.length = X.n * X.n) (hle : AbsLe l x.U) (hbelow : src + X.n * X.n ≤ fr)
    (hlow : fr + (bitLen x.U + 1) ≤ dst := by omega)
    (hhigh : dst + X.n * X.n < lim.space := by omega) :
    ResiduesPre lim μ' src dst (X.n * X.n) fr X.p (bitLen x.U) x.U l :=
  ⟨h.space, h.prime, hdbl, hsrc, hlen, hle, Nat.lt_size_self _, by omega, by omega, by omega, by omega, by omega, by omega, h.word⟩

theorem resid_then {pDbl pResid pResidues : ℕ} (hDbl : P[pDbl]? = some dblTableBody)
    (hResid : P[pResid]? = some residBody) (hResidues : P[pResidues]? = some (residuesBody pResid))
    (hr : Ready lim d x X μ fr) {g s : ℤ} {t : Stmt} {T : ℕ} {Q : State → Prop}
    (h : ∀ res μ', ResidMem x X fr μ μ' → Ends lim P d t ⟨frame (locals x X fr g s 0 res), μ'⟩
      (T - (tDblTable (bitLen x.U) + 3 * tResidues (X.n * X.n) (bitLen x.U) + 26)) Q)
    (hT : tDblTable (bitLen x.U) + 3 * tResidues (X.n * X.n) (bitLen x.U) + 26 ≤ T) :
    Ends lim P d
      (.call pDbl [v Free, v ThePrime, v Bits] Small ;;
        .call pResidues [v AdrAB, v ResAB, v SizeSq, v Free, v Bits] Small ;;
        .call pResidues [v AdrBC, v ResBC, v SizeSq, v Free, v Bits] Small ;;
        .call pResidues [v AdrAC, v ResAC, v SizeSq, v Free, v Bits] Small ;; t)
      ⟨frame (locals x X fr g s 0 0), μ⟩ T Q := by
  have := hr.depth; have := hr.top
  have := hr.lenAB; have := hr.lenBC; have := hr.lenAC
  have := hr.belowAB; have := hr.belowBC; have := hr.belowAC
  have h1 : aRab X x.U fr = fr + (bitLen x.U + 1) := rfl
  have h2 : aRbc X x.U fr = aRab X x.U fr + X.n * X.n := rfl
  have h3 : aRac X x.U fr = aRbc X x.U fr + X.n * X.n := rfl
  have h4 : aCls X x.U fr = aRac X x.U fr + X.n * X.n := rfl
  have h5 : aCls X x.U fr ≤ aFr X x.U fr := by simp only [aFr, aOut, aY, aX, aCw, aCl, aCr, aQj, aQi, aCur]; omega
  have hword : ((X.p * 2 ^ bitLen x.U : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))) hr.word
  have lenDbl : (dblList X.p (bitLen x.U)).length = bitLen x.U + 1 := by simp [dblList]
  have lenRAB : X.RAB.length = X.n * X.n := (length_residList _ _).trans hr.lenAB
  have lenRBC : X.RBC.length = X.n * X.n := (length_residList _ _).trans hr.lenBC
  light_call (dblTable_meets (dst := fr) (p := X.p) (len := bitLen x.U) hDbl hr.space (by omega) hword) with r₁ μ₁ ⟨hdbl, same₁⟩
  rw [setLocal_res]
  light_call (residues_meets hResidues hResid (by omega) (hr.residuesPre (dst := aRab X x.U fr) hdbl
    (hr.segAB.of_sameOn same₁ fun _ _ => Or.inl (by omega)) hr.lenAB hr.leAB hr.belowAB)) with r₂ μ₂ ⟨hrab, same₂⟩
  rw [setLocal_res]
  have same12 : SameOn (fun c => c < fr ∨ aRbc X x.U fr ≤ c) μ μ₂ := fun c hc => (same₂ c (by omega)).trans (same₁ c (by omega))
  light_call (residues_meets hResidues hResid (by omega) (hr.residuesPre (dst := aRbc X x.U fr)
    (hdbl.of_sameOn same₂ fun _ _ => Or.inl (by omega))
    (hr.segBC.of_sameOn same12 fun _ _ => Or.inl (by omega)) hr.lenBC hr.leBC hr.belowBC)) with r₃ μ₃ ⟨hrbc, same₃⟩
  rw [setLocal_res]
  have same23 : SameOn (fun c => c < aRbc X x.U fr ∨ aRac X x.U fr ≤ c) μ₂ μ₃ := fun c hc => same₃ c (by omega)
  have same13 : SameOn (fun c => c < fr ∨ aRac X x.U fr ≤ c) μ μ₃ := fun c hc => (same₃ c (by omega)).trans (same12 c (by omega))
  light_call (residues_meets hResidues hResid (by omega) (hr.residuesPre (dst := aRac X x.U fr)
    (hdbl.of_sameOn (K := fun c => c < aRab X x.U fr) (fun c hc => (same₃ c (by omega)).trans (same₂ c (by omega))) fun _ _ => by omega)
    (hr.segAC.of_sameOn same13 fun _ _ => Or.inl (by omega)) hr.lenAC hr.leAC hr.belowAC)) with r₄ μ₄ ⟨hrac, same₄⟩
  rw [setLocal_res]
  exact (h r₄ μ₄ ⟨hrab.of_sameOn (K := fun c => c < aRbc X x.U fr) (fun c hc => (same₄ c (by omega)).trans (same23 c (Or.inl hc))) fun _ hi => by simp only [List.length_map, length_residList] at hi; omega,
    hrbc.of_sameOn same₄ fun _ hi => Or.inl (by simp only [List.length_map, length_residList] at hi; omega), hrac,
    fun c hc => (same₄ c (by omega)).trans (same13 c (by omega))⟩).mono (by simp; omega) fun _ hQ => hQ

theorem Ready.chunkCount_le (hr : Ready lim d x X μ fr) (hcap : 1 ≤ X.cap) :
    X.chunkCount ≤ X.n * X.n + X.p :=
  length_chunkTab_le_add hcap fun i hi => lt_of_mem_residList hr.prime (by
    rw [List.getD_eq_getElem _ _ (by rw [HostData.RAB, length_residList, hr.lenAB]; exact hi)]; exact List.getElem_mem _)

theorem classes_then {pClasses pChunks : ℕ} (hClasses : P[pClasses]? = some classesBody)
    (hChunks : P[pChunks]? = some chunksBody) (hr : Ready lim d x X μ fr) (hcap : 1 ≤ X.cap)
    {μ₁ : ℕ → ℤ} (hrab : SegN μ₁ (aRab X x.U fr) X.RAB) {g s res : ℤ} {t : Stmt} {T : ℕ} {Q : State → Prop}
    (h : ∀ res' μ', ClassMem x X fr μ₁ μ' → Ends lim P d t
      ⟨frame (locals x X fr g s X.chunkCount res'), μ'⟩
      (T - (tClasses X.n X.p + tChunks X.p X.chunkCount + 17)) Q)
    (hT : tClasses X.n X.p + tChunks X.p X.chunkCount + 17 ≤ T) :
    Ends lim P d
      (.call pClasses [v ResAB, v Size, v ThePrime, v Cls, v Cur, v Rows, v Cols] Small ;;
        .call pChunks [v Cls, v ThePrime, v Cap, v TabR, v TabL, v TabW] NumChunks ;; t)
      ⟨frame (locals x X fr g s 0 res), μ₁⟩ T Q := by
  have hchunks : X.chunkCount = (chunkTabOf X.p X.cap (classStarts X.n X.p X.RAB)).length := rfl
  rw [hchunks] at h hT
  have := hr.depth; have := hr.prime; have := hr.top; have := host_places X x.U fr
  have lenRAB : X.RAB.length = X.n * X.n := (length_residList _ _).trans hr.lenAB
  have hroom : (chunkTabOf X.p X.cap (classStarts X.n X.p X.RAB)).length ≤ X.n * X.n + X.p := hr.chunkCount_le hcap
  refine Ends.callToThen (classes_meets hClasses hr.space
    ⟨aRab X x.U fr, X.n, X.p, aCls X x.U fr, aCur X x.U fr, aQi X x.U fr, aQj X x.U fr, X.RAB⟩ μ₁
    { seg := hrab, len := lenRAB, lt := fun _ hm => lt_of_mem_residList (by omega) hm }) ?_ (by simp)
  rintro r₁ μ₂ ⟨hcls, hqi, hqj, same₂⟩; dsimp only at hcls hqi hqj same₂; rw [setLocal_res]
  refine Ends.callToThen (chunks_meets hChunks hr.space
    ⟨aCls X x.U fr, X.p, X.cap, aCr X x.U fr, aCl X x.U fr, aCw X x.U fr, X.n * X.n + X.p, X.n * X.n, classStarts X.n X.p X.RAB⟩ μ₂
    { seg := hcls, len := length_classStarts X.n X.p X.RAB, le := fun _ hy => le_of_mem_classStarts hy, room := hroom })
    ?_ (by simp) (hT := by simp only [ChunksArgs.table]; light_time)
  rintro _ μ₃ ⟨rfl, hcr, hcl, hcw, same₃⟩
  simp only [ChunksArgs.table, ChunksArgs.Same] at hcr hcl hcw same₃ ⊢
  have hsorted : (sortedIdx X.n X.p X.RAB).length ≤ X.n * X.n := (length_sortedIdx_eq ..).trans_le (classStart_le_sq X.n X.RAB X.p)
  have keep : ∀ {a : ℕ} {l : List ℕ}, SegN μ₂ a l → a + l.length ≤ aCr X x.U fr → SegN μ₃ a l := fun hs hle =>
    Seg.congr hs fun _ hi => same₃ _ ⟨Or.inl (by simp only [List.length_map] at hi; omega),
      Or.inl (by simp only [List.length_map] at hi; omega), Or.inl (by simp only [List.length_map] at hi; omega)⟩
  refine (h r₁ μ₃ ⟨keep hqi (by simp only [HostData.QI, queryRows, List.length_map]; omega),
    keep hqj (by simp only [HostData.QJ, queryCols, List.length_map]; omega), hcr, hcl, hcw,
    fun c hc => (same₃ c ⟨by omega, by omega, by omega⟩).trans (same₂ c (by simp only [Outside]; omega))⟩).mono (by simp; omega) fun _ hQ => hQ

theorem hostLay_of (hr : Ready lim d x X μ fr) (hchunks : X.chunkCount ≤ X.n * X.n + X.p) :
    HostLay X (hostAddr x X fr) := by
  light_facts hr; have := host_places X x.U fr; have : X.D * X.n = X.n * X.D := Nat.mul_comm _ _
  exact ⟨by simp [hostAddr]; omega, by simp [hostAddr]; omega, by simp [hostAddr]; omega, by simp [hostAddr]; omega,
    by simp [hostAddr]; omega, by simp [hostAddr]; omega, by simp [hostAddr]; omega, by simp [hostAddr]; omega,
    by simp [hostAddr]; omega, by simp [hostAddr]; omega, by simp [hostAddr]; omega, by simp [hostAddr]; omega,
    fun t ht => by have := X.w_le_cap ht; simp [hostAddr]; omega⟩

theorem hostMem_of (hr : Ready lim d x X μ fr) {μ₁ μ₂ : ℕ → ℤ}
    (hresid : ResidMem x X fr μ μ₁) (hclass : ClassMem x X fr μ₁ μ₂) :
    HostMem X (hostAddr x X fr) μ₂ := by
  have := hr.lenAB; have := hr.lenBC; have := hr.lenAC
  have := hr.belowAB; have := hr.belowBC; have := hr.belowAC
  have h1 : fr ≤ aCls X x.U fr := by simp only [aCls, aRac, aRbc, aRab]; omega
  have h2 : aRac X x.U fr + X.n * X.n = aCls X x.U fr := rfl
  have h3 : aRbc X x.U fr + X.n * X.n = aRac X x.U fr := rfl
  have : X.RAC.length = X.n * X.n := (length_residList _ _).trans hr.lenAC
  have : X.RBC.length = X.n * X.n := (length_residList _ _).trans hr.lenBC
  have h12 : SameOn (fun c => c < fr) μ μ₂ := fun c hc => (hclass.same c (Or.inl (by omega))).trans (hresid.same c (Or.inl hc))
  exact ⟨hr.segAB.of_sameOn h12 fun _ _ => by omega, hr.segBC.of_sameOn h12 fun _ _ => by omega,
    hr.segAC.of_sameOn h12 fun _ _ => by omega,
    hresid.rac.of_sameOn hclass.same fun _ hi => Or.inl (by simp only [List.length_map] at hi; omega),
    hresid.rbc.of_sameOn hclass.same fun _ hi => Or.inl (by simp only [List.length_map] at hi; omega),
    hclass.qi, hclass.qj, hclass.cr, hclass.cl, hclass.cw⟩

theorem ready_of {need : List ℕ → Need} {D g a b : ℕ} (hpre : x.Pre μ fr)
    (hbig : BigCase x.n D g) (hok : (hostNeedAt a b need x.n x.U D g).Ok lim fr d) :
    Ready lim d x (hostData x D g) μ fr := by
  have hD16 := hbig.sixteen_le; have hcells := hok.cells; have hdepth := hok.depth
  have := aFr_le (x := x) (g := g) hD16 fr; have := two_le_hostData_p x g hD16
  have := Nat.mul_le_mul_right (2 ^ (bitLen x.U + 1)) (hostData_p_le x g hD16)
  simp only [hostNeedAt] at hcells hdepth
  exact ⟨hok.space, by omega, by omega, le_word_of_le_hostWord hok, by omega,
    hpre.segAB, hpre.segBC, hpre.segAC, hpre.lenAB, hpre.lenBC, hpre.lenAC,
    hpre.leAB, hpre.leBC, hpre.leAC, hpre.belowAB, hpre.belowBC, hpre.belowAC⟩

end Et17

end Light.Sec3
