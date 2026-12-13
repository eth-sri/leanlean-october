module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Hashing.Count
public import ThreeSumApsp.Programs.Sec3.Theorem17.Hashing.StrassenTime
public import ThreeSumApsp.Programs.Sec3.Theorem17.Hashing.ZOrder
public import ThreeSumApsp.Programs.Sec3.Theorem17.Parameters.Residues

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

structure CpNums : Type where
  (pDbl pResid pResidues pSpread pSz pBuild pCount : ℕ)
  str : StrNums

structure CpCtx (P : Program) (ν : CpNums) : Prop where
  hDbl : P[ν.pDbl]? = some dblTableBody
  hResid : P[ν.pResid]? = some residBody
  hResidues : P[ν.pResidues]? = some (residuesBody ν.pResid)
  hSpread : P[ν.pSpread]? = some spreadTableBody
  hSz : P[ν.pSz]? = some szTableBody
  hBuild : P[ν.pBuild]? = some buildZBody
  hCount : P[ν.pCount]? = some countZeroBody
  str : StrProg P ν.str

def countPrimeBody (ν : CpNums) : Stmt :=
  .set 9 (v 0 *' v 0) ;; .set 10 (v 8 +' v 5 +' k 1) ;; .set 11 (v 10 +' v 9) ;;
  .set 12 (v 11 +' v 9) ;; .set 13 (v 12 +' v 9) ;; .set 14 (v 13 +' v 7) ;;
  .set 15 (v 7 *' v 7 *' v 4) ;; .set 16 (v 14 +' v 6 +' k 1) ;; .set 17 (v 16 +' v 15) ;;
  .set 18 (v 17 +' v 15) ;; .set 19 (v 18 +' v 15) ;;
  .call ν.pDbl [v 8, v 4, v 5] 20 ;;
  .call ν.pResidues [v 1, v 10, v 9, v 8, v 5] 20 ;;
  .call ν.pResidues [v 2, v 11, v 9, v 8, v 5] 20 ;;
  .call ν.pResidues [v 3, v 12, v 9, v 8, v 5] 20 ;;
  .call ν.pSpread [v 13, v 7] 20 ;;
  .call ν.pSz [v 14, v 4, v 6] 20 ;;
  .call ν.pBuild [v 16, v 12, v 13, v 0, v 7, v 4, k 2, k 1] 20 ;;
  .call ν.pBuild [v 17, v 11, v 13, v 0, v 7, v 4, k 1, k 2] 20 ;;
  .call ν.str.pStr [v 18, v 16, v 17, v 6, v 14, v 4, v 19] 20 ;;
  .call ν.pCount [v 18, v 10, v 13, v 0, v 4] 0

def countCells (n p len K : ℕ) : ℕ :=
  (len + 1) + 3 * (n * n) + 2 ^ K + (K + 1) + 3 * (4 ^ K * p) + strScr p K + (8 * (4 ^ K * p) + 1)

def countTime (n p len K : ℕ) : ℕ :=
  tDblTable len + 3 * tResidues (n * n) len + (30 * 2 ^ K + 17) + tSzTable K +
    2 * buildZTime n (2 ^ K) p + strSteps p K + countZeroTime n + 150

structure CountPrimePre (lim : Limits) (d : ℕ) (μ : ℕ → ℤ) (x : TriInst) (p len K w : ℕ) : Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  inst : x.Pre μ w
  p_pos : 1 ≤ p
  hK : K = Nat.clog 2 x.n
  hU : x.U < 2 ^ len
  cells : w + countCells x.n p len K ≤ lim.space
  wordDbl : ((p * 2 ^ (len + 1) : ℕ) : ℤ) ≤ lim.word
  wordStr : ((4 * (16 ^ K * p) : ℕ) : ℤ) ≤ lim.word
  wordSum : ((x.n * x.n * (16 ^ K * p) : ℕ) : ℤ) ≤ lim.word
  depth : d + 2 * K + 2 ≤ lim.depth

@[simp] theorem length_residList (p : ℕ) (l : List ℤ) : (residList p l).length = l.length := by simp [residList]

theorem lt_of_mem_residList {p : ℕ} (hp : 1 ≤ p) {l : List ℤ} {x : ℕ} (hx : x ∈ residList p l) : x < p :=
  let ⟨w, _, h⟩ := List.mem_map.1 hx; h ▸ resid_lt (by omega) w

theorem dblTable_meets {μ : ℕ → ℤ} {q dst p len : ℕ} (hP : P[q]? = some dblTableBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + (len + 1) ≤ lim.space)
    (hp : ((p * 2 ^ len : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P q d [dst, p, len] μ (tDblTable len) fun _ μ' =>
      Seg μ' dst (dblList p len) ∧ SameOutside μ μ' dst (len + 1) :=
  Meets.of_body hP (dblTable_spec hw hdst hp)

theorem residues_meets {μ : ℕ → ℤ} {q pResid src dst m dbl p len U : ℕ} {l : List ℤ}
    (hP : P[q]? = some (residuesBody pResid)) (hR : P[pResid]? = some residBody)
    (hd : d < lim.depth) (pre : ResiduesPre lim μ src dst m dbl p len U l) :
    Meets lim P q d [src, dst, m, dbl, len] μ (tResidues m len) fun _ μ' =>
      SegN μ' dst (residList p l) ∧ SameOutside μ μ' dst m :=
  Meets.of_body hP (residues_spec hR hd pre)

private theorem cpProduct_ends {ν : CpNums} {μ₀ μ : ℕ → ℤ} {x : TriInst} {p len K w : ℕ} {r : ℤ}
    (ctx : CpCtx P ν) (pre : CountPrimePre lim d μ₀ x p len K w)
    (h4 : (4 : ℤ) ≤ lim.word)
    (hrab : SegN μ (w + (len + 1)) (residList p x.AB))
    (hrbc : SegN μ (w + (len + 1) + x.n * x.n) (residList p x.BC))
    (hrac : SegN μ (w + (len + 1) + x.n * x.n + x.n * x.n) (residList p x.AC))
    (hmort : Seg μ (w + (len + 1) + x.n * x.n + x.n * x.n + x.n * x.n) (spreadList (2 ^ K)))
    (hszt : Seg μ (w + (len + 1) + x.n * x.n + x.n * x.n + x.n * x.n + 2 ^ K) (szList p K)) :
    let rab := w + (len + 1); let rbc := rab + x.n * x.n; let rac := rbc + x.n * x.n
    let mort := rac + x.n * x.n; let szt := mort + 2 ^ K; let pm := szt + (K + 1)
    let qm := pm + 4 ^ K * p; let rm := qm + 4 ^ K * p; let scr := rm + 4 ^ K * p
    Ends lim P d
      (.call ν.pBuild [v 16, v 12, v 13, v 0, v 7, v 4, k 2, k 1] 20 ;;
       .call ν.pBuild [v 17, v 11, v 13, v 0, v 7, v 4, k 1, k 2] 20 ;;
       .call ν.str.pStr [v 18, v 16, v 17, v 6, v 14, v 4, v 19] 20 ;;
       .call ν.pCount [v 18, v 10, v 13, v 0, v 4] 0)
      ⟨frame [x.n, x.ab, x.bc, x.ac, p, len, K, (2 ^ K : ℕ), w, (x.n * x.n : ℕ),
        rab, rbc, rac, mort, szt, (4 ^ K * p : ℕ), pm, qm, rm, scr, r], μ⟩
      (2 * buildZTime x.n (2 ^ K) p + strSteps p K + countZeroTime x.n + 36) fun σ' =>
        σ'.loc 0 = countOf x.n p x.AB x.BC x.AC ∧ SameOutside μ σ'.mem w (countCells x.n p len K) := by
  intro rab rbc rac mort szt pm qm rm scr
  have hcc : w + countCells x.n p len K = scr + strScr p K + (8 * (4 ^ K * p) + 1) := by
    dsimp only [scr, rm, qm, pm, szt, mort, rac, rbc, rab, countCells]; omega
  have hrows := Nat.one_le_two_pow (n := K)
  have hw := pre.space_le; have cells := pre.cells; have depth := pre.depth
  have lenP := length_matPList x.n p K (residList p x.AC)
  have lenM := length_spreadList (2 ^ K)
  have hmk : ∀ {ν₁ : ℕ → ℤ} {dst rp : ℕ} {l : List ℤ}, SegN ν₁ rp (residList p l) → Seg ν₁ mort (spreadList (2 ^ K)) →
      l.length = x.n * x.n → rp + x.n * x.n ≤ mort → pm ≤ dst → dst + 4 ^ K * p ≤ scr →
      BuildZPre lim ν₁ dst rp mort x.n K p (residList p l) := fun sR sM hl hrp hdst hend =>
    ⟨hw, { len := by simp [hl], seg := sR, lt := fun _ h => lt_of_mem_residList pre.p_pos h }, { len := lenM, seg := sM },
      pre.hK ▸ Nat.le_pow_clog (by norm_num) x.n, pre.p_pos, by omega, Or.inr (by omega), Or.inr (by omega)⟩
  light_facts pre.inst
  light_call (buildZ_P_meets ctx.hBuild (hmk hrac hmort pre.inst.lenAC (by omega) le_rfl (by omega))) with _ μ₁ ⟨segP, rest₁⟩
  light_call (buildZ_Q_meets ctx.hBuild (hmk (dst := qm) hrbc.keep hmort.keep pre.inst.lenBC (by omega) (by omega) (by omega))) with _ μ₂ ⟨segQ, rest₂⟩
  light_call (strassen_spec ctx.str hw K
    ⟨rm, pm, qm, szt, p, scr, 4 ^ K * p, K, matPList x.n p K (residList p x.AC), matQList x.n p K (residList p x.BC), 1, 1⟩ μ₂
    { size := rfl, prime := pre.p_pos
      opA := { len := lenP, bound := absLe_matPList _ _ _ _, seg := segP.keep }
      opB := { len := length_matQList _ _ _ _, bound := absLe_matQList _ _ _ _, seg := segQ }
      table := { len := length_szList _ _, seg := hszt.keep }
      word := by rw [strassenBound_one_one]; exact_mod_cast pre.wordStr } _ (by omega)) with _ μ₃ ⟨segR, rest₃⟩
  dsimp only at segR rest₃
  light_call (countZero_meets ctx.hCount (V := strassenBound p K 1 1)
    { space_le := hw
      mat := { len := length_strassenList p K _ _ lenP (length_matQList _ _ _ _), seg := segR, bound := absLe_strassenList p K _ _ 1 1 (absLe_matPList _ _ _ _) (absLe_matQList _ _ _ _) (by norm_num) (by norm_num) }
      res := { len := by simp [pre.inst.lenAB], seg := hrab.keep, lt := fun _ h => lt_of_mem_residList pre.p_pos h }
      table := { len := lenM, seg := hmort.keep }
      n_le := pre.hK ▸ Nat.le_pow_clog (by norm_num) x.n, rm_lt := by omega
      sum_le := by rw [strassenBound_one_one]; exact_mod_cast pre.wordSum }) with _ μ₄ ⟨rfl, rfl⟩
  exact ⟨by simp [countOf, pre.hK], by light_keep⟩

theorem countPrime_meets {ν : CpNums} {μ : ℕ → ℤ} {x : TriInst} {p len K w q : ℕ}
    (hP : P[q]? = some (countPrimeBody ν)) (ctx : CpCtx P ν)
    (pre : CountPrimePre lim d μ x p len K w) :
    Meets lim P q d [x.n, x.ab, x.bc, x.ac, p, len, K, (2 ^ K : ℕ), w] μ (countTime x.n p len K)
      fun r μ' => r = countOf x.n p x.AB x.BC x.AC ∧ SameOutside μ μ' w (countCells x.n p len K) := by
  refine Meets.of_body hP ?_
  set rab := w + (len + 1); set rbc := rab + x.n * x.n; set rac := rbc + x.n * x.n
  set mort := rac + x.n * x.n; set szt := mort + 2 ^ K; set pm := szt + (K + 1)
  set qm := pm + 4 ^ K * p; set rm := qm + 4 ^ K * p; set scr := rm + 4 ^ K * p
  have hcc : w + countCells x.n p len K = scr + strScr p K + (8 * (4 ^ K * p) + 1) := by
    dsimp only [scr, rm, qm, pm, szt, mort, rac, rbc, rab, countCells]; omega
  have hsq : (2 : ℤ) ^ K * (2 : ℤ) ^ K = (4 : ℤ) ^ K := by rw [← mul_pow]; norm_num
  have h4p : (4 : ℤ) ^ K * p = ((4 ^ K * p : ℕ) : ℤ) := by norm_cast
  have h4le : 4 ^ K ≤ 4 ^ K * p := Nat.le_mul_of_pos_right _ pre.p_pos
  have h4 : (4 : ℤ) ≤ lim.word := le_trans (by have := Nat.mul_pos (by positivity : 0 < 16 ^ K) pre.p_pos; exact_mod_cast (by omega : 4 ≤ 4 * (16 ^ K * p))) pre.wordStr
  have hszW : ((4 ^ K * p : ℕ) : ℤ) ≤ lim.word := le_trans (by have := Nat.mul_le_mul_right p (Nat.pow_le_pow_left (by norm_num : 4 ≤ 16) K); exact_mod_cast (by omega : 4 ^ K * p ≤ 4 * (16 ^ K * p))) pre.wordStr
  have hsqW : ((2 ^ K * 2 ^ K : ℕ) : ℤ) ≤ lim.word := by rw [show 2 ^ K * 2 ^ K = 4 ^ K by rw [← mul_pow]; norm_num]; exact le_trans (by exact_mod_cast h4le) hszW
  have hdblW : ((p * 2 ^ len : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ len))) pre.wordDbl
  have hw := pre.space_le; have cells := pre.cells; have depth := pre.depth
  have hrows := Nat.one_le_two_pow (n := K)
  light_facts pre.inst
  have hres : ∀ {ν₁ : ℕ → ℤ} {src dst : ℕ} {l : List ℤ}, Seg ν₁ w (dblList p len) → Seg ν₁ src l →
      l.length = x.n * x.n → AbsLe l x.U → src + x.n * x.n ≤ w → w + (len + 1) ≤ dst → dst + x.n * x.n ≤ lim.space →
      ResiduesPre lim ν₁ src dst (x.n * x.n) w p len x.U l := fun sd ss hl hle hs hd1 hd2 =>
    ⟨hw, pre.p_pos, sd, ss, hl, hle, pre.hU, by omega, by omega, hd2, by omega, Or.inr (by omega), Or.inr (by omega), pre.wordDbl⟩
  unfold countPrimeBody countTime
  have h2K : (2 : ℤ) ^ K = ((2 ^ K : ℕ) : ℤ) := by norm_cast
  have h4K : (4 : ℤ) ^ K = ((4 ^ K : ℕ) : ℤ) := by norm_cast
  light_set (x.n * x.n : ℕ); light_set rab; light_set rbc; light_set rac; light_set mort; light_set szt
  light_set (4 ^ K * p : ℕ) using hsq
  light_set pm; light_set qm; light_set rm; light_set scr
  light_call (dblTable_meets (dst := w) ctx.hDbl hw (by omega) hdblW) with _ μ₁ ⟨dbl₁, rest₁⟩
  light_call (residues_meets ctx.hResidues ctx.hResid (by omega)
    (hres (dst := rab) dbl₁ pre.inst.segAB.keep pre.inst.lenAB pre.inst.leAB pre.inst.belowAB le_rfl (by omega))) with _ μ₂ ⟨rab₂, rest₂⟩
  light_call (residues_meets ctx.hResidues ctx.hResid (by omega)
    (hres (dst := rbc) dbl₁.keep pre.inst.segBC.keep pre.inst.lenBC pre.inst.leBC pre.inst.belowBC (by omega) (by omega))) with _ μ₃ ⟨rbc₃, rest₃⟩
  light_call (residues_meets ctx.hResidues ctx.hResid (by omega)
    (hres (dst := rac) dbl₁.keep pre.inst.segAC.keep pre.inst.lenAC pre.inst.leAC pre.inst.belowAC (by omega) (by omega))) with _ μ₄ ⟨rac₄, rest₄⟩
  light_call (spreadTable_meets (dst := mort) ctx.hSpread hw h4 hsqW (by omega)) with _ μ₅ ⟨mort₅, rest₅⟩
  light_call (szTable_meets (dst := szt) ctx.hSz hw h4 (by omega) hszW) with r μ₆ ⟨szt₆, rest₆⟩
  have := length_spreadList (2 ^ K)
  refine (cpProduct_ends ctx pre h4 rab₂.keep rbc₃.keep rac₄.keep mort₅.keep szt₆).mono (by simp; omega) fun σ' ⟨hc, hr⟩ =>
    ⟨hc, by light_keep⟩

theorem countCells_mono {p q : ℕ} (h : p ≤ q) (n len K : ℕ) : countCells n p len K ≤ countCells n q len K := by
  have := Nat.mul_le_mul_left (4 ^ K) h; have := strScr_mono h K; unfold countCells; omega

theorem countTime_mono {p q : ℕ} (h : p ≤ q) (n len K : ℕ) : countTime n p len K ≤ countTime n q len K := by
  have := Nat.mul_le_mul_left (2 ^ K * 2 ^ K) h; have := strSteps_mono h K; unfold countTime buildZTime; omega

end Light.Sec3
