module

public import ImprovedExponents.AllEdges.Host.Flags

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def scanPairsAEStep (pScan : ℕ) : Stmt :=
  .ite (M (v 0 +' v 11) =' k 0) .skip
    (.set 12 (v 4 +' M (v 1 +' v 11) *' v 8 +' M (v 2 +' v 11)) ;;
      .ite (M (v 12) =' k 0)
        (.call pScan [v 5, v 6, v 7, v 8, M (v 1 +' v 11), M (v 2 +' v 11), v 9, v 10] 13 ;;
          .store (v 12) (v 13))
        .skip)

def scanPairsAEBody (pScan : ℕ) : Stmt :=
  .set 11 (k 0) ;; .while (v 11 <' v 3) (scanPairsAEStep pScan ;; .set 11 (v 11 +' k 1))

def tAnswersAE (w : ℕ) : ℕ := 68 * w + 6

def tScanCallAE (len : ℕ) : ℕ := tScan len + 30

def tScanPairsAE (w len execs : ℕ) : ℕ := tAnswersAE w + tScanCallAE len * execs

def idxOf (n : ℕ) (QA QB : List ℕ) (i : ℕ) : ℕ := QA.getD i 0 * n + QB.getD i 0

theorem scanPairsAE_spec {pScan : ℕ} {μ : ℕ → ℤ} {out qa qb w ab bc ac n c0 len U flg : ℕ}
    {OUT AB BC AC F : List ℤ} {QA QB : List ℕ}
    (hp : P[pScan]? = some scanBody)
    (C : Weights lim μ ab bc ac n U AB BC AC) (A : Answers lim μ out qa qb w n OUT QA QB)
    (hlo : ab + n * n ≤ flg ∧ bc + n * n ≤ flg ∧ ac + n * n ≤ flg ∧
      out + w ≤ flg ∧ qa + w ≤ flg ∧ qb + w ≤ flg)
    (hFlen : F.length = n * n) (hFseg : Seg μ flg F) (hFhi : flg + n * n ≤ lim.space)
    (hd : d < lim.depth) (hc : c0 + len ≤ n) :
    Ends lim P d (scanPairsAEBody pScan)
      ⟨frame [out, qa, qb, w, flg, ab, bc, ac, n, c0, len], μ⟩
      (tScanPairsAE w len (aeExecs (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (idxOf n QA QB)
        F w)) fun σ' =>
      Seg σ'.mem flg (aeStep (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (idxOf n QA QB) F w) ∧
        SameOutside μ σ'.mem flg (n * n) := by
  light_facts C C.arrAB C.arrBC C.arrAC A A.arrOUT A.arrQA A.arrQB
  let acc := accOf OUT; let hit := hitOf n AB BC AC QA QB c0 len; let idx := idxOf n QA QB
  have hsum : ∀ w', ∑ i ∈ Finset.range w', (4 + (64 + if aeExec acc hit idx F i then
      tScanCallAE len else 0)) = 68 * w' + tScanCallAE len * aeExecs acc hit idx F w' := by
    intro w'; induction w' with
    | zero => simp [aeExecs]
    | succ w' ih => rw [Finset.sum_range_succ, ih, aeExecs_succ]; split_ifs <;> ring
  have hsum := hsum w
  let st : ℕ → ℕ → ℤ → ℤ → State := fun i j x r =>
    ⟨frame [out, qa, qb, w, flg, ab, bc, ac, n, c0, len, j, x, r],
      wrote μ flg (fun q => (aeStep acc hit idx F i).getD q 0) (n * n)⟩
  unfold scanPairsAEBody tScanPairsAE tAnswersAE
  light_set (0 : ℕ)
  refine (Ends.while (fun i σ => ∃ x r, σ = st i i x r) w
    (fun i => 64 + if aeExec acc hit idx F i then tScanCallAE len else 0) ?start ?round ?done).mono
    (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd, hsum]; dsimp only [acc, hit, idx]; omega) fun _ h => h
  case start =>
    have hmem : μ = wrote μ flg (fun q => F.getD q 0) (n * n) := by
      funext y; by_cases hin : Inside flg (n * n) y
      · obtain ⟨q, rfl⟩ : ∃ q, y = flg + q := ⟨y - flg, by omega⟩
        rw [wrote_done (by omega), hFseg.getD (by omega)]
      · rw [wrote_rest (by simp only [Inside, Outside] at hin ⊢; omega)]
    refine ⟨0, 0, ?_⟩; simp only [st, aeStep_zero, ← hmem]
    simpa using (frame_append_zeros [(out : ℤ), qa, qb, w, flg, ab, bc, ac, n, c0, len, 0] 2).symm
  case round =>
    rintro i _ hi ⟨x, r, rfl⟩
    refine ⟨by simp, by simp [st]; omega, ?_⟩
    have hstep : Ends lim P d (scanPairsAEStep pScan) (st i i x r)
        (60 + if aeExec acc hit idx F i then tScanCallAE len else 0)
        fun σ' => ∃ x' r', σ' = st (i + 1) i x' r' := by
      set μ₁ := wrote μ flg (fun q => (aeStep acc hit idx F i).getD q 0) (n * n) with hμ₁
      have hreadOUT : μ₁ (out + i) = OUT.getD i 0 := by rw [hμ₁, wrote_rest (by omega)]; exact A.arrOUT.read hi
      have hreadQA : μ₁ (qa + i) = (QA.getD i 0 : ℕ) := by rw [hμ₁, wrote_rest (by omega)]; exact A.arrQA.read hi
      have hreadQB : μ₁ (qb + i) = (QB.getD i 0 : ℕ) := by rw [hμ₁, wrote_rest (by omega)]; exact A.arrQB.read hi
      have ha := A.arrQA.getD_lt hi; have hb := A.arrQB.getD_lt hi
      have hidx : idx i < n * n := Nat.mul_add_lt_mul ha hb
      have hlenS : idx i < (aeStep acc hit idx F i).length := by rw [length_aeStep, hFlen]; exact hidx
      have hreadF : μ₁ (flg + idx i) = (aeStep acc hit idx F i).getD (idx i) 0 := by
        rw [hμ₁, wrote_done hidx]
      have C₁ : Weights lim μ₁ ab bc ac n U AB BC AC :=
        { C with arrAB := C.arrAB.keep fun _ _ => wrote_rest (by omega)
                 arrBC := C.arrBC.keep fun _ _ => wrote_rest (by omega)
                 arrAC := C.arrAC.keep fun _ _ => wrote_rest (by omega) }
      dsimp only [st]; unfold scanPairsAEStep
      change Ends lim P d _ _ (60 + if aeExec (accOf OUT) (hitOf n AB BC AC QA QB c0 len)
        (idxOf n QA QB) F i then tScanCallAE len else 0) fun σ' => ∃ x' r', σ' =
        ⟨_, wrote μ flg (fun q => (aeStep (accOf OUT) (hitOf n AB BC AC QA QB c0 len)
          (idxOf n QA QB) F (i + 1)).getD q 0) (n * n)⟩
      rw [← hμ₁, aeStep_succ, aePair, aeExec, accOf, hitOf]
      dsimp only [acc, hit, idx] at hidx hlenS hreadF hμ₁
      generalize hS : aeStep (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (idxOf n QA QB) F i = S
        at hreadF hμ₁ hlenS ⊢
      generalize hcell : S.getD (idxOf n QA QB i) 0 = cell at hreadF ⊢
      generalize OUT.getD i 0 = answer at hreadOUT ⊢
      unfold idxOf at hidx hreadF hlenS ⊢
      generalize QA.getD i 0 = a at hreadQA ha hidx hreadF hlenS ⊢
      generalize QB.getD i 0 = b at hreadQB hb hidx hreadF hlenS ⊢
      have haddr : ((flg : ℤ) + ((a : ℤ) * (n : ℤ) + (b : ℤ))).toNat = flg + (a * n + b) := by
        rw [show (flg : ℤ) + ((a : ℤ) * (n : ℤ) + (b : ℤ)) = ((flg + (a * n + b) : ℕ) : ℤ) by
          push_cast; ring, Int.toNat_natCast]
      by_cases hz : answer = 0
      · exact Ends.iteLast (fun _ => Ends.skip ⟨x, r, by rw [hμ₁]; simp [hz]⟩)
          (fun h => absurd (by simp [hreadOUT, hz]) h) (by light_side)
      refine Ends.iteLast (fun h => absurd h (by simp [hreadOUT, hz])) (fun _ => ?_) (by light_side)
      light_set (flg + (a * n + b) : ℕ) using hreadQA, hreadQB
      by_cases hcell0 : cell = 0
      · refine Ends.iteLast (fun _ => ?_) fun h => absurd (by simp [haddr, hreadF, hcell0]) h
        light_call (scan_meets hp C₁ ha hb hc) using hreadQA, hreadQB, hz, hcell0, tScanCallAE with
          _ _ ⟨rfl, rfl⟩
        rw [flag_eq_bit]
        light_store (flg + (a * n + b) : ℕ) (bit (scanHit n AB BC AC a b c0 len)) using hz, hcell0,
          tScanCallAE
        refine ⟨(flg + (a * n + b) : ℕ), bit (scanHit n AB BC AC a b c0 len), ?_⟩
        rw [ite_eq_left ⟨decide_eq_true hz, hcell0⟩]; congr 1; funext y
        by_cases hy : y = flg + (a * n + b)
        · subst hy; rw [Function.update_self, wrote_done hidx, getD_set_self _ hlenS]
        · rw [Function.update_of_ne hy, hμ₁]
          by_cases hin : Inside flg (n * n) y
          · obtain ⟨q, rfl⟩ : ∃ q, y = flg + q := ⟨y - flg, by omega⟩
            rw [wrote_done (by omega), wrote_done (by omega), getD_set_ne _ (by omega)]
          · have hout : Outside flg (n * n) y := by simp only [Inside, Outside] at hin ⊢; omega
            rw [wrote_rest hout, wrote_rest hout]
      · exact Ends.iteLast (fun h => absurd h (by simp [haddr, hreadF, hcell0])) fun _ =>
          Ends.skip ⟨(flg + (a * n + b) : ℕ), r, by rw [hμ₁]; simp [hcell0]⟩
    refine Ends.next _ (hstep.mono le_rfl ?_) (by omega)
    rintro _ ⟨x', r', rfl⟩; dsimp only [st]; light_set (i + 1 : ℕ); exact ⟨x', r', rfl⟩
  case done =>
    rintro _ ⟨x, r, rfl⟩
    dsimp only [st]
    refine ⟨by simp, by simp, fun q hq => ?_, sameOutside_wrote le_rfl⟩
    rw [length_aeStep, hFlen] at hq; rw [wrote_done hq, List.getD_eq_getElem]

end Light.Sec3
