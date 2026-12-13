module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Hashing.CountPrime
public import ThreeSumApsp.Programs.Sec3.Theorem17.Parameters.Primes
public import ThreeSumApsp.Spec.Sec3.Theorem17.Choice

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

structure ChNums : Type where
  (pPrimes pBitLen pCountPrime : ℕ)
  cp : CpNums
  (pSqrt pSieve : ℕ)

structure ChCtx (P : Program) (ν : ChNums) : Prop where
  hPrimes : P[ν.pPrimes]? = some (primesBody ν.pSqrt ν.pSieve)
  hBitLen : P[ν.pBitLen]? = some bitLenBody
  hCountPrime : P[ν.pCountPrime]? = some (countPrimeBody ν.cp)
  cp : CpCtx P ν.cp
  primes : Primes.Ctx P ν.pSqrt ν.pSieve

def choosePrimeBody (ν : ChNums) : Stmt :=
  .call ν.pPrimes [v 6, v 5] 7 ;; .call ν.pBitLen [v 1] 8 ;;
  .set 9 (k 0) ;; .set 10 (k 1) ;; .while (v 10 <' v 0) (.set 10 (v 10 +' v 10) ;; .set 9 (v 9 +' k 1)) ;;
  .set 11 (v 6 +' v 7) ;; .set 15 (k 0) ;; .set 16 (k 0) ;;
  .for 12 (v 7) (
    .set 13 (M (v 6 +' v 12)) ;;
    .call ν.pCountPrime [v 0, v 2, v 3, v 4, v 13, v 8, v 9, v 10, v 11] 14 ;;
    .ite (v 12 =' k 0) (.set 15 (v 13) ;; .set 16 (v 14))
      (.ite (v 14 <' v 16) (.set 15 (v 13) ;; .set 16 (v 14)) .skip)) ;;
  .set 0 (v 15)

def chooseCells (n U D : ℕ) : ℕ := Nat.sqrt D + countCells n (Nat.sqrt D) (bitLen U) (Nat.clog 2 n)

def chooseTime (n U D : ℕ) : ℕ :=
  tPrimes D + tBitLen U + 12 * Nat.clog 2 n +
    Nat.sqrt D * (countTime n (Nat.sqrt D) (bitLen U) (Nat.clog 2 n) + 50) + 60

structure ChoosePrimePre (lim : Limits) (d : ℕ) (μ : ℕ → ℤ) (x : TriInst) (D w : ℕ) : Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  inst : x.Pre μ w
  cells : w + chooseCells x.n x.U D ≤ lim.space
  wordD : ((4 * D + 4 : ℕ) : ℤ) ≤ lim.word
  wordU : ((2 * x.U + 2 : ℕ) : ℤ) ≤ lim.word
  wordN : ((2 * x.n + 1 : ℕ) : ℤ) ≤ lim.word
  wordDbl : ((Nat.sqrt D * 2 ^ (bitLen x.U + 1) : ℕ) : ℤ) ≤ lim.word
  wordStr : ((4 * (16 ^ Nat.clog 2 x.n * Nat.sqrt D) : ℕ) : ℤ) ≤ lim.word
  wordSum : ((x.n * x.n * (16 ^ Nat.clog 2 x.n * Nat.sqrt D) : ℕ) : ℤ) ≤ lim.word
  depth : d + 2 * Nat.clog 2 x.n + 3 ≤ lim.depth

theorem primes_meets {μ : ℕ → ℤ} {q dst pSqrt pSieve D : ℕ} (hP : P[q]? = some (primesBody pSqrt pSieve))
    (C : Primes.Ctx P pSqrt pSieve) (hw : (lim.space : ℤ) ≤ lim.word)
    (hD : ((4 * D + 4 : ℕ) : ℤ) ≤ lim.word) (hdst : dst + (2 * Nat.sqrt D + 1) ≤ lim.space) (hd : d < lim.depth) :
    Meets lim P q d [dst, D] μ (tPrimes D) fun r μ' =>
      r = ((primesList D).length : ℕ) ∧ SegN μ' dst (primesList D) ∧ SameOutside μ μ' dst (2 * Nat.sqrt D + 1) :=
  Meets.of_body hP (primes_spec C hw hD hdst hd)

theorem bitLen_meets {μ : ℕ → ℤ} {q U : ℕ} (hP : P[q]? = some bitLenBody)
    (hU : ((2 * U + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P q d [U] μ (tBitLen U) fun r μ' => r = (bitLen U : ℕ) ∧ μ' = μ :=
  Meets.of_body hP (bitLen_spec hU)

theorem choosePrime_meets {ν : ChNums} {μ : ℕ → ℤ} {x : TriInst} {D w q : ℕ}
    (hP : P[q]? = some (choosePrimeBody ν)) (ctx : ChCtx P ν) (pre : ChoosePrimePre lim d μ x D w) :
    Meets lim P q d [x.n, x.U, x.ab, x.bc, x.ac, D, w] μ (chooseTime x.n x.U D) fun r μ' =>
      r = (chosenPrime x.n D x.AB x.BC x.AC : ℕ) ∧ SameOutside μ μ' w (chooseCells x.n x.U D) := by
  refine Meets.of_body hP ?_
  have hw := pre.space_le; have cells : w + (Nat.sqrt D + countCells x.n (Nat.sqrt D) (bitLen x.U) (Nat.clog 2 x.n)) ≤ lim.space := pre.cells
  have depth := pre.depth; have hprimes := length_primesList_le D
  have hroom : Nat.sqrt D + 1 ≤ countCells x.n (Nat.sqrt D) (bitLen x.U) (Nat.clog 2 x.n) := by
    have hle : Nat.sqrt D ≤ 4 ^ Nat.clog 2 x.n * Nat.sqrt D := Nat.le_mul_of_pos_left _ (by positivity)
    unfold countCells; generalize 4 ^ Nat.clog 2 x.n * Nat.sqrt D = A at hle ⊢; generalize 2 ^ Nat.clog 2 x.n = B; omega
  have hloop : (primesList D).length * (countTime x.n (Nat.sqrt D) (bitLen x.U) (Nat.clog 2 x.n) + 36) ≤
      Nat.sqrt D * (countTime x.n (Nat.sqrt D) (bitLen x.U) (Nat.clog 2 x.n) + 50) :=
    Nat.mul_le_mul (length_primesList_le D) (by omega)
  unfold choosePrimeBody chooseTime
  light_call (primes_meets (dst := w) ctx.hPrimes ctx.primes hw pre.wordD (by omega) (by omega)) with _ μ₁ ⟨rfl, seg, rest⟩
  light_call (bitLen_meets ctx.hBitLen pre.wordU) with _ μ₂ ⟨rfl, hμ⟩
  rw [hμ]
  have hlevel : Ends lim P d (.while (v 10 <' v 0) (.set 10 (v 10 +' v 10) ;; .set 9 (v 9 +' k 1)))
      ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, D, w, (primesList D).length, bitLen x.U, (0 : ℕ), (1 : ℕ)], μ₁⟩ (12 * Nat.clog 2 x.n + 4)
      (· = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, D, w, (primesList D).length, bitLen x.U, (Nat.clog 2 x.n : ℕ), (2 ^ Nat.clog 2 x.n : ℕ)], μ₁⟩) := by
    have test : ∀ j, 2 ^ j < x.n ↔ j < Nat.clog 2 x.n := fun _ => (Nat.lt_clog_iff_pow_lt (by norm_num)).symm
    have hword := pre.wordN; push_cast at hword
    generalize Nat.clog 2 x.n = L at test
    refine Ends.whileBlock (fun j σ => σ = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, D, w, (primesList D).length, bitLen x.U, j, (2 ^ j : ℕ)], μ₁⟩) L (by simp)
      (fun j _ hj hσ => by
        subst hσ; have hlt := (test j).2 hj; have hjlt : j < 2 ^ j := Nat.lt_two_pow_self
        rw [pow_succ, Nat.mul_two]; generalize 2 ^ j = r at hlt hjlt
        exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩)
      (fun _ hσ => by subst hσ; have hnot := mt (test L).1 (lt_irrefl L); generalize 2 ^ L = r at hnot; exact ⟨by light_side, by light_side, rfl⟩)
  light_set (0 : ℕ); light_set (1 : ℕ)
  light_piece hlevel with _ rfl
  light_set (w + (primesList D).length : ℕ); light_set 0; light_set 0
  let cF : ℕ → ℤ := fun p => countOf x.n p x.AB x.BC x.AC
  let Bsf : ℕ → ℤ → ℤ → Prop := fun i best cnt =>
    (i = 0 ∧ best = 0) ∨ (1 ≤ i ∧ best = (bestOf (fun q => (cF q).toNat) (primesList D) i : ℕ) ∧
      cnt = cF (bestOf (fun q => (cF q).toNat) (primesList D) i) ∧ 0 ≤ cnt)
  refine Ends.next _ (Ends.for (fun i σ => ∃ (q c best cnt : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, D, w, (primesList D).length, bitLen x.U, Nat.clog 2 x.n,
        (2 ^ Nat.clog 2 x.n : ℕ), (w + (primesList D).length : ℕ), i, q, c, best, cnt], μ'⟩ ∧
      Bsf i best cnt ∧ SegN μ' w (primesList D) ∧ SameOutside μ μ' w (chooseCells x.n x.U D))
    (primesList D).length (countTime x.n (Nat.sqrt D) (bitLen x.U) (Nat.clog 2 x.n) + 28)
    ⟨0, 0, 0, 0, μ₁, by simp [update_frame_setLocal], Or.inl ⟨rfl, rfl⟩, seg, rest.mono le_rfl (by unfold chooseCells; omega)⟩
    (fun i _ hi _ ⟨_, _, best, cnt, μ', hσ, hbest, seg', rest'⟩ => by
      subst hσ
      have hmem : (primesList D)[i] ∈ primesList D := List.getElem_mem hi
      have hqS := le_sqrt_of_mem_primesList hmem
      have htime := countTime_mono hqS x.n (bitLen x.U) (Nat.clog 2 x.n)
      have hcells := countCells_mono hqS x.n (bitLen x.U) (Nat.clog 2 x.n)
      have hread : μ' (w + i) = ((primesList D)[i] : ℕ) := by rw [seg' i (by simpa using hi), List.getElem_map]
      have hcp : CountPrimePre lim (d + 1) μ' x (primesList D)[i] (bitLen x.U) (Nat.clog 2 x.n) (w + (primesList D).length) :=
        ⟨hw, pre.inst.keep.mono (Nat.le_add_right _ _), (mem_primesList.1 hmem).1.one_le, rfl, Nat.lt_size_self x.U, by omega,
         le_trans (by exact_mod_cast Nat.mul_le_mul_right _ hqS) pre.wordDbl,
         le_trans (by exact_mod_cast Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hqS)) pre.wordStr,
         le_trans (by exact_mod_cast Nat.mul_le_mul_left (x.n * x.n) (Nat.mul_le_mul_left _ hqS)) pre.wordSum, by omega⟩
      light_set ((primesList D)[i] : ℕ) using hread
      refine Ends.callToThen (countPrime_meets ctx.hCountPrime ctx.cp hcp) (fun _ μ'' ⟨hct, rest''⟩ => by
        subst hct
        have hkeep : Ends lim P d (.ite (v 12 =' k 0) (.set 15 (v 13) ;; .set 16 (v 14))
              (.ite (v 14 <' v 16) (.set 15 (v 13) ;; .set 16 (v 14)) .skip))
            ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, D, w, (primesList D).length, bitLen x.U, Nat.clog 2 x.n,
              (2 ^ Nat.clog 2 x.n : ℕ), (w + (primesList D).length : ℕ), i, (primesList D)[i], cF (primesList D)[i], best, cnt], μ''⟩ 12
            (· = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, D, w, (primesList D).length, bitLen x.U, Nat.clog 2 x.n,
              (2 ^ Nat.clog 2 x.n : ℕ), (w + (primesList D).length : ℕ), i, (primesList D)[i], cF (primesList D)[i],
              (if i = 0 ∨ cF (primesList D)[i] < cnt then ((primesList D)[i] : ℕ) else best),
              (if i = 0 ∨ cF (primesList D)[i] < cnt then cF (primesList D)[i] else cnt)], μ''⟩) :=
          Ends.block ⟨by simp; omega, by by_cases hi0 : i = 0 <;> by_cases hc0 : cF (primesList D)[i] < cnt <;> simp [update_frame_setLocal, hi0, hc0]⟩ (by simp)
        refine hkeep.mono (by simp; omega) fun _ h => by
          subst h
          have hc0 : 0 ≤ cF (primesList D)[i] := by dsimp only [cF]; rw [countOf_eq x.n x.AB x.BC x.AC (by have := (mem_primesList.1 hmem).1.one_le; omega)]; exact Int.natCast_nonneg _
          have hbsf : Bsf (i + 1) (if i = 0 ∨ cF (primesList D)[i] < cnt then ((primesList D)[i] : ℕ) else best)
              (if i = 0 ∨ cF (primesList D)[i] < cnt then cF (primesList D)[i] else cnt) := by
            refine Or.inr ⟨Nat.succ_pos i, ?_⟩
            obtain ⟨rfl, _⟩ | ⟨hi1, rfl, rfl, hcnt⟩ := hbest
            · rw [show bestOf (fun q => (cF q).toNat) (primesList D) 1 = (primesList D)[0] from (bestOf_one _ _).trans (List.getD_eq_getElem _ _ hi)]; simp [hc0]
            · have hcmp : (cF (primesList D)[i]).toNat < (cF (bestOf (fun q => (cF q).toNat) (primesList D) i)).toNat ↔
                  cF (primesList D)[i] < cF (bestOf (fun q => (cF q).toNat) (primesList D) i) := by omega
              rw [bestOf_succ _ _ hi1 hi]; simp only [hcmp, show i ≠ 0 by omega, false_or]; split_ifs <;> simp [hc0, hcnt]
          exact ⟨by simp, ((primesList D)[i] : ℕ), cF (primesList D)[i], _, _, μ'', by simp [update_frame_setLocal], hbsf, seg'.keep, rest'.trans (rest''.mono (by omega) (by unfold chooseCells; omega))⟩)
        (hT := by simp; omega))
    (fun _ _ ⟨_, _, best, _, μ', hσ, hbest, _, rest'⟩ => by
      subst hσ
      refine Ends.setTo best ⟨?_, rest'⟩ (hT := by simp; ring_nf at hloop ⊢; omega)
      change best = (((primesList D).argmin fun q => (cF q).toNat).getD 0 : ℕ)
      obtain ⟨hnil, rfl⟩ | ⟨_, rfl, _, _⟩ := hbest
      · rw [List.eq_nil_of_length_eq_zero hnil]; rfl
      · rw [bestOf_length])
    (fun _ _ _ _ ⟨_, _, _, _, _, hσ, _⟩ => by subst hσ; simp) (hT := le_rfl)) (by simp; ring_nf at hloop ⊢; omega)

end Light.Sec3
