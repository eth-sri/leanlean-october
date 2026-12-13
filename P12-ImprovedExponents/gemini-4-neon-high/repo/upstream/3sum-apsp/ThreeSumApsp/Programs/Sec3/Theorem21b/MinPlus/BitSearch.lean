module

public import ThreeSumApsp.Lang.Lib.Copy
public import ThreeSumApsp.Lang.PolyBounded
public import ThreeSumApsp.Programs.Sec3.Theorem21b.MinPlus.Passes
public import ThreeSumApsp.Programs.Sec3.Theorem21b.MinPlus.Tasks
public import ThreeSumApsp.Spec.Sec3.Theorem21b.BitSearch

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

def mpRounds (U : ℕ) : ℕ := Nat.log 2 (4 * U) + 1

def mpConsts : Stmt :=
  .set 6 (v 0 *' v 0) ;; .set 7 (v 1 +' v 1) ;; .set 8 (v 7 +' v 7) ;;
  .set 9 (k 0 -' v 7) ;; .set 10 (v 7 +' v 8)

def mpPowers : Stmt :=
  .set 11 (k 0) ;; .set 12 (k 1) ;;
  .while (v 12 ≤' v 8) (.store (v 5 +' v 11) (v 12) ;; .set 11 (v 11 +' k 1) ;; .set 12 (v 12 +' v 12))

def mpRound (pPairs pAddc pBump : ℕ) : Stmt :=
  .set 11 (v 11 -' k 1) ;; .set 12 (M (v 5 +' v 11)) ;;
  .call pAddc [v 6, v 12, v 4, v 13] 16 ;;
  .call pPairs [v 0, v 10, v 2, v 3, v 13, v 14, v 15] 16 ;;
  .call pBump [v 6, v 12, v 14, v 4] 16

def mpBody (pPairs pFill pAddc pBump : ℕ) : Stmt :=
  mpConsts ;; mpPowers ;;
  .set 13 (v 5 +' v 11) ;; .set 14 (v 13 +' v 6) ;; .set 15 (v 14 +' v 6) ;;
  .call pFill [v 4, v 6, v 9] 16 ;;
  .while (k 0 <' v 11) (mpRound pPairs pAddc pBump)

def mpTime (T : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ :=
  mpRounds U * (T n (6 * U) + 49 * (n * n) + 70) + 13 * (n * n) + 60

def mpNeed (r : ℕ → ℕ → Need) (n U : ℕ) : Need :=
  ⟨max (r n (6 * U)).word (8 * U + 1), mpRounds U + 2 * (n * n) + (r n (6 * U)).cells, (r n (6 * U)).depth + 1⟩

private def mpLows (x : MatInst) (t : ℕ) : List ℤ := (minPlusList x.n x.A x.B).map (bitLo x.U t)
private def mpAsked (x : MatInst) (t : ℕ) : List ℤ := (mpLows x (t + 1)).map (· + (2 : ℤ) ^ t)
private noncomputable def mpFlags (x : MatInst) (t : ℕ) : List ℤ := pairFlags x.n x.A x.B (mpAsked x t)

private abbrev mpConstsL (x : MatInst) (fr : ℕ) : List ℤ :=
  [x.n, x.U, x.a, x.b, x.c, fr, (x.n * x.n : ℕ), (2 * x.U : ℕ), (4 * x.U : ℕ), -(2 * (x.U : ℤ)), (6 * x.U : ℕ)]

private abbrev mpLocals (x : MatInst) (fr count : ℕ) (power unused : ℤ) : List ℤ :=
  mpConstsL x fr ++ [(count : ℤ), power, (fr + mpRounds x.U : ℕ),
    (fr + mpRounds x.U + x.n * x.n : ℕ), (fr + mpRounds x.U + x.n * x.n + x.n * x.n : ℕ), unused]

private def mpInv (x : MatInst) (μ : ℕ → ℤ) (fr t : ℕ) (σ : State) : Prop :=
  ∃ (power unused : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame (mpLocals x fr t power unused), μ'⟩ ∧
    Seg μ' x.c (mpLows x t) ∧ (∀ i < mpRounds x.U, μ' (fr + i) = 2 ^ i) ∧ KeptBut μ μ' fr x.c (x.n * x.n)

private theorem mpPowRange {U i : ℕ} (hU : 1 ≤ U) (hi : i < mpRounds U) : 0 < (2 : ℤ) ^ i ∧ (2 : ℤ) ^ i ≤ 4 * U :=
  ⟨by positivity, by exact_mod_cast Nat.pow_le_of_le_log (by omega) (by simp only [mpRounds] at hi; omega)⟩

private theorem mpEntryRange {x : MatInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr) (i j : ℕ) :
    -(2 * (x.U : ℤ)) ≤ minPlusEntry x.n x.A x.B i j ∧ minPlusEntry x.n x.A x.B i j ≤ 2 * x.U :=
  abs_le.1 (abs_minPlusEntry_le hpre.n_pos (by positivity) hpre.leA hpre.leB i j)

private theorem mpLowsRange {x : MatInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr) (t q : ℕ) (hq : q < (mpLows x t).length) :
    -(2 * (x.U : ℤ)) ≤ (mpLows x t)[q] ∧ (mpLows x t)[q] ≤ 2 * x.U := by
  simp only [mpLows, minPlusList, List.getElem_map, List.getElem_range]
  exact ⟨le_bitLo _ _ _, (bitLo_le (mpEntryRange hpre _ _).1 _).trans (mpEntryRange hpre _ _).2⟩

private theorem mpRound_spec {P₀ R₀ : Program} {pPairs pAddc pBump : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    {lim : Limits} {d : ℕ} {x : MatInst} {μ : ℕ → ℤ} {fr t : ℕ} {σ : State}
    (hsol : Solves pairsTask P₀ pPairs T r) (haddc : (P₀ ++ R₀)[pAddc]? = some addcBody)
    (hbump : (P₀ ++ R₀)[pBump]? = some bumpBody) (hpre : x.Pre μ fr)
    (hok : (mpNeed r x.n x.U).Ok lim fr d) (ht : t < mpRounds x.U) (hI : mpInv x μ fr (t + 1) σ) :
    Ends lim (P₀ ++ R₀) d (mpRound pPairs pAddc pBump) σ (T x.n (6 * x.U) + 49 * (x.n * x.n) + 42) (mpInv x μ fr t) := by
  obtain ⟨power, unused, μ₀, rfl, hlo, hpows, hkept⟩ := hI
  have hsolW : ((r x.n (6 * x.U)).word : ℤ) ≤ lim.word := le_trans (by exact_mod_cast le_max_left _ _) hok.word
  have hword : 8 * (x.U : ℤ) + 1 ≤ lim.word := le_trans (by exact_mod_cast le_max_right (r x.n (6 * x.U)).word (8 * x.U + 1)) hok.word
  have hcells := hok.cells; have hw := hok.space; have hdepth := hok.depth
  dsimp only [mpNeed] at hcells hdepth
  have hlenLo : (mpLows x (t + 1)).length = x.n * x.n := by simp [mpLows, length_minPlusList]
  have hlenAsk : (mpAsked x t).length = x.n * x.n := by simp [mpAsked, hlenLo]
  have hlenFlg : (mpFlags x t).length = x.n * x.n := by simp [mpFlags, pairFlags]
  have hpow := mpPowRange hpre.U_pos ht
  have habsAsk : ∀ y ∈ mpLows x (t + 1), |y + (2 : ℤ) ^ t| ≤ 6 * (x.U : ℤ) := fun y hy => by
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy; have := mpLowsRange hpre (t + 1) q hq; exact abs_le.2 ⟨by omega, by omega⟩
  light_facts hpre
  unfold mpRound
  light_set t; light_set (2 ^ t) using hpows t ht
  light_call (addc_meets haddc (2 ^ t) (fr + mpRounds x.U) hlo hlenLo (by omega) (by omega)
    fun y hy => (habsAsk y hy).trans (by omega)) with _ μ₁ ⟨sV, sameAddc⟩
  let pi : PairsInst := ⟨x.n, 6 * x.U, x.a, x.b, fr + mpRounds x.U, fr + mpRounds x.U + x.n * x.n, x.A, x.B, mpAsked x t⟩
  have hle6 : ∀ L : List ℤ, AbsLe L x.U → AbsLe L (6 * x.U : ℕ) := fun _ hL y hy => (hL y hy).trans (by push_cast; omega)
  refine Ends.callToThen (T' := T x.n (6 * x.U)) (hsol.meets R₀ pi (fr + mpRounds x.U + x.n * x.n + x.n * x.n)
    ⟨hpre.n_pos, by change 1 ≤ 6 * x.U; omega, hpre.lenA, hpre.lenB, hlenAsk, hpre.segA.keep, hpre.segB.keep, sV,
      hle6 _ hpre.leA, hle6 _ hpre.leB, fun y hy => by
        obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy; exact (habsAsk y' hy').trans (le_of_eq (by simp [pi])),
      by simp only [pi]; omega, by simp only [pi]; omega, by simp only [pi]; omega, by simp only [pi]; omega,
      by simp only [pi]; omega, by simp only [pi]; omega, by simp only [pi]; omega⟩
    ⟨hsolW, by simp only [pairsTask, pi]; omega, hw, by simp only [pairsTask, pi]; omega⟩) ?_ (by simp [pairsTask, pi])
  rintro _ μ₂ ⟨sF, keptSolver⟩
  replace sF : Seg μ₂ (fr + mpRounds x.U + x.n * x.n) (mpFlags x t) := sF
  replace keptSolver : KeptBut μ₁ μ₂ (fr + mpRounds x.U + x.n * x.n + x.n * x.n) (fr + mpRounds x.U + x.n * x.n) (x.n * x.n) := keptSolver
  light_call (bump_meets hbump (2 ^ t) sF hlo.keep ⟨hlenFlg, hlenLo⟩ (by omega) (by omega)
    (fun f hf => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hf; have := flag_mem (∃ k < x.n, x.A.getD (q / x.n * x.n + k) 0 + x.B.getD (k * x.n + q % x.n) 0 < (mpAsked x t).getD q 0); omega)
    (fun y hy => by obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy; exact abs_le.2 (mpLowsRange hpre (t + 1) q hq))
    ⟨by rw [abs_of_pos hpow.1]; omega, by omega⟩) with _ μ₃ ⟨hnew, sameBump⟩
  have hstep : List.zipWith (fun l f => l + (2 : ℤ) ^ t * (1 - f)) (mpLows x (t + 1)) (mpFlags x t) = mpLows x t := by
    refine List.ext_getElem (by simp [mpLows, mpFlags, pairFlags, length_minPlusList]) fun q hq _ => ?_
    have hq' : q < x.n * x.n := by simpa [mpLows, mpFlags, pairFlags, length_minPlusList] using hq
    have hV : (mpAsked x t).getD q 0 = bitLo x.U (t + 1) (minPlusEntry x.n x.A x.B (q / x.n) (q % x.n)) + 2 ^ t := by
      rw [List.getD_eq_getElem _ _ (by omega)]; simp [mpAsked, mpLows, minPlusList]
    simp only [List.getElem_zipWith, mpFlags, pairFlags, mpLows, minPlusList, List.getElem_map, List.getElem_range, hV]
    rw [flag_congr (exists_sum_lt_iff hpre.n_pos x.A x.B (q / x.n) (q % x.n) _), bitLo_step (mpEntryRange hpre _ _).1 t]
  exact ⟨_, _, μ₃, rfl, hstep ▸ hnew, fun i hi => (by light_keep : μ₃ (fr + i) = μ₀ (fr + i)).trans (hpows i hi), by light_keep⟩

theorem mp_spec {P₀ R₀ : Program} {pPairs pFill pAddc pBump : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (hsol : Solves pairsTask P₀ pPairs T r) (hfill : (P₀ ++ R₀)[pFill]? = some fillBody)
    (haddc : (P₀ ++ R₀)[pAddc]? = some addcBody) (hbump : (P₀ ++ R₀)[pBump]? = some bumpBody)
    {lim : Limits} {d : ℕ} {x : MatInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hok : (mpNeed r x.n x.U).Ok lim fr d) :
    Ends lim (P₀ ++ R₀) d (mpBody pPairs pFill pAddc pBump) ⟨frame (mpTask.args x ++ [(fr : ℤ)]), μ⟩
      (mpTime T x.n x.U) fun σ' => mpTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hword : 8 * (x.U : ℤ) + 1 ≤ lim.word := le_trans (by exact_mod_cast le_max_right (r x.n (6 * x.U)).word (8 * x.U + 1)) hok.word
  have hcells := hok.cells; have hw := hok.space; have hdepth := hok.depth
  dsimp only [mpNeed] at hcells hdepth
  have harea : 1 ≤ x.n * x.n := Nat.mul_pos hpre.n_pos hpre.n_pos
  have hltR : 4 * (x.U : ℤ) < 2 ^ mpRounds x.U := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (4 * x.U)
  light_facts hpre
  have hconsts : Ends lim (P₀ ++ R₀) d mpConsts ⟨frame [x.n, x.U, x.a, x.b, x.c, fr], μ⟩ 20 (· = ⟨frame (mpConstsL x fr), μ⟩) := by
    unfold mpConsts
    exact Ends.setToThen (x.n * x.n : ℕ) (Ends.setToThen (2 * x.U : ℕ) (Ends.setToThen (4 * x.U : ℕ)
      (Ends.setToThen (-(2 * (x.U : ℤ))) (Ends.setTo (6 * x.U : ℕ) rfl))))
  have hpows : Ends lim (P₀ ++ R₀) d mpPowers ⟨frame (mpConstsL x fr), μ⟩ (19 * mpRounds x.U + 10)
      (· = ⟨frame (mpConstsL x fr ++ [(mpRounds x.U : ℤ), 2 ^ mpRounds x.U]), wrote μ fr (fun i => 2 ^ i) (mpRounds x.U)⟩) := by
    unfold mpPowers; light_set (0 : ℕ); light_set (2 ^ 0)
    refine Ends.whileBlock (fun i σ => σ = ⟨frame (mpConstsL x fr ++ [(i : ℤ), 2 ^ i]), wrote μ fr (fun i => 2 ^ i) i⟩)
      (mpRounds x.U) (by rw [wrote_zero]; rfl)
      (fun i _ hi hσ => by subst hσ; have := mpPowRange hpre.U_pos hi; exact ⟨by light_side, by simp; omega, by light_side, by rw [← wrote_succ]; simp [update_frame_setLocal, pow_succ, mul_two]⟩)
      (fun _ hσ => by subst hσ; exact ⟨by light_side, by simp; omega, rfl⟩)
  have hsplit : mpRounds x.U * (T x.n (6 * x.U) + 49 * (x.n * x.n) + 70) =
      mpRounds x.U * (T x.n (6 * x.U) + 49 * (x.n * x.n) + 42 + 4) + 24 * mpRounds x.U := by ring
  unfold mpBody mpTime
  light_piece hconsts with _ rfl
  light_piece hpows with _ rfl
  light_set (fr + mpRounds x.U : ℕ); light_set (fr + mpRounds x.U + x.n * x.n : ℕ); light_set (fr + mpRounds x.U + x.n * x.n + x.n * x.n : ℕ)
  light_call (fill_meets hfill (dst := x.c) (n := x.n * x.n) (x := -(2 * (x.U : ℤ))) hw (by omega)) with r₁ μ₁ ⟨sLo, sameFill⟩
  have htop : mpLows x (mpRounds x.U) = List.replicate (x.n * x.n) (-(2 * (x.U : ℤ))) :=
    List.ext_getElem (by simp [mpLows, length_minPlusList]) fun q hq _ => by
      simp only [mpLows, minPlusList, List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact bitLo_top (by linarith [(mpEntryRange hpre (q / x.n) (q % x.n)).2])
  have hzero : mpLows x 0 = minPlusList x.n x.A x.B :=
    List.ext_getElem (by simp [mpLows, length_minPlusList]) fun q hq _ => by
      simp only [mpLows, minPlusList, List.getElem_map, List.getElem_range]; exact bitLo_zero (mpEntryRange hpre _ _).1
  refine (Ends.whileConst (fun j σ => mpInv x μ fr (mpRounds x.U - j) σ) (mpRounds x.U)
    (T x.n (6 * x.U) + 49 * (x.n * x.n) + 42)
    (by rw [Nat.sub_zero]; exact ⟨2 ^ mpRounds x.U, r₁, μ₁, rfl, htop ▸ sLo, fun i hi => (sameFill _ (by omega)).trans (wrote_done hi), by light_keep⟩)
    (fun j σ₂ hj hI₂ => by
      obtain ⟨t, ht⟩ : ∃ t, mpRounds x.U - j = t + 1 := ⟨mpRounds x.U - j - 1, by omega⟩
      rw [show mpRounds x.U - (j + 1) = t by omega]; rw [ht] at hI₂
      have hloc : σ₂.loc 11 = (t + 1 : ℕ) := by obtain ⟨_, _, _, rfl, _⟩ := hI₂; rfl
      exact ⟨⟨by simp; omega, trivial⟩, by light_norm [hloc]; omega, mpRound_spec hsol haddc hbump hpre hok (by omega) hI₂⟩)
    (fun σ₂ hI₂ => by
      rw [Nat.sub_self] at hI₂; have hloc : σ₂.loc 11 = (0 : ℕ) := by obtain ⟨_, _, _, rfl, _⟩ := hI₂; rfl
      exact ⟨⟨by simp; omega, trivial⟩, by light_norm [hloc]; omega, hI₂⟩)
    (by light_time)).mono le_rfl (by rintro _ ⟨_, _, μ', rfl, hlo, _, hkept⟩; exact ⟨hzero ▸ hlo, hkept⟩)

theorem polyNeed_mpNeed {r : ℕ → ℕ → Need} (hr : PolyNeed r) : PolyNeed (mpNeed r) := by
  unfold mpNeed mpRounds; poly_need [hr.word, hr.cells, hr.depth]

theorem isHost_mp : IsHost pairsTask mpTask mpTime mpNeed :=
  ⟨fun P p T r hs => ⟨[fillBody, addcBody, bumpBody, mpBody p P.length (P.length + 1) (P.length + 2)],
    P.length + 3, mpBody p P.length (P.length + 1) (P.length + 2), by simp, fun R lim d x μ fr hpre hok => by
      rw [List.append_assoc]; exact mp_spec hs (by simp) (by simp) (by simp) hpre hok⟩,
   fun _ hr => polyNeed_mpNeed hr⟩

end Light.Sec3
