module

public import ThreeSumApsp.Lang.PolyBounded
public import ThreeSumApsp.Programs.Sec3.Theorem21b.Apsp.Passes
public import ThreeSumApsp.Programs.Tasks

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

def apRound (pMP pClip : ℕ) : Stmt :=
  .call pMP [v 0, v 8, v 5, v 5, v 10, v 11] 13 ;;
  .call pClip [v 6, v 7, v 8, v 10, v 5] 13 ;;
  .set 12 (v 12 +' v 12)

def apBody (pMP pInit pClip pOut : ℕ) : Stmt :=
  .set 6 (v 0 *' v 0) ;; .set 7 (v 0 *' v 1) ;; .set 8 (k 3 *' v 7) ;;
  .set 10 (v 5 +' v 6) ;; .set 11 (v 10 +' v 6) ;;
  .call pInit [v 0, v 8, v 2, v 3, v 5] 13 ;; .set 12 (k 1) ;;
  .while (v 12 <' v 0) (apRound pMP pClip) ;;
  .call pOut [v 6, v 8, v 5, v 4] 13

def apTime (T : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ :=
  Nat.clog 2 n * (T n (3 * (n * U)) + 23 * (n * n) + 29) + 53 * (n * n) + 17 * n + 65

def apNeed (r : ℕ → ℕ → Need) (n U : ℕ) : Need :=
  ⟨max (r n (3 * (n * U))).word (3 * (n * U)), 2 * (n * n) + (r n (3 * (n * U))).cells, (r n (3 * (n * U))).depth + 1⟩

private abbrev apLocals (x : GraphInst) (fr : ℕ) (pw res : ℤ) : List ℤ :=
  [x.n, x.U, x.adj, x.w, x.out, fr, (x.n * x.n : ℕ), (x.n * x.U : ℕ), 3 * (x.n * x.U : ℕ), 0,
    (fr + x.n * x.n : ℕ), (fr + 2 * (x.n * x.n) : ℕ), pw, res]

private def apInv (x : GraphInst) (μ : ℕ → ℤ) (fr t : ℕ) (σ : State) : Prop :=
  ∃ (res : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame (apLocals x fr (2 ^ t : ℕ) res), μ'⟩ ∧
    Seg μ' fr (squareList x.n x.U x.ADJ x.W t) ∧ Kept μ μ' fr

theorem ap_spec {P₀ R₀ : Program} {pMP pInit pClip pOut : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    {lim : Limits} {d : ℕ} {x : GraphInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hsol : Solves mpTask P₀ pMP T r) (hinit : (P₀ ++ R₀)[pInit]? = some apInitBody)
    (hclip : (P₀ ++ R₀)[pClip]? = some clipBody) (hout : (P₀ ++ R₀)[pOut]? = some apOutBody)
    (hpre : x.Pre μ fr) (hok : (apNeed r x.n x.U).Ok lim fr d) :
    Ends lim (P₀ ++ R₀) d (apBody pMP pInit pClip pOut) ⟨frame (apTask.args x ++ [(fr : ℤ)]), μ⟩
      (apTime T x.n x.U) fun σ' => apTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hw := hok.space
  have hbigW : 3 * ((x.n : ℤ) * x.U) ≤ lim.word := by exact_mod_cast le_trans (Nat.cast_le.2 (le_max_right _ _)) hok.word
  have hsolW : ((r x.n (3 * (x.n * x.U))).word : ℤ) ≤ lim.word := le_trans (by exact_mod_cast le_max_left _ _) hok.word
  have hcells := hok.cells; have hdepth := hok.depth; dsimp only [apNeed] at hcells hdepth
  have hnn : x.n ≤ x.n * x.n := Nat.le_mul_of_pos_left _ hpre.n_pos
  have hnU : 1 ≤ x.n * x.U := Nat.mul_pos hpre.n_pos hpre.U_pos
  have := hpre.belowADJ; have := hpre.belowW; have := hpre.belowOut
  have hsquare : (0 : ℤ) ≤ (x.n : ℤ) * x.n := by positivity
  have hthresh : (0 : ℤ) ≤ (x.n : ℤ) * x.U := by positivity
  unfold apBody apTime
  change Ends _ _ _ _ ⟨frame [(x.n : ℤ), x.U, x.adj, x.w, x.out, fr], μ⟩ _ _
  light_set (x.n * x.n : ℕ); light_set (x.n * x.U : ℕ); light_set (3 * (x.n * x.U : ℕ))
  light_set (fr + x.n * x.n : ℕ); light_set (fr + 2 * (x.n * x.n) : ℕ)
  light_call (apInit_meets hinit (INF := 3 * (x.n * x.U : ℕ)) (A := fr) hpre.n_pos hpre.lenADJ hpre.lenW
    hpre.segADJ hpre.segW hw (by omega) (by omega) (by omega) (Or.inl hpre.belowADJ) (Or.inl hpre.belowW)) with r₁ μ₁ ⟨hseg₁, hsame₁⟩
  light_set (2 ^ 0 : ℕ)
  refine Ends.next _ (Ends.whileConst (apInv x μ fr) (Nat.clog 2 x.n) (T x.n (3 * (x.n * x.U)) + 23 * (x.n * x.n) + 25)
    ⟨r₁, μ₁, rfl, hseg₁, fun a ha => hsame₁ a (Or.inl ha)⟩
    (fun t σ ht hσ => by
      have hpow : 2 ^ t < x.n := Nat.pow_lt_of_lt_clog ht
      obtain ⟨res, μ', rfl, hseg, hkept⟩ := hσ
      refine ⟨⟨trivial, trivial⟩, by simpa using (by exact_mod_cast hpow : ((2 : ℤ) ^ t < x.n)), ?_⟩
      set L := squareList x.n x.U x.ADJ x.W t
      have hlen : L.length = x.n * x.n := length_squareList _ _ _ _ _
      have hlenP : (minPlusList x.n L L).length = x.n * x.n := length_minPlusList _ _ _
      have hle := abs_squareList_le hpre.n_pos hpre.U_pos hpre.leW hpre.noNegativeCycle t
      unfold apRound
      refine Ends.callToThen (hsol.meets R₀ (⟨x.n, 3 * (x.n * x.U), fr, fr, fr + x.n * x.n, L, L⟩ : MatInst) (fr + 2 * (x.n * x.n))
        ⟨hpre.n_pos, by simp only; omega, hlen, hlen, hseg, hseg, hle, hle, by simp only; omega, by simp only; omega, by simp only; omega, Or.inl le_rfl, Or.inl le_rfl⟩
        ⟨by simp only [mpTask]; omega, by simp only [mpTask]; omega, hw, by simp only [mpTask]; omega⟩) ?_ (by simp [mpTask]) (by omega) (by simp [mpTask]; omega)
      rintro r₁ μ₁ ⟨hprod, hkept₁⟩; simp only at hprod hkept₁
      refine Ends.callToThen (clip_meets hclip (thr := (x.n * x.U : ℕ)) (INF := 3 * (x.n * x.U : ℕ)) (dst := fr) hprod hw (by omega) (by omega) (Or.inr (by omega)))
        ?_ (by simp [hlenP]) (by omega) (by simp [mpTask, hlenP]; omega)
      rintro r₂ μ₂ ⟨hseg₂, hsame₂⟩; rw [hlenP] at hsame₂
      refine Ends.setTo (2 ^ (t + 1) : ℕ) ⟨r₂, μ₂, rfl, hseg₂, fun a ha => by light_keep⟩ ?_ (by simp [mpTask, hlenP]; omega)
      have : (2 : ℤ) ^ t < x.n := (by exact_mod_cast hpow); have : (0 : ℤ) ≤ 2 ^ t := (by positivity)
      simp [abs_le, pow_succ]; omega)
    (fun σ hσ => by
      have hpow : x.n ≤ 2 ^ Nat.clog 2 x.n := Nat.le_pow_clog (by norm_num) x.n
      obtain ⟨res, μ', rfl, hseg, hkept⟩ := hσ
      have hlen : (squareList x.n x.U x.ADJ x.W (Nat.clog 2 x.n)).length = x.n * x.n := length_squareList _ _ _ _ _
      refine ⟨⟨trivial, trivial⟩, by simpa using (by exact_mod_cast hpow : ((x.n : ℤ) ≤ 2 ^ Nat.clog 2 x.n)),
        (Ends.callTo (apOut_meets hout (INF := 3 * (x.n * x.U : ℕ)) (out := x.out) hseg hw (by omega) (by omega) (Or.inr (by omega)))
          (fun _ μ₂ ⟨hans, hsame₂⟩ => by
            rw [hlen] at hsame₂
            obtain ⟨dist, hdist, hentries⟩ := squareList_distances hpre.n_pos hpre.U_pos hpre.leW hpre.noNegativeCycle
            refine ⟨⟨dist, hdist, fun i j => ?_⟩, fun a ⟨ha, ho⟩ => (hsame₂ a ho).trans (hkept a ha)⟩
            have hq : i.val * x.n + j.val < (squareList x.n x.U x.ADJ x.W (Nat.clog 2 x.n)).length := by rw [length_squareList]; exact Nat.mul_add_lt_mul i.isLt j.isLt
            obtain ⟨htop, hfin⟩ := hentries i j; rw [entry, List.getD_eq_getElem _ _ hq] at htop hfin
            obtain ⟨hz, h1⟩ := hans _ hq
            exact ⟨fun h => hz (htop h), fun z hz' => let ⟨hv, hne⟩ := hfin z hz'; hv ▸ h1 (hv ▸ hne)⟩)
          (by simp [hlen]) (hT := by rw [hlen])).mono (by light_time) fun _ h => h⟩) le_rfl)

theorem polyNeed_apNeed {r : ℕ → ℕ → Need} (hr : PolyNeed r) : PolyNeed (apNeed r) := by
  unfold apNeed; poly_need [hr.word, hr.cells, hr.depth]

theorem isHost_ap : IsHost mpTask apTask apTime apNeed :=
  ⟨fun P p T r hs => ⟨[apInitBody, clipBody, apOutBody, apBody p P.length (P.length + 1) (P.length + 2)],
    P.length + 3, apBody p P.length (P.length + 1) (P.length + 2), by simp, fun R lim d x μ fr hpre hok => by
      rw [List.append_assoc]; exact ap_spec hs (by simp) (by simp) (by simp) hpre hok⟩,
   fun _ hr => polyNeed_apNeed hr⟩

end Light.Sec3
