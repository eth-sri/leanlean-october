module

public import ImprovedExponents.AllEdges.Model
public import ImprovedExponents.AllEdges.Host.BruteAE
public import ImprovedExponents.Pipeline.HostBound
public import ThreeSumApsp.Lang.PolyBounded

@[expose] public section

namespace ImprovedExponents.AllEdges

open Light Light.Sec3 ThreeSumApsp ThreeSumApsp.Spec

def scanFlags : Stmt :=
  .set 7 (k 0) ;;
  .for 6 (v 8) (.ite (k 0 <' M (v 5 +' v 6)) (.set 7 (k 1)) .skip) ;;
  .set 0 (v 7)

def etFromAeBody (pAE : ℕ) : Stmt :=
  .set 8 (v 0 *' v 0) ;; .call pAE [v 0, v 1, v 2, v 3, v 4, v 5, v 5 +' v 8] 7 ;; scanFlags

def etFromAeTime (Tn : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ := Tn n U + 24 * (n * n) + 40

def etFromAeNeed (need : ℕ → ℕ → Need) (n U : ℕ) : Need :=
  ⟨max (need n U).word (n * n + 100), (need n U).cells + n * n, (need n U).depth + 1⟩

private theorem scanFlags_spec {lim : Limits} {P : Program} {d fr : ℕ} {r₁ : ℤ} {x : TriInst}
    {μ μ₁ : ℕ → ℤ} (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hfrnn : ((fr + x.n * x.n : ℕ) : ℤ) ≤ lim.space)
    (hseg : Seg μ₁ fr (aeFlags x.n x.AB x.BC x.AC)) (hkept : Kept μ μ₁ fr) :
    Ends lim P d scanFlags
      ⟨frame [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr, 0, r₁, (x.n * x.n : ℕ)], μ₁⟩
      (24 * (x.n * x.n) + 12)
      fun σ => σ.loc 0 = flag (triOf x.n x.AB x.BC x.AC).HasZeroTriangle ∧ Kept μ σ.mem fr := by
  unfold scanFlags
  light_set (0 : ℕ)
  let P_any (k : ℕ) : Prop := ∃ q < k, (aeFlags x.n x.AB x.BC x.AC).getD q 0 = 1
  have hinv : Ends lim P d (.for 6 (v 8) (.ite (k 0 <' M (v 5 +' v 6)) (.set 7 (k 1)) .skip))
      ⟨frame [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr, 0, 0, (x.n * x.n : ℕ)], μ₁⟩
      ((x.n * x.n) * 24 + 6)
      (· = ⟨frame [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr, (x.n * x.n : ℕ),
        flag (P_any (x.n * x.n)), (x.n * x.n : ℕ)], μ₁⟩) := by
    refine Ends.for (fun i σ => σ = ⟨frame [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr, i,
        flag (P_any i), (x.n * x.n : ℕ)], μ₁⟩) (x.n * x.n) 16
      (by simp [P_any, flag, update_frame_setLocal]) ?_ (by rintro _ - rfl; rfl)
      (by rintro _ _ - - rfl; simp) (hT := by simp)
    rintro i _ hi - rfl
    have hread : μ₁ (fr + i) = (aeFlags x.n x.AB x.BC x.AC).getD i 0 := by
      simpa [List.getD_eq_getElem?_getD, hi] using hseg i (by simp [hi])
    have haddr : ((fr : ℤ) + (i : ℤ)).toNat = fr + i := by omega
    have hval : (aeFlags x.n x.AB x.BC x.AC).getD i 0 = 0 ∨
        (aeFlags x.n x.AB x.BC x.AC).getD i 0 = 1 := by
      rw [aeFlags_getD _ _ _ hi]; simp only [flag]; split_ifs <;> simp
    have hite : Ends lim P d (.ite (k 0 <' M (v 5 +' v 6)) (.set 7 (k 1)) .skip)
        ⟨frame [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr, i, flag (P_any i), (x.n * x.n : ℕ)], μ₁⟩ 16
        (· = ⟨frame [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr, i, flag (P_any (i + 1)),
          (x.n * x.n : ℕ)], μ₁⟩) := by
      refine Ends.iteLast (fun ht => ?_) (fun hf => ?_) (by light_side [haddr, hread])
      · have h1 : (aeFlags x.n x.AB x.BC x.AC).getD i 0 = 1 := by
          simp [Cond.Holds, haddr, hread, List.getD_eq_getElem?_getD] at ht hval ⊢; omega
        exact (Ends.setTo (1 : ℕ) rfl (by light_side) (hT := by simp)).mono le_rfl
          fun _ hσ => by subst hσ; simp [setLocal, flag_eq_one_iff.2 (show P_any (i + 1) from ⟨i, Nat.lt_succ_self i, h1⟩)]
      · have h0 : (aeFlags x.n x.AB x.BC x.AC).getD i 0 = 0 := by
          simp [Cond.Holds, haddr, hread, List.getD_eq_getElem?_getD] at hf hval ⊢; omega
        exact Ends.skip (by rw [flag_congr (show P_any (i + 1) ↔ P_any i from
          ⟨fun ⟨q, hq, hq1⟩ => by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hq) with hlt | rfl
            · exact ⟨q, hlt, hq1⟩
            · omega,
          fun ⟨q, hq, hq1⟩ => ⟨q, Nat.lt_succ_of_lt hq, hq1⟩⟩)])
    exact hite.mono le_rfl fun _ hσ => ⟨by subst hσ; simp, by subst hσ; simp [update_frame_setLocal]⟩
  light_piece hinv with _ rfl
  have hfl : |flag (P_any (x.n * x.n))| ≤ 1 := by by_cases h : P_any (x.n * x.n) <;> simp [flag, h]
  refine (Ends.setTo (flag (P_any (x.n * x.n))) rfl (by light_side)
    (hT := by simp; omega)).mono le_rfl fun _ hσ => ?_
  subst hσ; refine ⟨?_, hkept⟩
  simp only [frame, setLocal, List.getD_cons_zero]
  refine flag_congr ⟨?_, ?_⟩
  · rintro ⟨q, hq, h1⟩
    rw [aeFlags_getD _ _ _ hq, flag_eq_one_iff] at h1; obtain ⟨c, hc, hsum⟩ := h1
    have hqeq : q / x.n * x.n + q % x.n = q := by rw [Nat.mul_comm, Nat.div_add_mod]
    exact ⟨⟨q / x.n, Nat.div_lt_of_lt_mul hq⟩,
      ⟨q % x.n, Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hq))⟩, ⟨c, hc⟩,
      by simpa [TriangleInstance.IsZeroTriangle, TriangleInstance.S, triOf, hqeq] using hsum⟩
  · rintro ⟨a, b, c, hsum⟩
    refine ⟨a.1 * x.n + b.1, Nat.mul_add_lt_mul a.2 b.2, ?_⟩
    rw [aeFlags_getD _ _ _ (Nat.mul_add_lt_mul a.2 b.2), flag_eq_one_iff]
    have hn : 0 < x.n := Nat.zero_lt_of_lt a.2
    rw [show (a.1 * x.n + b.1) / x.n = a.1 by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt b.2, Nat.add_zero],
      show (a.1 * x.n + b.1) % x.n = b.1 by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]]
    exact ⟨c.1, c.2, by simpa [TriangleInstance.IsZeroTriangle, TriangleInstance.S, triOf] using hsum⟩

theorem isHost_etFromAe : IsHost aeTask etTask etFromAeTime etFromAeNeed := by
  refine ⟨fun P pAE Tn need hsol => ⟨[etFromAeBody pAE], P.length, etFromAeBody pAE, by simp,
    fun R lim d x μ fr hpre hok => ?_⟩, fun need h => by
      have hw : PolyBounded (fun n U => max (need n U).word (n * n + 100)) :=
        (show PolyBounded (fun n U => (need n U).word + (n * n + 100)) by growth_poly [h.word]).of_le
          fun _ _ => by omega
      exact PolyBounded.polyNeed hw (by dsimp [etFromAeNeed]; growth_poly [h.cells])
        (by dsimp [etFromAeNeed]; growth_poly [h.depth])⟩
  have hw := hok.space; have hcells := hok.cells; have hdepth := hok.depth; have hword := hok.word
  simp only [etTask, etFromAeNeed] at hcells hdepth hword
  have h100 : (100 : ℤ) ≤ lim.word := by omega
  have hnn : ((x.n * x.n : ℕ) : ℤ) ≤ lim.word := by omega
  have hfrnn : ((fr + x.n * x.n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : fr + x.n * x.n ≤ lim.space)
  let xAE : AeInst := ⟨x.n, x.U, x.ab, x.bc, x.ac, fr, x.AB, x.BC, x.AC⟩
  have hpreAE : xAE.Pre μ (fr + x.n * x.n) :=
    ⟨hpre.n_pos, hpre.U_pos, hpre.lenAB, hpre.lenBC, hpre.lenAC, hpre.segAB, hpre.segBC, hpre.segAC,
      hpre.leAB, hpre.leBC, hpre.leAC, hpre.belowAB.trans (Nat.le_add_right _ _),
      hpre.belowBC.trans (Nat.le_add_right _ _), hpre.belowAC.trans (Nat.le_add_right _ _), le_rfl,
      Or.inl hpre.belowAB, Or.inl hpre.belowBC, Or.inl hpre.belowAC⟩
  rw [List.append_assoc]
  have hcall : Meets lim (P ++ ([etFromAeBody pAE] ++ R)) pAE (d + 1)
      [x.n, x.U, x.ab, x.bc, x.ac, fr, (fr + x.n * x.n : ℕ)] μ (Tn x.n x.U)
      (aeTask.Post xAE μ (fr + x.n * x.n)) := by
    simpa [aeTask, xAE] using hsol.meets ([etFromAeBody pAE] ++ R) xAE (fr + x.n * x.n) hpreAE
      (hok.mono (by simp [aeTask, etTask, etFromAeNeed, xAE])
        (by simp [aeTask, etTask, etFromAeNeed, xAE]; omega)
        (by simp [aeTask, etTask, etFromAeNeed, xAE]; omega))
  have hn_le : (x.n : ℤ) ≤ lim.word := by have := Nat.le_mul_self x.n; omega
  unfold etFromAeBody etFromAeTime
  change Ends lim (P ++ ([etFromAeBody pAE] ++ R)) d _
    ⟨frame [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr], μ⟩ (Tn x.n x.U + 24 * (x.n * x.n) + 40) _
  rw [← frame_append_zeros [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr] 3]
  light_set (x.n * x.n : ℕ)
  light_call hcall with _ μ₁ ⟨hseg, hkept⟩
  exact (scanFlags_spec hw h100 hfrnn hseg
    (fun a ha => hkept a ⟨by omega, Or.inl ha⟩)).mono (by simp; omega) fun _ h => h

theorem explicitFrom_et_of_ae {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (h : ExplicitFrom lightModelAE δ e) : ExplicitFrom lightModel δ e := by
  obtain ⟨n₀, K, T, hT, hb⟩ := h
  refine ⟨max n₀ 3, max K 0 + 64, fun n u => T n u + 24 * (n : ℝ) ^ 2 + 40,
    isHost_etFromAe.solvedIn hT fun _ hTn n U u hn hU hu => by
      have := hTn n U u hn hU hu; simp only [etFromAeTime]; push_cast; nlinarith,
    fun n κ u hn hκ hu => ?_⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := (le_max_right n₀ 3).trans hn; omega : 1 ≤ n)
  have hlogp : (1 : ℝ) ≤ Real.log n ^ e :=
    one_le_pow₀ (Real.one_le_log_natCast_of_three_le ((le_max_right _ _).trans hn))
  have hpow2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 - δ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num; linarith)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ h1
  have hbase : (n : ℝ) ^ 2 ≤ κ * ((n : ℝ) ^ (3 - δ) * Real.log n ^ e) :=
    hpow2.trans <| (le_mul_of_one_le_right (by positivity) hlogp).trans
      (le_mul_of_one_le_left (by positivity) hκ)
  have hTle := hb n κ u ((le_max_left _ _).trans hn) hκ hu
  linarith [mul_le_mul_of_nonneg_right (le_max_left K 0)
    (by positivity : 0 ≤ κ * ((n : ℝ) ^ (3 - δ) * Real.log n ^ e))]

def bruteEtBody : Stmt :=
  .set 8 (v 0 *' v 0) ;; .call 1 [v 0, v 1, v 2, v 3, v 4, v 5] 7 ;; scanFlags

theorem claim_bruteForce_ae : Claim.BruteForce lightModel := by
  refine ⟨300, [bruteEtBody, bruteAEBody 2, scanBody], 0,
    fun n _ => tBruteAE n + 24 * (n * n) + 40,
    fun n U => ⟨max (3 * U + 1) (n * n + 100), n * n, 2⟩,
    ⟨7, 2, fun n U => ?_⟩, ⟨bruteEtBody, rfl, fun R lim d x μ fr hpre hok => ?_⟩,
    fun n U u hn _ _ => ?_⟩
  · set Q := (n + 1) * (U + 1)
    have hQ : n + 1 ≤ Q ∧ U + 1 ≤ Q := ⟨Nat.le_mul_of_pos_right _ (by omega),
      Nat.le_mul_of_pos_left _ (by omega)⟩
    rw [show polyBound 7 2 [n, U] = 128 * Q ^ 2 by simp [polyBound, Q]]; dsimp only
    exact ⟨max_le (by nlinarith) (by nlinarith), by nlinarith, by nlinarith⟩
  · have hw := hok.space; have hcells := hok.cells; have hdepth := hok.depth; have hword := hok.word
    simp only [etTask] at hcells hdepth hword
    have h100 : (100 : ℤ) ≤ lim.word := by omega
    have hnn : ((x.n * x.n : ℕ) : ℤ) ≤ lim.word := by omega
    have hn_le : (x.n : ℤ) ≤ lim.word := by have := Nat.le_mul_self x.n; omega
    have hcall := bruteAE_meets (P := [bruteEtBody, bruteAEBody 2, scanBody] ++ R)
      (p := 1) (pScan := 2) (d := d + 1) rfl rfl x μ fr hpre
      (hok.mono (by simp [bruteNeed, etTask]) (by simp [bruteNeed, etTask]) (by simp [bruteNeed])) hcells
    unfold bruteEtBody
    change Ends lim ([bruteEtBody, bruteAEBody 2, scanBody] ++ R) d _
      ⟨frame [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr], μ⟩ (tBruteAE x.n + 24 * (x.n * x.n) + 40) _
    rw [← frame_append_zeros [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr] 3]
    light_set (x.n * x.n : ℕ)
    light_call hcall with _ _ ⟨_, hseg, hkept⟩
    exact (scanFlags_spec hw h100 (by exact_mod_cast hcells) hseg hkept).mono (by simp; omega) fun _ h => h
  · have hlog : 0 ≤ logU u := Real.log_nonneg (le_trans (by norm_num) (le_max_right u 2))
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
    simp only [tBruteAE]; push_cast; nlinarith

end ImprovedExponents.AllEdges
