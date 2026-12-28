module

public import Erdos821.S2.RestorationTask
public import Erdos821.S2.ActualGhostNorms
public import Erdos821.S2.CountableSchur
public import Erdos821.P3Restore.RankSum
public import Erdos821.P3Restore.Scalar

/-! The restored memory norm: the exact truncated distinct expression is the finite
equality-rank sum of low-rank expressions; low ranks use `LowRankMemoryTask`, high ranks
`HighRankMemoryTask`, and the scalar margin absorbs both. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Restore

open Erdos821.Blueprint.Graph

theorem normBound_mono {α : Type*} {mass : α → ℝ} {K } {C C' }
    (hK : NormBound mass K C) (hCC : C ≤ C') : NormBound mass K C' := by
  intro s t f g
  refine (hK s t f g).trans ?_
  gcongr

theorem birthAddress_card_le (P) (J ell n B : ℕ) (ℓ C0)
    (hℓ : 4 ≤ ℓ) (hJ : (J : ℝ) + ell + 1 ≤ ℓ) (hC0 : 0 < C0)
    (hb : Fintype.card P.BigGroup ≤ C0 * Real.log ℓ)
    (hn : n + 1 ≤ 3 * ℓ) (hB : B ≤ ℓ ^ 2 + 1)
    (h6 : 6 * C0 * Real.log ℓ ≤ ℓ) :
    (Fintype.card (Erdos821.S2Core.BirthAddress P (J + ell) n B) : ℝ) ≤ ℓ ^ (4 : ℕ) := by
  rw [Erdos821.S2Core.birthAddress_card]
  push_cast
  have hℓsq : ℓ ≤ ℓ ^ 2 := by nlinarith
  rw [show ((J : ℝ) + ell) * Fintype.card P.BigGroup * (n + 1) + (n + 1) * Fintype.card P.BigGroup * B = (n + 1) * Fintype.card P.BigGroup * (J + ell + B) by ring]
  calc _
      ≤ 3 * ℓ * (C0 * Real.log ℓ) * (2 * ℓ ^ 2) := by
        apply mul_le_mul (mul_le_mul hn hb (Nat.cast_nonneg _) (by linarith)) (by linarith) (by positivity)
          (mul_nonneg (by linarith) (mul_nonneg hC0.le (by nlinarith)))
    _ = 6 * C0 * Real.log ℓ * ℓ ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by ring

end Erdos821.P3Restore

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph Erdos821.P3Restore

theorem RestoredMemoryNormTask_proof (F) (r) :
    RestoredMemoryNormTask F r := by
  intro hGA hBd hAbs hRare hClean hContr hLR hHR E hE
  obtain ⟨Cv, hCv, xg, hGx⟩ := hGA
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = E + Cv + 5 := ⟨_, rfl⟩
  have hGpos : 0 < G := by linarith
  obtain ⟨Eid, hEid, hCtr⟩ := hContr hRare hClean G hGpos
  refine ⟨Eid, hEid, fun m C₁ => ?_⟩
  obtain ⟨Ca, hCa⟩ := hAbs m C₁
  obtain ⟨Ch, hCh0, hCh⟩ := hHR GhostRowsTask_proof hAbs m C₁
  obtain ⟨J₀, hJ₀⟩ := hCtr m C₁
  refine ⟨J₀, fun J hJ C₂ => ?_⟩
  obtain ⟨C, hCpos, xh, hHx⟩ := hCh J
  obtain ⟨xa, hAx⟩ := hCa J
  obtain ⟨xb, hBx⟩ := hBd F J
  obtain ⟨xc, hCx⟩ := hJ₀ J hJ C₂
  have hc : 0 < F.c := lt_trans (lt_trans F.a_pos F.ab) F.bc
  obtain ⟨Ca', hCa'⟩ : ∃ Ca' : ℝ, Ca' = max 0 Ca := ⟨_, rfl⟩
  have hCa'0 : 0 ≤ Ca' := by rw [hCa']; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 + 2 * (Ca' + G) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨C'', hC''⟩ : ∃ C'' : ℝ, C'' = 2 * (Ch + E + 2) := ⟨_, rfl⟩
  have hC''0 : 0 ≤ C'' := by linarith
  have hev : ∀ᶠ ℓ : ℝ in Filter.atTop,
      4 ≤ ℓ ∧ (J : ℝ) + F.ell + 1 ≤ ℓ ∧ 6 * F.C₀ * Real.log ℓ ≤ ℓ ^ (1 : ℝ) ∧
      (K + 1) * C'' * Real.log ℓ ≤ ℓ ^ F.c ∧ 32 * Real.log ℓ ≤ ℓ ^ F.c ∧
      4 * Real.log C ≤ ℓ ^ F.c ∧ 2 * Real.log 2 ≤ ℓ ^ F.c ∧
      max ((K + 2 + Cv) / 4) (Ch + 1) ≤
        ((2 * ⌈ℓ ^ ((52 : ℝ) / 100)⌉₊ : ℕ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ),
      Filter.eventually_ge_atTop ((J : ℝ) + F.ell + 1),
      ev_log_le one_pos (6 * F.C₀), ev_log_le hc ((K + 1) * C''), ev_log_le hc 32,
      ev_rpow_ge hc (4 * Real.log C), ev_rpow_ge hc (2 * Real.log 2),
      ev_N_ge (max ((K + 2 + Cv) / 4) (Ch + 1))] with ℓ h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨xs, hxs⟩ := Filter.eventually_atTop.mp (Real.tendsto_log_atTop.eventually hev)
  refine ⟨max (max xg xh) (max (max xa xb) (max xc xs)), ?_⟩
  intro x hx P hP A hA hk0 hk hId theta
  have hxg : x ≥ xg := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxh : x ≥ xh := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxb : x ≥ xb := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) hx
  have hxs' : x ≥ xs := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hx
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hxs x hxs'
  have q1 : 4 ≤ L x := q1
  have q3 : 6 * F.C₀ * Real.log (L x) ≤ L x := by
    have h : 6 * F.C₀ * Real.log (L x) ≤ L x ^ (1 : ℝ) := q3
    rwa [Real.rpow_one] at h
  have q4 : (K + 1) * C'' * Real.log (L x) ≤ L x ^ F.c := q4
  have q5 : 32 * Real.log (L x) ≤ L x ^ F.c := q5
  have q6 : 4 * Real.log C ≤ L x ^ F.c := q6
  have q7 : 2 * Real.log 2 ≤ L x ^ F.c := q7
  have q8 : max ((K + 2 + Cv) / 4) (Ch + 1) ≤ (N x : ℝ) := q8
  obtain ⟨hV, hb, hmu, hCGle⟩ := hGx x hxg P hP
  set CG := Real.exp (4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card with hCGdef
  have hℓ0 : 0 < L x := by linarith
  have hℓ1 : 1 ≤ L x := by linarith
  have hT0 := Real.log_nonneg hℓ1
  -- the number of potential birth addresses
  have hBc : memoryCutoff x ≤ L x ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (sq_nonneg (L x))).le
  have ha := birthAddress_card_le P J F.ell _ _ _ F.C₀ q1 q2 F.C₀_pos
      (by
          rw [show Fintype.card P.BigGroup = P.bigGroups.card by
              congr 1
              simp only [PrimeGroups.bigGroups, Fintype.card_subtype]]
          exact hP.2.2.2.1) (show (N x : ℝ) + 1 ≤ 3 * L x by
              have hR : (⌈ L x ^ ((52 : ℝ) / 100)⌉₊ : ℝ) < L x ^ ((52 : ℝ) / 100) + 1 :=
                Nat.ceil_lt_add_one (Real.rpow_nonneg hℓ0.le _)
              have hrp : L x ^ ((52 : ℝ) / 100) ≤ L x := by
                have h := Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num : (52 : ℝ) / 100 ≤ 1)
                rwa [Real.rpow_one] at h
              have hN : (N x : ℝ) = 2 * ⌈ L x ^ ((52 : ℝ) / 100)⌉₊ := by
                simp only [N, R, Nat.cast_mul, Nat.cast_ofNat]
              linarith) hBc q3
  -- the rank cutoff
  have hA4 : K + 2 + Cv ≤ 4 * (N x : ℝ) := by
    have := le_trans (le_max_left _ _) q8; linarith
  obtain ⟨hr0, hr0'⟩ := r0_bounds (L x) F.c K C'' Cv (N x) hℓ1 hK0 hC''0 q4 hA4
  have h5 : 8 * Real.log (L x) + Real.log C ≤ L x ^ F.c / 2 := by linarith only [q5, q6]
  have hmass : ∀ s : P.MemoryState (J + F.ell), 0 ≤ P.memoryMass F J (N x) s :=
    memoryMass_nonneg F J (N x) (fun g => (hV g).1) hb
  have hw : ∀ s : P.MemoryState (J + F.ell), 0 < P.memoryWeight r.v s := by
    intro s
    unfold PrimeGroups.memoryWeight
    exact pow_pos (by linarith [r.v_gt]) _
  have hCG0 : 0 ≤ CG :=
    by positivity
  have hCEpos : 0 < L x ^ (-G) := Real.rpow_pos_of_pos hℓ0 _
  rw [truncatedDistinctMemoryExpression_rank_expansion]
  have hVle := smallV_le hℓ0 hCpos ha h5
  have hhalf := exp_neg_half_le q7
  refine le_trans (rank_sum_bound
    (lowRankHistoryExpression A (N x) (memoryCutoff x) r.rho theta)
    (2 * CG ^ (N x + 1) *
      (L x ^ (-G)) ^ N x)
    ((L x ^ Ca' / L x ^ (-G)) ^ 2)
    (L x ^ (Ch * (N x + 1 : ℕ)))
    (C / Real.exp (L x ^ F.c))
    ⌈C'' * (N x : ℝ) * Real.log (L x) / L x ^ F.c⌉₊
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCG0 _)) (pow_nonneg hCEpos.le _))
    (sq_nonneg _) (Real.rpow_nonneg hℓ0.le _)
    (div_nonneg hCpos.le (Real.exp_pos _).le) (by linarith) ?_ ?_) ?_
  · intro π hπ _
    have h := hLR F P J m _ _ A r.rho theta
      CG _ _ hCG0 hCEpos (show L x ^ (-G) ≤ L x ^ Ca' from Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)) hmass
      (fun i phi hphi => actual_projected_ghost_norm F J (N x) (memoryCutoff x) r hV hb hmu
        i phi hphi)
      (by
          intro i phi hphi
          have hW := hAx x (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
                (le_max_right _ _)) hx) P hP A hA theta i
          have h2 := normBound_project _ _ _ (Real.rpow_nonneg hℓ0.le _) hmass (show NormBound (P.memoryMass F J (N x)) (memoryEdgeKernel A (N x) r.rho theta i .all phi) (L x ^ Ca) from weightedBounds_domination _ _ _ _ _ hmass hw (Real.rpow_nonneg hℓ0.le _) hW
                (fun s t => by
                  rw [Complex.norm_real, Real.norm_eq_abs]
                  exact (memoryEdgeKernel_norm_le A (N x) r.rho theta i .all phi hphi s t).trans
                    (le_abs_self _)))
            (fun s => P.memorySize s ≤ memoryCutoff x)
          exact normBound_mono h2 (Real.rpow_le_rpow_of_exponent_le hℓ1 (show Ca ≤ Ca' by
              rw [hCa']
              simp))) (fun i => hCx x (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
                (le_max_right _ _)) hx) P hP A hA hk0 hk hId theta i) π hπ
    calc _ ≤ _ := h
      _ = initialMemoryBoundaryMass A (N x) *
          (CG ^ (N x + 1) *
            (L x ^ (-G)) ^ N x * (L x ^ Ca' / L x ^ (-G)) ^ (2 * birthRank π)) := by
          ring
      _ ≤ _ :=
          mul_le_mul_of_nonneg_right (hBx x hxb P hP m A) (show 0 ≤ CG ^ (N x + 1) * (L x ^ (-G)) ^ N x * (L x ^ Ca' / L x ^ (-G)) ^ (2 * birthRank π) by positivity)
      _ = _ := by ring
  · intro π hπ
    exact (show ‖lowRankHistoryExpression A (N x) (memoryCutoff x) r.rho theta π‖ ≤ highRankHistoryExpression A (N x) (memoryCutoff x) r.rho theta π by
        let f (H : MemoryHistory A (N x)) : ℂ :=
          if H.Valid ∧ H.Truncated (memoryCutoff x) ∧ birthEvent (H.performedFin (memoryCutoff x)) (H.valueFin (memoryCutoff x)) π then
            H.Weight r.rho theta else 0
        have he (H : MemoryHistory A (N x)) : ‖f H‖ =
            if H.Valid ∧ H.Truncated (memoryCutoff x) ∧ birthEvent (H.performedFin (memoryCutoff x)) (H.valueFin (memoryCutoff x)) π then
              ‖H.Weight r.rho theta‖ else 0 := by
          simp only [f, apply_ite norm, norm_zero]
        have hs : Summable (fun H => ‖f H‖) := by
          simp_rw [he]
          exact summable_of_hasFiniteSupport (by
                apply (@Set.toFinite (MemoryHistory A (N x)) {H | H.Truncated (memoryCutoff x)}
                      (truncated_history_finite A (N x) (memoryCutoff x))).subset
                intro H hH
                change (if H.Valid ∧ H.Truncated (memoryCutoff x) ∧ birthEvent (H.performedFin (memoryCutoff x)) (H.valueFin (memoryCutoff x)) π then
                  (fun H => ‖H.Weight r.rho theta‖) H else 0) ≠ 0 at hH
                grind)
        simpa only [lowRankHistoryExpression, highRankHistoryExpression, he] using
          norm_tsum_le_tsum_norm hs).trans
      (hHx x hxh P hP A hA theta π hπ)
  · exact scalar_bound (L x) E Cv Ca' Ch C F.c
      CG G K (N x)
      (Fintype.card (BirthAddress P (J + F.ell) (N x) (memoryCutoff x)))
      ⌈C'' * (N x : ℝ) * Real.log (L x) / L x ^ F.c⌉₊
      hG hK q1 hCv hCa'0 hE.le hCpos hCG0 hCGle ha hr0 (by rwa [← hC'']) h5 q7 (by
          linarith only [mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) q8) hT0, mul_nonneg hCh0 hT0, show Real.log 4 ≤ Real.log (L x) by gcongr, hT0])
