module

public import PottsDiscontinuity.Bethe.Evaluation
public import PottsDiscontinuity.Analysis.Identity44
public import PottsDiscontinuity.Torus.Corollary313
public import PottsDiscontinuity.TorusRC.BarrierPrice
public import PottsDiscontinuity.TorusExploration.Eq316
public import PottsDiscontinuity.TorusRC.Eq315

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.RCMProof

open MeasureTheory Filter Topology Real SixVertex Torus TorusRC TorusExploration FK Finset
open scoped Classical

variable {N M : ℕ} {q : Set.Ici (1 : ℝ)}

/-!
# Direct comparison with the first sector

We only need relative sector weights. Use (3.13)(ii) for the numerator
and (iii), **including r = 0**, for the denominator. In this way the two
partition functions cancel, without needing either a winding-loop density
estimate or dominance of the central Perron root.
-/

private theorem event_sum (hN : Even N) (hM : Even M) (q : Set.Ici 1)
    (p : RCConfig N M → Prop) [DecidablePred p] :
    torusRCProbability hN hM q {A | p A} * torusRCPartition hN hM q =
      ∑ A : {A // p A}, torusRCWeight hN hM q A := by
  rw [torusRCProbability_eq_sum, Finset.sum_mul,
    ← sum_subtype (univ.filter p) (by simp) (torusRCWeight hN hM q), sum_filter]
  apply sum_congr rfl
  intro A _
  by_cases h : p A <;> simp [Set.indicator, h, torusRCMass, (torusRCPartition_pos hN hM q).ne']

private theorem sector_pos {c : ℝ} (hc : 0 < c) (hN : 0 < N) (hM : 0 < M) {r : ℕ}
    (hr : r ≤ N/2) : 0 < Z6Vr c N M r := by
  rw [Z6Vr_eq_trace_block hN hM c hr, Matrix.trace]
  have : Nonempty (State N (N/2-r)) := ⟨packed (by omega)⟩
  apply sum_pos _ univ_nonempty
  intro i _
  simp only [Matrix.diag_apply]
  clear hM
  induction M with
  | zero => simp
  | succ m ih =>
    exact pow_succ_apply_pos (transferBlock_nonneg hc.le _) ih
      (by rw [transferBlock_apply_self]; norm_num)

private theorem sector_comparison (hN : Even N) (hM : Even M) (hq : 4 < q.val)
    (i : Fin N) (j : Fin M) (r : ℕ) (hr : r ≤ N/2) :
    torusRCProbability hN hM q {A | rcVerticalWinding hN hM j A = 1} *
        Z6Vr √(2 + √q.val) N M r ≤
      q.val^2 * Z6Vr √(2 + √q.val) N M 1 *
        torusRCProbability hN hM q (torusRCVerticalTail hN hM j r) := by
  have hq0 : 0 < q.val := by linarith
  have hq1 : 1 ≤ q.val := q.property
  have hs : 2 ≤ √q.val := by rw [le_sqrt (by norm_num) hq0.le]; linarith
  let C := torusNormalization q N M
  let Z := torusRCPartition hN hM q
  let U := rcVerticalWinding hN hM j
  have h₁ : torusRCProbability hN hM q {A | U A = 1} * Z ≤
      q.val ^ 2 * (C * Z6Vr √(2 + √q.val) N M 1) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 / q.val^2 by positivity)
    refine le_trans ?_ ((corollary_313_ii_final hN hM q hq i j).trans_eq ?_)
    · dsimp only [Z, U]
      rw [event_sum, mul_sum]
      apply sum_le_sum
      intro A _
      unfold torusCorrectedRCWeight
      rw [TorusTopology.windingLoopCount_eq_two_of_U_eq_one _ _ _ _ _ A.property,
        div_pow, sq_sqrt hq0.le]
      have hw := torusRCWeight_pos hN hM q A.val
      have hn : q.val ^ rcNetIndicator hN hM A.val ≤ q.val := by
        unfold rcNetIndicator
        split <;> simp_all
      apply le_div_iff₀ (by positivity) |>.mpr
      exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by field_simp; ring)
    · dsimp only [C]; field_simp
  have h₂ : C * Z6Vr √(2 + √q.val) N M r ≤
      torusRCProbability hN hM q (torusRCVerticalTail hN hM j r) * Z := by
    refine (corollary_313_iii_final hN hM q hq i j r).trans ?_
    dsimp only [torusRCVerticalTail, Z]
    rw [event_sum]
    apply sum_le_sum
    intro A _
    unfold torusCorrectedRCWeight
    have hw := torusRCWeight_pos hN hM q A.val
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr hs)).trans
        (one_le_pow₀ hq1)) hw.le
  apply le_of_mul_le_mul_right _ (mul_pos (torusRCPartition_pos hN hM q)
    (torusNormalization_pos q N M))
  have hz := sector_pos (show 0 < √(2 + √q.val) by positivity) (Fin.pos i) (Fin.pos j) hr
  convert mul_le_mul h₁ h₂ (mul_pos (torusNormalization_pos q N M) hz).le
    ((mul_nonneg (torusRCProbability_nonneg ..) (torusRCPartition_pos hN hM q).le).trans h₁)
    using 1 <;> dsimp only [U,C,Z] <;> ring

private abbrev ice (q : Set.Ici (1 : ℝ)) := √(2 + √q.val)

/-- First let the height grow. The free connection in the cylinder estimate
costs `(r - 1) ξ`, with truncated subtraction also covering sector zero. -/
private theorem height_bound (hN : Even N) (hN8 : 8 ≤ N)
    (hq : 4 < q.val) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit (criticalParameters q).toP (criticalParameters q).toQ 0 μ)
    (ξ : ℝ) (hξ : Tendsto (fun n : ℕ => -log
      (μ.real (CorrLength.connectionEvent (0,0) (diagonalSite n))) / n) atTop (𝓝 ξ))
    {n : ℕ} {C c t : ℝ} (hn : 0 < n) (hC : 0 < C) (hp' : 0 < c) (ht : 0 < t)
    (hl : ∀ (M : ℕ) (hM : Even M) (hNM : N/2 < M),
      C * c^(3*M) * t^(M/(2*n)) ≤
        torusRCProbability hN hM q {A | rcVerticalWinding hN hM ⟨0,by omega⟩ A = 1})
    (r : ℕ) (hr : r ≤ N/2) :
    3*log c + log t/(2*n:ℕ) ≤
      (log (Lambda (ice q) N 1) - log (Lambda (ice q) N r) + (r-1 : ℕ) * -ξ) := by
  let D (n) := μ.real (CorrLength.connectionEvent (0,0) (diagonalSite n))
  have hD (n) : 0 < D n := CorrLength.isRCInfiniteVolumeLimit_connection_positive (criticalParameters q) μ hμ _ _
  let K := N^(2*r)/(1-(rcCriticalParameter q).val)^N
  have hq0 : 0 < q.val := by linarith
  have hN0 : 0 < N := by omega
  have hc : 0 < ice q := by unfold ice; positivity
  have hp := sub_pos.mpr (criticalParameter_lt_one q)
  have hk : 0 < K := by unfold K; positivity
  have h1 : 1 ≤ N/2 := by omega
  have hz (s) (hs : s ≤ N/2) := tendsto_log_Z6Vr hc hN0 hs positiveEvenPeriod_tendsto positiveEvenPeriod_even
  have H := ((hz 1 h1).sub (hz r hr)).add
    ((log_sqrt_diagonal_rate D (fun n => (hD n).le) ξ hξ).const_mul ((r-1 : ℕ) : ℝ))
  have H' := H.add ((tendsto_const_div_atTop_nhds_zero_nat (log (q.val^2 * K))).comp
    positiveEvenPeriod_tendsto)
  rw [add_zero] at H'
  have lhs := ((tendsto_const_div_atTop_nhds_zero_nat (log C)).add_const
    (3 * log c)).add ((tendsto_completeBlocks_div (2*n) (by omega)).mul_const (log t))
  rw [zero_add,one_div_mul_eq_div] at lhs
  apply le_of_tendsto_of_tendsto (lhs.comp positiveEvenPeriod_tendsto) H'
  filter_upwards [positiveEvenPeriod_tendsto.eventually (eventually_gt_atTop N)] with m hm
  let M := positiveEvenPeriod m
  have hM := positiveEvenPeriod_even m
  have hM4 : 4 ≤ M := by dsimp [M]; omega
  let j : Fin M := ⟨0, positiveEvenPeriod_pos m⟩
  have htail : torusRCProbability hN hM q (torusRCVerticalTail hN hM j r) ≤
      K * (√(D (2*(M-1))))^(r-1) := by
    cases r with
    | succ s => exact windingTail_probability_le hN hM (by omega) hM4 q μ hμ _ (by omega)
    | zero =>
      refine (torusRCProbability_le_one ..).trans ?_
      simp only [K, mul_zero, pow_zero, Nat.zero_sub, mul_one]
      exact (one_le_div (pow_pos hp N)).mpr (pow_le_one₀ hp.le (sub_le_self _ (criticalParameter_pos q).le))
  have h := (sector_comparison hN hM hq ⟨0,hN0⟩ j r hr).trans
    (mul_le_mul_of_nonneg_left htail (mul_nonneg (sq_nonneg _) (sector_pos hc hN0 j.pos h1).le))
  have z1 := sector_pos hc hN0 j.pos h1
  have zr := sector_pos hc hN0 j.pos hr
  have hs := sqrt_pos.mpr (hD (2*(M-1)))
  have hg := hl M hM (by unfold M; omega)
  have hlog := Real.log_le_log (mul_pos (by positivity) zr)
    ((mul_le_mul_of_nonneg_right hg zr.le).trans h)
  rw [log_mul (by positivity) zr.ne', log_mul (by positivity) (pow_pos ht _).ne',
    log_mul hC.ne' (pow_pos hp' _).ne',log_pow,log_pow, log_mul (mul_pos (sq_pos_of_pos hq0) z1).ne'
    (mul_pos hk (pow_pos hs _)).ne', log_mul (sq_pos_of_pos hq0).ne' z1.ne',
    log_mul hk.ne' (pow_pos hs _).ne', log_pow _ (r-1)] at hlog
  simp only [Function.comp_apply, log_mul (sq_pos_of_pos hq0).ne' hk.ne']
  have hMP : 0 < positiveEvenPeriod m := by exact_mod_cast positiveEvenPeriod_pos m
  dsimp [M,j,ice] at hlog ⊢
  push_cast at hlog ⊢
  field_simp
  linarith only [hlog]

/-- The two relevant bounds are the cases `r = 0` and `r → ∞`. -/
private theorem identify {ξ R : ℝ}
    (h : ∀ r : ℕ, -ξ ≤ -(1 : ℕ) * R - (-r * R) + (r-1 : ℕ) * -ξ) :
    ξ = R := by
  apply le_antisymm
  · by_contra! hn
    obtain ⟨n,hn'⟩ := exists_nat_gt (ξ / (ξ - R))
    have e := h (n+1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at e
    linarith [(div_lt_iff₀ (sub_pos.mpr hn)).mp hn', mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr hn).le]
  · simpa using h 0

private lemma from_below {a b : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hc : ContinuousAt f a)
    (h : ∀ t, 0 < t → t < a → f t ≤ b) : f a ≤ b := by
  apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio a)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha), self_mem_nhdsWithin]
    with t ht hlt using h t ht hlt

/-- Positive diagonal rate in the free state at the critical point. -/
theorem critical_rate (q : ℝ) (hq : 4 < q) (μ : Measure FK.LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit
      (rcCriticalParameter ⟨q, Set.mem_Ici.mpr (by linarith)⟩)
      ⟨q, Set.mem_Ioi.mpr (by linarith)⟩ 0 μ)
    (lam : ℝ) (hlam : 0 < lam) (hcosh : cosh lam = √q / 2) :
    ∃ S, Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ)^k/k*tanh (k*lam)) atTop (𝓝 S) ∧
      Tendsto (fun n : ℕ => -(1 / n) * Real.log
        (μ.real {ω | (rcInfiniteOpenGraph ω).Reachable (0, 0) (diagonalSite n)}))
        atTop (𝓝 (lam + 2 * S)) ∧ 0 < lam + 2 * S := by
  let Q : Set.Ici (1 : ℝ) := ⟨q, Set.mem_Ici.mpr (by linarith)⟩
  obtain ⟨S, _, hS, _, hpos, _⟩ := identity44 _ hlam
  have hw : 2 * Bethe.weight lam π = lam + 2*S := by
    linarith [tendsto_nhds_unique (Bethe.weight_pi hlam) hS]
  have hc : 2 < ice Q := by
    change 2 < √(2 + √q)
    rw [Real.lt_sqrt (by norm_num)]
    linarith [(show 2 < √q from (Real.lt_sqrt (by norm_num)).mpr (by linarith))]
  have hc' : cosh lam = -BetheAnsatz.anisotropy (ice Q) := by
    rw [hcosh,BetheAnsatz.anisotropy,ice,Real.sq_sqrt (by positivity)]
    dsimp [Q];ring
  have gap := Bethe.perron_limit hlam hc hc' eightfoldPeriod eightfoldPeriod_even
    (tendsto_atTop_mono (by intro i;dsimp [eightfoldPeriod];omega) tendsto_id)
  rw [hw] at gap
  let R := lam + 2 * S
  obtain ⟨a, _, ha, h⟩ := CorrLength.rotated_correlation_rate_exists_for_limit
    (criticalParameters Q) μ hμ
  have hx : a/2 = R := by
    apply identify
    intro r
    have hv := ((gap 1).sub (gap r)).add_const ((r-1 : ℕ) * -(a/2))
    nth_rw 1 [show -(a/2) = 3 * log 1 + -(a/2) by simp]
    -- Let the cost of the auxiliary winding tend to zero.
    apply from_below (f := fun c => 3 * log c + -(a/2)) one_pos (by fun_prop (disch := norm_num))
    intro c hc hc1
    apply le_of_tendsto ((ha.neg).const_add (3 * log c))
    filter_upwards [cheap_winding Q hc hc1] with n hn
    simp only [neg_div,neg_neg]
    apply from_below (f := fun t => 3 * log c + log t/((2*n:ℕ):ℝ))
      (rotatedDiagonalProbability_pos _ _) (by have := rotatedDiagonalProbability_pos (criticalParameters Q) n; fun_prop (disch := positivity))
    intro t ht htp
    have he := liftedBoxFreeDiagonalProbability_eventually_gt (torusRCBridgeParameters Q) n t ht.le htp
    have hk : Tendsto (fun k => eightfoldPeriod k/4) atTop atTop :=
      tendsto_atTop_mono (by intro i; dsimp [eightfoldPeriod]; omega) tendsto_id
    apply ge_of_tendsto hv
    filter_upwards [hk.eventually he,eventually_gt_atTop (max r n)] with k ht' hkn
    rw [sub_sub_sub_cancel_right]
    obtain ⟨C,hC,hL⟩ := hn.2 _ (eightfoldPeriod_even k) (eightfoldPeriod_dvd k) (by dsimp [eightfoldPeriod]; omega)
    apply height_bound (eightfoldPeriod_even k) (by dsimp [eightfoldPeriod]; omega)
      hq μ hμ _ h hn.1 hC hc ht _ r (by dsimp [eightfoldPeriod]; omega)
    exact fun M hM hNM => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht'.le _)
      (by positivity)).trans (hL M hM hNM)
  refine ⟨S, hS, ?_, hpos⟩
  rw [hx] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have e : CorrLength.connectionEvent (0, 0) (diagonalSite n) =
      {ω | (rcInfiniteOpenGraph ω).Reachable (0, 0) (diagonalSite n)} :=
    Set.ext (CorrLength.connectionEvent_iff_rcInfiniteReachable _ _)
  rw [e]
  ring

end PottsDiscontinuity.RCMProof
