module

public import PottsDiscontinuity.RCMProof.BetheAssembly
public import PottsDiscontinuity.RCMProof.Contracts
public import PottsDiscontinuity.RCMProof.ExactOneWitness
public import PottsDiscontinuity.SixVertex.Sec33Ratios
public import PottsDiscontinuity.TorusTopology.UnitWindingContract

@[expose] public section

open Finset Filter Topology

namespace PottsDiscontinuity.RCMProof

open PottsDiscontinuity Torus

private lemma exactOneProbability_le_qsq_mul_sector_ratio
    (hW12i : contract_cor313_i) (hW12ii : contract_cor313_ii)
    (q : Set.Ici (1 : ℝ)) (hq : 4 < q.val) {N M : ℕ}
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M) :
    TorusRC.torusRCProbability hN hM q {A | rcVerticalWinding hN hM ⟨0, hMp⟩ A = 1} ≤
      q.val ^ 2 * (SixVertex.Z6Vr (Real.sqrt (2 + Real.sqrt q.val)) N M 1 /
        SixVertex.Z6V (Real.sqrt (2 + Real.sqrt q.val)) N M) := by
  classical
  let E : Set (RCConfig N M) := {A | rcVerticalWinding hN hM ⟨0, hMp⟩ A = 1}
  let w := Torus.torusRCWeight hN hM q
  let f := torusLoopWeightFactor hN hM q hNp hMp
  let C := Torus.torusNormalization q N M
  let Z0 := SixVertex.Z6V (Real.sqrt (2 + Real.sqrt q.val)) N M
  let Z1 := SixVertex.Z6Vr (Real.sqrt (2 + Real.sqrt q.val)) N M 1
  have hqpos : 0 < q.val := by linarith
  have hsqrt : 2 < Real.sqrt q.val := by nlinarith [Real.sq_sqrt hqpos.le, Real.sqrt_nonneg q.val]
  have hC : 0 < C := Torus.torusNormalization_pos q N M
  have hZ0 : 0 < Z0 := SixVertex.Z6V_pos (by positivity) hNp hMp
  have hZ1 : 0 < Z1 := SixVertex.Z6Vr_pos (by positivity) hNp hMp (by rcases hN with ⟨k, rfl⟩; omega)
  have htot : (∑ A : RCConfig N M, w A * f A) = C * Z0 := hW12i q hq N M hN hM hNp hMp
  have hone : (∑ A ∈ Finset.univ.filter (fun A => A ∈ E), w A * f A) ≤ 4 * C * Z1 :=
    (Finset.sum_congr (by ext A; simp [E]) fun _ _ => rfl).trans_le (hW12ii q hq N M hN hM hNp hMp)
  have hden : C * Z0 ≤ TorusRC.torusRCPartition hN hM q := by
    rw [← htot]
    refine Finset.sum_le_sum fun A _ => mul_le_of_le_one_right (TorusRC.torusRCWeight_pos hN hM q A).le ?_
    have hf1 := Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).2 hsqrt.le)
      (Nat.cast_nonneg (TorusLoops.windingLoopCount hN hM ⟨0, hNp⟩ ⟨0, hMp⟩ A))
    have hf2 := Real.rpow_le_one_of_one_le_of_nonpos q.property (neg_nonpos.2 (Nat.cast_nonneg (Torus.rcNetIndicator hN hM A)))
    exact (mul_le_mul_of_nonneg_right hf1 (Real.rpow_nonneg hqpos.le _)).trans (by linarith)
  have hnum : (∑ A ∈ Finset.univ.filter (fun A => A ∈ E), w A) ≤ q.val ^ 2 * C * Z1 := by
    have h1 : (∑ A ∈ Finset.univ.filter (fun A => A ∈ E), w A) ≤
        (q.val ^ 2 / 4) * (∑ A ∈ Finset.univ.filter (fun A => A ∈ E), w A * f A) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA => ?_
      have hU : rcVerticalWinding hN hM ⟨0, hMp⟩ A = 1 := by simpa [E] using hA
      have hcnt := TorusTopology.windingLoopCount_eq_two_of_U_eq_one hN hM ⟨0, hNp⟩ ⟨0, hMp⟩ A hU
      have hnet : (Torus.rcNetIndicator hN hM A : ℝ) ≤ 1 := by
        exact_mod_cast (show Torus.rcNetIndicator hN hM A ≤ 1 by unfold Torus.rcNetIndicator; split_ifs <;> omega)
      have hpow : 1 / q.val ≤ q.val ^ (-(Torus.rcNetIndicator hN hM A : ℝ)) := by
        simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le q.property (by linarith : (-1 : ℝ) ≤ -(Torus.rcNetIndicator hN hM A : ℝ))
      have hsq : (2 / Real.sqrt q.val) ^ ((2 : ℕ) : ℝ) = 4 / q.val := by
        rw [Real.rpow_natCast, div_pow, Real.sq_sqrt hqpos.le]; norm_num
      have hfge : 4 / q.val ^ 2 ≤ f A := by
        change 4 / q.val ^ 2 ≤ (2 / Real.sqrt q.val) ^ (TorusLoops.windingLoopCount hN hM ⟨0, hNp⟩ ⟨0, hMp⟩ A : ℝ) *
          q.val ^ (-(Torus.rcNetIndicator hN hM A : ℝ))
        rw [hcnt, hsq]
        have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 4 / q.val)
        linarith [show (4 / q.val) * (1 / q.val) = 4 / q.val ^ 2 by field_simp]
      have hcoef : 1 ≤ (q.val ^ 2 / 4) * f A := by
        have := mul_le_mul_of_nonneg_left hfge (by positivity : 0 ≤ q.val ^ 2 / 4)
        linarith [show (q.val ^ 2 / 4) * (4 / q.val ^ 2) = 1 by field_simp]
      nlinarith [(TorusRC.torusRCWeight_pos hN hM q A).le]
    exact h1.trans ((mul_le_mul_of_nonneg_left hone (by positivity)).trans_eq (by ring))
  have hprob : TorusRC.torusRCProbability hN hM q E =
      (∑ A ∈ Finset.univ.filter (fun A => A ∈ E), w A) / TorusRC.torusRCPartition hN hM q := by
    rw [TorusRC.torusRCProbability_eq_sum]; simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]; simp_rw [TorusRC.torusRCMass, w]; rw [← Finset.sum_div]
  change TorusRC.torusRCProbability hN hM q E ≤ q.val ^ 2 * (Z1 / Z0)
  rw [hprob]
  calc _ ≤ (q.val ^ 2 * C * Z1) / TorusRC.torusRCPartition hN hM q :=
        div_le_div_of_nonneg_right hnum (TorusRC.torusRCPartition_pos hN hM q).le
    _ ≤ (q.val ^ 2 * C * Z1) / (C * Z0) := div_le_div_of_nonneg_left (by positivity) (mul_pos hC hZ0) hden
    _ = q.val ^ 2 * (Z1 / Z0) := by field_simp [hC.ne', hZ0.ne']

private lemma lowerExactOneRate_liminf_le_lambda_gap
    (hW12i : contract_cor313_i) (hW12ii : contract_cor313_ii)
    (q : Set.Ici (1 : ℝ)) (hq : 4 < q.val) {N : ℕ} (hN : Even N)
    (hNlarge : 8 ≤ N) (hNdiv : 8 ∣ N) {δ : ℝ} (hδ : 0 < δ) :
    Filter.liminf (TorusRC.torusRCUOneRateE hN q) atTop ≤
      ((Real.log (SixVertex.Lambda (Real.sqrt (2 + Real.sqrt q.val)) N 1) -
        Real.log (SixVertex.Lambda (Real.sqrt (2 + Real.sqrt q.val)) N 0) + δ : ℝ) : EReal) := by
  have hNpos : 0 < N := by omega
  let c := Real.sqrt (2 + Real.sqrt q.val)
  let gap := Real.log (SixVertex.Lambda c N 1) - Real.log (SixVertex.Lambda c N 0)
  have hc : 0 < c := by positivity
  have hMseq : Tendsto TorusRC.positiveEvenPeriod atTop atTop :=
    tendsto_atTop.2 fun K => (eventually_ge_atTop K).mono fun m hm => by dsimp [TorusRC.positiveEvenPeriod]; omega
  have hbd : IsBoundedUnder (· ≤ ·) atTop
      (fun M : ℕ => (1 / (M : ℝ)) * Real.log (SixVertex.Z6Vr c N M 1 / SixVertex.Z6V c N M)) := by
    refine isBoundedUnder_of_eventually_le (a := 0) ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hZden := SixVertex.Z6V_pos hc hNpos hM
    have hle : SixVertex.Z6Vr c N M 1 ≤ SixVertex.Z6V c N M := by
      rw [SixVertex.Z6Vr_eq_trace_block hNpos hM c (by omega), ← SixVertex.Z6Vn_eq_trace_block hNpos hM c]
      exact SixVertex.Z6Vn_le_Z6V hc.le hM (by omega)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos (div_pos (SixVertex.Z6Vr_pos hc hNpos hM (by omega)) hZden).le ((div_le_one hZden).2 hle))
  have hsec := hMseq.eventually (eventually_lt_of_limsup_lt
    ((SixVertex.limsup_log_Z6V_ratio_le_center hc hNpos (r := 1) (by omega)).trans_lt (by linarith : gap < gap + δ / 2)) hbd)
  have hconst := ((tendsto_natCast_atTop_atTop.comp hMseq).const_div_atTop (Real.log (q.val ^ 2))).eventually
    (Iio_mem_nhds (by linarith : (0 : ℝ) < δ / 2))
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [hMseq.eventually (eventually_gt_atTop (N / 2)), hsec, hconst] with m hmL hsm hcm
  let M := TorusRC.positiveEvenPeriod m
  have hM := TorusRC.positiveEvenPeriod_even m; have hMp := TorusRC.positiveEvenPeriod_pos m
  have hprob := exactOneProbability_le_qsq_mul_sector_ratio hW12i hW12ii q hq hN hM hNpos hMp
  have hpos := exactOneProbability_pos_of_large_eight_width q hN hM hNdiv hNlarge hMp hmL
  have hlog := Real.log_le_log hpos hprob
  rw [Real.log_mul (by positivity) (div_pos (SixVertex.Z6Vr_pos hc hNpos hMp (by omega)) (SixVertex.Z6V_pos hc hNpos hMp)).ne'] at hlog
  refine EReal.coe_le_coe_iff.mpr ?_
  have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg M)
  rw [add_div, show Real.log (SixVertex.Z6Vr c N M 1 / SixVertex.Z6V c N M) / M =
    (1 / (M : ℝ)) * Real.log (SixVertex.Z6Vr c N M 1 / SixVertex.Z6V c N M) by ring] at hdiv
  exact hdiv.trans (by dsimp [gap, c, M] at hsm hcm ⊢; linarith)

/-- The exact-one-winding lower bound (3.24). -/
theorem xi_inverse_ge_critical_rate
    (hW12i : contract_cor313_i) (hW12ii : contract_cor313_ii) (hW21 : contract_eq315)
    (q : Set.Ici (1 : ℝ)) (hh319 : TorusRC.h319 q) (hq : 4 < q.val)
    (μ : MeasureTheory.Measure FK.LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit (FK.criticalParameters q).toP
      (FK.criticalParameters q).toQ 0 μ)
    (ξinv : ℝ)
    (hRate : Tendsto (fun n : ℕ =>
      -Real.log (μ.real (CorrLength.connectionEvent (0, 0) (diagonalSite n))) /
        (n : ℝ)) atTop (𝓝 ξinv)) :
    ∃ S : ℝ,
      Tendsto (altTanhPartial (Real.arcosh (Real.sqrt q.val / 2))) atTop (𝓝 S) ∧
      ξinv ≥ Real.arcosh (Real.sqrt q.val / 2) + 2 * S := by
  obtain ⟨B, S, hS, hroot⟩ := apply_17_at_critical_c q.val hq 1 (by omega)
  let R := Real.arcosh (Real.sqrt q.val / 2) + 2 * S
  let c := Real.sqrt (2 + Real.sqrt q.val)
  let idx : ℕ → ℕ := fun j => 2 * (j + 1) + B % 2
  let kSeq : ℕ → ℕ := fun j => (idx j + B) / 2 - 1
  have hidxAtTop : Tendsto idx atTop atTop :=
    tendsto_atTop.2 fun K => (eventually_ge_atTop K).mono fun j hj => by dsimp [idx]; omega
  have hkAtTop : Tendsto kSeq atTop atTop :=
    tendsto_atTop.2 fun K => (eventually_ge_atTop K).mono fun j hj => by dsimp [kSeq, idx]; omega
  have hwidth (j : ℕ) : TorusRC.eightfoldPeriod (kSeq j) = 4 * (idx j + B) := by
    dsimp [TorusRC.eightfoldPeriod, kSeq, idx]; omega
  have hgap : Tendsto (fun j => Real.log (SixVertex.Lambda c (4 * (idx j + B)) 1) -
      Real.log (SixVertex.Lambda c (4 * (idx j + B)) 0)) atTop (𝓝 (-R)) := by
    have hlog := ((Real.continuousAt_log (Real.exp_pos (-R)).ne').tendsto.comp
      (by simpa [R, c] using hroot.comp hidxAtTop))
    refine (by simpa [Function.comp_def, Real.log_exp] using hlog : Tendsto _ atTop (𝓝 (-R))).congr fun j => ?_
    exact Real.log_div (SixVertex.Lambda_pos (by positivity) (by dsimp [idx]; omega)).ne'
      (SixVertex.Lambda_pos (by positivity) (Nat.zero_le _)).ne'
  let outer8 : ℕ → EReal := fun k => liminf (TorusRC.torusRCUOneRateE (TorusRC.eightfoldPeriod_even k) q) atTop
  have houter (ε : ℝ) (hε : 0 < ε) : liminf outer8 atTop ≤ ((-R + ε : ℝ) : EReal) := by
    have hev : ∀ᶠ j in atTop, outer8 (kSeq j) ≤ ((-R + ε : ℝ) : EReal) := by
      filter_upwards [hgap.eventually (Iio_mem_nhds (by linarith : -R < -R + ε / 2))] with j hj
      have hfix := lowerExactOneRate_liminf_le_lambda_gap hW12i hW12ii q hq
        (TorusRC.eightfoldPeriod_even (kSeq j)) (by dsimp [TorusRC.eightfoldPeriod]; omega)
        (TorusRC.eightfoldPeriod_dvd (kSeq j)) (by linarith : 0 < ε / 2)
      exact hfix.trans (EReal.coe_le_coe_iff.2 (by rw [hwidth j]; dsimp [c] at hj; linarith))
    refine liminf_le_of_frequently_le' (frequently_atTop'.2 fun K => ?_)
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hev
    obtain ⟨Jk, hJk⟩ := eventually_atTop.1 (hkAtTop.eventually (eventually_gt_atTop K))
    exact ⟨kSeq (max J Jk), hJk _ (le_max_right _ _), hJ _ (le_max_left _ _)⟩
  obtain ⟨aInf, _, hrot, hdiag⟩ := CorrLength.rotated_correlation_rate_exists_for_limit (FK.criticalParameters q) μ hμ
  have hxiCan : ξinv = TorusRC.inverseCorrelationLength q :=
    (tendsto_nhds_unique hRate hdiag).trans (tendsto_nhds_unique
      (by simpa [TorusRC.torusRCBridgeParameters, TorusRC.torusRCFKParameters, FK.criticalParameters] using hrot)
      (TorusRC.tendsto_inverseCorrelationLength q))
  have hW21' : ((-ξinv : ℝ) : EReal) ≤ liminf outer8 atTop := by
    rw [hxiCan]; exact hW21 q hh319
  refine ⟨S, hS, ?_⟩
  by_contra hnot
  have := EReal.coe_le_coe_iff.1 (hW21'.trans (houter ((R - ξinv) / 2) (by linarith)))
  linarith

end PottsDiscontinuity.RCMProof
