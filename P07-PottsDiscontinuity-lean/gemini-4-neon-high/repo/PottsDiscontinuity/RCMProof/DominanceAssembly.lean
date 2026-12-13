module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Path
public import PottsDiscontinuity.Infra.Lambda
public import PottsDiscontinuity.RCMProof.RouteB
public import PottsDiscontinuity.RCMProof.Lemma314Adapters
public import PottsDiscontinuity.SixVertex.Sec33Dominance
public import PottsDiscontinuity.SixVertex.Sec33RealAnalysis

@[expose] public section

open Finset Filter Topology

namespace PottsDiscontinuity.RCMProof

open PottsDiscontinuity SixVertex Torus

private noncomputable def upperLoopFactor {N M : ℕ} (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M) : ℝ :=
  (2 / Real.sqrt q.val) ^ (TorusLoops.windingLoopCount hN hM ⟨0, hNp⟩ ⟨0, hMp⟩ A : ℝ) *
    q.val ^ (-(Torus.rcNetIndicator hN hM A : ℝ))

private lemma upperLoopFactor_eq_densityWeight {N M : ℕ} (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M) :
    upperLoopFactor hN hM q hNp hMp A = TorusLoops.windingLoopDensityWeight hN hM hNp hMp q A := by
  unfold upperLoopFactor TorusLoops.windingLoopDensityWeight TorusLoops.windingLoopDensityBase
  rw [Real.rpow_natCast, Real.rpow_neg (le_trans (by norm_num) q.property), Real.rpow_natCast, ← div_eq_mul_inv]

private lemma upperLoopFactor_le_one {N M : ℕ} (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (hq : 4 < q.val) (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M) :
    upperLoopFactor hN hM q hNp hMp A ≤ 1 := by
  have hsqrt : 2 < Real.sqrt q.val := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ q.val), Real.sqrt_nonneg q.val]
  have hbase : TorusLoops.windingLoopDensityUpperBase q = 1 := by
    unfold TorusLoops.windingLoopDensityUpperBase TorusLoops.windingLoopDensityBase
    exact max_eq_left ((div_le_one (by positivity)).mpr hsqrt.le)
  rw [upperLoopFactor_eq_densityWeight]
  exact (TorusLoops.windingLoopDensityWeight_le_global hN hM hNp hMp q A).trans (by simp [hbase])

private lemma upperTailRateEventually_general (hW21 : contract_eq316) (q : Set.Ici (1 : ℝ))
    (μ : MeasureTheory.Measure FK.LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit (FK.criticalParameters q).toP (FK.criticalParameters q).toQ 0 μ)
    (ξinv : ℝ) (hRate : Tendsto (fun n : ℕ => -Real.log (μ.real (CorrLength.connectionEvent (0, 0) (diagonalSite n))) / (n : ℝ)) atTop (𝓝 ξinv))
    {r : ℕ} (hr1 : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      TorusRC.positiveEvenVerticalTailRate q r n m < -((r - 1 : ℕ) : ℝ) * ξinv + δ := by
  have hnonpos : ∀ n m, TorusRC.positiveEvenVerticalTailRateE q r n m ≤ 0 := fun n m =>
    EReal.coe_le_coe_iff.mpr <| div_nonpos_of_nonpos_of_nonneg (TorusRC.torusRCVerticalTail_log_nonpos _ _ q _ r) (Nat.cast_nonneg _)
  have hu_le : ∀ n, Filter.limsup (fun m => TorusRC.positiveEvenVerticalTailRateE q r n m) atTop ≤ 0 := fun n => by
    simpa using Filter.limsup_le_limsup (f := atTop) (v := fun _ : ℕ => (0 : EReal)) (Eventually.of_forall (hnonpos n))
  have houter := lt_of_le_of_lt (hW21 q μ hμ ξinv hRate r hr1)
    (EReal.coe_lt_coe_iff.mpr (by linarith : -((r - 1 : ℕ) : ℝ) * ξinv < -((r - 1 : ℕ) : ℝ) * ξinv + δ))
  filter_upwards [Filter.eventually_lt_of_limsup_lt houter (Filter.isBoundedUnder_of_eventually_le (Eventually.of_forall hu_le))] with n hn
  filter_upwards [Filter.eventually_lt_of_limsup_lt hn (Filter.isBoundedUnder_of_eventually_le (Eventually.of_forall (hnonpos n)))] with m hm
  exact EReal.coe_lt_coe_iff.mp hm

private noncomputable def upperTailProb {N M : ℕ} (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (hMp : 0 < M) (r : ℕ) : ℝ :=
  TorusRC.torusRCProbability hN hM q (TorusRC.torusRCVerticalTail hN hM ⟨0, hMp⟩ r)

private noncomputable def upperLoopExp {N M : ℕ} (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (hNp : 0 < N) (hMp : 0 < M) : ℝ :=
  TorusLoops.phi_T_windingLoopDensityExpectation hN hM hNp hMp q

private lemma upperLoopExp_eq_div {N M : ℕ} (hN : Even N) (hM : Even M)
    (q : Set.Ici (1 : ℝ)) (hNp : 0 < N) (hMp : 0 < M) :
    upperLoopExp hN hM q hNp hMp =
      (∑ A : RCConfig N M, Torus.torusRCWeight hN hM q A * upperLoopFactor hN hM q hNp hMp A) /
        TorusRC.torusRCPartition hN hM q := by
  unfold upperLoopExp TorusLoops.phi_T_windingLoopDensityExpectation
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun A _ => ?_
  rw [← upperLoopFactor_eq_densityWeight, TorusRC.torusRCMass, div_mul_eq_mul_div]

private lemma upperLoopExp_pos (hW12i : contract_cor313_i) (q : Set.Ici (1 : ℝ)) (hq : 4 < q.val)
    {N M : ℕ} (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M) :
    0 < upperLoopExp hN hM q hNp hMp := by
  have htot : (∑ A : RCConfig N M, Torus.torusRCWeight hN hM q A * upperLoopFactor hN hM q hNp hMp A) =
      Torus.torusNormalization q N M * SixVertex.Z6V (Real.sqrt (2 + Real.sqrt q.val)) N M :=
    hW12i q hq N M hN hM hNp hMp
  rw [upperLoopExp_eq_div, htot]
  exact div_pos (mul_pos (Torus.torusNormalization_pos q N M) (SixVertex.Z6V_pos (by positivity) hNp hMp))
    (TorusRC.torusRCPartition_pos hN hM q)

private lemma upperTailFactorization (hW12i : contract_cor313_i) (hW12iii : contract_cor313_iii)
    (q : Set.Ici (1 : ℝ)) (hq : 4 < q.val) {N M : ℕ} (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    {r : ℕ} (hr : r ≤ N / 2) (hr1 : 1 ≤ r) :
    SixVertex.Z6Vr (Real.sqrt (2 + Real.sqrt q.val)) N M r ≤
      SixVertex.Z6V (Real.sqrt (2 + Real.sqrt q.val)) N M *
        (upperTailProb hN hM q hMp r / upperLoopExp hN hM q hNp hMp) ∧
      0 < upperTailProb hN hM q hMp r := by
  classical
  let c := Real.sqrt (2 + Real.sqrt q.val)
  let E := TorusRC.torusRCVerticalTail hN hM ⟨0, hMp⟩ r
  have hC : 0 < Torus.torusNormalization q N M := Torus.torusNormalization_pos q N M
  have hP : 0 < TorusRC.torusRCPartition hN hM q := TorusRC.torusRCPartition_pos hN hM q
  have hZ : 0 < SixVertex.Z6V c N M := SixVertex.Z6V_pos (by positivity) hNp hMp
  have hZr : 0 < SixVertex.Z6Vr c N M r := SixVertex.Z6Vr_pos (by positivity) hNp hMp hr
  have hE : 0 < upperLoopExp hN hM q hNp hMp := upperLoopExp_pos hW12i q hq hN hM hNp hMp
  have hprob : TorusRC.torusRCProbability hN hM q E =
      (∑ A ∈ Finset.univ.filter (fun A => A ∈ E), Torus.torusRCWeight hN hM q A) / TorusRC.torusRCPartition hN hM q := by
    rw [TorusRC.torusRCProbability_eq_sum]; simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]; simp_rw [TorusRC.torusRCMass]; rw [← Finset.sum_div]
  have hsec : Torus.torusNormalization q N M * SixVertex.Z6Vr c N M r ≤
      ∑ A ∈ Finset.univ.filter (fun A => A ∈ E),
        Torus.torusRCWeight hN hM q A * upperLoopFactor hN hM q hNp hMp A :=
    (hW12iii q hq r N M hr1 hN hM hNp hMp).trans_eq
      (Finset.sum_congr (by ext A; simp [E, TorusRC.torusRCVerticalTail]) fun _ _ => rfl)
  have htail : Torus.torusNormalization q N M * SixVertex.Z6Vr c N M r ≤
      TorusRC.torusRCPartition hN hM q * TorusRC.torusRCProbability hN hM q E := by
    calc _ ≤ ∑ A ∈ Finset.univ.filter (fun A => A ∈ E),
          Torus.torusRCWeight hN hM q A * upperLoopFactor hN hM q hNp hMp A := hsec
      _ ≤ ∑ A ∈ Finset.univ.filter (fun A => A ∈ E), Torus.torusRCWeight hN hM q A :=
          Finset.sum_le_sum fun A _ => mul_le_of_le_one_right (TorusRC.torusRCWeight_pos hN hM q A).le
            (upperLoopFactor_le_one hN hM q hq hNp hMp A)
      _ = _ := by rw [hprob]; field_simp [hP.ne']
  have hpart : TorusRC.torusRCPartition hN hM q =
      Torus.torusNormalization q N M * SixVertex.Z6V c N M / upperLoopExp hN hM q hNp hMp := by
    have htot : (∑ A : RCConfig N M, Torus.torusRCWeight hN hM q A * upperLoopFactor hN hM q hNp hMp A) =
        Torus.torusNormalization q N M * SixVertex.Z6V c N M := hW12i q hq N M hN hM hNp hMp
    have h1 := upperLoopExp_eq_div hN hM q hNp hMp
    rw [htot] at h1; rw [h1]; field_simp [hC.ne', hZ.ne', hP.ne']
  have hratio : SixVertex.Z6Vr c N M r ≤
      SixVertex.Z6V c N M * (upperTailProb hN hM q hMp r / upperLoopExp hN hM q hNp hMp) := by
    rw [hpart] at htail
    have : Torus.torusNormalization q N M * SixVertex.Z6Vr c N M r ≤
        Torus.torusNormalization q N M * (SixVertex.Z6V c N M * (upperTailProb hN hM q hMp r / upperLoopExp hN hM q hNp hMp)) := by
      convert htail using 1; dsimp [upperTailProb, E]; ring
    exact (mul_le_mul_iff_of_pos_left hC).mp this
  refine ⟨hratio, ?_⟩
  by_contra hnot
  have : SixVertex.Z6V c N M * (upperTailProb hN hM q hMp r / upperLoopExp hN hM q hNp hMp) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hZ.le (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnot) hE.le)
  linarith

private lemma upperLoopExp_abs_log_rate_eventually {N : ℕ} (hN : Even N) (q : Set.Ici (1 : ℝ)) (hNp : 0 < N)
    {lim bound : ℝ} (hlim : Filter.limsup (fun m => |TorusLoops.windingLoopDensityLogRate hN hNp q m|) atTop ≤ lim)
    (hbd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun m => |TorusLoops.windingLoopDensityLogRate hN hNp q m|))
    (hbound : lim < bound) :
    ∀ᶠ m : ℕ in atTop,
      |Real.log (upperLoopExp hN (TorusRC.positiveEvenPeriod_even m) q hNp (TorusRC.positiveEvenPeriod_pos m)) /
        (TorusRC.positiveEvenPeriod m : ℝ)| ≤ bound :=
  (Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hbound) hbd).mono fun _ hm => by
    simpa [upperLoopExp, TorusLoops.windingLoopDensityLogRate, TorusRC.positiveEvenPeriod] using hm.le

private lemma upperDominanceGap_fixedIndex (hW12i : contract_cor313_i) (hW12iii : contract_cor313_iii)
    (q : Set.Ici (1 : ℝ)) (hq : 4 < q.val) (ξinv : ℝ) (hξ : 0 < ξinv) (n : ℕ)
    (hTail : ∀ᶠ m : ℕ in atTop, TorusRC.positiveEvenVerticalTailRate q 2 n m < -3 * ξinv / 4)
    (hLoop : ∀ᶠ m : ℕ in atTop,
      |Real.log (upperLoopExp (TorusRC.positiveEvenPeriod_even n) (TorusRC.positiveEvenPeriod_even m) q
        (TorusRC.positiveEvenPeriod_pos n) (TorusRC.positiveEvenPeriod_pos m)) /
          (TorusRC.positiveEvenPeriod m : ℝ)| ≤ ξinv / 32)
    {r : ℕ} (hr : r ≤ TorusRC.positiveEvenPeriod n / 2) (hr2 : 2 ≤ r) :
    Real.log (SixVertex.Lambda (Real.sqrt (2 + Real.sqrt q.val)) (TorusRC.positiveEvenPeriod n) r) ≤
      Real.log (SixVertex.LambdaMax (Real.sqrt (2 + Real.sqrt q.val)) (TorusRC.positiveEvenPeriod n)) - ξinv / 2 := by
  classical
  let N := TorusRC.positiveEvenPeriod n
  let c := Real.sqrt (2 + Real.sqrt q.val)
  let Lr := SixVertex.Lambda c N r
  let Lmax := SixVertex.LambdaMax c N
  let X : ℕ → ℝ := fun m => Lr ^ TorusRC.positiveEvenPeriod m
  let Y : ℕ → ℝ := fun m =>
    upperTailProb (TorusRC.positiveEvenPeriod_even n) (TorusRC.positiveEvenPeriod_even m) q (TorusRC.positiveEvenPeriod_pos m) 2 /
    upperLoopExp (TorusRC.positiveEvenPeriod_even n) (TorusRC.positiveEvenPeriod_even m) q (TorusRC.positiveEvenPeriod_pos n) (TorusRC.positiveEvenPeriod_pos m)
  let Z : ℕ → ℝ := fun m => (2 ^ N : ℝ) * Lmax ^ TorusRC.positiveEvenPeriod m
  have hN := TorusRC.positiveEvenPeriod_even n; have hNp := TorusRC.positiveEvenPeriod_pos n
  have hc : 0 < c := by positivity
  have hLr : 0 < Lr := SixVertex.Lambda_pos hc hr
  have hLmax : 0 < Lmax := SixVertex.LambdaMax_pos hc
  have hpow2 : ∀ (x : ℝ) (m : ℕ), x ^ TorusRC.positiveEvenPeriod m = x ^ 2 * (x ^ 2) ^ m := fun x m => by
    rw [show TorusRC.positiveEvenPeriod m = 2 + 2 * m by simp [TorusRC.positiveEvenPeriod]; omega, pow_add, ← pow_mul]
  have hEpos : ∀ m, 0 < upperLoopExp hN (TorusRC.positiveEvenPeriod_even m) q hNp (TorusRC.positiveEvenPeriod_pos m) :=
    fun m => upperLoopExp_pos hW12i q hq hN (TorusRC.positiveEvenPeriod_even m) hNp (TorusRC.positiveEvenPeriod_pos m)
  have hT2pos : ∀ m, 0 < upperTailProb hN (TorusRC.positiveEvenPeriod_even m) q (TorusRC.positiveEvenPeriod_pos m) 2 :=
    fun m => (upperTailFactorization hW12i hW12iii q hq hN (TorusRC.positiveEvenPeriod_even m) hNp (TorusRC.positiveEvenPeriod_pos m)
      (r := 2) (by omega) (by norm_num)).2
  have hupper : ∀ᶠ m : ℕ in atTop, X m ≤ Y m * Z m := Eventually.of_forall fun m => by
    let M := TorusRC.positiveEvenPeriod m
    have hM := TorusRC.positiveEvenPeriod_even m; have hMp := TorusRC.positiveEvenPeriod_pos m
    have hmono : upperTailProb hN hM q hMp r ≤ upperTailProb hN hM q hMp 2 :=
      TorusRC.torusRCProbability_mono hN hM q fun A hA => le_trans hr2 hA
    have h1 := SixVertex.Lambda_pow_le_Z6Vr_even hc hNp hMp hr hM
    have h2 := (upperTailFactorization hW12i hW12iii q hq hN hM hNp hMp hr (by omega)).1
    have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmono (hEpos m).le) (SixVertex.Z6V_pos hc hNp hMp).le
    have h4 := mul_le_mul_of_nonneg_right (SixVertex.Z6V_le_two_pow_mul_LambdaMax_pow hc hNp hMp) (div_pos (hT2pos m) (hEpos m)).le
    have h5 : X m ≤ ((2 ^ N : ℝ) * Lmax ^ M) * (Y m) := h1.trans (h2.trans (h3.trans h4))
    linarith
  have hYrate : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, (1 / (m : ℝ)) * Real.log (Y m) ≤ -ξinv + ε := fun ε hε => by
    filter_upwards [Filter.eventually_ge_atTop 1, hTail, hLoop] with m hm htail hloop
    let M := TorusRC.positiveEvenPeriod m
    have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hMR : (M : ℝ) = 2 * ((m : ℝ) + 1) := by dsimp [M, TorusRC.positiveEvenPeriod]; push_cast; ring
    have hMpos : (0 : ℝ) < M := by exact_mod_cast TorusRC.positiveEvenPeriod_pos m
    have hlo : 2 ≤ (M : ℝ) / m := by rw [hMR]; field_simp; nlinarith
    have hhi : (M : ℝ) / m ≤ 4 := by rw [hMR]; field_simp; nlinarith
    have htail' : Real.log (upperTailProb hN (TorusRC.positiveEvenPeriod_even m) q (TorusRC.positiveEvenPeriod_pos m) 2) / M < -3 * ξinv / 4 := htail
    have hloop' : -(Real.log (upperLoopExp hN (TorusRC.positiveEvenPeriod_even m) q hNp (TorusRC.positiveEvenPeriod_pos m)) / M) ≤ ξinv / 32 := by
      linarith [(abs_le.mp hloop).1]
    have hscaled : (1 / (m : ℝ)) * Real.log (Y m) =
        ((M : ℝ) / m) * (Real.log (upperTailProb hN (TorusRC.positiveEvenPeriod_even m) q (TorusRC.positiveEvenPeriod_pos m) 2) / M) +
        ((M : ℝ) / m) * (-(Real.log (upperLoopExp hN (TorusRC.positiveEvenPeriod_even m) q hNp (TorusRC.positiveEvenPeriod_pos m)) / M)) := by
      dsimp [Y]; rw [Real.log_div (hT2pos m).ne' (hEpos m).ne']; field_simp [hMpos.ne', (show (m : ℝ) ≠ 0 by linarith)]; ring
    rw [hscaled]
    have h1 : ((M : ℝ) / m) * (Real.log (upperTailProb hN (TorusRC.positiveEvenPeriod_even m) q (TorusRC.positiveEvenPeriod_pos m) 2) / M) < -3 * ξinv / 2 :=
      (mul_le_mul_of_nonpos_right hlo (by linarith)).trans_lt (by linarith)
    have h2 : ((M : ℝ) / m) * (-(Real.log (upperLoopExp hN (TorusRC.positiveEvenPeriod_even m) q hNp (TorusRC.positiveEvenPeriod_pos m)) / M)) ≤ ξinv / 8 :=
      (mul_le_mul_of_nonneg_left hloop' (by positivity)).trans (by nlinarith)
    linarith
  have hZrate : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, (1 / (m : ℝ)) * Real.log (Z m) ≤ Real.log (Lmax ^ 2) + ε := fun ε hε => by
    let K := (2 ^ N : ℝ) * Lmax ^ 2
    have hK : 0 < K := by positivity
    have hconv : Tendsto (fun m : ℕ => Real.log (Lmax ^ 2) + (1 / (m : ℝ)) * Real.log K) atTop (𝓝 (Real.log (Lmax ^ 2))) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.mul_const (Real.log K))
    have hEq : (fun m : ℕ => (1 / (m : ℝ)) * Real.log (Z m)) =ᶠ[atTop] fun m => Real.log (Lmax ^ 2) + (1 / (m : ℝ)) * Real.log K := by
      filter_upwards [Filter.eventually_gt_atTop 0] with m hm
      have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hZeq : Z m = K * (Lmax ^ 2) ^ m := by dsimp [Z, K]; rw [hpow2 Lmax m]; ring
      rw [hZeq, Real.log_mul hK.ne' (pow_ne_zero _ (sq_pos_of_pos hLmax).ne'), Real.log_pow]; field_simp [hmne]; ring
    exact ((hconv.congr' hEq.symm).eventually (Iio_mem_nhds (by linarith))).mono fun _ h => h.le
  have hgrowth := SixVertex.log_growth_le_of_eventually_factorized (C := Lr ^ 2) (Λ := Lr ^ 2) (Λmax := Lmax ^ 2)
    (a := -ξinv) (b := 0) (by positivity) (by positivity) X Y Z
    (Eventually.of_forall fun m => div_pos (hT2pos m) (hEpos m)) (Eventually.of_forall fun m => by dsimp [Z]; positivity)
    (Eventually.of_forall fun m => by dsimp [X]; rw [hpow2]) hupper hYrate (by simpa using hZrate)
  rw [Real.log_pow, Real.log_pow] at hgrowth; dsimp [Lr, Lmax, c, N] at hgrowth ⊢; linarith

private lemma sectorLogRate_le_of_eventual_tail (hW12i : contract_cor313_i) (hW12iii : contract_cor313_iii)
    (q : Set.Ici (1 : ℝ)) (hq : 4 < q.val) (n : ℕ) (ξinv δ : ℝ)
    {r : ℕ} (hr : r ≤ TorusRC.positiveEvenPeriod n / 2) (hr1 : 1 ≤ r)
    (hcenter : SixVertex.LambdaMax (Real.sqrt (2 + Real.sqrt q.val)) (TorusRC.positiveEvenPeriod n) =
      SixVertex.Lambda (Real.sqrt (2 + Real.sqrt q.val)) (TorusRC.positiveEvenPeriod n) 0)
    (hTail : ∀ᶠ m : ℕ in atTop, TorusRC.positiveEvenVerticalTailRate q r n m < -((r - 1 : ℕ) : ℝ) * ξinv + δ / 2)
    (hLoop : ∀ᶠ m : ℕ in atTop,
      |Real.log (upperLoopExp (TorusRC.positiveEvenPeriod_even n) (TorusRC.positiveEvenPeriod_even m) q
        (TorusRC.positiveEvenPeriod_pos n) (TorusRC.positiveEvenPeriod_pos m)) /
          (TorusRC.positiveEvenPeriod m : ℝ)| ≤ δ / 2) :
    Real.log (SixVertex.Lambda (Real.sqrt (2 + Real.sqrt q.val)) (TorusRC.positiveEvenPeriod n) r /
      SixVertex.Lambda (Real.sqrt (2 + Real.sqrt q.val)) (TorusRC.positiveEvenPeriod n) 0) ≤
      -((r - 1 : ℕ) : ℝ) * ξinv + δ := by
  let N := TorusRC.positiveEvenPeriod n
  let c := Real.sqrt (2 + Real.sqrt q.val)
  have hNp := TorusRC.positiveEvenPeriod_pos n; have hc : 0 < c := by positivity
  have hMseq : Tendsto TorusRC.positiveEvenPeriod atTop atTop :=
    Filter.tendsto_atTop.2 fun K => (Filter.eventually_ge_atTop K).mono fun m hm => by dsimp [TorusRC.positiveEvenPeriod]; omega
  have hlimit := (SixVertex.tendsto_log_Z6V_ratio_eq_Lambda_ratio (c := c) (N := N) hc hNp hr hcenter).comp hMseq
  refine le_of_tendsto hlimit ?_
  filter_upwards [hTail, hLoop] with m htail hloop
  let M := TorusRC.positiveEvenPeriod m
  have hM := TorusRC.positiveEvenPeriod_even m; have hMp := TorusRC.positiveEvenPeriod_pos m
  have hZV := SixVertex.Z6V_pos hc hNp hMp
  have hE := upperLoopExp_pos hW12i q hq (TorusRC.positiveEvenPeriod_even n) hM hNp hMp
  obtain ⟨hfac, hP⟩ := upperTailFactorization hW12i hW12iii q hq (TorusRC.positiveEvenPeriod_even n) hM hNp hMp hr hr1
  have hlog : Real.log (SixVertex.Z6Vr c N M r / SixVertex.Z6V c N M) ≤
      Real.log (upperTailProb (TorusRC.positiveEvenPeriod_even n) hM q hMp r) -
        Real.log (upperLoopExp (TorusRC.positiveEvenPeriod_even n) hM q hNp hMp) := by
    rw [← Real.log_div hP.ne' hE.ne']
    exact Real.log_le_log (div_pos (SixVertex.Z6Vr_pos hc hNp hMp hr) hZV) ((div_le_iff₀ hZV).2 (by simpa [mul_comm] using hfac))
  have hMcast : (0 : ℝ) < M := by exact_mod_cast hMp
  have h1 : (1 / (M : ℝ)) * Real.log (SixVertex.Z6Vr c N M r / SixVertex.Z6V c N M) ≤
      Real.log (upperTailProb (TorusRC.positiveEvenPeriod_even n) hM q hMp r) / M -
        Real.log (upperLoopExp (TorusRC.positiveEvenPeriod_even n) hM q hNp hMp) / M := by
    simpa [div_eq_mul_inv, mul_sub, mul_comm] using mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / M)
  have htail' : Real.log (upperTailProb (TorusRC.positiveEvenPeriod_even n) hM q hMp r) / M < -((r - 1 : ℕ) : ℝ) * ξinv + δ / 2 := htail
  have hloop' : -(Real.log (upperLoopExp (TorusRC.positiveEvenPeriod_even n) hM q hNp hMp) / M) ≤ δ / 2 := by linarith [(abs_le.mp hloop).1]
  change (1 / (M : ℝ)) * Real.log (SixVertex.Z6Vr c N M r / SixVertex.Z6V c N M) ≤ _; linarith

private lemma rc_dominance_for_large_width (hW12i : contract_cor313_i) (hW12ii : contract_cor313_ii)
    (hW12iii : contract_cor313_iii) (hW21eq315 : contract_eq315) (hW21eq316 : contract_eq316)
    (q : Set.Ici (1 : ℝ)) (hh319 : TorusRC.h319 q) (hq : 4 < q.val)
    (μ : MeasureTheory.Measure FK.LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit (FK.criticalParameters q).toP (FK.criticalParameters q).toQ 0 μ)
    (ξinv : ℝ) (hRate : Tendsto (fun n : ℕ => -Real.log (μ.real (CorrLength.connectionEvent (0, 0) (diagonalSite n))) / (n : ℝ)) atTop (𝓝 ξinv)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, 4 ∣ N → N₀ ≤ N →
      SixVertex.LambdaMax (Real.sqrt (2 + Real.sqrt q.val)) N =
        SixVertex.Lambda (Real.sqrt (2 + Real.sqrt q.val)) N 0 := by
  obtain ⟨S, hS, hxi, hno⟩ := routeB_free_nonpercolation_and_boundary_decay hW12i hW12ii hW21eq315 q hh319 hq μ hμ ξinv hRate
  let lam := Real.arcosh (Real.sqrt q.val / 2)
  have hlam : 0 < lam := (PottsDiscontinuity.arcosh_pos_of_gt4 q.val hq).1
  obtain ⟨S₀, _, hS₀, _, hpos0, _⟩ := PottsDiscontinuity.identity44 lam hlam
  have hSS : S = S₀ := tendsto_nhds_unique hS hS₀
  have hxiPos : 0 < ξinv := lt_of_lt_of_le (hSS ▸ hpos0) hxi
  obtain ⟨B, S₁, hS₁, hratio1⟩ := apply_17_at_critical_c q.val hq 1 (by omega)
  have hS₁eq : S₁ = S₀ := tendsto_nhds_unique hS₁ hS₀
  have hexp1 : Real.exp (-((1 : ℕ) : ℝ) * (lam + 2 * S₁)) < 1 := Real.exp_lt_one_iff.2 (by simp; linarith [hS₁eq ▸ hpos0])
  obtain ⟨i₁, hi₁⟩ := Filter.eventually_atTop.1 (hratio1.eventually (Iio_mem_nhds (by simpa only [lam] using hexp1)))
  obtain ⟨nTail, hnTail⟩ := Filter.eventually_atTop.1
    (upperTailRateEventually_general hW21eq316 q μ hμ ξinv hRate (r := 2) (by norm_num) (δ := ξinv / 4) (by positivity))
  obtain ⟨NloopCut, hloopData⟩ := lemma314_limsup_and_one_arm_cutoff q
    (lemma314_square_boundary_decay_of_nonpercolation q μ hμ hno) (ξinv / 64) (by positivity)
  refine ⟨max 4 (max (4 * (max nTail NloopCut.val + 1)) (4 * (i₁ + B))), fun N ⟨k, hk⟩ hlarge => ?_⟩
  let n := 2 * k - 1
  have hNpos : 0 < N := by omega
  have hperiod : TorusRC.positiveEvenPeriod n = N := by dsimp [n, TorusRC.positiveEvenPeriod]; omega
  have hfirst : SixVertex.Lambda (Real.sqrt (2 + Real.sqrt q.val)) N 1 <
      SixVertex.Lambda (Real.sqrt (2 + Real.sqrt q.val)) N 0 := by
    have hkB : i₁ ≤ k - B := by omega
    have hlt := hi₁ (k - B) hkB
    rw [show 4 * (k - B + B) = N by omega] at hlt
    exact (div_lt_one (SixVertex.Lambda_pos (by positivity) (Nat.zero_le _))).1 hlt
  have hTail : ∀ᶠ m : ℕ in atTop, TorusRC.positiveEvenVerticalTailRate q 2 n m < -3 * ξinv / 4 :=
    (hnTail n (by omega)).mono fun _ h => by linarith
  obtain ⟨hlim, harm⟩ := hloopData (TorusRC.positiveEvenPeriod n) (TorusRC.positiveEvenPeriod_even n) (by omega)
  have hLoop := upperLoopExp_abs_log_rate_eventually (TorusRC.positiveEvenPeriod_even n) q (TorusRC.positiveEvenPeriod_pos n)
    hlim (windingLoopDensityLogRate_abs_bounded q _ _ harm) (by linarith : ξinv / 64 < ξinv / 32)
  have hbulk : ∀ r, 2 ≤ r → r ≤ N / 2 →
      SixVertex.Lambda (Real.sqrt (2 + Real.sqrt q.val)) N r ≤
        Real.exp (-(ξinv / 2)) * SixVertex.LambdaMax (Real.sqrt (2 + Real.sqrt q.val)) N := fun r hr2 hr => by
    have hgap := upperDominanceGap_fixedIndex hW12i hW12iii q hq ξinv hxiPos n hTail hLoop (by simpa [hperiod] using hr) hr2
    rw [hperiod] at hgap
    have hexp := Real.exp_le_exp.mpr hgap
    rw [Real.exp_log (SixVertex.Lambda_pos (by positivity) hr), Real.exp_sub,
      Real.exp_log (SixVertex.LambdaMax_pos (by positivity)), div_eq_mul_inv, ← Real.exp_neg, mul_comm] at hexp
    exact hexp
  exact SixVertex.LambdaMax_eq_Lambda0_of_dominance (by positivity) ⟨2 * k, by omega⟩ hNpos (by positivity) hbulk hfirst

/-- The upper estimate for the inverse correlation length follows from the
fixed-sector bounds after the repaired dominant-eigenvalue identification. -/
theorem rc_xi_inverse_le_critical_rate
    (hW12i : contract_cor313_i) (hW12ii : contract_cor313_ii)
    (hW12iii : contract_cor313_iii)
    (hW21eq315 : contract_eq315) (hW21eq316 : contract_eq316)
    (q : Set.Ici (1 : ℝ)) (hh319 : TorusRC.h319 q) (hq : 4 < q.val)
    (μ : MeasureTheory.Measure FK.LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit (FK.criticalParameters q).toP
      (FK.criticalParameters q).toQ 0 μ)
    (ξinv : ℝ)
    (hRate : Tendsto (fun n : ℕ => -Real.log
      (μ.real (CorrLength.connectionEvent (0, 0) (diagonalSite n))) / (n : ℝ))
      atTop (𝓝 ξinv)) :
    ∃ S : ℝ, Tendsto (PottsDiscontinuity.altTanhPartial
        (Real.arcosh (Real.sqrt q.val / 2))) atTop (𝓝 S) ∧
      ξinv ≤ Real.arcosh (Real.sqrt q.val / 2) + 2 * S := by
  obtain ⟨Ndom, hdom⟩ := rc_dominance_for_large_width hW12i hW12ii hW12iii hW21eq315 hW21eq316 q hh319 hq μ hμ ξinv hRate
  obtain ⟨Sfree, hSfree, _, hno⟩ := routeB_free_nonpercolation_and_boundary_decay hW12i hW12ii hW21eq315 q hh319 hq μ hμ ξinv hRate
  have hzeroSquare := lemma314_square_boundary_decay_of_nonpercolation q μ hμ hno
  let R := Real.arcosh (Real.sqrt q.val / 2) + 2 * Sfree
  have hbound : ∀ r : ℕ, 2 ≤ r → ((r - 1 : ℕ) : ℝ) * ξinv ≤ (r : ℝ) * R := fun r hr2 => by
    obtain ⟨B, Sb, hSb, hratio⟩ := apply_17_at_critical_c q.val hq r (by omega)
    have hSb_eq : Sb = Sfree := tendsto_nhds_unique hSb hSfree
    have hlogLimit : Tendsto (fun i : ℕ => Real.log (SixVertex.Lambda (Real.sqrt (2 + Real.sqrt q.val)) (4 * (i + B)) r /
        SixVertex.Lambda (Real.sqrt (2 + Real.sqrt q.val)) (4 * (i + B)) 0)) atTop (𝓝 (-(r : ℝ) * R)) := by
      have h := (Real.continuousAt_log (Real.exp_pos (-(r : ℝ) * R)).ne').tendsto.comp (hSb_eq ▸ hratio)
      simpa [Function.comp_def, R, Real.log_exp] using h
    have hforδ : ∀ δ > 0, -(r : ℝ) * R ≤ -((r - 1 : ℕ) : ℝ) * ξinv + δ := fun δ hδ => by
      obtain ⟨nTail, hnTail⟩ := Filter.eventually_atTop.1
        (upperTailRateEventually_general hW21eq316 q μ hμ ξinv hRate (r := r) (by omega) (δ := δ / 2) (by linarith))
      obtain ⟨NloopCut, hloopData⟩ := lemma314_limsup_and_one_arm_cutoff q hzeroSquare (δ / 4) (by linarith)
      refine le_of_tendsto hlogLimit ?_
      filter_upwards [Filter.eventually_ge_atTop (max r (max 1 (max nTail (max NloopCut.val Ndom))))] with i hi
      let N := 4 * (i + B); let n := 2 * (i + B) - 1
      have hperiod : TorusRC.positiveEvenPeriod n = N := by dsimp [n, N, TorusRC.positiveEvenPeriod]; omega
      obtain ⟨hlim, harm⟩ := hloopData (TorusRC.positiveEvenPeriod n) (TorusRC.positiveEvenPeriod_even n) (by dsimp [N] at hperiod; omega)
      have hLoop := upperLoopExp_abs_log_rate_eventually (TorusRC.positiveEvenPeriod_even n) q (TorusRC.positiveEvenPeriod_pos n)
        hlim (windingLoopDensityLogRate_abs_bounded q _ _ harm) (by linarith : δ / 4 < δ / 2)
      have hfixed := sectorLogRate_le_of_eventual_tail hW12i hW12iii q hq n ξinv δ (r := r)
        (by rw [hperiod]; dsimp [N]; omega) (by omega)
        (by rw [hperiod]; exact hdom N ⟨i + B, rfl⟩ (by dsimp [N]; omega))
        (hnTail n (by dsimp [n]; omega)) hLoop
      simpa [hperiod, N] using hfixed
    by_contra hnot
    linarith [hforδ ((-(r : ℝ) * R - (-((r - 1 : ℕ) : ℝ) * ξinv)) / 2) (by linarith)]
  refine ⟨Sfree, hSfree, ?_⟩
  by_contra hnot
  have hzero : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * R) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.mul_const R
  obtain ⟨n, hnsmall, hnpos⟩ :=
    ((hzero.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < (ξinv - R) / 2))).and (Filter.eventually_gt_atTop 0)).exists
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have h1 := hbound (n + 1) (by omega)
  rw [Nat.add_sub_cancel] at h1; push_cast at h1
  have h2 : ξinv ≤ R + (1 / (n : ℝ)) * R := by
    rw [show R + (1 / (n : ℝ)) * R = ((n : ℝ) + 1) * R / n by field_simp [hnR.ne']]
    exact (le_div_iff₀ hnR).2 (by linarith)
  linarith

end PottsDiscontinuity.RCMProof
