module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part12
public import NearlyMinimax.Part15
public import NearlyMinimax.Part17
public import NearlyMinimax.Part18

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
def higherBandInterpolationBase (d : ℕ) (lam : ℝ) := 1024 * |lam| *d^2

def higherBandGeometricConstant (B Ci : ℝ) := 2*(1+B)*(1+Ci)
def higherBandGeometricPrefactor (B Ci Rsp : ℝ) := 8*Rsp*(1+B)^2*(1+Ci)
def higherBandGeometricRatio (d D : ℕ) (Cact H base a : ℝ) :=
  Cact*D*H*base^(a/d)

/-- A generic true cap is a geometric-ratio row bound once its T² and
logarithmic scale are bounded by the actual target powers. -/
theorem higherBandRowActivityCap_geometric_le {d r m D q : ℕ} (hr : 2 ≤ r)
    (a b C lam T B H base P alpha) (hT : 1 ≤ T) (hB : 0 ≤ B)
    (hbase : 0 ≤ base) (hP : 0 ≤ P) (_hH : 0 ≤ H)
    (hbB : ordinaryDensityActivityBase a b ≤ B)
    (hlog : 1+Real.log T ≤ H)
    (hT2 : T^2 ≤ P*(base^(alpha/(d : ℝ)))^(r-2)) :
    higherBandRowActivityCap d r m D q a b C lam T ≤
      higherBandGeometricPrefactor B (higherBandInterpolationBase d lam)
        ((∑ h : Fin _, |responseWeight q h|)*(2*C^2)) *
      D^2 * Real.exp (m*exteriorTau ((a+b)/(b-a))) * P *
      higherBandGeometricRatio d D (higherBandGeometricConstant B (higherBandInterpolationBase d lam)) H base alpha^(r-2) := by
  have hb0 : 0 ≤ ordinaryDensityActivityBase a b := by unfold ordinaryDensityActivityBase; positivity
  have hCi : 0 ≤ higherBandInterpolationBase d lam := by unfold higherBandInterpolationBase; positivity
  have hlog0 : 0 ≤ 1+Real.log T := by linarith [Real.log_nonneg hT]
  have hlogpow := pow_le_pow_left₀ hlog0 hlog (r-2)
  have hCact : 0 ≤ higherBandGeometricConstant B (higherBandInterpolationBase d lam) := by
    unfold higherBandGeometricConstant
    positivity
  have hDpower : D^r = D^2*(D : ℝ)^(r-2) := by
    nth_rw 1 [show r=r-2+2 by omega]
    ring
  have h := mul_le_mul ((by
    have hrEq : r = r-2+2 := by omega
    have hrEq1 : r-1 = r-2+1 := by omega
    have hbpow : (ordinaryDensityActivityBase a b)^r ≤ (1+B)^2*(1+B)^(r-2) := by
      calc _ ≤ (1+B)^r := pow_le_pow_left₀ hb0 (by linarith) r
           _ = _ := by grind
    have hcipow : (higherBandInterpolationBase d lam)^(r-1) ≤ (1+(higherBandInterpolationBase d lam))*(1+(higherBandInterpolationBase d lam))^(r-2) := by
      calc _ ≤ (1+(higherBandInterpolationBase d lam))^(r-1) := pow_le_pow_left₀ hCi (by linarith) _
           _ = _ := by grind
    have hrpow : r ≤ (2 : ℝ)^r := by exact_mod_cast (Nat.lt_two_pow_self).le
    have hrcoef : 2*r ≤ 8*(2 : ℝ)^(r-2) := by
      have he : 2^r = 4*(2 : ℝ)^(r-2) := by grind
      linarith
    apply (mul_le_mul (mul_le_mul hbpow hcipow (by positivity) (by positivity)) hrcoef
      (by positivity) (by positivity)).trans_eq
    unfold higherBandGeometricConstant
    rw [mul_pow, mul_pow]
    ring : (ordinaryDensityActivityBase a b)^r * (higherBandInterpolationBase d lam)^(r-1) * (2*r) ≤
    8*(1+B)^2*(1+(higherBandInterpolationBase d lam)) * higherBandGeometricConstant B (higherBandInterpolationBase d lam)^(r-2))) (mul_le_mul hT2 hlogpow (by positivity) (by positivity)) (by positivity) (by positivity)
  convert mul_le_mul_of_nonneg_left h
    (show 0 ≤ D^r * Real.exp (m*exteriorTau ((a+b)/(b-a))) *
      (∑ h : Fin _, |responseWeight q h|)*2*C^2 by positivity) using 1 <;>
    simp [higherBandRowActivityCap, higherBandInterpolationCap, higherBandGeometricPrefactor, higherBandGeometricRatio, higherBandInterpolationBase, hDpower] <;> ring

theorem higherBandTargetScale_le_N (_hd : 0 < d) (hr : 2 ≤ r)
     (hN : 1 ≤ N) (hmu : 0 ≤ mu) (hbase1 : mu*(1+Real.log N) ≤ 1) :
    higherBandTargetScale d r N mu ≤ N := by
  have hH : 0 ≤ 1+Real.log N := by linarith [Real.log_nonneg hN]
  have hpower := Real.rpow_le_one (mul_nonneg hmu hH) hbase1
    (show 0 ≤ (r-2)/(d : ℝ) by
      have hrR : (2 : ℝ) ≤ r := by simp_all
      positivity)
  simpa [higherBandTargetScale] using mul_le_mul_of_nonneg_left hpower (by linarith : 0 ≤ N)

theorem higherBandTargetScale_eq (hr : 2 ≤ r) (N mu)
    (hbase : 0 ≤ mu*(1+Real.log N)) :
    higherBandTargetScale d r N mu =
      N*((mu*(1+Real.log N))^(1/(d : ℝ)))^(r-2) := by
  unfold higherBandTargetScale
  have he : (r-2)/d = 1/(d : ℝ)*(r-2 : ℕ) := by
    rw [Nat.cast_sub hr]
    ring
  rw [he, Real.rpow_mul_natCast hbase]

/-- Actual coarse target cap, uniformly for every legal selected target. -/
theorem higherBandRowActivityCap_coarse_geometric_le (hd : 0 < d) (hr : 2 ≤ r)
    (a b C lam N mu ell B) (hN : 1 ≤ N) (hmu : 0 ≤ mu)
    (hbase1 : mu*(1+Real.log N) ≤ 1)
    (hT : 1 ≤ min ell (higherBandTargetScale d r N mu)) (hB : 0 ≤ B)
    (hbB : ordinaryDensityActivityBase a b ≤ B) :
    higherBandRowActivityCap d r D D q a b C lam (min ell (higherBandTargetScale d r N mu)) ≤
      higherBandGeometricPrefactor B (higherBandInterpolationBase d lam)
        ((∑ h : Fin _, |responseWeight q h|)*(2*C^2)) *
      D^2 * Real.exp (D*exteriorTau ((a+b)/(b-a))) * (N*ell) *
      higherBandGeometricRatio d D (higherBandGeometricConstant B (higherBandInterpolationBase d lam))
        (1+Real.log N) (mu*(1+Real.log N)) 1^(r-2) := by
  have hH : 0 ≤ 1+Real.log N := by linarith [Real.log_nonneg hN]
  have hbase := mul_nonneg hmu hH
  have hell : 0 ≤ ell := by grind
  have hnu := higherBandTargetScale_le_N hd hr hN hmu hbase1
  have hTN : min ell (higherBandTargetScale d r N mu) ≤ N := by grind
  apply higherBandRowActivityCap_geometric_le hr a b C lam _ B _ _ _ 1 hT hB hbase (by positivity) hH hbB
  · gcongr
  · have h := mul_le_mul (min_le_left ell (higherBandTargetScale d r N mu))
      (min_le_right ell _) (by linarith) hell
    calc
      _ ≤ ell * higherBandTargetScale d r N mu := by linarith
      _ = _ := by grind [higherBandTargetScale_eq]

/-- Actual fine target cap with the exact q2 power, uniformly over all legal selected targets. -/
theorem higherBandRowActivityCap_fine_geometric_le (hd : 0 < d) (hr : 2 ≤ r)
    (a b C lam N mu B) (hN : 1 ≤ N) (hmu : 0 ≤ mu)
    (hbase1 : mu*(1+Real.log N) ≤ 1) (hT : 1 ≤ higherBandTargetScale d r N mu)
    (hB : 0 ≤ B) (hbB : ordinaryDensityActivityBase a b ≤ B) :
    higherBandRowActivityCap d r M D q a b C lam (higherBandTargetScale d r N mu) ≤
      higherBandGeometricPrefactor B (higherBandInterpolationBase d lam)
        ((∑ h : Fin _, |responseWeight q h|)*(2*C^2)) *
      D^2 * Real.exp (M*exteriorTau ((a+b)/(b-a))) * N^2 *
      higherBandGeometricRatio d D (higherBandGeometricConstant B (higherBandInterpolationBase d lam))
        (1+Real.log N) (mu*(1+Real.log N)) 2^(r-2) := by
  have hH : 0 ≤ 1+Real.log N := by linarith [Real.log_nonneg hN]
  have hbase := mul_nonneg hmu hH
  have hnu := higherBandTargetScale_le_N hd hr hN hmu hbase1
  apply higherBandRowActivityCap_geometric_le hr a b C lam _ B _ _ _ 2 hT hB hbase (by positivity) hH hbB
  · gcongr
  · rw [(by
    unfold higherBandTargetScale
    have he : (r-2)/d = 1/(d : ℝ)*(r-2 : ℕ) := by
      rw [Nat.cast_sub hr]
      ring
    rw [he, Real.rpow_mul_natCast hbase] : higherBandTargetScale d r N mu =
    N*((mu*(1+Real.log N))^(1/(d : ℝ)))^(r-2)), mul_pow]
    have he : ((mu*(1+Real.log N))^(1/(d : ℝ)))^2 = (mu*(1+Real.log N))^(2/(d : ℝ)) := by
      rw [← Real.rpow_mul_natCast hbase]
      ring
    rw [← pow_mul, Nat.mul_comm _ 2, pow_mul, he]

/-- Exact elementary density-base simplification, including the true exterior interval exponent. -/
theorem ordinaryDensityActivityBase_eq (ha : 0 < a) (hab : a < b) :
    ordinaryDensityActivityBase a b = Real.exp (1+densityIntervalExponent a b)*((b-a)/a) := by
  have he : b/densityMargin a b 0 = -((b-a)/a) := by
    grind [densityMargin]
  unfold ordinaryDensityActivityBase
  rw [he, abs_neg, abs_of_pos (by positivity), exteriorTau_sqrt_ratio a b ha hab]
  rfl

def uniformOrdinaryDensityActivityBase (a b c0) :=
  Real.exp (1+c0)*((b-a)/a)

/-- One fixed density base bounds every legal shrunk interval with tauM<=c0. -/
theorem ordinaryDensityActivityBase_shrunk_le
    (ha : 0 < a) (ht : 0 ≤ t) (hshrink : a+t < b-t)
    (htau : densityIntervalExponent (a+t) (b-t) ≤ c0) :
    ordinaryDensityActivityBase (a+t) (b-t) ≤ uniformOrdinaryDensityActivityBase a b c0 := by
  have hap : 0 < a+t := by linarith
  rw [ordinaryDensityActivityBase_eq hap hshrink]
  exact mul_le_mul (by gcongr) (by
    apply (div_le_div_iff₀ hap ha).mpr
    nlinarith)
    (by positivity) (by positivity)

def higherBandSourceCact (d a b c0 lam) :=
  higherBandGeometricConstant (uniformOrdinaryDensityActivityBase a b c0) (higherBandInterpolationBase d lam)

theorem higherBandSourceCact_positive (d) (ha : 0 < a) (hab : a < b) :
    0 < higherBandSourceCact d a b c0 lam := by
  have hB : 0 < uniformOrdinaryDensityActivityBase a b c0 :=
    mul_pos (Real.exp_pos _) (by positivity)
  unfold higherBandSourceCact higherBandGeometricConstant higherBandInterpolationBase
  positivity

section
attribute [local instance] Classical.propDecidable
/-- The exact raw target-r ordinary fine-band expression produced by the
finite density selector and finite response matrix action. -/
def ordinaryFineAliasRawAction (ad bd lam L T M r q C a V η U) (p g w : Fin n → ℝ)
    (c : HighFrameIndex d F → ℝ) (y) :=
  densityCountCoefficient ad bd M r n *
    ∑ S ∈ Finset.univ.powersetCard r,
      (∏ i ∈ S, p i) * responseMatrixAction q C
        (globalCardinalBandMatrix lam L T (spatialSubsetConfiguration S U)) c
        fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y

def ordinaryAliasResponseConstant (q C a ρ) :=
  2*C^2 * (∑ j : Fin _, |responseWeight q j|) * highSeparatedDerivativeBudget a ρ

/-- Exact subset lifting of the constructed fine-band matrix envelope. -/
theorem ordinaryFineAliasKernel_sum_square_integrable_and_le
    (hd : 5 ≤ d) (hr : 2 ≤ r) (hL : 1 ≤ L) (hT : 1 ≤ T) (hLT : L ≤ T) :
    Integrable (fun U =>
      (∑ S ∈ Finset.univ.powersetCard r,
        spatialMatrixL1 (globalCardinalBandMatrix (D := F) (spatialInterpolationLambda d) L T
          (spatialSubsetConfiguration S U)))^2) (fullSpatialPatchDesign d n) ∧
    ∫ U : Fin n → Covariate d,
      (∑ S ∈ Finset.univ.powersetCard r,
        spatialMatrixL1 (globalCardinalBandMatrix (D := F) (spatialInterpolationLambda d) L T
          (spatialSubsetConfiguration S U)))^2 ∂fullSpatialPatchDesign d n ≤
      n.choose r^2 * 2^(d*(n-r)) *
        (r^2*2^d*cardinalBandSquareBudget d r L) := by
  let f := fun (S : Finset (Fin n)) (V : Fin S.card → Covariate d) =>
    spatialMatrixL1 (globalCardinalBandMatrix (D := F) (spatialInterpolationLambda d) L T V)
  have hf S : Measurable (f S) := by
    exact Finset.measurable_sum _ fun γ _ => Finset.measurable_sum _
      fun δ _ => (integrated_cardinal_band_continuous _ hL hT γ δ).measurable.abs
  have hi (S) (hS : S ∈ Finset.univ.powersetCard r) :
      Integrable (fun V => f S V^2) _ :=
    globalCardinalBandMatrix_square_integrable hd (by grind) hL hT hLT
  constructor
  · simpa [f, abs_of_nonneg (spatial_matrix_l1_nonnegative _)] using finite_sum_abs_square_integrable _
      _
      (fun S U => f S _)
      (fun S _ => (hf S).comp (spatialSubsetConfiguration_measurable S))
      fun S hS => spatial_subset_square_integrable_enumerated S _ (by fun_prop)
  · exact spatial_subset_sum_square_integral_le f _ (by fun_prop) hi
      fun S hS => by
        have h := globalCardinalBandMatrix_square_integral_le (D := F) hd
          (show 2 ≤ S.card by grind) hL hT hLT
        grind

def ordinaryFineAliasSpatialBudget (d n M r R q : ℕ) (ad bd c0 C a ρ η L) :=
  ((1+bd)^n * (1+uniformOrdinaryDensityActivityBase ad bd c0)^R *
      Real.exp (M*shrunkDensityExponent ad bd M) *
    (ordinaryAliasResponseConstant q C a ρ * n^2 * η^2))^2 *
      (n.choose r^2 * 2^(d*(n-r)) *
        (r^2*2^d*cardinalBandSquareBudget d r L))

def ordinaryAliasSpatialPrefactor (d q R ad bd c0 C a ρ) :=
  ((1+uniformOrdinaryDensityActivityBase ad bd c0)^R)^2 *
    ordinaryAliasResponseConstant q C a ρ^2 * lowerAliasSpatialA d R

def ordinaryAliasSpatialCountBase (d) (bd : ℝ) :=
  64*2^d*(1+bd)^2

def ordinaryAliasSpatialResponseBase (d bd) :=
  3*ordinaryAliasSpatialCountBase d bd

theorem ordinaryAliasSpatialPrefactor_nonneg (d q R ad bd c0 C a ρ) :
    0 ≤ ordinaryAliasSpatialPrefactor d q R ad bd c0 C a ρ := mul_nonneg (by positivity) ((by
      unfold lowerAliasSpatialA
      have := cardinalBandDimensionConstant_nonneg d
      positivity))

/-- Genuine cardinal-band integration and elementary count factors give the
source alias scale, with constants fixed before M,n or nuisance values. -/
theorem ordinaryFineAliasSpatialBudget_source_scale_le {d n M r R : ℕ}
    (hd : 5 ≤ d) (hrR : r ≤ R) {ad bd c0 C a ρ η D K N : ℝ}
    (hbd : 0 ≤ bd) (hD : 0 ≤ D) (hK : 0 ≤ K) (hc0 : 0 ≤ c0)
    (hDK : D ≤ K*M) (hN : 0 < N) (hell : 1 ≤ N*Real.exp (-c0*D))
    (hH : Real.log (1+Real.log N) ≤ M) (q) :
    ordinaryFineAliasSpatialBudget d n M r R q ad bd c0 C a ρ η (N*Real.exp (-c0*D)) ≤
      ordinaryAliasSpatialPrefactor d q R ad bd c0 C a ρ *
        η^4 * Real.exp (2*shrunkDensityExponent ad bd M*M) * N^(4-(d : ℝ)) *
          Real.exp (lowerAliasSpatialL d R c0 K*M) * ordinaryAliasSpatialCountBase d bd^n := by
  have hkernel := cardinalBandSquareBudget_cutoff_le (by omega : 4 ≤ d) hrR
    (Nat.cast_nonneg M) hD hK hc0 hDK hN hell hH
  have hcount : ((1+bd)^n)^2 * n^4 * n.choose r^2 * 2^(d*(n-r)) ≤
    (64*(2 : ℝ)^d*(1+bd)^2)^n := by
    have hn : n ≤ (2 : ℝ)^n := by exact_mod_cast Nat.lt_two_pow_self (n := n).le
    have hc : n.choose r ≤ (2 : ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n r
    have hn4 : n^4 ≤ (16 : ℝ)^n := by
      convert pow_le_pow_left₀ (Nat.cast_nonneg n) hn 4 using 1 <;> rw [← pow_mul, Nat.mul_comm n 4, pow_mul] <;> norm_num
    have hc2 : n.choose r^2 ≤ (4 : ℝ)^n := by
      convert pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2 using 1 <;> rw [← pow_mul, Nat.mul_comm n 2, pow_mul] <;> norm_num
    have hv : 2^(d*(n-r)) ≤ ((2 : ℝ)^d)^n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d (by simp))
    apply (mul_le_mul (mul_le_mul (mul_le_mul (le_refl (((1+bd)^n)^2)) hn4
        (by positivity) (by positivity)) hc2 (by positivity) (by positivity)) hv (by positivity) (by positivity)).trans_eq
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
    ring
  let P := ((1+uniformOrdinaryDensityActivityBase ad bd c0)^R)^2 *
    ordinaryAliasResponseConstant q C a ρ^2 * η^4 * Real.exp (2*shrunkDensityExponent ad bd M*M)
  have hP : 0 ≤ P := by positivity
  have he : Real.exp (M*shrunkDensityExponent ad bd M)^2 =
      Real.exp (2*shrunkDensityExponent ad bd M*M) := by
    rw [← Real.exp_nat_mul]
    ring
  have hid : ordinaryFineAliasSpatialBudget d n M r R q ad bd c0 C a ρ η (N*Real.exp (-c0*D)) =
      P * (((1+bd)^n)^2 * n^4 * n.choose r^2 * 2^(d*(n-r))) *
        (r^2*2^d*cardinalBandSquareBudget d r (N*Real.exp (-c0*D))) := by
    grind [ordinaryFineAliasSpatialBudget]
  rw [hid]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hcount hP) hkernel (by
      unfold cardinalBandSquareBudget
      have := cardinalBandDimensionConstant_nonneg d
      have hlog : 0 ≤ 1+Real.log (N*Real.exp (-c0*D)) := by linarith [Real.log_nonneg hell]
      positivity) (by positivity)).trans_eq (by unfold P ordinaryAliasSpatialPrefactor ordinaryAliasSpatialCountBase; ring)

end

section
attribute [local instance] Classical.propDecidable
def ordinaryFineAliasTargetSet (d D L N mu) :=
  (Finset.range (D+1)).filter fun r => 3 ≤ r ∧ L < higherBandTargetScale d r N mu

def ordinaryFineAliasFamilyRawAction (I ad bd lam L) (T : ℕ → ℝ) (M q C a V eta U p g w)
    (c : HighFrameIndex d F → ℝ) (y : Fin n → Fin 3) :=
  ∑ r ∈ I, ordinaryFineAliasRawAction ad bd lam L (T r) M r q C a V eta U p g w c y

def ordinaryAliasFamilySpatialPrefactor (d q R ad bd c0 C a rho) :=
  (R+1 : ℕ)^2 * ordinaryAliasSpatialPrefactor d q R ad bd c0 C a rho

theorem ordinaryAliasFamilySpatialPrefactor_nonneg (d q R ad bd c0 C a rho) :
    0 ≤ ordinaryAliasFamilySpatialPrefactor d q R ad bd c0 C a rho :=
  mul_nonneg (sq_nonneg _) (ordinaryAliasSpatialPrefactor_nonneg _ _ _ _ _ _ _ _ _)

/-- Numerical guards for the actual canonical fine-alias scale. -/
structure OrdinaryFineAliasSaddleGuards (s : ℝ) (d : ℕ) (ad bd Cw x : ℝ) : Prop where
  dimension : 5 ≤ d
  shrunkInterval : ad+(lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x : ℝ)⁻¹ <
    bd-(lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x : ℝ)⁻¹
  exponent : shrunkDensityExponent ad bd
    (lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x) ≤ densityIntervalExponent ad bd+1
  degree : (lowerSaddleD d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x : ℝ) ≤
    (((d : ℝ)+8)/4+1)*(lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x : ℝ)
  cutoff : 1 ≤ lowerAliasCutoff s d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
    (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw (densityIntervalExponent ad bd+1)
    (shrunkDensityExponent ad bd) x
  logarithm : Real.log (1+Real.log (lowerSaddleN s d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
    (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw (shrunkDensityExponent ad bd) x)) ≤
      lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x
  targets : ∀ r ∈ ordinaryFineAliasTargetSet d
    (lowerSaddleD d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x)
    (lowerAliasCutoff s d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
      (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw (densityIntervalExponent ad bd+1)
      (shrunkDensityExponent ad bd) x)
    (lowerSaddleN s d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
      (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw (shrunkDensityExponent ad bd) x)
    (lowerSaddleMu d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
      (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw x),
    2 ≤ r ∧ r ≤ lowerAliasFineTargetBound d
      (lowerSaddleTheta s d (densityIntervalExponent ad bd)) (densityIntervalExponent ad bd+1)

/-- All guards come from the canonical rounded saddle and actual shrunk
endpoints, with a fixed number of fine targets before count/spatial tuples. -/
theorem eventually_ordinaryFineAlias_saddle_guards {d : ℕ}
    (hs : 1 < s) (hd : 4*s < (d : ℝ)) (haD : 0 < ad) (hab : ad < bd) (Cw) :
    ∀ᶠ x in atTop, OrdinaryFineAliasSaddleGuards s d ad bd Cw x := by
  let m := lowerSaddleCoefficient s d (densityIntervalExponent ad bd)
  have htau := densityIntervalExponent_pos haD hab
  have hM := lowerSaddleM_tendsto_atTop (lowerSaddleCoefficient_pos hs hd htau)
  have hsmall := hM.inv_tendsto_atTop.eventually (gt_mem_nhds (by linarith : 0<(bd-ad)/2))
  filter_upwards [actual_lowerAlias_hierarchy hs hd haD hab (Cact := 1) (Cs := 1)
      (by norm_num) (by norm_num) Cw,
    hM.eventually (eventually_ge_atTop (1 : ℝ)), hsmall] with x hh hM1 hsmall
  simp at hsmall
  rcases hh with ⟨hell,hτ,_hbase,hlog,_hgap,_hq21,_hq1,_hDq,_hco,_hsingle,_hRM,hactive⟩
  use by
    have h : (4 : ℝ)<d := by linarith
    have h' : 4<d := by simp_all
    omega, by linarith,
    hτ, lowerSaddleD_le_fixed_linear (by linarith) hM1, hell.le, hlog
  intro r hr
  have hrmem := (Finset.mem_filter.mp hr).2
  exact ⟨by omega, hactive r hrmem.2⟩

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Matrix

def higherBandCoarseFirstAction (ad bd lam ell N mu r D q C U) (p : Fin n → ℝ)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :=
  higherBandFirstAction ad bd lam ell (min ell (higherBandTargetScale d r N mu)) r D D q C false U p c Φ

def higherBandFineFirstAction (ad bd lam ell N mu r M D q C U) (p : Fin n → ℝ)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :=
  if ell < higherBandTargetScale d r N mu then
    higherBandFirstAction ad bd lam ell (higherBandTargetScale d r N mu) r M D q C true U p c Φ else 0

theorem higherBandCoarseFirstAction_zero_other_count
    (ad bd lam ell N mu) (ha : 0 < ad) (hab : ad < bd) (hell : 0 < ell)
    (r D q) (hr : 1 ≤ r) (hD : 1 ≤ D) (hnD : n ≤ D) (hne : n ≠ r)
    (hnu : 0 < higherBandTargetScale d r N mu) (C U) (hU : ∀ i j, |U i j| ≤ 2)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    higherBandCoarseFirstAction ad bd lam ell N mu r D q C U p c Φ = 0 := by
  unfold higherBandCoarseFirstAction
  by_cases hT : 1 ≤ min ell (higherBandTargetScale d r N mu)
  · by_cases hnr : n < r
    · grind [higherBandFirstAction_zero_small_count]
    rw [higherBandFirstAction_count_expansion ad bd lam ell (min ell (higherBandTargetScale d r N mu)) ha hab hT r D D q hr hD hnD
      C false U hU p hp c Φ,
      densityCountCoefficient_exact ad bd ha hab D r n hr (by omega) hnD, if_neg hne, zero_mul]
  · unfold higherBandFirstAction
    rw [higherBand_coarse_below_one_signed_zero d r D D q ad bd C lam ell _ (by positivity) (not_le.mp hT)]
    simp

theorem ordinaryFineAliasFamilyRawAction_below_eq_zero
    (ad bd lam ell N mu) (ha : 0 < ad) (hab : ad < bd)
    (D M q) (hnM : n ≤ M) (C a V eta U p g w) (c : HighFrameIndex d F → ℝ)
    (y : Fin n → Fin 3) :
    ordinaryFineAliasFamilyRawAction ((ordinaryFineAliasTargetSet d D ell N mu).filter fun r => r<n)
      ad bd lam ell (fun r => higherBandTargetScale d r N mu) M q C a V eta U p g w c y = 0 := by
  apply Finset.sum_eq_zero
  intro r hr
  have hfilter := Finset.mem_filter.mp hr
  have htarget := Finset.mem_filter.mp hfilter.1
  unfold ordinaryFineAliasRawAction
  rw [densityCountCoefficient_exact ad bd ha hab M r n (by omega) (hfilter.2).le hnM, if_neg (by grind), zero_mul]

theorem ordinaryFineAliasTargetSet_below_eq (d D n M ell N mu) (hMn : M < n)
    (hFine : ∀ j : Fin (D-2), ell < higherBandTargetScale d (j.val+3) N mu → j.val+3 ≤ M) :
    (ordinaryFineAliasTargetSet d D ell N mu).filter fun r => r<n = ordinaryFineAliasTargetSet d D ell N mu := by
  apply Finset.filter_eq_self.mpr
  intro r hr
  have htarget := Finset.mem_filter.mp hr
  have hrd := Finset.mem_range.mp htarget.1
  let j : Fin (D-2) := ⟨r-3, by omega⟩
  have hj : j.val+3 = r := by dsimp [j]; omega
  have hm := hFine j (by simp_all)
  nlinarith

section Pair
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Z]

theorem ordinaryPairPacket_zero_other_count (hn : 3 ≤ n)
    (σ) [IsFiniteMeasure σ] (a b) (ha : 0 < a) (hab : a < b)
    (m D q) (hnm : n ≤ m) (hnD : n ≤ D) (C A) (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ) (c p) (hp : ∀ i, p i ∈ Icc a b) (ψ : Z → Fin n → ℝ)
    (hmψ : ∀ i, Measurable fun ζ => ψ ζ i) (hbψ : ∀ ζ i, |ψ ζ i| ≤ 1)
    (Φ : (ι → ℝ) → ℝ) :
    ∫ᵛ e, highPacketObservable a b m 2 D q C c
      (fun ζ z eps => ∏ i, localDensityReset a b 2 z eps p (fun i _ => ψ ζ i) i) Φ e
      ∂<•highPacketSignedMeasure σ a b m 2 D q C A = 0 := by
  rw [highPacketSignedMeasure_factor_integral σ a b m 2 D q C A hA hcost c
    _
    (fun z eps => Finset.measurable_fun_prod _ fun i _ => ordinaryPairReset_measurable a b p ψ hmψ z eps i)
    _ (pow_nonneg (by linarith) n)
    (fun ζ e => finite_density_product_abs_bound _ b (by linarith)
      (ordinaryPairReset_atom_abs_le a b ha hab m D p hp _ (hbψ ζ) e))
    Φ _ (finePairResponseAtomBound_le q C c Φ)]
  simpa [if_neg (show n ≠ 2 by omega)] using highSeparatedPacketAction_count_selector σ a b ha hab m 2 D q
    (by omega) (by omega) Finset.univ (by simp_all)
    (by simp_all) (by simpa using by omega) p
    (fun ζ i _ => ψ ζ i) (by fun_prop) (by grind) C A hA hcost c Φ

end Pair

theorem completeSourceSignedFirstAction_higher [NeZero d]
    (ad bd lam ℓ N μ) (ha : 0 < ad) (hab : ad < bd)
    (D M q) (hn : 3 ≤ n) (hnD : n ≤ D) (C U) (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd)
    (c) (Φ : (HighFrameIndex d D → ℝ) → ℝ) :
    completeSourceSignedFirstAction ad bd lam ℓ N μ D M q C U p c Φ =
      higherBandFamilyFirstAction ad bd lam ℓ N μ D M q C U p c Φ +
        finePairPairAliasAction ad bd ℓ N M q C U p c Φ +
        finePairEvenFieldAction ad bd ℓ N M q C U p c Φ := by
  rw [completeSourceSignedFirstAction_eq_family,
    singletonFirstAction_zero_other_count ad bd ha hab D q (by omega) hnD (by omega) C p hp c Φ,
    (by
      have hu : finePairUnitFirstAction ad bd D q C p c Φ = 0 :=
        ordinaryPairPacket_zero_other_count hn _ ad bd ha hab D D q hnD hnD C
          _ (by fun_prop) (integrable_const _) c p hp
          _ (by fun_prop) (by simp) Φ
      have hc : finePairCoarseFirstAction ad bd ℓ D q C U p c Φ = 0 :=
        ordinaryPairPacket_zero_other_count hn _ ad bd ha hab D D q hnD hnD C _
          (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 ℓ _) c p hp
          _
          (fun i => (boundedHyperplaneFieldValue_section_measurable d _).comp measurable_snd)
          (fun ζ i => (finePairTimeFieldValue_abs ζ _).le) Φ
      rw [finePairThreeRowFirstAction, hu, hc,
        finePairFineFirstAction_alias_even_field ad bd ℓ N ha hab M q C U p hp c Φ]
      ring : finePairThreeRowFirstAction ad bd ℓ N D M q C U p c Φ =
      finePairPairAliasAction ad bd ℓ N M q C U p c Φ +
        finePairEvenFieldAction ad bd ℓ N M q C U p c Φ)]
  ring

def ordinaryFineAliasAmplitudeFactor (n M R q : ℕ) (ad bd c0 C a rho eta) :=
  (1+bd)^n * (1+uniformOrdinaryDensityActivityBase ad bd c0)^R *
    Real.exp (M*shrunkDensityExponent ad bd M) *
      (ordinaryAliasResponseConstant q C a rho * n^2 * eta^2)

def ordinaryFineAliasGeometryKernel {d n F } (r L T)
    (U : Fin n → Covariate d) :=
  ∑ S ∈ Finset.univ.powersetCard r,
    spatialMatrixL1 (globalCardinalBandMatrix (D := F) (spatialInterpolationLambda d) L T
      (spatialSubsetConfiguration S U))

/-- The actual universal envelope on the full Q^n spatial domain. -/
def ordinaryFineAliasResponseSquareEnvelope {d n F } (M r R q ad bd c0 C a rho eta L T) (U : Fin n → Covariate d) :=
  3^n * ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta^2 *
    ordinaryFineAliasGeometryKernel (F := F) r L T U^2

/-- Sum the actual geometric bands before squaring. This is the genuine
triangle/Cauchy envelope for the sum of fine signed-row actions. -/
def ordinaryFineAliasFamilyResponseSquareEnvelope {d n F } (I M R q ad bd c0 C a rho eta L) (T : ℕ → ℝ)
    (U : Fin n → Covariate d) :=
  3^n *
    (∑ r ∈ I, ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta *
      ordinaryFineAliasGeometryKernel (F := F) r L (T r) U)^2

theorem ordinaryFineAliasFamilyResponseSquareEnvelope_nonneg (I M R q ad bd c0 C a rho eta L T) (U : Fin n → Covariate d) :
    0 ≤ ordinaryFineAliasFamilyResponseSquareEnvelope (F := F) I M R q ad bd c0 C a rho eta L T U := by
  unfold ordinaryFineAliasFamilyResponseSquareEnvelope
  positivity

theorem ordinaryFineAliasGeometryKernel_measurable (r)
    (hL : 1 ≤ L) (hT : 1 ≤ T) :
    Measurable (ordinaryFineAliasGeometryKernel (d := d) (n := n) (F := F) r L T) := Finset.measurable_sum _ fun S _ => Finset.measurable_sum _
    fun gamma _ => Finset.measurable_sum _ fun beta _ =>
      (integrated_cardinal_band_continuous _ hL hT gamma beta).measurable.abs.comp
        (spatialSubsetConfiguration_measurable S)

/-- True integrability and geometric scale for the response-summed family
envelope itself; independent of every nuisance field and chart inverse. -/
theorem ordinaryFineAliasFamilyResponseSquareEnvelope_integrable_and_scale_le {d n F M R : ℕ}
    (hd : 5 ≤ d) (I) (hI : ∀ r ∈ I, 2 ≤ r ∧ r ≤ R)
    (ad bd c0 C a rho eta D K N : ℝ) (hbd : 0 ≤ bd)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hc0 : 0 ≤ c0) (hDK : D ≤ K*M)
    (hN : 0 < N) (hell : 1 ≤ N*Real.exp (-c0*D))
    (hH : Real.log (1+Real.log N) ≤ M) (T)
    (hLT : ∀ r ∈ I, N*Real.exp (-c0*D) ≤ T r) (q) :
    Integrable (ordinaryFineAliasFamilyResponseSquareEnvelope (F := F)
      I M R q ad bd c0 C a rho eta (N*Real.exp (-c0*D)) T) (fullSpatialPatchDesign d n) ∧
    ∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope (F := F)
      I M R q ad bd c0 C a rho eta (N*Real.exp (-c0*D)) T U ∂fullSpatialPatchDesign d n ≤
      ordinaryAliasFamilySpatialPrefactor d q R ad bd c0 C a rho *
        eta^4 * Real.exp (2*shrunkDensityExponent ad bd M*M) * N^(4-(d : ℝ)) *
          Real.exp (lowerAliasSpatialL d R c0 K*M) * ordinaryAliasSpatialResponseBase d bd^n := by
  let f := fun r (U : Fin n → Covariate d) =>
    ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta *
      ordinaryFineAliasGeometryKernel (F := F) r (N*Real.exp (-c0*D)) (T r) U
  let B := ordinaryAliasSpatialPrefactor d q R ad bd c0 C a rho *
    eta^4 * Real.exp (2*shrunkDensityExponent ad bd M*M) * N^(4-(d : ℝ)) *
      Real.exp (lowerAliasSpatialL d R c0 K*M) * ordinaryAliasSpatialCountBase d bd^n
  have hB : 0 ≤ B := by
    unfold B
    have := ordinaryAliasSpatialPrefactor_nonneg d q R ad bd c0 C a rho
    unfold ordinaryAliasSpatialCountBase
    positivity
  have hm (r) (hr : r ∈ I) : Measurable (f r) :=
    (ordinaryFineAliasGeometryKernel_measurable r hell (by grind)).const_mul _
  have hk (r) hr := ordinaryFineAliasKernel_sum_square_integrable_and_le (F := F) (n := n)
    hd (hI r hr).1 hell (by grind) (hLT r hr)
  have hi (r) (hr : r ∈ I) : Integrable (fun U => f r U^2) (fullSpatialPatchDesign d n) := by
    have h := (hk r hr).1.const_mul (ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta^2)
    grind [ordinaryFineAliasGeometryKernel]
  have hb (r) (hr : r ∈ I) : (∫ U, f r U^2 ∂fullSpatialPatchDesign d n) ≤ B := by
    have h : (∫ U, f r U^2 ∂fullSpatialPatchDesign d n) ≤
        ordinaryFineAliasSpatialBudget d n M r R q ad bd c0 C a rho eta (N*Real.exp (-c0*D)) := by
      have hid : (∫ U, f r U^2 ∂fullSpatialPatchDesign d n) =
          (ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta)^2 *
            (∫ U, (ordinaryFineAliasGeometryKernel (F := F) r (N*Real.exp (-c0*D)) (T r) U)^2
              ∂fullSpatialPatchDesign d n) := by
        rw [← integral_const_mul]
        grind
      exact hid ▸ (mul_le_mul_of_nonneg_left (hk r hr).2 (sq_nonneg _)).trans_eq (by rfl)
    exact h.trans (ordinaryFineAliasSpatialBudget_source_scale_le hd (by grind) hbd hD hK hc0
      hDK hN hell hH q)
  have hs : Integrable (fun U => (∑ r ∈ I, f r U)^2) (fullSpatialPatchDesign d n) := by
    have hupper : ∀ U, (∑ r ∈ I, f r U)^2 ≤ (∑ r ∈ I, |f r U|)^2 := by
      intro U
      simpa using (sq_le_sq₀ (abs_nonneg _)
        (by positivity)).mpr (Finset.abs_sum_le_sum_abs (fun r => f r U) I)
    exact (finite_sum_abs_square_integrable _ I f hm hi).mono' (by fun_prop)
      (Filter.Eventually.of_forall (fun U => by simp_all))
  have hcard : (I.card : ℝ)^2 ≤ ((R+1 : ℕ) : ℝ)^2 := by
    have hsub : I ⊆ Finset.range (R+1) := by grind
    have h := Finset.card_le_card hsub
    rw [Finset.card_range] at h
    gcongr
  use hs.const_mul _
  exact show ∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope
      I M R q ad bd c0 C a rho eta _ T U ∂fullSpatialPatchDesign d n =
      3^n * ∫ U, (∑ r ∈ I, f r U)^2 ∂fullSpatialPatchDesign d n by
    rw [← integral_const_mul]; rfl ▸ (mul_le_mul_of_nonneg_left ((finite_sum_square_integral_le _ I f B hm hi hb).trans
    (mul_le_mul_of_nonneg_right hcard hB)) (by positivity)).trans_eq (by
    unfold B ordinaryAliasFamilySpatialPrefactor ordinaryAliasSpatialResponseBase
    ring)

theorem highCardinalRawNumerator_eq_matrix_heat
    (ad bd lam) (haD : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam)
     (hT : 1 ≤ T) (m D q) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hnD : n ≤ D) (hnF : n ≤ F) (C a V η) (hC : C ≠ 0)
    (U) (hU : ∀ i l, |U i l| ≤ 2)
    (p g w) (hp : ∀ i, p i ∈ Icc ad bd)
    (c : HighFrameIndex d F → ℝ) (y : Fin n → Fin 3) :
    highCardinalRawNumerator ad bd lam T m D q C a V η U p g w c y =
      (∏ i, p i)*responseMatrixAction q C (integratedCardinalMatrix lam T U) c
        (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
      η^2*(∏ i, p i)*∑ i, w i^2*highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i := by
  rw [highCardinalRawNumerator_eq_alias_defect ad bd lam haD hab hlam hT m D q hn hnm hnD hnF
    C a V η hC U hU p g w hp c y, integrated_cardinal_response_heat hnF q C a V η lam T hC hT U g w c y]
  simp [mul_sub, sub_mul]
  ring

theorem completeSourceRawNumerator_higher_components [NeZero d]
    (ad bd lam ℓ N μ) (haD : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam) (hℓ : 1 ≤ ℓ)
    (D M q) (hn : 3 ≤ n) (hnD : n ≤ D)
    (hnu : ∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N μ)
    (hFine : ∀ j : Fin (D-2), ℓ < higherBandTargetScale d (j.val+3) N μ → j.val+3 ≤ M)
    (C a V η) (hC : C ≠ 0) (U) (hU : ∀ i l, |U i l| ≤ 2)
    (p g w) (hp : ∀ i, p i ∈ Icc ad bd) (c : HighFrameIndex d D → ℝ) (y : Fin n → Fin 3) :
    completeSourceRawNumerator ad bd lam ℓ N μ D M q C a V η U p g w c y =
      highCardinalRawNumerator ad bd lam (max 1 (higherBandTargetScale d n N μ)) D D q C a V η U p g w c y +
      (if M<n then ordinaryFineAliasFamilyRawAction (ordinaryFineAliasTargetSet d D ℓ N μ)
        ad bd lam ℓ (fun r => higherBandTargetScale d r N μ) M q C a V η U p g w c y else 0) +
      (if M<n then finePairPairAliasAction ad bd ℓ N M q C U p c
        fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y else 0) +
      finePairEvenFieldAction ad bd ℓ N M q C U p c
        fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y := by
  have hmat : integratedCardinalMatrix (D := D) lam (max 1 (higherBandTargetScale d n N μ)) U =
      integratedCardinalMatrix lam (higherBandTargetScale d n N μ) U := by
    funext γ δ
    exact integrated_cardinal_matrix_max_one (by omega) lam ((by
      let j : Fin (D-2) := ⟨n-3, by omega⟩
      have hj : j.val+3 = n := by dsimp [j]; omega
      simpa [hj] using hnu j)) U γ δ
  rw [(by grind [completeSourceRawNumerator, completeSourceSignedFirstAction_higher] : completeSourceRawNumerator ad bd lam ℓ N μ D M q C a V η U p g w c y =
    higherBandFamilyFirstAction ad bd lam ℓ N μ D M q C U p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) +
    finePairPairAliasAction ad bd ℓ N M q C U p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) +
    finePairEvenFieldAction ad bd ℓ N M q C U p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
    η^2 * (∏ i, p i) * ∑ i, w i^2 *
      highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i),
    (by
      rw [(by
        have higherBandFamilyFirstAction_matched_and_fine_below (Φ : (HighFrameIndex d D → ℝ) → ℝ) : higherBandFamilyFirstAction ad bd lam ℓ N μ D M q C U p c Φ =
          (∏ i, p i) * responseMatrixAction q C (integratedCardinalMatrix lam (higherBandTargetScale d n N μ) U) c Φ +
          ∑ j : Fin (D-2), if j.val+3 < n then
            higherBandFineFirstAction ad bd lam ℓ N μ (j.val+3) M D q C U p c Φ else 0 := by
          have hD : 1 ≤ D := by omega
          let b : Fin (D-2) := ⟨n-3, by omega⟩
          have hb : b.val+3 = n := by dsimp [b]; omega
          have hcSum : (∑ j : Fin (D-2), higherBandCoarseFirstAction ad bd lam ℓ N μ (j.val+3) D q C U p c Φ) =
              higherBandCoarseFirstAction ad bd lam ℓ N μ n D q C U p c Φ := by
            calc
              _ = higherBandCoarseFirstAction ad bd lam ℓ N μ (b.val+3) D q C U p c Φ := by
                apply Finset.sum_eq_single b
                all_goals grind [higherBandCoarseFirstAction_zero_other_count]
              _ = _ := by grind
          have hfPoint (j : Fin (D-2)) :
              higherBandFineFirstAction ad bd lam ℓ N μ (j.val+3) M D q C U p c Φ =
                (if j = b then higherBandFineFirstAction ad bd lam ℓ N μ n M D q C U p c Φ else 0) +
                (if j.val+3 < n then higherBandFineFirstAction ad bd lam ℓ N μ (j.val+3) M D q C U p c Φ else 0) := by
            by_cases hj : j = b
            · simp_all
            · by_cases hlt : j.val+3 < n
              · simp_all
              · have hgt : n < j.val+3 := by
                  have hne : j.val+3 ≠ n := by
                    intro he
                    apply hj
                    apply Fin.ext
                    nlinarith
                  omega
                have hz : higherBandFineFirstAction ad bd lam ℓ N μ (j.val+3) M D q C U p c Φ = 0 := by
                  unfold higherBandFineFirstAction
                  split_ifs with hactive
                  · exact higherBandFirstAction_zero_small_count ad bd lam ℓ _ haD hab (hℓ.trans hactive.le)
                      (j.val+3) M D q (by omega) hD hnD hgt C true U hU p hp c Φ
                  rfl
                simp_all
          have hfSum : ∑ j : Fin (D-2), higherBandFineFirstAction ad bd lam ℓ N μ (j.val+3) M D q C U p c Φ =
              higherBandFineFirstAction ad bd lam ℓ N μ n M D q C U p c Φ +
              ∑ j : Fin (D-2), if j.val+3 < n then
                higherBandFineFirstAction ad bd lam ℓ N μ (j.val+3) M D q C U p c Φ else 0 := by
            exact (Finset.sum_congr rfl fun j _ => hfPoint j).trans (by rw [Finset.sum_add_distrib]; simp)
          have hnupos := by simpa [hb] using hnu b
          have hFineN := by simpa [hb] using hFine b
          rw [(by
            rw [higherBandFamilyFirstAction, higherBandFamilyFirstAction_eq_physical ad bd lam ℓ N μ D M q C hℓ hnu hFine U p c Φ,
              Fintype.sum_prod_type]
            simp [higherBandPhysicalFirstAction, higherBandFamilyTarget, higherBandFamilyUpper, higherBandFamilyGuardDegree, higherBandCoarseFirstAction, higherBandFineFirstAction, Finset.sum_add_distrib]
            ring : higherBandFamilyFirstAction ad bd lam ℓ N μ D M q C U p c Φ =
            ∑ j : Fin (D-2), higherBandCoarseFirstAction ad bd lam ℓ N μ (j.val+3) D q C U p c Φ +
            ∑ j : Fin (D-2), higherBandFineFirstAction ad bd lam ℓ N μ (j.val+3) M D q C U p c Φ), hcSum, hfSum,
            ← add_assoc, (by
              have hell0 : 0 < ℓ := by linarith
              by_cases hT : 1 ≤ higherBandTargetScale d n N μ
              · unfold higherBandCoarseFirstAction higherBandFineFirstAction
                have higherBandFirstAction_target_count (T) (hT : 1 ≤ T) (m) (hnm : n ≤ m) (fine) : higherBandFirstAction ad bd lam ℓ T n m D q C fine U p c Φ =
                  (∏ i, p i) * responseMatrixAction q C (higherBandActualMatrix lam ℓ T fine U) c Φ := by
                  rw [higherBandFirstAction_actual_count_expansion ad bd lam ℓ T haD hab hlam hell0 hT n m D q (by omega) hD hnD
                    C fine U hU p hp c Φ, densityCountCoefficient_exact ad bd haD hab m n n (by omega) le_rfl hnm]
                  have hS := by
                    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
                  grind [higherBandActualMatrix_full_subset]
                rw [higherBandFirstAction_target_count (min ℓ (higherBandTargetScale d n N μ))
                      (by grind) D hnD false]
                by_cases hactive : ℓ < higherBandTargetScale d n N μ
                · rw [ite_eq_left hactive, higherBandFirstAction_target_count _ hT
                    M (hFineN hactive) true]
                  simp [higherBandActualMatrix, min_eq_left hactive.le]
                  rw [← mul_add, ← responseMatrixAction_matrix_add]
                  unfold globalCardinalBandMatrix
                  ring
                grind [higherBandActualMatrix]
              · have hmin : min ℓ (higherBandTargetScale d n N μ) = higherBandTargetScale d n N μ :=
                  by grind
                unfold higherBandCoarseFirstAction higherBandFineFirstAction higherBandFirstAction
                rw [higherBand_coarse_below_one_signed_zero d n D D q ad bd C lam ℓ _ (by positivity)
                  (by linarith)]
                rw [ite_eq_right (by linarith)]
                simp only [VectorMeasure.integral_zero_vectorMeasure, add_zero]
                have hmat : (integratedCardinalMatrix lam (higherBandTargetScale d n N μ) U : HighFrameIndex d D → _ → ℝ) =
                    fun _ _ => 0 := by
                  funext i j
                  exact integrated_cardinal_matrix_below_one_eq_zero ⟨0, by omega⟩ lam hnupos (not_le.mp hT) U i j
                rw [hmat, (by simp [responseMatrixAction, covarianceAction, covarianceWeight] : responseMatrixAction q C (fun _ _ => 0) c Φ = 0), mul_zero] : higherBandCoarseFirstAction ad bd lam ℓ N μ n D q C U p c Φ +
              higherBandFineFirstAction ad bd lam ℓ N μ n M D q C U p c Φ =
              (∏ i, p i) * responseMatrixAction q C (integratedCardinalMatrix lam (higherBandTargetScale d n N μ) U) c Φ)]
        rw [higherBandFamilyFirstAction_matched_and_fine_below,
          (by
            have he : (∑ j : Fin (D-2), if j.val+3 < n then
                if ℓ < higherBandTargetScale d (j.val+3) N μ then
                  higherBandFirstAction ad bd lam ℓ (higherBandTargetScale d (j.val+3) N μ) (j.val+3) M D q C true U p c
                    fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y else 0 else 0) =
                ∑ j : Fin (D-2), if j.val+3 < n then
                  if ℓ < higherBandTargetScale d (j.val+3) N μ then
                    ordinaryFineAliasRawAction ad bd lam ℓ (higherBandTargetScale d (j.val+3) N μ)
                      M (j.val+3) q C a V η U p g w c y else 0 else 0 := by
              congr with j
              split_ifs with hn ha'
              · have higherBandFirstAction_fine_eq_aliasRawAction (T) (hT : 1 ≤ T) : higherBandFirstAction ad bd lam ℓ T (↑j + 3) M D q C true U p c
                  (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) =
                  ordinaryFineAliasRawAction ad bd lam ℓ T M (↑j + 3) q C a V η U p g w c y := by
                  rw [higherBandFirstAction_actual_count_expansion ad bd lam ℓ T haD hab hlam (by linarith) hT
                    (↑j + 3) M D q (by omega) (by omega) hnD C true U hU p hp c]
                  rfl
                exact higherBandFirstAction_fine_eq_aliasRawAction _
                  (hℓ.trans ha'.le)
              all_goals rfl
            exact he ▸ (by
              classical
              have hi (j : Fin (D-2)) :
                  (if j.val+3 < n then if ℓ < higherBandTargetScale d (j.val+3) N μ then (fun r => ordinaryFineAliasRawAction ad bd lam ℓ (higherBandTargetScale d r N μ) M r q C a V η U p g w c y) (j.val+3) else 0 else 0) =
                  if j.val+3 < n ∧ ℓ < higherBandTargetScale d (j.val+3) N μ then (fun r => ordinaryFineAliasRawAction ad bd lam ℓ (higherBandTargetScale d r N μ) M r q C a V η U p g w c y) (j.val+3) else 0 := by
                grind
              simp_rw [hi]
              rw [← Finset.sum_filter]
              apply Finset.sum_bij fun j _ => j.val+3
              · intro j hj
                have hg := (Finset.mem_filter.mp hj).2
                apply Finset.mem_filter.mpr
                constructor
                · apply Finset.mem_filter.mpr
                  grind
                omega
              · omega
              · intro r' hr
                have hI := Finset.mem_filter.mp (Finset.mem_filter.mp hr).1
                have hrd := Finset.mem_range.mp hI.1
                let j : Fin (D-2) := ⟨r'-3, by omega⟩
                have hj : j.val+3 = r' := by dsimp [j]; omega
                exact ⟨j, by simp_all, hj⟩
              simp) : (∑ j : Fin (D-2), if j.val+3 < n then
            higherBandFineFirstAction ad bd lam ℓ N μ (j.val+3) M D q C U p c
              fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y else 0) =
            ordinaryFineAliasFamilyRawAction ((ordinaryFineAliasTargetSet d D ℓ N μ).filter fun r => r<n)
              ad bd lam ℓ (fun r => higherBandTargetScale d r N μ) M q C a V η U p g w c y)] : higherBandFamilyFirstAction ad bd lam ℓ N μ D M q C U p c
        (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) =
        (∏ i, p i) * responseMatrixAction q C (integratedCardinalMatrix lam (higherBandTargetScale d n N μ) U) c
          (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) +
        ordinaryFineAliasFamilyRawAction ((ordinaryFineAliasTargetSet d D ℓ N μ).filter fun r => r<n)
          ad bd lam ℓ (fun r => higherBandTargetScale d r N μ) M q C a V η U p g w c y)]
      grind [ordinaryFineAliasTargetSet_below_eq, ordinaryFineAliasFamilyRawAction_below_eq_zero] : higherBandFamilyFirstAction ad bd lam ℓ N μ D M q C U p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) =
      (∏ i, p i) * responseMatrixAction q C (integratedCardinalMatrix lam (higherBandTargetScale d n N μ) U) c
        (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) +
      if M<n then ordinaryFineAliasFamilyRawAction (ordinaryFineAliasTargetSet d D ℓ N μ)
        ad bd lam ℓ (fun r => higherBandTargetScale d r N μ) M q C a V η U p g w c y else 0),
    highCardinalRawNumerator_eq_matrix_heat ad bd lam haD hab hlam (by simp) D D q (by omega) hnD hnD hnD
      C a V η hC U hU p g w hp c y, hmat]
  by_cases hnM : M<n
  · grind
  · rw [if_neg hnM, finePairPairAliasAction_zero_selected_count ad bd ℓ N haD hab M q hn (le_of_not_gt hnM) C U p c]
    grind

def completeSourceHigherGeometryEnvelope {d n D } (aD bD c0 ℓ N μ)
    (M R q : ℕ) (C a ρ η) (U : Fin n → Covariate d) :=
  4*(cardinalGeometryEnvelope (F := D) q (bD-(M : ℝ)⁻¹) C a ρ η (max 1 (higherBandTargetScale d n N μ)) U +
    (if M<n then ordinaryFineAliasFamilyResponseSquareEnvelope (F := D) (ordinaryFineAliasTargetSet d D ℓ N μ)
      M R q aD bD c0 C a ρ η ℓ (fun r => higherBandTargetScale d r N μ) U else 0) +
    (if M<n then finePairAliasGeometryEnvelope (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ℓ N M q C a ρ η U else 0) +
    fineFieldGeometryEnvelope (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ℓ N M q C a ρ η U)

theorem completeSourceHigherGeometryEnvelope_nonneg (aD bD c0 ℓ N μ M R q C a ρ η) (U : Fin n → Covariate d) :
    0 ≤ completeSourceHigherGeometryEnvelope (D := D) aD bD c0 ℓ N μ M R q C a ρ η U := by
  unfold completeSourceHigherGeometryEnvelope
  have hA : 0 ≤ cardinalGeometryEnvelope (F := D) q ((bD-(M : ℝ)⁻¹)) C a ρ η ((max 1 (higherBandTargetScale d n N μ))) U := by
    unfold cardinalGeometryEnvelope
    positivity
  have hB := ordinaryFineAliasFamilyResponseSquareEnvelope_nonneg (F := D) (ordinaryFineAliasTargetSet d D ℓ N μ) M R q aD bD c0 C a ρ η ℓ (fun r => higherBandTargetScale d r N μ) U
  have hP : 0 ≤ finePairAliasGeometryEnvelope ((aD+(M : ℝ)⁻¹)) ((bD-(M : ℝ)⁻¹)) ℓ N M q C a ρ η U := by unfold finePairAliasGeometryEnvelope; positivity
  have hF : 0 ≤ fineFieldGeometryEnvelope ((aD+(M : ℝ)⁻¹)) ((bD-(M : ℝ)⁻¹)) ℓ N M q C a ρ η U := by unfold fineFieldGeometryEnvelope; positivity
  positivity

theorem completeSourceRawNumerator_higher_square_le_geometry [NeZero d]
    (aD bD c0 ℓ N μ) (haD : 0 < aD) (hℓ : 1 ≤ ℓ) (D M R q : ℕ)
    (hshrink : aD+(M : ℝ)⁻¹ < bD-(M : ℝ)⁻¹) (htau : shrunkDensityExponent aD bD M ≤ c0)
    (hn : 3 ≤ n) (hnD : n ≤ D) (hq : 1 ≤ q)
    (hnu : ∀ j : Fin (D-2), 0 < higherBandTargetScale d (j.val+3) N μ)
    (hFine : ∀ j : Fin (D-2), ℓ < higherBandTargetScale d (j.val+3) N μ → j.val+3 ≤ M)
    (hI : ∀ r ∈ ordinaryFineAliasTargetSet d D ℓ N μ, 1 ≤ r ∧ r ≤ R)
    (C a V η ρ) (hC : 1 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ/2)
    (U) (hU : ∀ i l, |U i l| ≤ 2)
    (p g w) (hpD : ∀ i, p i ∈ Icc (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹))
    (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1) (c : HighFrameIndex d D → ℝ)
    (hc : ∑ γ, |c γ| ≤ C⁻¹) (hp : ∀ f, |f| ≤ ρ → ∀ u, 0 ≤ ternaryMass a f V u) :
    ∑ y : Fin n → Fin 3, completeSourceRawNumerator (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹)
      (spatialInterpolationLambda d) ℓ N μ D M q C a V η U p g w c y^2 ≤
      completeSourceHigherGeometryEnvelope (D := D) aD bD c0 ℓ N μ M R q C a ρ η U := by
  let ad := aD+(M : ℝ)⁻¹
  let bd := bD-(M : ℝ)⁻¹
  have had : 0 < ad := by positivity
  let A := fun y => highCardinalRawNumerator ad bd (spatialInterpolationLambda d)
    (max 1 (higherBandTargetScale d n N μ)) D D q C a V η U p g w c y
  let B := fun y => if M<n then ordinaryFineAliasFamilyRawAction (ordinaryFineAliasTargetSet d D ℓ N μ)
    ad bd (spatialInterpolationLambda d) ℓ (fun r => higherBandTargetScale d r N μ) M q C a V η U p g w c y else 0
  let P := fun y => if M<n then finePairPairAliasAction ad bd ℓ N M q C U p c
    fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y else 0
  let F := fun y => finePairEvenFieldAction ad bd ℓ N M q C U p c
    fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y
  have hA := highCardinalRawNumerator_sum_square_le_geometry (T := max 1 (higherBandTargetScale d n N μ)) ad bd had hshrink (by simp) D D q
    (by omega) hnD hnD hnD hq C a V η ρ hC ha hη hρ hηρ U hU p g w hpD hg hw c hc hp
  have hB : ∑ y, B y^2 ≤ if M<n then ordinaryFineAliasFamilyResponseSquareEnvelope (F := D)
      (ordinaryFineAliasTargetSet d D ℓ N μ) M R q aD bD c0 C a ρ η ℓ (fun r => higherBandTargetScale d r N μ) U else 0 := by
    by_cases hMn : M<n
    · simp [B, if_pos hMn]
      have ordinaryFineAliasFamilyResponseSquareEnvelope_dominates (I T) (hI : ∀ r ∈ I, 1 ≤ r ∧ r ≤ R) (p g w : (Fin n → Fin 3) → Fin n → ℝ) (hpD : ∀ y i, p y i ∈ Icc (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹)) (hg : ∀ y i, |g y i| ≤ ρ/2) (hw : ∀ y i, |w y i| ≤ 1) : ∑ y : Fin n → Fin 3,
        ordinaryFineAliasFamilyRawAction I (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) (spatialInterpolationLambda d)
          ℓ T M q C a V η U (p y) (g y) (w y) ((fun x => c) y) y^2 ≤
        ordinaryFineAliasFamilyResponseSquareEnvelope (F := D) I M R q aD bD c0 C a ρ η ℓ T U := by
        have hb y :
            |ordinaryFineAliasFamilyRawAction I (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹)
              (spatialInterpolationLambda d) ℓ T M q C a V η U (p y) (g y) (w y) ((fun x => c) y) y| ≤ ∑ r ∈ I, ordinaryFineAliasAmplitudeFactor n M R q aD bD c0 C a ρ η *
          ordinaryFineAliasGeometryKernel (F := D) r ℓ (T r) U := by
          apply (Finset.abs_sum_le_sum_abs _ I).trans
          have ordinaryFineAliasRawAction_abs_bound_of_chart {r : ℕ} (lam T) (hr : 1 ≤ r) (hrR : r ≤ R) (p) (hpD : ∀ i, p i ∈ Icc (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹)) : |ordinaryFineAliasRawAction (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) lam ℓ T M r q C a V η U p (g y) (w y) ((fun x => c) y) y| ≤
            (1+bD)^n * (1+uniformOrdinaryDensityActivityBase aD bD c0)^R *
              Real.exp (M*shrunkDensityExponent aD bD M) *
            (ordinaryAliasResponseConstant q C a ρ * n^2 * η^2) *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
                spatialMatrixL1 (globalCardinalBandMatrix (D := D) lam ℓ T (spatialSubsetConfiguration S U)) := by
            unfold ordinaryFineAliasRawAction
            rw [Finset.mul_sum]
            apply (Finset.abs_sum_le_sum_abs _ _).trans
            have hS : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, S.card = r :=
              by simp
            have ordinary_count_product_shrunk_abs_bound (S) (hS : S.card = r) : |densityCountCoefficient (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) M r n * ∏ i ∈ S, p i| ≤
              (1+bD)^n * (1+uniformOrdinaryDensityActivityBase aD bD c0)^R *
                Real.exp (M*shrunkDensityExponent aD bD M) := by
              have ht : 0 ≤ (M : ℝ)⁻¹ := by simp
              have hab : aD < bD := by linarith
              have hap : 0 < aD+(M : ℝ)⁻¹ := by linarith
              have hbp := hap.trans hshrink
              have he : exteriorTau ((aD+(M : ℝ)⁻¹+(bD-(M : ℝ)⁻¹))/
                  (bD-(M : ℝ)⁻¹-(aD+(M : ℝ)⁻¹))) = shrunkDensityExponent aD bD M := by
                rw [exteriorTau_sqrt_ratio _ _ hap hshrink]
                rfl
              have hB : 0 ≤ uniformOrdinaryDensityActivityBase aD bD c0 := by
                unfold uniformOrdinaryDensityActivityBase
                positivity
              have hb := ordinaryDensityActivityBase_shrunk_le haD ht hshrink htau
              have ordinary_count_product_abs_bound (aD bD) (haD : 0 < aD) (hab : aD < bD) (hpD : ∀ i, p i ∈ Icc aD bD) : |densityCountCoefficient aD bD M r n * ∏ i ∈ S, p i| ≤
                bD^n * ordinaryDensityActivityBase aD bD^r *
                  Real.exp (M * exteriorTau ((aD+bD)/(bD-aD))) := by
                have hbd : 0 < bD := haD.trans hab
                have hτ : 0 ≤ exteriorTau ((aD+bD)/(bD-aD)) := by
                  rw [exteriorTau_sqrt_ratio aD bD haD hab]
                  exact (densityIntervalExponent_pos haD hab).le
                have hprod : |∏ i ∈ S, p i| ≤ bD^r := by
                  rw [Finset.abs_prod]
                  calc
                    _ ≤ ∏ i ∈ S, bD := Finset.prod_le_prod₀ (by simp) (by grind)
                    _ = _ := by simp_all
                have hcosh : Real.cosh ((M+r : ℕ)*exteriorTau ((aD+bD)/(bD-aD))) ≤
                    Real.exp ((M+r : ℕ)*exteriorTau ((aD+bD)/(bD-aD))) := by
                  rw [Real.cosh_eq]
                  have he := Real.exp_le_exp.mpr (show -((M+r : ℕ)*exteriorTau _) ≤
                    (M+r : ℕ)*exteriorTau _ by
                      nlinarith)
                  linarith
                have hj : (bD-aD)/4 ≤ bD := by linarith
                have he : Real.exp (exteriorTau ((aD+bD)/(bD-aD))) ≤
                    Real.exp (1+exteriorTau ((aD+bD)/(bD-aD))) := by simp
                have hb : (bD-aD)/4/|densityMargin aD bD 0| * Real.exp (exteriorTau ((aD+bD)/(bD-aD))) ≤
                    ordinaryDensityActivityBase aD bD := by
                  unfold ordinaryDensityActivityBase
                  rw [abs_div, abs_of_pos hbd]
                  exact (mul_le_mul (by gcongr) he
                    (by positivity) (div_nonneg hbd.le (abs_pos.mpr (densityMargin_zero_ne aD bD haD hab)).le)).trans_eq (by ring)
                have h1 := mul_le_mul ((by
                  have hbn : 0 ≤ bD := by linarith
                  have hb : ∀ j : Fin _,
                      |exteriorNode aD bD _ j ^ (n - r) *
                        densityMargin aD bD (exteriorNode aD bD (M + r) j) ^ r| ≤
                      bD ^ (n - r) * ((bD - aD) / 4) ^ r := by
                    intro j
                    have hz := exteriorNode_mem aD bD hab.le _ j
                    have ht := densityMargin_bounds aD bD hab _ hz
                    rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (haD.le.trans hz.1), abs_of_nonneg ht.1]
                    exact mul_le_mul (pow_le_pow_left₀ (haD.le.trans hz.1) hz.2 _)
                      (pow_le_pow_left₀ ht.1 ht.2.2.2 _) (by simp_all) (by positivity)
                  unfold densityCountCoefficient
                  rw [abs_div, abs_pow]
                  exact (div_le_div_of_nonneg_right (by
                    calc
                      _ ≤ _ := by
                        apply (Finset.abs_sum_le_sum_abs _ _).trans
                        apply Finset.sum_le_sum
                        intro j _
                        simpa using mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
                      _ = _ := by rw [← Finset.sum_mul, exterior_rule_variation aD bD haD hab _ (by omega)]) (by positivity)).trans_eq (by ring) : |densityCountCoefficient aD bD M r n| ≤
                  bD ^ (n - r) * ((bD - aD) / 4) ^ r / |densityMargin aD bD 0| ^ r *
                    Real.cosh ((M + r : ℕ) * exteriorTau ((aD + bD) / (bD - aD))))) hprod (abs_nonneg _) (by positivity)
                have h2 := mul_le_mul_of_nonneg_left hcosh
                  (show 0 ≤ bD^(n-r)*((bD-aD)/4)^r/|densityMargin aD bD 0|^r*bD^r by positivity)
                have hid : bD^(n-r)*((bD-aD)/4)^r/|densityMargin aD bD 0|^r*bD^r*
                    Real.exp ((M+r : ℕ)*exteriorTau ((aD+bD)/(bD-aD))) =
                    bD^n * (((bD-aD)/4/|densityMargin aD bD 0|)*Real.exp (exteriorTau ((aD+bD)/(bD-aD))))^r *
                      Real.exp (M*exteriorTau ((aD+bD)/(bD-aD))) := by
                  have heq : Real.exp ((M+r : ℕ)*exteriorTau ((aD+bD)/(bD-aD))) =
                      Real.exp (M*exteriorTau ((aD+bD)/(bD-aD))) *
                        Real.exp (exteriorTau ((aD+bD)/(bD-aD)))^r := by
                    rw [Nat.cast_add, add_mul, Real.exp_add]
                    simpa using Real.exp_nat_mul (exteriorTau ((aD+bD)/(bD-aD))) r
                  generalize (bD-aD)/4 = J
                  rw [mul_pow, div_pow]
                  have hpw : bD^(n-r)*bD^r = bD^n := by rw [← pow_add, Nat.sub_add_cancel (by simpa [hS] using Finset.card_le_univ S)]
                  grind
                have h3 := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb r) (pow_nonneg hbd.le n))
                  (Real.exp_pos (M*exteriorTau ((aD+bD)/(bD-aD)))).le
                grind
              have h := ordinary_count_product_abs_bound _ _
                hap hshrink hpD
              rw [he] at h
              exact h.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul (pow_le_pow_left₀ hbp.le (by linarith) n) (by
                exact (pow_le_pow_left₀ (by
                  unfold ordinaryDensityActivityBase
                  positivity) (by linarith) r).trans
                  (pow_le_pow_right₀ (by linarith) hrR))
                  (pow_nonneg (by unfold ordinaryDensityActivityBase; positivity) r)
                  (pow_nonneg (by linarith) n)) (by positivity))
            have hterm (S) (hmem : S ∈ Finset.univ.powersetCard r) :=
              ordinary_count_product_shrunk_abs_bound S (by grind)
            have hresponse S := high_response_matrix_all_count_bound q (by omega) C a V η ρ
              (by positivity) ha hη hρ hηρ
              (globalCardinalBandMatrix lam ℓ T (spatialSubsetConfiguration S U))
              (g y) (w y) _ ((fun x => c) y) y ((fun _ => hc) y) (hg y) (hw y)
              (fun v hv i => highFrameProfile_abs_le_one C hC _ (hU i) v hv) hp
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro S hmem
            simpa [mul_assoc] using (mul_le_mul (hterm S hmem) (hresponse S) (abs_nonneg _)
              (by grind)).trans_eq (by
              unfold ordinaryAliasResponseConstant highSeparatedDerivativeBudget spatialMatrixL1
              ring)
          exact Finset.sum_le_sum fun r hr =>
            ordinaryFineAliasRawAction_abs_bound_of_chart _ _
                 (by grind) (by grind)
                _ (hpD y)
        have hsq y := by
          simpa using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hb y))).mpr (hb y)
        simpa [ordinaryFineAliasFamilyResponseSquareEnvelope] using Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hsq y
      exact ordinaryFineAliasFamilyResponseSquareEnvelope_dominates _ _ hI
                     _ _ _
          (by tauto) (by grind) (fun _ => hw)
    · simp [B, hMn]
  have hP : ∑ y, P y^2 ≤ if M<n then finePairAliasGeometryEnvelope ad bd ℓ N M q C a ρ η U else 0 := by
    by_cases hMn : M<n
    · simp [P, if_pos hMn]
      exact finePairPairAliasAction_sum_square_le_geometry ad bd ℓ N had hshrink M q (by omega) C a V η ρ
        hC ha hη hρ hηρ U hU p g w hpD c hc hg hw hp
    grind
  have hF := finePairEvenFieldAction_sum_square_le_geometry ad bd ℓ N had hshrink M q (by omega) C a V η ρ
    hC ha hη hρ hηρ U hU p g w hpD c hc hg hw hp
  have hb y : completeSourceRawNumerator ad bd (spatialInterpolationLambda d) ℓ N μ
      D M q C a V η U p g w c y^2 ≤ 4*(A y^2+B y^2+P y^2+F y^2) := by
    rw [completeSourceRawNumerator_higher_components ad bd _ ℓ N μ had hshrink (by unfold spatialInterpolationLambda; positivity) hℓ D M q hn hnD
      hnu hFine C a V η (by positivity) U hU p g w hpD c y]
    nlinarith only [sq_nonneg (A y-B y), sq_nonneg (P y-F y), sq_nonneg (A y+B y-P y-F y)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun y _ => hb y
  simp [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  grind [completeSourceHigherGeometryEnvelope]

theorem ordinaryFineAliasFamilyResponseSquareEnvelope_integrable
    (hd : 5 ≤ d) (I M R q ad bd c0 C a ρ η L T) (hL : 1 ≤ L) (hI : ∀ r ∈ I, 2 ≤ r ∧ L ≤ T r) :
    Integrable (ordinaryFineAliasFamilyResponseSquareEnvelope (F := F)
      I M R q ad bd c0 C a ρ η L T) (fullSpatialPatchDesign d n) := by
  let f := fun r (U : Fin n → Covariate d) => ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a ρ η *
    ordinaryFineAliasGeometryKernel (F := F) r L (T r) U
  have hm (r) (hr : r ∈ I) : Measurable (f r) :=
    (ordinaryFineAliasGeometryKernel_measurable r hL (by grind)).const_mul _
  have hi (r) (hr : r ∈ I) : Integrable (fun U => f r U^2) (fullSpatialPatchDesign d n) := by
    have h := (ordinaryFineAliasKernel_sum_square_integrable_and_le (F := F) (n := n)
      hd (hI r hr).1 hL (by grind) (hI r hr).2).1.const_mul
        (ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a ρ η^2)
    grind [ordinaryFineAliasGeometryKernel]
  have hs : Integrable (fun U => (∑ r ∈ I, f r U)^2) (fullSpatialPatchDesign d n) := by
    apply (finite_sum_abs_square_integrable _ I f hm hi).mono' (by fun_prop)
    apply Filter.Eventually.of_forall
    intro U
    simpa using
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (Finset.abs_sum_le_sum_abs (fun r => f r U) I)
  exact hs.const_mul _

theorem completeSourceHigherGeometryEnvelope_integrable [NeZero d]
    (hd : 5 ≤ d) (hn : 2 ≤ n) (aD bD c0 ℓ N μ M R q C a ρ η)
    (hℓ : 1 ≤ ℓ) (hN : ℓ ≤ N) :
    Integrable (completeSourceHigherGeometryEnvelope (D := D)
      aD bD c0 ℓ N μ M R q C a ρ η) (fullSpatialPatchDesign d n) := by
  have hA := (cardinalGeometryEnvelope_integrable_and_le (F := D) hd hn q (bD-(M : ℝ)⁻¹) C a ρ η
    (T := max 1 (higherBandTargetScale d n N μ)) (by simp)).1
  have hB := ordinaryFineAliasFamilyResponseSquareEnvelope_integrable (n := n) (F := D) hd
    (ordinaryFineAliasTargetSet d D ℓ N μ) M R q aD bD c0 C a ρ η ℓ
    (fun r => higherBandTargetScale d r N μ) hℓ fun r hr => by
      have h := (Finset.mem_filter.mp hr).2
      grind
  have hP := (finePairAliasGeometryEnvelope_integrable_and_le (d := d) (n := n) (by omega)
    (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ℓ N (by positivity) hN M q C a ρ η).1
  have hF := (fineFieldGeometryEnvelope_integrable_and_le (d := d) (n := n) (by omega)
    (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ℓ N (by positivity) M q C a ρ η).1
  unfold completeSourceHigherGeometryEnvelope
  split_ifs
  all_goals fun_prop

end
end NearlyMinimax
