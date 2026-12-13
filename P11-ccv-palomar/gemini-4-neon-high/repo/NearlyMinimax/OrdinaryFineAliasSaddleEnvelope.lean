module

public import NearlyMinimax.HighCardinalSpatialEnergy
public import NearlyMinimax.LowerActivityHierarchy
public import NearlyMinimax.HigherBandActivityConversion
public import NearlyMinimax.AliasTailSummation

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable

def ordinaryFineAliasRawAction {d n F : ℕ} (ad bd lam L T : ℝ) (M r q : ℕ)
    (C a V η : ℝ) (U : Fin n → Covariate d) (p g w : Fin n → ℝ)
    (c : HighFrameIndex d F → ℝ) (y : Fin n → Fin 3) : ℝ :=
  densityCountCoefficient ad bd M r n *
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      (∏ i ∈ S, p i) * responseMatrixAction q C
        (globalCardinalBandMatrix lam L T (spatialSubsetConfiguration S U)) c
        (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y)

def ordinaryFineAliasTargetSet (d D : ℕ) (L N mu : ℝ) : Finset ℕ :=
  (Finset.range (D + 1)).filter fun r => 3 ≤ r ∧ L < higherBandTargetScale d r N mu

def ordinaryFineAliasFamilyRawAction {d n F : ℕ} (I : Finset ℕ)
    (ad bd lam L : ℝ) (T : ℕ → ℝ) (M q : ℕ) (C a V eta : ℝ)
    (U : Fin n → Covariate d) (p g w : Fin n → ℝ)
    (c : HighFrameIndex d F → ℝ) (y : Fin n → Fin 3) : ℝ :=
  ∑ r ∈ I, ordinaryFineAliasRawAction ad bd lam L (T r) M r q C a V eta U p g w c y

def ordinaryAliasResponseConstant (q : ℕ) (C a ρ : ℝ) : ℝ :=
  (2 * C ^ 2) * (∑ j : Fin (2 * q + 2), |responseWeight q j|) * highSeparatedDerivativeBudget a ρ

def ordinaryAliasSpatialPrefactor (d q R : ℕ) (ad bd c0 C a ρ : ℝ) : ℝ :=
  ((1 + uniformOrdinaryDensityActivityBase ad bd c0) ^ R) ^ 2 *
    (ordinaryAliasResponseConstant q C a ρ) ^ 2 * lowerAliasSpatialA d R

def ordinaryAliasSpatialCountBase (d : ℕ) (bd : ℝ) : ℝ := 64 * (2 : ℝ) ^ d * (1 + bd) ^ 2
def ordinaryAliasSpatialResponseBase (d : ℕ) (bd : ℝ) : ℝ := 3 * ordinaryAliasSpatialCountBase d bd

def ordinaryAliasFamilySpatialPrefactor (d q R : ℕ) (ad bd c0 C a rho : ℝ) : ℝ :=
  ((R + 1 : ℕ) : ℝ) ^ 2 * ordinaryAliasSpatialPrefactor d q R ad bd c0 C a rho

def ordinaryFineAliasSaddleCoefficient (s : ℝ) (d : ℕ) (ad bd : ℝ) : ℝ :=
  lowerSaddleCoefficient s d (densityIntervalExponent ad bd)

def ordinaryFineAliasSaddleTheta (s : ℝ) (d : ℕ) (ad bd : ℝ) : ℝ :=
  lowerSaddleTheta s d (densityIntervalExponent ad bd)

def ordinaryFineAliasSaddleTargetBound (s : ℝ) (d : ℕ) (ad bd : ℝ) : ℕ :=
  lowerAliasFineTargetBound d (ordinaryFineAliasSaddleTheta s d ad bd) (densityIntervalExponent ad bd + 1)

def ordinaryFineAliasFactorialConstant (s : ℝ) (d q : ℕ) (ad bd C a rho Csharp : ℝ) : ℝ :=
  aliasTailConstant
    (ordinaryAliasFamilySpatialPrefactor d q (ordinaryFineAliasSaddleTargetBound s d ad bd) ad bd (densityIntervalExponent ad bd + 1) C a rho)
    Csharp (ordinaryAliasSpatialResponseBase d bd)
    (lowerAliasSpatialFixedL d (ordinaryFineAliasSaddleTheta s d ad bd) (densityIntervalExponent ad bd + 1))

theorem ordinaryFineAliasFactorialConstant_ge_one {s ad bd C a rho Csharp : ℝ} {d q : ℕ}
    (hbd : 0 ≤ bd) (hCs : 0 ≤ Csharp) :
    1 ≤ ordinaryFineAliasFactorialConstant s d q ad bd C a rho Csharp :=
  aliasTailConstant_ge_one
    (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (lowerAliasSpatialA_nonneg _ _)))
    hCs (by unfold ordinaryAliasSpatialResponseBase ordinaryAliasSpatialCountBase; positivity)

def ordinaryFineAliasAmplitudeFactor (n M R q : ℕ) (ad bd c0 C a rho eta : ℝ) : ℝ :=
  ((1 + bd) ^ n * (1 + uniformOrdinaryDensityActivityBase ad bd c0) ^ R *
    Real.exp ((M : ℝ) * shrunkDensityExponent ad bd M)) *
      (ordinaryAliasResponseConstant q C a rho * (n : ℝ) ^ 2 * eta ^ 2)

def ordinaryFineAliasGeometryKernel {d n F : ℕ} (r : ℕ) (L T : ℝ) (U : Fin n → Covariate d) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
    spatialMatrixL1 (globalCardinalBandMatrix (D := F) (spatialInterpolationLambda d) L T (spatialSubsetConfiguration S U))

def ordinaryFineAliasFamilyResponseSquareEnvelope {d n F : ℕ} (I : Finset ℕ)
    (M R q : ℕ) (ad bd c0 C a rho eta L : ℝ) (T : ℕ → ℝ) (U : Fin n → Covariate d) : ℝ :=
  (3 : ℝ) ^ n *
    (∑ r ∈ I, ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta *
      ordinaryFineAliasGeometryKernel (F := F) r L (T r) U) ^ 2

theorem ordinaryFineAliasFamilyResponseSquareEnvelope_nonneg {d n F : ℕ} (I : Finset ℕ)
    (M R q : ℕ) (ad bd c0 C a rho eta L : ℝ) (T : ℕ → ℝ) (U : Fin n → Covariate d) :
    0 ≤ ordinaryFineAliasFamilyResponseSquareEnvelope (F := F) I M R q ad bd c0 C a rho eta L T U := by
  unfold ordinaryFineAliasFamilyResponseSquareEnvelope; positivity

theorem ordinaryFineAliasGeometryKernel_measurable {d n F : ℕ} (r : ℕ) {L T : ℝ}
    (hL : 1 ≤ L) (hT : 1 ≤ T) :
    Measurable (ordinaryFineAliasGeometryKernel (d := d) (n := n) (F := F) r L T) :=
  Finset.measurable_sum _ fun S _ => Finset.measurable_sum _ fun γ _ => Finset.measurable_sum _ fun β _ =>
    ((integrated_cardinal_band_continuous (spatialInterpolationLambda d) hL hT γ β).measurable.abs).comp
      (spatialSubsetConfiguration_measurable S)

theorem ordinaryFineAliasKernel_sum_square_integrable_and_le {d n F r : ℕ}
    (hd : 5 ≤ d) (hr : 2 ≤ r) {L T : ℝ} (hL : 1 ≤ L) (hT : 1 ≤ T) (hLT : L ≤ T) :
    Integrable (fun U : Fin n → Covariate d =>
      (ordinaryFineAliasGeometryKernel (F := F) r L T U) ^ 2) (fullSpatialPatchDesign d n) ∧
    (∫ U : Fin n → Covariate d,
      (ordinaryFineAliasGeometryKernel (F := F) r L T U) ^ 2 ∂fullSpatialPatchDesign d n) ≤
      (n.choose r : ℝ) ^ 2 * (2 : ℝ) ^ (d * (n - r)) *
        ((r : ℝ) ^ 2 * (2 : ℝ) ^ d * cardinalBandSquareBudget d r L) := by
  let f (S : Finset (Fin n)) (V : Fin S.card → Covariate d) : ℝ :=
    spatialMatrixL1 (globalCardinalBandMatrix (D := F) (spatialInterpolationLambda d) L T V)
  have hf (S : Finset (Fin n)) : Measurable (f S) :=
    Finset.measurable_sum _ fun γ _ => Finset.measurable_sum _ fun δ _ =>
      (integrated_cardinal_band_continuous (spatialInterpolationLambda d) hL hT γ δ).measurable.abs
  have hs {S} (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard r) : S.card = r := (Finset.mem_powersetCard.mp hS).2
  have hi (S) (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard r) : Integrable (fun V => f S V ^ 2) (fullSpatialPatchDesign d S.card) :=
    globalCardinalBandMatrix_square_integrable hd (by rw [hs hS]; exact hr) hL hT hLT
  refine ⟨?_, spatial_subset_sum_square_integral_le f _ (fun S _ => hf S) hi fun S hS => by
      simpa only [f, hs hS] using globalCardinalBandMatrix_square_integral_le (D := F) hd (show 2 ≤ S.card by rw [hs hS]; exact hr) hL hT hLT⟩
  simpa only [f, ordinaryFineAliasGeometryKernel, abs_of_nonneg (spatial_matrix_l1_nonnegative _)] using
    finite_sum_abs_square_integrable (fullSpatialPatchDesign d n) ((Finset.univ : Finset (Fin n)).powersetCard r)
      (fun S U => f S (spatialSubsetConfiguration S U)) (fun S _ => (hf S).comp (spatialSubsetConfiguration_measurable S))
      (fun S hS => spatial_subset_square_integrable_enumerated S (f S) (hi S hS))

private theorem ordinary_count_product_shrunk_abs_bound {n M r R : ℕ}
    (ad bd c0 : ℝ) (ha : 0 < ad) (hshrink : ad + (M : ℝ)⁻¹ < bd - (M : ℝ)⁻¹)
    (htau : shrunkDensityExponent ad bd M ≤ c0) (hr : 1 ≤ r) (hrR : r ≤ R)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc (ad + (M : ℝ)⁻¹) (bd - (M : ℝ)⁻¹))
    (S : Finset (Fin n)) (hS : S.card = r) :
    |densityCountCoefficient (ad + (M : ℝ)⁻¹) (bd - (M : ℝ)⁻¹) M r n * (∏ i ∈ S, p i)| ≤
      (1 + bd) ^ n * (1 + uniformOrdinaryDensityActivityBase ad bd c0) ^ R *
        Real.exp ((M : ℝ) * shrunkDensityExponent ad bd M) := by
  let a' := ad + (M : ℝ)⁻¹; let b' := bd - (M : ℝ)⁻¹
  have ht : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hap : 0 < a' := by dsimp [a']; linarith
  have hbp : 0 < b' := hap.trans hshrink
  have hcard : r ≤ n := by simpa only [hS, Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  have hm : 0 < |densityMargin a' b' 0| := abs_pos.mpr (densityMargin_zero_ne a' b' hap hshrink)
  have he : exteriorTau ((a' + b') / (b' - a')) = shrunkDensityExponent ad bd M := by
    rw [exteriorTau_sqrt_ratio _ _ hap hshrink]; rfl
  have hτ : 0 ≤ shrunkDensityExponent ad bd M := by
    rw [← he, exteriorTau_sqrt_ratio _ _ hap hshrink]; exact (densityIntervalExponent_pos hap hshrink).le
  have hprod : |∏ i ∈ S, p i| ≤ b' ^ r := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
      simpa only [abs_of_pos (hap.trans_le (hp i).1)] using (hp i).2).trans_eq (by rw [Finset.prod_const, hS])
  have hcoeff := densityCountCoefficient_abs_bound a' b' hap hshrink M r n hr
  rw [he] at hcoeff
  have hcosh : Real.cosh ((M + r : ℕ) * shrunkDensityExponent ad bd M) ≤
      Real.exp ((M : ℝ) * shrunkDensityExponent ad bd M) * (Real.exp (shrunkDensityExponent ad bd M)) ^ r := by
    have h1 : Real.cosh ((M + r : ℕ) * shrunkDensityExponent ad bd M) ≤ Real.exp ((M + r : ℕ) * shrunkDensityExponent ad bd M) := by
      rw [Real.cosh_eq]; have := Real.exp_le_exp.mpr (show -((M + r : ℕ) * shrunkDensityExponent ad bd M) ≤ (M + r : ℕ) * shrunkDensityExponent ad bd M by
        have := mul_nonneg (Nat.cast_nonneg (M + r)) hτ; linarith); linarith
    refine h1.trans_eq ?_; rw [Nat.cast_add, add_mul, Real.exp_add]; congr 1
    simpa only [mul_comm] using Real.exp_nat_mul (shrunkDensityExponent ad bd M) r
  have hb : (b' - a') / 4 / |densityMargin a' b' 0| * Real.exp (shrunkDensityExponent ad bd M) ≤
      1 + uniformOrdinaryDensityActivityBase ad bd c0 := by
    have h1 : (b' - a') / 4 / |densityMargin a' b' 0| * Real.exp (shrunkDensityExponent ad bd M) ≤ ordinaryDensityActivityBase a' b' := by
      unfold ordinaryDensityActivityBase; rw [he, abs_div, abs_of_pos hbp]
      exact (mul_le_mul (div_le_div_of_nonneg_right (by linarith) hm.le)
        (Real.exp_le_exp.mpr (le_add_of_nonneg_left zero_le_one))
        (Real.exp_pos _).le (div_nonneg hbp.le hm.le)).trans_eq (by ring)
    linarith [ordinaryDensityActivityBase_shrunk_le ha ht hshrink htau]
  have hB : 0 ≤ uniformOrdinaryDensityActivityBase ad bd c0 := by
    unfold uniformOrdinaryDensityActivityBase
    have hab : ad < bd := by linarith
    positivity
  have h1 := mul_le_mul hcoeff hprod (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hcosh
    (by positivity : 0 ≤ b' ^ (n - r) * ((b' - a') / 4) ^ r / |densityMargin a' b' 0| ^ r * b' ^ r)
  have hpw : b' ^ (n - r) * b' ^ r = b' ^ n := by rw [← pow_add, Nat.sub_add_cancel hcard]
  have hid : b' ^ (n - r) * ((b' - a') / 4) ^ r / |densityMargin a' b' 0| ^ r * b' ^ r *
      (Real.exp ((M : ℝ) * shrunkDensityExponent ad bd M) * Real.exp (shrunkDensityExponent ad bd M) ^ r) =
      b' ^ n * ((b' - a') / 4 / |densityMargin a' b' 0| * Real.exp (shrunkDensityExponent ad bd M)) ^ r *
        Real.exp ((M : ℝ) * shrunkDensityExponent ad bd M) := by
    generalize (b' - a') / 4 = J
    rw [mul_pow, div_pow, ← hpw]; ring
  have hbd0 : 0 ≤ 1 + bd := by dsimp [b'] at hbp; linarith
  have h3 : b' ^ n ≤ (1 + bd) ^ n := pow_le_pow_left₀ hbp.le (by dsimp [b']; linarith) n
  have h4 : ((b' - a') / 4 / |densityMargin a' b' 0| * Real.exp (shrunkDensityExponent ad bd M)) ^ r ≤
      (1 + uniformOrdinaryDensityActivityBase ad bd c0) ^ R :=
    (pow_le_pow_left₀ (by positivity) hb r).trans (pow_le_pow_right₀ (by linarith) hrR)
  calc |densityCountCoefficient a' b' M r n * ∏ i ∈ S, p i|
      ≤ b' ^ (n - r) * ((b' - a') / 4) ^ r / |densityMargin a' b' 0| ^ r * b' ^ r *
          Real.cosh ((M + r : ℕ) * shrunkDensityExponent ad bd M) := by
        simpa only [abs_mul, mul_assoc, mul_left_comm, mul_comm] using h1
    _ ≤ _ := h2
    _ = _ := hid
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h3 h4 (by positivity) (by positivity)) (Real.exp_pos _).le

theorem ordinaryFineAliasFamilyResponseSquareEnvelope_dominates {d n F M R : ℕ}
    (I : Finset ℕ) (ad bd c0 L : ℝ) (T : ℕ → ℝ) (haD : 0 < ad)
    (hshrink : ad + (M : ℝ)⁻¹ < bd - (M : ℝ)⁻¹)
    (htau : shrunkDensityExponent ad bd M ≤ c0) (hI : ∀ r ∈ I, 1 ≤ r ∧ r ≤ R)
    (q : ℕ) (hn : 1 ≤ n) (C a V eta rho : ℝ) (hC : 1 ≤ C) (ha : 0 < a)
    (heta : 0 ≤ eta) (hrho : 0 ≤ rho) (hetarho : eta ≤ rho / 2)
    (U : Fin n → Covariate d) (hU : ∀ i l, |U i l| ≤ 2)
    (p g w : (Fin n → Fin 3) → Fin n → ℝ)
    (c : (Fin n → Fin 3) → HighFrameIndex d F → ℝ)
    (hpD : ∀ y i, p y i ∈ Icc (ad + (M : ℝ)⁻¹) (bd - (M : ℝ)⁻¹))
    (hg : ∀ y i, |g y i| ≤ rho / 2) (hw : ∀ y i, |w y i| ≤ 1)
    (hc : ∀ y, ∑ gamma, |c y gamma| ≤ C⁻¹)
    (hp : ∀ f : ℝ, |f| ≤ rho → ∀ u, 0 ≤ ternaryMass a f V u) :
    (∑ y : Fin n → Fin 3,
      ordinaryFineAliasFamilyRawAction I (ad + (M : ℝ)⁻¹) (bd - (M : ℝ)⁻¹) (spatialInterpolationLambda d)
        L T M q C a V eta U (p y) (g y) (w y) (c y) y ^ 2) ≤
      ordinaryFineAliasFamilyResponseSquareEnvelope (F := F) I M R q ad bd c0 C a rho eta L T U := by
  have hamp0 : 0 ≤ (1 + bd) ^ n * (1 + uniformOrdinaryDensityActivityBase ad bd c0) ^ R *
      Real.exp ((M : ℝ) * shrunkDensityExponent ad bd M) := by
    have hMinv : 0 ≤ (M : ℝ)⁻¹ := by positivity
    have hbd : 0 < bd := by linarith
    have hsub : 0 < bd - ad := by linarith
    unfold uniformOrdinaryDensityActivityBase; positivity
  let H := ∑ r ∈ I, ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta *
    ordinaryFineAliasGeometryKernel (F := F) r L (T r) U
  have hb (y : Fin n → Fin 3) :
      |ordinaryFineAliasFamilyRawAction I (ad + (M : ℝ)⁻¹) (bd - (M : ℝ)⁻¹)
        (spatialInterpolationLambda d) L T M q C a V eta U (p y) (g y) (w y) (c y) y| ≤ H := by
    refine (Finset.abs_sum_le_sum_abs _ I).trans (Finset.sum_le_sum fun r hr => ?_)
    unfold ordinaryFineAliasRawAction ordinaryFineAliasAmplitudeFactor ordinaryFineAliasGeometryKernel
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
    have ht := ordinary_count_product_shrunk_abs_bound ad bd c0 haD hshrink htau (hI r hr).1 (hI r hr).2
      (p y) (hpD y) S (Finset.mem_powersetCard.mp hS).2
    have hresp := high_response_matrix_all_count_bound q hn C a V eta rho (zero_lt_one.trans_le hC) ha heta hrho hetarho
      (globalCardinalBandMatrix (D := F) (spatialInterpolationLambda d) L (T r) (spatialSubsetConfiguration S U))
      (g y) (w y) (fun i => highFrameFeature (U i)) (c y) y (hc y) (hg y) (hw y)
      (fun v hv i => highFrameProfile_abs_le_one C hC (U i) (hU i) v hv) hp
    simpa only [abs_mul, mul_assoc] using (mul_le_mul ht hresp (abs_nonneg _) hamp0).trans_eq (by
      unfold ordinaryAliasResponseConstant highSeparatedDerivativeBudget spatialMatrixL1; ring)
  have hs := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (Fin n → Fin 3))) => by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hb y))).mpr (hb y)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ordinaryFineAliasFamilyResponseSquareEnvelope, H] using hs

structure OrdinaryFineAliasSaddleGuards (s : ℝ) (d : ℕ) (ad bd Cw x : ℝ) : Prop where
  dimension : 5 ≤ d
  shrunkInterval : ad + (lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x : ℝ)⁻¹ <
    bd - (lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x : ℝ)⁻¹
  exponent : shrunkDensityExponent ad bd
    (lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x) ≤ densityIntervalExponent ad bd + 1
  degree : (lowerSaddleD d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x : ℝ) ≤
    (((d : ℝ) + 8) / 4 + 1) * (lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x : ℝ)
  cutoff : 1 ≤ lowerAliasCutoff s d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
    (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw (densityIntervalExponent ad bd + 1)
    (shrunkDensityExponent ad bd) x
  logarithm : Real.log (1 + Real.log (lowerSaddleN s d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
    (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw (shrunkDensityExponent ad bd) x)) ≤
      lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x
  targets : ∀ r ∈ ordinaryFineAliasTargetSet d
    (lowerSaddleD d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x)
    (lowerAliasCutoff s d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
      (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw (densityIntervalExponent ad bd + 1)
      (shrunkDensityExponent ad bd) x)
    (lowerSaddleN s d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
      (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw (shrunkDensityExponent ad bd) x)
    (lowerSaddleMu d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
      (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw x),
    2 ≤ r ∧ r ≤ lowerAliasFineTargetBound d
      (lowerSaddleTheta s d (densityIntervalExponent ad bd)) (densityIntervalExponent ad bd + 1)

theorem eventually_ordinaryFineAlias_saddle_guards {s ad bd : ℝ} {d : ℕ}
    (hs : 1 < s) (hd : 4 * s < (d : ℝ)) (haD : 0 < ad) (hab : ad < bd) (Cw : ℝ) :
    ∀ᶠ x in atTop, OrdinaryFineAliasSaddleGuards s d ad bd Cw x := by
  have hm : 0 < lowerSaddleCoefficient s d (densityIntervalExponent ad bd) :=
    lowerSaddleCoefficient_pos hs hd (densityIntervalExponent_pos haD hab)
  have hM := lowerSaddleM_tendsto_atTop hm
  filter_upwards [actual_lowerAlias_hierarchy hs hd haD hab (Cact := 1) (Cs := 1) (by norm_num) (by norm_num) Cw,
    hM.eventually (eventually_ge_atTop (1 : ℝ)),
    hM.inv_tendsto_atTop.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (bd - ad) / 2))] with x hh hM1 hsmall
  simp only [Pi.inv_apply] at hsmall
  rcases hh with ⟨hell, hτ, _, hlog, _, _, _, _, _, _, _, hactive⟩
  have hd5 : 5 ≤ d := by
    have h4 : 4 < d := by exact_mod_cast (show (4 : ℝ) < d by linarith)
    omega
  exact ⟨hd5, by change ad + (lowerSaddleM _ x : ℝ)⁻¹ < bd - (lowerSaddleM _ x : ℝ)⁻¹; linarith,
    hτ, lowerSaddleD_le_fixed_linear (by linarith) hM1, hell.le, hlog,
    fun r hr => ⟨by have := (Finset.mem_filter.mp hr).2.1; omega, hactive r (Finset.mem_filter.mp hr).2.2⟩⟩

def ordinaryFineAliasSaddleGeometryEnvelope (s : ℝ) (d q : ℕ)
    (ad bd Cw cf C a rho x : ℝ) (n F : ℕ) (U : Fin n → Covariate d) : ℝ :=
  let m := ordinaryFineAliasSaddleCoefficient s d ad bd
  let theta := ordinaryFineAliasSaddleTheta s d ad bd
  let c0 := densityIntervalExponent ad bd + 1
  let M := lowerSaddleM m x; let D := lowerSaddleD d m x
  let N := lowerSaddleN s d m theta Cw (shrunkDensityExponent ad bd) x
  let mu := lowerSaddleMu d m theta Cw x
  let L := lowerAliasCutoff s d m theta Cw c0 (shrunkDensityExponent ad bd) x
  ordinaryFineAliasFamilyResponseSquareEnvelope (F := F) (ordinaryFineAliasTargetSet d D L N mu)
    M (ordinaryFineAliasSaddleTargetBound s d ad bd) q ad bd c0 C a rho
    (lowerSaddleEta s d m theta Cw cf x) L (fun r => higherBandTargetScale d r N mu) U

theorem eventually_ordinaryFineAliasSaddleGeometryEnvelope_factorial_tail
    {s ad bd : ℝ} {d : ℕ} (hs : 1 < s) (hd : 4 * s < (d : ℝ))
    (haD : 0 < ad) (hab : ad < bd) (Cw cf : ℝ) (q : ℕ)
    (C a rho Csharp : ℝ) (hCs : 0 ≤ Csharp) :
    ∀ᶠ x in atTop,
      let m := ordinaryFineAliasSaddleCoefficient s d ad bd
      let theta := ordinaryFineAliasSaddleTheta s d ad bd
      let M := lowerSaddleM m x; let D := lowerSaddleD d m x
      let N := lowerSaddleN s d m theta Cw (shrunkDensityExponent ad bd) x
      let mu := lowerSaddleMu d m theta Cw x
      let eta := lowerSaddleEta s d m theta Cw cf x
      let C6 := ordinaryFineAliasFactorialConstant s d q ad bd C a rho Csharp
      ∀ F : ℕ → ℕ,
        (∑ j ∈ Finset.range (D - M), poissonCountWeight (Csharp * mu) (M + 1 + j) *
          (∫ U, ordinaryFineAliasSaddleGeometryEnvelope s d q ad bd Cw cf C a rho x
            (M + 1 + j) (F (M + 1 + j)) U ∂fullSpatialPatchDesign d (M + 1 + j))) ≤
        C6 * (eta ^ 4 * Real.exp (2 * shrunkDensityExponent ad bd M * M) * N ^ (4 - (d : ℝ))) *
          poissonCountWeight (C6 * mu) (M + 1) := by
  have htau : 0 < densityIntervalExponent ad bd := densityIntervalExponent_pos haD hab
  have hm : 0 < ordinaryFineAliasSaddleCoefficient s d ad bd := lowerSaddleCoefficient_pos hs hd htau
  have htheta : 0 < ordinaryFineAliasSaddleTheta s d ad bd := lowerSaddleTheta_pos hs hd htau
  have hd4 : 4 ≤ d := by
    have h4 : 4 < d := by exact_mod_cast (show (4 : ℝ) < d by linarith)
    omega
  filter_upwards [eventually_ordinaryFineAlias_saddle_guards hs hd haD hab Cw,
    (lowerSaddleMu_tends_zero (show (0 : ℝ) < d by linarith) hm htheta Cw).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℝ)] with x G hmu1 hx
  dsimp only; intro F
  let m := ordinaryFineAliasSaddleCoefficient s d ad bd
  let theta := ordinaryFineAliasSaddleTheta s d ad bd
  let c0 := densityIntervalExponent ad bd + 1
  let M := lowerSaddleM m x; let D := lowerSaddleD d m x
  let N := lowerSaddleN s d m theta Cw (shrunkDensityExponent ad bd) x
  let mu := lowerSaddleMu d m theta Cw x; let eta := lowerSaddleEta s d m theta Cw cf x
  let Lc := lowerAliasCutoff s d m theta Cw c0 (shrunkDensityExponent ad bd) x
  let R := ordinaryFineAliasSaddleTargetBound s d ad bd
  let I := ordinaryFineAliasTargetSet d D Lc N mu
  let A := ordinaryAliasFamilySpatialPrefactor d q R ad bd c0 C a rho
  let L := lowerAliasSpatialFixedL d theta c0
  let B := ordinaryAliasSpatialResponseBase d bd
  let P := eta ^ 4 * Real.exp (2 * shrunkDensityExponent ad bd M * M) * N ^ (4 - (d : ℝ))
  have hbd : 0 ≤ bd := (haD.trans hab).le
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (lowerAliasSpatialA_nonneg _ _))
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (Real.rpow_nonneg (lowerSaddleN_positive _ _ _ _ _ _ _).le _)
  have hB : 0 ≤ B := by unfold B ordinaryAliasSpatialResponseBase ordinaryAliasSpatialCountBase; positivity
  have hL : 0 ≤ L := lowerAliasSpatialFixedL_nonneg hd4 theta (by dsimp [c0]; linarith)
  have hmu0 : 0 ≤ mu := by dsimp [mu]; rw [lowerSaddleMu_eq_exp hx]; positivity
  refine finite_alias_energy_tail_le hA hP hCs hB hL hmu0 hmu1.le M (D - M)
    (fun n => ∫ U, ordinaryFineAliasSaddleGeometryEnvelope s d q ad bd Cw cf C a rho x n (F n) U ∂fullSpatialPatchDesign d n) fun j _ => ?_
  set n := M + 1 + j; set Fn := F n
  let f (r : ℕ) (U : Fin n → Covariate d) :=
    ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta *
      ordinaryFineAliasGeometryKernel (F := Fn) r Lc (higherBandTargetScale d r N mu) U
  have hLT {r} (hr : r ∈ I) : Lc ≤ higherBandTargetScale d r N mu := (Finset.mem_filter.mp hr).2.2.le
  have hm_f (r) (hr : r ∈ I) : Measurable (f r) :=
    (ordinaryFineAliasGeometryKernel_measurable r G.cutoff (G.cutoff.trans (hLT hr))).const_mul _
  have hk_f (r) (hr : r ∈ I) := ordinaryFineAliasKernel_sum_square_integrable_and_le (F := Fn) (n := n)
    G.dimension (G.targets r hr).1 G.cutoff (G.cutoff.trans (hLT hr)) (hLT hr)
  have hi_f (r) (hr : r ∈ I) : Integrable (fun U => f r U ^ 2) (fullSpatialPatchDesign d n) := by
    convert (hk_f r hr).1.const_mul (ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta ^ 2) using 1
    funext U; exact mul_pow _ _ 2
  let B0 := ordinaryAliasSpatialPrefactor d q R ad bd c0 C a rho * P * Real.exp (L * M) * (ordinaryAliasSpatialCountBase d bd) ^ n
  have hB0 : 0 ≤ B0 := by
    have : 0 ≤ ordinaryAliasSpatialPrefactor d q R ad bd c0 C a rho := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (lowerAliasSpatialA_nonneg _ _)
    unfold B0 ordinaryAliasSpatialCountBase; positivity
  have hb_f (r) (hr : r ∈ I) : (∫ U, f r U ^ 2 ∂fullSpatialPatchDesign d n) ≤ B0 := by
    have h1 : (∫ U, f r U ^ 2 ∂fullSpatialPatchDesign d n) =
        ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta ^ 2 *
          ∫ U, ordinaryFineAliasGeometryKernel (F := Fn) r Lc (higherBandTargetScale d r N mu) U ^ 2 ∂fullSpatialPatchDesign d n := by
      rw [← integral_const_mul]; congr 1; funext U; dsimp [f]; ring
    have hcnt : ((1 + bd) ^ n) ^ 2 * (n : ℝ) ^ 4 * (n.choose r : ℝ) ^ 2 * (2 : ℝ) ^ (d * (n - r)) ≤ (ordinaryAliasSpatialCountBase d bd) ^ n := by
      have hn4 : (n : ℝ) ^ 4 ≤ (16 : ℝ) ^ n := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg n) (show (n : ℝ) ≤ (2 : ℝ) ^ n by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le) 4
        convert h using 1 <;> rw [← pow_mul, Nat.mul_comm n 4, pow_mul] <;> norm_num
      have hc2 : (n.choose r : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (show (n.choose r : ℝ) ≤ (2 : ℝ) ^ n by exact_mod_cast Nat.choose_le_two_pow n r) 2
        convert h using 1 <;> rw [← pow_mul, Nat.mul_comm n 2, pow_mul] <;> norm_num
      have hv : (2 : ℝ) ^ (d * (n - r)) ≤ ((2 : ℝ) ^ d) ^ n := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d (Nat.sub_le n r))
      exact (mul_le_mul (mul_le_mul (mul_le_mul le_rfl hn4 (by positivity) (by positivity)) hc2 (by positivity) (by positivity)) hv (by positivity) (by positivity)).trans_eq (by
        unfold ordinaryAliasSpatialCountBase; rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring)
    have hker : (r : ℝ) ^ 2 * (2 : ℝ) ^ d * cardinalBandSquareBudget d r Lc ≤
        lowerAliasSpatialA d R * N ^ (4 - (d : ℝ)) * Real.exp (L * M) :=
      cardinalBandSquareBudget_cutoff_le hd4 (G.targets r hr).2 (Nat.cast_nonneg M) (Nat.cast_nonneg D)
        (by positivity : 0 ≤ ((d : ℝ) + 8) / 4 + 1) (by dsimp [c0]; linarith) G.degree
        (lowerSaddleN_positive _ _ _ _ _ _ _) G.cutoff G.logarithm
    have hker0 : 0 ≤ (r : ℝ) ^ 2 * (2 : ℝ) ^ d * cardinalBandSquareBudget d r Lc := by
      unfold cardinalBandSquareBudget; have := cardinalBandDimensionConstant_nonneg d
      have h1 : 1 ≤ Lc := G.cutoff
      have hlog : 0 ≤ 1 + Real.log Lc := by linarith [Real.log_nonneg h1]
      positivity
    have he2 : Real.exp ((M : ℝ) * shrunkDensityExponent ad bd M) ^ 2 = Real.exp (2 * shrunkDensityExponent ad bd M * M) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (hk_f r hr).2 (sq_nonneg _)).trans ?_
    have hrew : ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta ^ 2 *
        ((n.choose r : ℝ) ^ 2 * (2 : ℝ) ^ (d * (n - r)) * ((r : ℝ) ^ 2 * (2 : ℝ) ^ d * cardinalBandSquareBudget d r Lc)) =
        (((1 + uniformOrdinaryDensityActivityBase ad bd c0) ^ R) ^ 2 * (ordinaryAliasResponseConstant q C a rho) ^ 2 * eta ^ 4 *
          Real.exp (2 * shrunkDensityExponent ad bd M * M)) *
        (((1 + bd) ^ n) ^ 2 * (n : ℝ) ^ 4 * (n.choose r : ℝ) ^ 2 * (2 : ℝ) ^ (d * (n - r))) *
        ((r : ℝ) ^ 2 * (2 : ℝ) ^ d * cardinalBandSquareBudget d r Lc) := by
      unfold ordinaryFineAliasAmplitudeFactor; rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, he2]; ring
    change ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta ^ 2 *
        ((n.choose r : ℝ) ^ 2 * (2 : ℝ) ^ (d * (n - r)) * ((r : ℝ) ^ 2 * (2 : ℝ) ^ d * cardinalBandSquareBudget d r Lc)) ≤ B0
    rw [hrew]
    have hbase0 : 0 ≤ ordinaryAliasSpatialCountBase d bd := by unfold ordinaryAliasSpatialCountBase; positivity
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hcnt (by positivity)) hker hker0 (by positivity)).trans_eq (by
      unfold B0 P L ordinaryAliasSpatialPrefactor; ring)
  have hcard : (I.card : ℝ) ^ 2 ≤ ((R + 1 : ℕ) : ℝ) ^ 2 := by
    have h := Finset.card_le_card (show I ⊆ Finset.range (R + 1) from fun r hr => Finset.mem_range.mpr (by
      have hle : r ≤ R := (G.targets r hr).2; omega))
    rw [Finset.card_range] at h; exact_mod_cast Nat.pow_le_pow_left h 2
  have hsum := (finite_sum_square_integral_le (fullSpatialPatchDesign d n) I f B0 hm_f hi_f hb_f).trans (mul_le_mul_of_nonneg_right hcard hB0)
  have hint : (∫ U, ordinaryFineAliasSaddleGeometryEnvelope s d q ad bd Cw cf C a rho x n Fn U ∂fullSpatialPatchDesign d n) =
      (3 : ℝ) ^ n * ∫ U, (∑ r ∈ I, f r U) ^ 2 ∂fullSpatialPatchDesign d n := by
    rw [← integral_const_mul]; rfl
  rw [hint]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (3 : ℝ) ^ n)).trans_eq (by
    unfold A B B0 P L ordinaryAliasFamilySpatialPrefactor ordinaryAliasSpatialResponseBase; rw [mul_pow]; ring)

end NearlyMinimax
