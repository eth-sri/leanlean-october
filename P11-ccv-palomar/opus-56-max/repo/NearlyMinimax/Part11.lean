module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part07
public import NearlyMinimax.Part08
public import NearlyMinimax.Part09
public import NearlyMinimax.Part10

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
/-- The true scalar pair kernel from the source integral. -/
def pairLaplaceKernel (N r) := ∫ T in 0..N, T * Real.exp (-(T*r))

/-- The true fine alias Laplace kernel. -/
def fineAliasLaplaceKernel (T0 N r) := ∫ T in T0..N, T * Real.exp (-(T*r))

theorem exactEuclideanDistance_eq_euclideanNorm (x y : Covariate d) :
    exactEuclideanDistance x y = euclideanNorm fun i => x i - y i := by
  unfold exactEuclideanDistance spatialSquaredDistance euclideanNorm
  grind

/-- The actual complete positive-tail Laplace integral. -/
theorem laplace_linear_tail_integral (hr : 0 < r) (A) :
    ∫ T : ℝ in Ici A, T * Real.exp (-(T*r)) =
      (1 + A*r) * Real.exp (-(A*r)) / r^2 := by
  have he : ∫ T : ℝ in Ici A, T * Real.exp (-(T*r)) =
      Real.exp (-(r*A)) * (1/r^2 + A/r) := by
    simpa [Finset.sum_range_succ, mul_comm] using gamma_polynomial_tail_integral hr A 1
  grind

theorem laplace_linear_tail_integrable (hr : 0 < r) (A) :
    IntegrableOn (fun T => T * Real.exp (-(T*r))) (Ici A) := by
  simpa [mul_comm] using gamma_polynomial_tail_integrable hr A 1

/-- Actual finite Laplace integration, derived by subtracting two genuine complete tails. -/
theorem pairLaplaceKernel_formula (hr : 0 < r) (N) :
    pairLaplaceKernel N r = (1 - (1+N*r)*Real.exp (-(N*r))) / r^2 := by
  unfold pairLaplaceKernel
  rw [← intervalIntegral.integral_Ici_sub_Ici'
    (laplace_linear_tail_integrable hr 0) (laplace_linear_tail_integrable hr N),
    laplace_linear_tail_integral hr 0, laplace_linear_tail_integral hr N]
  simp
  ring

/-- Fine Laplace integration is nonnegative and bounded by its complete tail. -/
theorem fineAliasLaplaceKernel_nonneg_le (hr : 0 < r) (hT0 : 0 ≤ T0) (hN : T0 ≤ N) :
    0 ≤ fineAliasLaplaceKernel T0 N r ∧
      fineAliasLaplaceKernel T0 N r ≤ (1+T0*r)*Real.exp (-(T0*r))/r^2 := by
  constructor
  · apply intervalIntegral.integral_nonneg hN
    intro T hT
    exact mul_nonneg (hT0.trans hT.1) (by positivity)
  · rw [(by
    unfold fineAliasLaplaceKernel
    rw [← intervalIntegral.integral_Ici_sub_Ici'
      (laplace_linear_tail_integrable hr T0) (laplace_linear_tail_integrable hr N),
      laplace_linear_tail_integral hr T0, laplace_linear_tail_integral hr N]
    ring : fineAliasLaplaceKernel T0 N r =
    ((1+T0*r)*Real.exp (-(T0*r)) - (1+N*r)*Real.exp (-(N*r))) / r^2)]
    have hpos : 0 ≤ (1+N*r)*Real.exp (-(N*r)) := by
      have hn0 := hT0.trans hN
      positivity
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem fineAliasLaplaceKernel_measurable (T0 N) (hN : T0 ≤ N) :
    Measurable (fineAliasLaplaceKernel T0 N) := by
  unfold fineAliasLaplaceKernel
  simp_rw [intervalIntegral.integral_of_le hN]
  have hm : Measurable fun rt : ℝ × ℝ => rt.2 * Real.exp (-(rt.2*rt.1)) := by fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- A true complete-space radial constant for the fine alias tail. -/
def spatialInverseFourConstant (d) :=
  d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (d-5).factorial

private theorem radial_inverse_four_monomial (hd : 4 < d) (hr : r ≠ 0) (T) :
    r^(d-1) * (Real.exp (-(T*r))/r^4) = r^(d-5) * Real.exp (-(T*r)) := by
  calc
    _ = r^(d-1)/r^4 * Real.exp _ := by ring
    _ = _ := by
      rw [show d-1 = d-5+4 by omega, pow_add]
      field_simp

/-- The same genuine fine-alias squared bound in actual source coordinates and at every center. -/
theorem fineAlias_spatial_squared_integrable_and_integral_le (hd : 4 < d)
     (hT0 : 0 < T0) (hN : T0 ≤ N) (x : Covariate d) :
    Integrable (fun y => fineAliasLaplaceKernel T0 N (exactEuclideanDistance x y)^2) volume ∧
      ∫ y, fineAliasLaplaceKernel T0 N (exactEuclideanDistance x y)^2 ≤
        6 * spatialInverseFourConstant d / T0^(d-4) := by
  have he : Integrable (fun z : EuclideanSpace ℝ (Fin d) => fineAliasLaplaceKernel T0 N ‖z‖^2) volume ∧
    ∫ z : EuclideanSpace ℝ (Fin d), fineAliasLaplaceKernel T0 N ‖z‖^2 ≤
      6 * spatialInverseFourConstant d / T0^(d-4) := by
    let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    have henv : Integrable (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-(T0*‖z‖))/‖z‖^4) volume := by
      let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
      apply integrable_fun_norm_addHaar volume (f := fun r => Real.exp (-(T0*r))/r^4).2
      apply ((gamma_monomial_integrable hT0 (d-5)).mono_set Ioi_subset_Ici_self).congr_fun _ measurableSet_Ioi
      intro r hr
      simpa using (radial_inverse_four_monomial hd hr.ne' T0).symm
    have hb : ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume,
        (fineAliasLaplaceKernel T0 N ‖z‖)^2 ≤ 6 * (Real.exp (-(T0*‖z‖))/‖z‖^4) := by
      filter_upwards [volume.ae_ne _] with z hz
      have hw := fineAliasLaplaceKernel_nonneg_le (norm_pos_iff.mpr hz) hT0.le hN
      have hp := pair_defect_exponential_absorption (T0*‖z‖) (by positivity)
      calc
        _ ≤ ((1+T0*‖z‖)*Real.exp (-(T0*‖z‖))/‖z‖^2)^2 := by nlinarith
        _ = (1+T0*‖z‖)^2 * Real.exp (-(2*T0*‖z‖)) / ‖z‖^4 := by
          rw [div_pow, mul_pow, ← Real.exp_nat_mul,
            show (‖z‖^2)^2 = ‖z‖^4 by ring,
            show (2 : ℕ) * -(T0*‖z‖) = -(2*T0*‖z‖) by ring]
        _ ≤ 6 * Real.exp (-(T0*‖z‖)) / ‖z‖^4 :=
          div_le_div_of_nonneg_right (by grind) (by positivity)
        _ = _ := by ring
    have hi :=
      (henv.const_mul 6).mono' (((fineAliasLaplaceKernel_measurable T0 N hN).comp continuous_norm.measurable).pow_const 2).aestronglyMeasurable (by simp_all)
    use hi
    exact (integral_mono_ae hi (henv.const_mul 6) hb).trans_eq (by have euclidean_inverse_four_exponential_integral : ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-(T0*‖z‖))/‖z‖^4 =
                                                                     spatialInverseFourConstant d / T0^(d-4) := by
                                                                     let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
                                                                     rw [integral_fun_norm_addHaar volume fun r => Real.exp (-(T0*r))/r^4]
                                                                     simp
                                                                     rw [setIntegral_congr_fun measurableSet_Ioi fun r hr => radial_inverse_four_monomial hd hr.ne' T0, ← integral_Ici_eq_integral_Ioi, gamma_monomial_integral hT0]
                                                                     grind [spatialInverseFourConstant]
                                                                   rw [integral_const_mul, euclidean_inverse_four_exponential_integral]; ring)
  have hi := he.1
  rw [← (PiLp.volume_preserving_toLp _).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding] at hi
  have hi0 : Integrable (fun z : Covariate d => fineAliasLaplaceKernel T0 N ‖WithLp.toLp 2 z‖^2) volume := by
    fun_prop
  use by simpa [exactEuclideanDistance_eq_norm] using hi0.comp_sub_right x
  simp_rw [exactEuclideanDistance_eq_norm]
  rw [integral_sub_right_eq_self fun z => fineAliasLaplaceKernel T0 N ‖WithLp.toLp 2 z‖^2]
  exact ((PiLp.volume_preserving_toLp _).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    _).trans_le he.2

theorem ordinaryPairDensity_action_small_count (hn : n < 2)
    (a b) (ha : 0 < a) (hab : a < b) (m D) (hD : 1 ≤ D)
    (p ψ : Fin n → ℝ) :
    densityPacketAction a b m 2 D (fun z eps =>
      ∏ i, localDensityReset a b 2 z eps p (fun i _ => ψ i) i) = 0 := density_packet_product_zero_of_small_count Finset.univ a b ha hab m 2 D
    (by omega) hD (by simpa using by omega) (by simp_all) p _

theorem finePairTime_response_integral [Fintype ι] [DecidableEq ι]
    (d) [NeZero d] (lo hi) (hlo : 0 ≤ lo)
    (u v) (hu : u ∈ hyperplaneCube d) (hv : v ∈ hyperplaneCube d)
    (q C A c) (Φ : (ι → ℝ) → ℝ) :
    ∫ e, finePairTimeFieldValue e u * finePairTimeFieldValue e v *
      responseMatrixAction q C (finePairTimeMatrix d A e) c Φ
      ∂finePairTimeFieldMeasure d lo hi =
      (∫ T in Icc lo hi, T * Real.exp (-T * euclideanNorm fun r => u r - v r)) *
        responseMatrixAction q C A c Φ := by
  change ∫ e, finePairTimeFieldValue e u * finePairTimeFieldValue e v *
    responseMatrixAction q C (fun i j => e.1 * A i j) c Φ
    ∂finePairTimeFieldMeasure d lo hi = _
  simp_rw [responseMatrixAction_scalar_matrix]
  have he e : finePairTimeFieldValue e u * finePairTimeFieldValue e v *
      (e.1 * responseMatrixAction q C A c Φ) =
      e.1 * (finePairTimeFieldValue e u * finePairTimeFieldValue e v) *
        responseMatrixAction q C A c Φ := by ring
  simp_rw [he]
  rw [integral_mul_const, finePairTimeFieldValue_weighted_covariance d lo hi hlo u v hu hv]

theorem pairLaplaceKernel_split (hT0 : 0 ≤ T0) (hN : T0 ≤ N) (r) :
    (∫ T in Icc 0 T0, T * Real.exp (-(T*r))) +
      ∫ T in Icc T0 N, T * Real.exp (-(T*r)) = pairLaplaceKernel N r := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT0, ← intervalIntegral.integral_of_le hN]
  exact intervalIntegral.integral_add_adjacent_intervals
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)

section SignedPacket
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Z]

def finePairResponseAtomBound (q C c) (Φ : (ι → ℝ) → ℝ) :=
  ∑ h : HighResponseMarkIndex ι q,
    |Φ (coefficientReset c (highResponseMarkAtom C q h).2 (highResponseMarkAtom C q h).1)|

theorem finePairResponseAtomBound_le (q C c Φ)
    (h : HighResponseMarkIndex ι q) :
    |Φ (coefficientReset c (highResponseMarkAtom C q h).2 (highResponseMarkAtom C q h).1)| ≤
      finePairResponseAtomBound q C c Φ := Finset.single_le_sum
    (f := fun h =>
      |Φ (coefficientReset c (highResponseMarkAtom C q h).2 (highResponseMarkAtom C q h).1)|)
    (by simp) (Finset.mem_univ h)

theorem ordinaryPairReset_measurable (a b p)
    (ψ : Z → Fin n → ℝ) (hψ : ∀ i, Measurable fun ζ => ψ ζ i)
    (z eps i) :
    Measurable fun ζ => localDensityReset a b 2 z eps p (fun i _ => ψ ζ i) i := by
  unfold localDensityReset
  fun_prop

theorem ordinaryPairReset_atom_abs_le (a b) (ha : 0 < a) (hab : a < b)
    (m D p) (hp : ∀ i, p i ∈ Icc a b)
    (ψ : Fin n → ℝ) (hψ : ∀ i, |ψ i| ≤ 1)
    (e : HighDensityMarkIndex m 2 D) (i) :
    |localDensityReset a b 2 (densityPacketAtom a b m 2 D e).1
      (densityPacketAtom a b m 2 D e).2 p (fun i _ => ψ i) i| ≤ b := by
  have hz := densityPacketAtom_mem a b hab.le m 2 D e
  have hh := localDensityReset_mem_interval a b ha hab 2 (by omega) _ hz.1 _ hz.2 p
    (fun i _ => ψ i) i
    (hp i) (by grind)
  grind

theorem ordinaryPairPacket_pair_action (σ) [IsFiniteMeasure σ]
    (a b) (ha : 0 < a) (hab : a < b) (m D q) (hm : 2 ≤ m) (hD : 2 ≤ D)
    (C A) (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ) (c p) (hp : ∀ i, p i ∈ Icc a b) (ψ : Z → Fin 2 → ℝ)
    (hmψ : ∀ i, Measurable fun ζ => ψ ζ i) (hbψ : ∀ ζ i, |ψ ζ i| ≤ 1)
    (Φ : (ι → ℝ) → ℝ) :
    ∫ᵛ e, highPacketObservable a b m 2 D q C c
      (fun ζ z eps => ∏ i, localDensityReset a b 2 z eps p (fun i _ => ψ ζ i) i) Φ e
      ∂<•highPacketSignedMeasure σ a b m 2 D q C A =
      p 0 * p 1 * ∫ ζ, ψ ζ 0 * ψ ζ 1 * responseMatrixAction q C (A ζ) c Φ ∂σ := by
  rw [highPacketSignedMeasure_factor_integral σ a b m 2 D q C A hA hcost c _
    (fun z eps => Finset.measurable_fun_prod _ fun i _ => ordinaryPairReset_measurable a b p ψ hmψ z eps i)
    _ (by positivity)
    (fun ζ e => finite_density_product_abs_bound _ b (by linarith)
      (ordinaryPairReset_atom_abs_le a b ha hab m D p hp _ (hbψ ζ) e))
    Φ _ (finePairResponseAtomBound_le q C c Φ)]
  unfold highSeparatedPacketAction
  have ordinaryPairDensity_action (p ψ : Fin 2 → ℝ) : densityPacketAction a b m 2 D (fun z eps =>
    ∏ i, localDensityReset a b 2 z eps p (fun i _ => ψ i) i) =
    p 0 * p 1 * ψ 0 * ψ 1 := by
    have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
      rfl
    simpa [hpow, (by
      classical
      let e : Fin 2 ≃ Finset.univ :=
        (Equiv.subtypeUnivEquiv (by simp)).symm
      rw [densitySeparatedSym_eq_permutation_average 2 _ Finset.univ e]
      simp [e]
      simp [Fintype.card_perm] : densitySeparatedSym 2 (fun i _ => ψ i) Finset.univ = ψ 0 * ψ 1), mul_assoc] using density_packet_product_count_selector Finset.univ
      a b ha hab m 2 D (by omega) (by omega) (by simp_all)
      (by simp_all) p fun i _ => ψ i
  simp_rw [densityPacketAction_mul_right, ordinaryPairDensity_action]
  have he ζ : p 0 * p 1 * ψ ζ 0 * ψ ζ 1 * responseMatrixAction q C (A ζ) c Φ =
      p 0 * p 1 * (ψ ζ 0 * ψ ζ 1 * responseMatrixAction q C (A ζ) c Φ) := by ring
  simp_rw [he]
  exact integral_const_mul _ _

theorem ordinaryPairPacket_small_count (hn : n < 2)
    (σ) [IsFiniteMeasure σ] (a b) (ha : 0 < a) (hab : a < b)
    (m D q) (hD : 1 ≤ D) (C A) (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ) (c p) (hp : ∀ i, p i ∈ Icc a b) (ψ : Z → Fin n → ℝ)
    (hmψ : ∀ i, Measurable fun ζ => ψ ζ i) (hbψ : ∀ ζ i, |ψ ζ i| ≤ 1)
    (Φ : (ι → ℝ) → ℝ) :
    ∫ᵛ e, highPacketObservable a b m 2 D q C c
      (fun ζ z eps => ∏ i, localDensityReset a b 2 z eps p (fun i _ => ψ ζ i) i) Φ e
      ∂<•highPacketSignedMeasure σ a b m 2 D q C A = 0 := by
  rw [highPacketSignedMeasure_factor_integral σ a b m 2 D q C A hA hcost c _
    (fun z eps => Finset.measurable_fun_prod _ fun i _ => ordinaryPairReset_measurable a b p ψ hmψ z eps i)
    _ (pow_nonneg (by linarith) n)
    (fun ζ e => finite_density_product_abs_bound _ b (by linarith)
      (ordinaryPairReset_atom_abs_le a b ha hab m D p hp _ (hbψ ζ) e))
    Φ _ (finePairResponseAtomBound_le q C c Φ)]
  unfold highSeparatedPacketAction
  simp_rw [densityPacketAction_mul_right, ordinaryPairDensity_action_small_count hn a b ha hab m D hD,
    zero_mul]
  simp

end SignedPacket

theorem responseMatrixAction_matrix_add [Fintype ι] [DecidableEq ι]
    (q C A B c) (Φ : (ι → ℝ) → ℝ) :
    responseMatrixAction q C (fun i j => A i j + B i j) c Φ =
      responseMatrixAction q C A c Φ + responseMatrixAction q C B c Φ := by
  simp [responseMatrixAction_entry_sum, add_mul, Finset.sum_add_distrib]

section ActualRows
variable {d F : ℕ} [NeZero d]

def finePairUnitFirstAction (ad bd D q C)
    (p : Fin n → ℝ) (c Φ) :=
  ∫ᵛ e, highPacketObservable ad bd D 2 D q C c
    (fun _ z eps => ∏ i, localDensityReset ad bd 2 z eps p (fun _ _ => 1) i) Φ e
    ∂<•highPacketSignedMeasure (Measure.dirac ()) ad bd D 2 D q C fun _ => finePairUnitMatrix d F

def finePairCoarseFirstAction (ad bd T0 D q C)
    (U : Fin n → Covariate d) (p c Φ) :=
  ∫ᵛ e, highPacketObservable ad bd D 2 D q C c
    (fun ζ z eps => ∏ i, localDensityReset ad bd 2 z eps p
      (fun i _ => finePairTimeFieldValue ζ (U i)) i) Φ e
    ∂<•highPacketSignedMeasure (finePairTimeFieldMeasure d 0 T0) ad bd D 2 D q C
      (finePairTimeMatrix d (finePairDistanceMatrix d F))

def finePairFineFirstAction (ad bd T0 N M q C)
    (U : Fin n → Covariate d) (p c Φ) :=
  ∫ᵛ e, finePairPacketObservable ad bd M q C c
    (fun ζ z eps => ∏ i, finePairDensityReset ad bd z eps p
      (fun i => finePairTimeFieldValue ζ (U i)) i) Φ e
    ∂<•finePairPacketSignedMeasure (finePairTimeFieldMeasure d T0 N) ad bd M q C
      (finePairTimeMatrix d (finePairDistanceMatrix d F))

def finePairThreeRowFirstAction (ad bd T0 N D M q C U) (p : Fin n → ℝ) (c)
    (Φ : (HighFrameIndex d F → ℝ) → ℝ) :=
  finePairUnitFirstAction ad bd D q C p c Φ + finePairCoarseFirstAction ad bd T0 D q C U p c Φ +
    finePairFineFirstAction ad bd T0 N M q C U p c Φ

theorem finePairThreeRow_count_two_numerator (hF : 3 ≤ F)
    (ad bd T0 N) (ha : 0 < ad) (hab : ad < bd) (hT0 : 0 ≤ T0) (hN : T0 ≤ N)
    (D M q) (hD : 2 ≤ D) (hM : 2 ≤ M) (hq : 2 ≤ q)
    (C a V η) (hC : C ≠ 0)
    (U) (hU : ∀ i, U i ∈ hyperplaneCube d)
    (p) (hp : ∀ i, p i ∈ Icc ad bd) (g w)
    (c : HighFrameIndex d F → ℝ) (y : Fin 2 → Fin 3) :
    finePairThreeRowFirstAction ad bd T0 N D M q C U p c
      (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y) -
      η^2 * (p 0 * p 1) * ∑ i, w i^2 *
        highResponseVarianceTerm a V η g w (fun i => highFrameFeature (U i)) c y i =
      η^2 * w 0 * w 1 * p 0 * p 1 *
        ((1 + N * exactEuclideanDistance (U 0) (U 1)) *
          Real.exp (-(N * exactEuclideanDistance (U 0) (U 1)))) *
        ternaryMeanDerivative a (coefficientRegression η g w (fun i => highFrameFeature (U i)) c 0) (y 0) *
        ternaryMeanDerivative a (coefficientRegression η g w (fun i => highFrameFeature (U i)) c 1) (y 1) := by
  have finePairThreeRowFirstAction_pair (Φ) : finePairThreeRowFirstAction ad bd T0 N D M q C U p c Φ = p 0 * p 1 *
    responseMatrixAction q C
      (finePairCombinedMatrix d F (pairLaplaceKernel N (exactEuclideanDistance (U 0) (U 1)))) c Φ := by
    rw [finePairThreeRowFirstAction, (by
      rw [finePairUnitFirstAction, ordinaryPairPacket_pair_action _ ad bd ha hab D D q hD hD C
        (fun _ => finePairUnitMatrix d F) (by fun_prop)
        (integrable_const _) c p hp _ (by fun_prop) (by simp)]
      simp : finePairUnitFirstAction ad bd D q C p c Φ =
      p 0 * p 1 * responseMatrixAction q C (finePairUnitMatrix d F) c Φ),
      (by
        rw [finePairCoarseFirstAction, ordinaryPairPacket_pair_action _ ad bd ha hab D D q hD hD C
          _ (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 T0 _)
          c p hp (fun ζ i => finePairTimeFieldValue ζ _)
          (fun i => (boundedHyperplaneFieldValue_section_measurable d (U i)).comp measurable_snd)
          fun ζ i => (finePairTimeFieldValue_abs ζ _).le, finePairTime_response_integral d 0 T0 (le_refl 0) _ _ (hU 0) (hU 1)] : finePairCoarseFirstAction ad bd T0 D q C U p c Φ = p 0 * p 1 *
        ((∫ T in Icc 0 T0, T * Real.exp (-T * euclideanNorm fun r => U 0 r - U 1 r)) *
          responseMatrixAction q C (finePairDistanceMatrix d F) c Φ)),
      (by
        unfold finePairFineFirstAction
        simp only [Fin.prod_univ_two]
        rw [finePairPacketSignedMeasure_pair_action _ ad bd ha hab M q hM C
          _ (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T0 N _)
          c p hp (fun ζ i => finePairTimeFieldValue ζ _)
          (fun i => (boundedHyperplaneFieldValue_section_measurable d (U i)).comp measurable_snd)
          (fun ζ i => (finePairTimeFieldValue_abs ζ _).le) 0 1
          Φ _ (finePairResponseAtomBound_le q C c Φ), finePairTime_response_integral d T0 N hT0 _ _ (hU 0) (hU 1)] : finePairFineFirstAction ad bd T0 N M q C U p c Φ = p 0 * p 1 *
        ((∫ T in Icc T0 N, T * Real.exp (-T * euclideanNorm fun r => U 0 r - U 1 r)) *
          responseMatrixAction q C (finePairDistanceMatrix d F) c Φ))]
    change _ = p 0 * p 1 * responseMatrixAction q C
      (fun i j => finePairUnitMatrix d F i j +
        pairLaplaceKernel N _ * finePairDistanceMatrix d F i j) c Φ
    rw [responseMatrixAction_matrix_add, responseMatrixAction_scalar_matrix, exactEuclideanDistance_eq_euclideanNorm]
    grind [pairLaplaceKernel_split]
  rw [finePairThreeRowFirstAction_pair,
    finePairResponseCountTwo_numerator hF q hq C a V η _ hC U p g w c y]
  have hr : 0 ≤ exactEuclideanDistance (U 0) (U 1) := Real.sqrt_nonneg _
  have hsq : exactEuclideanDistance _ _^2 = spatialSquaredDistance (U 0) (U 1) :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have pairLaplaceKernel_defect (r) (hr : 0 ≤ r) : 1 - r^2 * pairLaplaceKernel N r = (1+N*r) * Real.exp (-(N*r)) := by
    by_cases hr0 : r = 0
    · simp_all
    grind [pairLaplaceKernel_formula]
  rw [← hsq, mul_comm (pairLaplaceKernel _ _), pairLaplaceKernel_defect _ hr]

theorem fineModulation_moment_zero :
    ∑ i : Fin 3, fineModulationWeight i * fineModulationNode i ^ 0 = 0 := by
  rw [fineModulation_eval fun z => z ^ 0]
  norm_num

theorem finePairThreeRowFirstAction_small_count (hn : n < 2)
    (ad bd T0 N) (ha : 0 < ad) (hab : ad < bd) (D M q) (hD : 1 ≤ D)
    (C U) (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc ad bd)
    (c) (Φ : (HighFrameIndex d F → ℝ) → ℝ) :
    finePairThreeRowFirstAction ad bd T0 N D M q C U p c Φ = 0 := by
  have hunit : finePairUnitFirstAction ad bd D q C p c Φ = 0 := ordinaryPairPacket_small_count hn _ ad bd ha hab D D q hD C
      _ (by fun_prop) (integrable_const _) c p hp
      _ (by fun_prop) (by simp) Φ
  have hcoarse : finePairCoarseFirstAction ad bd T0 D q C U p c Φ = 0 := ordinaryPairPacket_small_count hn _ ad bd ha hab D D q hD C _
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d 0 T0 _) c p hp
      _
      (fun i => (boundedHyperplaneFieldValue_section_measurable d _).comp measurable_snd)
      (fun ζ i => (finePairTimeFieldValue_abs ζ _).le) Φ
  have finePairPacket_small_count (A) (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) (finePairTimeFieldMeasure d T0 N)) (ψ : (ℝ × FinePairFieldMark d) → Fin n → ℝ) (hmψ : ∀ i, Measurable fun ζ => ψ ζ i) (hbψ : ∀ ζ i, |ψ ζ i| ≤ 1) : ∫ᵛ e, finePairPacketObservable ad bd M q C c
    (fun ζ z eps => ∏ i, finePairDensityReset ad bd z eps p (ψ ζ) i) Φ e
    ∂<•finePairPacketSignedMeasure (finePairTimeFieldMeasure d T0 N) ad bd M q C A = 0 := by
    have hm z eps i :
        Measurable fun ζ => finePairDensityReset ad bd z eps p (ψ ζ) i := by
      unfold finePairDensityReset
      fun_prop
    rw [finePairPacketSignedMeasure_factor_integral (finePairTimeFieldMeasure d T0 N) ad bd M q C A hA hcost c _
      (by fun_prop)
      _ (pow_nonneg (by linarith) n) (fun ζ e => finite_density_product_abs_bound _ bd (by linarith)
        (fun i => finePairFieldReset_abs_le ad bd ha hab M p hp ψ hbψ (ζ,e) i))
      Φ _ (finePairResponseAtomBound_le q C c Φ)]
    have finePairDensity_action_small_count (p ψ : Fin n → ℝ) : ∫ᵛ e, ∏ i, finePairDensityReset ad bd e.1 e.2 p ψ i
      ∂<•finePairDensitySignedRule ad bd M = 0 := by
      rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
      · have finePairDensitySignedRule_mass_zero : ∫ᵛ _e, (1 : ℝ) ∂<•finePairDensitySignedRule ad bd M = 0 := by
          rw [finePairDensitySignedRule_integral ad bd M fun _ _ => 1]
          have hw : ∑ i : Fin 3, fineModulationWeight i = 0 := by
            grind [fineModulation_moment_zero]
          simp_all
        exact finePairDensitySignedRule_mass_zero
      · simpa using
          finePairDensitySignedRule_linear_zero ad bd M p ψ _
    simp_rw [finePairDensity_action_small_count, zero_mul]
    simp
  have hfine : finePairFineFirstAction ad bd T0 N M q C U p c Φ = 0 := finePairPacket_small_count _
      (finePairTimeMatrix_measurable d _) (finePairTimeMatrix_cost_integrable d T0 N _)
      _
      (fun i => (boundedHyperplaneFieldValue_section_measurable d _).comp measurable_snd)
      (fun ζ i => (finePairTimeFieldValue_abs ζ _).le)
  grind [finePairThreeRowFirstAction]

end ActualRows

section
attribute [local instance] Classical.propDecidable
section
open Function MvPolynomial
open scoped ContDiff
def highFrameMonomial (γ : HighFrameIndex d D) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.monomial (polynomialBoxExponent γ.val) 1

theorem highPeriodizedFrame_evaluation (d k D j)
    (c : HighFrameIndex d D → ℝ) (x) :
    highPeriodizedChart d k j (highFrameProfile (highFramePolynomial c)) x =
      ∑ γ, c γ * highPeriodizedChart d k j (highFrameProfile (highFrameMonomial γ)) x := by
  have hfinite γ : HasFiniteSupport fun z : Fin d → ℤ =>
      c γ * if ∀ r, z r = j r then
        highFrameProfile (highFrameMonomial γ) fun r => k * x r - z r else 0 := by
    apply HasFiniteSupport.mul_right _
    exact (highPeriodizedChart_locallyFinite d k j _
      (highFrameProfile_zero_of_window_zero _)).point_finite x
  unfold highPeriodizedChart
  calc
    _ = _ := by
      have highFrameProfile_evaluation (x) : highFrameProfile (highFramePolynomial c) x =
        ∑ γ, c γ * highFrameProfile (highFrameMonomial γ) x := by
        unfold highFrameProfile
        rw [(by
          classical
          rw [frameScaledPolynomial_eval]
          simp only [highFramePolynomial, map_sum, MvPolynomial.eval_monomial,
            highFrameFeature]
          simp : MvPolynomial.eval x (frameScaledPolynomial (highFramePolynomial c)) =
          ∑ γ, c γ * highFrameFeature x γ), Finset.mul_sum]
        congr with γ hγ
        have hm : MvPolynomial.eval x (frameScaledPolynomial (highFrameMonomial γ)) =
            highFrameFeature x γ := by
          rw [frameScaledPolynomial_eval]
          unfold highFrameMonomial highFrameFeature
          rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
          rfl
        grind
      simp [highFrameProfile_evaluation]
    _ = ∑ γ : HighFrameIndex d D, ∑ᶠ z : Fin d → ℤ,
        c γ * if ∀ r, z r = j r then
          highFrameProfile (highFrameMonomial γ) fun r => k * x r - z r else 0 :=
      (sum_finsum_comm Finset.univ _ (by tauto)).symm
    _ = _ := by simp_rw [← mul_finsum]

theorem highFrameField_joint_measurable [MeasurableSpace Ω]
    (d k D) [NeZero k] (η)
    (c : Ω → HighWindowLabels d k → HighFrameIndex d D → ℝ) (hc : Measurable c) :
    Measurable fun ωx : Ω × Covariate d =>
      highFrameField d k η (fun j => highFramePolynomial (c ωx.1 j)) ωx.2 := by
  have highFrameField_finite_evaluation (c : HighWindowLabels d k → HighFrameIndex d D → ℝ) (x) : highFrameField d k η (fun j => highFramePolynomial (c j)) x =
    η * ∑ j, ∑ γ, c j γ * highPeriodizedChart d k j (highFrameProfile (highFrameMonomial γ)) x := by
    unfold highFrameField
    simp_rw [highPeriodizedFrame_evaluation]
  simp_rw [highFrameField_finite_evaluation]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro j hj
  apply Finset.measurable_sum
  intro γ hγ
  have hcoef : Measurable fun ωx : Ω × Covariate d => c ωx.1 j γ :=
    by fun_prop
  exact hcoef.mul ((highPeriodizedChart_contDiff d k j _ (highFrameProfile_contDiff _)
      (highFrameProfile_zero_of_window_zero (highFrameMonomial γ))).continuous.measurable.comp
        measurable_snd)
end

section
open Function MvPolynomial
/-- The nearest representative of the residue j in the scaled coordinate. -/
def highChartLift (k) (j : ZMod k) (x : ℝ) :=
  j.val + k * Int.floor (x - j.val / k + 1 / 2)

theorem highChartLift_residue (k) [NeZero k] (j x) :
    highChartLift k j x = j := by
  simp [highChartLift]

def highRawChartCoordinate (k j x) :=
  k * x - highChartLift k j x

def highLocalCoordinate (k j x) :=
  if |highRawChartCoordinate k j x| ≤ 1 then highRawChartCoordinate k j x else 0

def highLocalCoordinates (d k) (j : HighWindowLabels d k) (x : Covariate d) : Covariate d :=
  fun r => highLocalCoordinate k (j r) (x r)

theorem highRawChartCoordinate_measurable (k j) :
    Measurable (highRawChartCoordinate k j) := (measurable_const.mul measurable_id).sub
    ((measurable_of_countable _).comp ((by
      unfold highChartLift
      fun_prop)))

theorem highLocalCoordinate_abs_le_one (k j x) :
    |highLocalCoordinate k j x| ≤ 1 := by
  grind [highLocalCoordinate]

theorem highLocalCoordinates_measurable (d k j) :
    Measurable (highLocalCoordinates d k j) := by
  apply measurable_pi_iff.mpr
  intro r
  have highLocalCoordinate_measurable (j) : Measurable (highLocalCoordinate k j) := by
    apply Measurable.ite
    · exact measurableSet_le (highRawChartCoordinate_measurable k j).abs measurable_const
    · exact highRawChartCoordinate_measurable k j
    fun_prop
  exact (highLocalCoordinate_measurable _).comp (measurable_pi_apply r)

theorem highLocalCoordinates_abs_le_one (d k j x r) : |highLocalCoordinates d k j x r| ≤ 1 :=
  highLocalCoordinate_abs_le_one k (j r) (x r)

def highRawChartCoordinates (d k) (j : HighWindowLabels d k) (x : Covariate d) : Covariate d :=
  fun r => highRawChartCoordinate k (j r) (x r)

/-- Every point inside the source patch selects the unique nearby lift. -/
theorem highChartLift_eq_of_close (k) [NeZero k] (hk : 4 ≤ k)
    (j x) (z : ℤ) (hz : (z : ZMod k) = j)
    (hclose : |(k : ℝ) * x - z| < 1) : highChartLift k j x = z := by
  have hk4 : (4 : ℝ) ≤ k := by simp_all
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_iff k z j).mp hz
  have htR : z = j.val + (k : ℝ) * t := by simp_all
  have harg : k * (x - j.val / k + 1/2) =
      k * x - j.val + k/2 := by field_simp
  have hbounds := abs_lt.mp hclose
  have hf : Int.floor (x - j.val / k + 1/2) = t := by
    apply Int.floor_eq_iff.mpr
    constructor
    all_goals nlinarith
  grind [highChartLift]

theorem highPeriodizedChart_eq_chart_lift (d k) [NeZero k] (hk : 4 ≤ k)
    (j G)
    (hG0 : ∀ u, highWindowTensor d u = 0 → G u = 0) (x) :
    highPeriodizedChart d k j G x = G (highRawChartCoordinates d k j x) := by
  unfold highPeriodizedChart
  rw [finsum_eq_single _ fun r => highChartLift k (j r) _]
  · simp [highChartLift_residue]
    rfl
  · intro z hz
    by_cases hres : ∀ r, z r = j r
    · simp [ite_eq_left hres]
      by_contra hG
      have hprof : highWindowTensor d (fun r => k * x r - z r) ≠ 0 :=
        by tauto
      apply hz
      funext r
      have hclose : |k * x r - z r| < 1 := by
        have hpclose : |k * x r - z r| < 3/4 := by
          by_contra hp
          exact (fun hp => hprof (Finset.prod_eq_zero (Finset.mem_univ r) hp)) (highWindowProfile_eq_zero _ (not_lt.mp hp))
        linarith
      grind [highChartLift_eq_of_close]
    grind

theorem highLocalCoordinates_eq_raw_of_active (d k) [NeZero k] (hk : 4 ≤ k)
    (j x) (hw : highPeriodicTensor d k j x ≠ 0) :
    highLocalCoordinates d k j x = highRawChartCoordinates d k j x := by
  funext r
  exact if_pos (by
    have h : |highRawChartCoordinates d k j x r| < 3/4 := by
      rw [(by
        unfold highPeriodicTensor highWindowTensor highRawChartCoordinates highRawChartCoordinate
        have highPeriodicWindow_eq_chart_lift (j x) : highPeriodicWindow k j x = highWindowProfile (k * x - highChartLift k j x) := by
          unfold highPeriodicWindow
          rw [finsum_eq_single _ (highChartLift k j x)]
          · simp [highChartLift_residue]
          · intro z hz
            by_cases hj : z = j
            · simp [ite_eq_left hj]
              by_contra hp
              have hclose : |k * x - z| < 1 := by
                have hc : |k * x - z| < 3/4 := by
                  by_contra h
                  exact hp (highWindowProfile_eq_zero _ (not_lt.mp h))
                linarith
              grind [highChartLift_eq_of_close]
            grind
        simp_rw [highPeriodicWindow_eq_chart_lift] : highPeriodicTensor d k j x = highWindowTensor d (highRawChartCoordinates d k j x))] at hw
      by_contra h
      exact (fun hp => hw (Finset.prod_eq_zero (Finset.mem_univ r) hp)) (highWindowProfile_eq_zero _ (not_lt.mp h))
    change |highRawChartCoordinate k _ _| < 3/4 at h
    linarith)

def highLocalFrameFeature (k j x) (γ : HighFrameIndex d D) :=
  highFrameFeature (highLocalCoordinates d k j x) γ

theorem highLocalFrameFeature_measurable (k j) (γ : HighFrameIndex d D) :
    Measurable fun x => highLocalFrameFeature k j x γ := by
  unfold highLocalFrameFeature highFrameFeature
  apply Finset.measurable_fun_prod
  intro r _
  exact (((measurable_pi_apply r).comp (highLocalCoordinates_measurable d k j)).div_const 8).pow_const _

theorem highFrameMonomial_scaled_eval (γ : HighFrameIndex d D) (u : Covariate d) :
    MvPolynomial.eval u (frameScaledPolynomial (highFrameMonomial γ)) = highFrameFeature u γ := by
  rw [frameScaledPolynomial_eval]
  unfold highFrameMonomial highFrameFeature
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

theorem highPeriodicWindow_eq_chart_lift (k) [NeZero k] (hk : 4 ≤ k)
    (j x) :
    highPeriodicWindow k j x = highWindowProfile (k * x - highChartLift k j x) := by
  unfold highPeriodicWindow
  rw [finsum_eq_single _ (highChartLift k j x)]
  · simp [highChartLift_residue]
  · intro z hz
    by_cases hj : z = j
    · simp [ite_eq_left hj]
      by_contra hp
      have hclose : |k * x - z| < 1 := by
        have hc : |k * x - z| < 3/4 := by
          by_contra h
          exact hp (highWindowProfile_eq_zero _ (not_lt.mp h))
        linarith
      grind [highChartLift_eq_of_close]
    grind

theorem highPeriodicTensor_eq_chart_lift (d k) [NeZero k] (hk : 4 ≤ k)
    (j x) :
    highPeriodicTensor d k j x = highWindowTensor d (highRawChartCoordinates d k j x) := by
  unfold highPeriodicTensor highWindowTensor highRawChartCoordinates highRawChartCoordinate
  simp_rw [highPeriodicWindow_eq_chart_lift k hk]

/-- The true periodized monomial chart equals its actual window times the
bounded Borel local monomial feature, including window zeros. -/
theorem highPeriodizedFrameMonomial_local_feature (k) [NeZero k]
    (hk : 4 ≤ k) (j x) (γ : HighFrameIndex d D) :
    highPeriodizedChart d k j (highFrameProfile (highFrameMonomial γ)) x =
      highPeriodicTensor d k j x * highLocalFrameFeature k j x γ := by
  grind [highPeriodizedChart_eq_chart_lift, highFrameProfile, highFrameMonomial_scaled_eval, highPeriodicTensor_eq_chart_lift, highLocalFrameFeature, highLocalCoordinates_eq_raw_of_active]

theorem highPeriodizedFrame_local_feature (k) [NeZero k]
    (hk : 4 ≤ k) (j x)
    (c : HighFrameIndex d D → ℝ) :
    highPeriodizedChart d k j (highFrameProfile (highFramePolynomial c)) x =
      highPeriodicTensor d k j x * ∑ γ, highLocalFrameFeature k j x γ * c γ := by
  rw [highPeriodizedFrame_evaluation, Finset.mul_sum]
  grind [highPeriodizedFrameMonomial_local_feature]

/-- The actual regression field with one window coefficient block removed. -/
def highLocalFieldWithout (d k D) [NeZero k] (η)
    (c : HighWindowLabels d k → HighFrameIndex d D → ℝ) (j x) :=
  η * ∑ l ∈ Finset.univ.erase j,
    highPeriodizedChart d k l (highFrameProfile (highFramePolynomial (c l))) x

theorem highFrameField_local_decomposition (d k D) [NeZero k] (hk : 4 ≤ k)
    (η c j x) :
    highFrameField d k η (fun l => highFramePolynomial (c l)) x =
      highLocalFieldWithout d k D η c j x + η * highPeriodicTensor d k j x *
        ∑ γ, highLocalFrameFeature k j x γ * c j γ := by
  have hs := Finset.sum_erase_add _
    (fun l => highPeriodizedChart d k l (highFrameProfile (highFramePolynomial (c l))) x)
    (Finset.mem_univ j)
  grind [highPeriodizedFrame_local_feature, highFrameField, highLocalFieldWithout]

/-- The source's local coefficient regression representation is a theorem
about the actual periodic field, not an additional model premise. -/
theorem highFrameField_coefficientRegression (d k D n) [NeZero k] (hk : 4 ≤ k)
    (η c j) (x : Fin n → Covariate d) :
    coefficientRegression η (fun i => highLocalFieldWithout d k D η c j (x i))
      (fun i => highPeriodicTensor d k j (x i))
      (fun i => highLocalFrameFeature k j (x i)) (c j) =
      fun i => highFrameField d k η (fun l => highFramePolynomial (c l)) (x i) := by
  funext i
  exact (highFrameField_local_decomposition d k D hk η c j _).symm

theorem highLocalFieldWithout_continuous (d k D) [NeZero k] (η c j) :
    Continuous (highLocalFieldWithout d k D η c j) := by
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro l _
  exact (highPeriodizedChart_contDiff d k l _
    (highFrameProfile_contDiff _)
    (highFrameProfile_zero_of_window_zero _)).continuous

theorem highLocalFrameFeature_ball_abs_le_one (k j x C) (hC : 1 ≤ C)
    (c : HighFrameIndex d D → ℝ) (hc : ∑ γ, |c γ| ≤ C⁻¹) :
    |∑ γ, highLocalFrameFeature k j x γ * c γ| ≤ 1 := by
  apply ((by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro γ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ((by
      unfold highLocalFrameFeature highFrameFeature
      rw [Finset.abs_prod]
      apply Finset.prod_le_one₀
      · simp
      · intro r _
        rw [abs_pow]
        apply pow_le_one₀ (abs_nonneg _)
        grind [highLocalCoordinates_abs_le_one]))
      (by simp)).trans_eq (one_mul _) : |∑ γ, highLocalFrameFeature k j x γ * c γ| ≤ ∑ γ, |c γ|)).trans
  exact hc.trans ((inv_le_one₀ (by positivity)).mpr hC)
end

end

theorem highFrameProfile_abs_le_one (C) (hC : 1 ≤ C)
    (x) (hx : ∀ i, |x i| ≤ 2) (v : HighFrameIndex d F → ℝ)
    (hv : ∑ γ, |v γ| ≤ C⁻¹) :
    |∑ γ, highFrameFeature x γ * v γ| ≤ 1 :=
  ((by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro γ _
    simpa using (mul_le_mul_of_nonneg_right ((by
      unfold highFrameFeature
      rw [Finset.abs_prod]
      apply Finset.prod_le_one₀
      · simp
      · intro i _
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (by
          grind))) (abs_nonneg _)).trans_eq (one_mul _) : |∑ γ, highFrameFeature x γ * v γ| ≤ ∑ γ, |v γ|)).trans (hv.trans (inv_le_one_of_one_le₀ hC))

section
open MvPolynomial
theorem frameCoefficientL1_mul (P Q : MvPolynomial (Fin d) ℝ) :
    frameCoefficientL1 (P * Q) ≤ frameCoefficientL1 P * frameCoefficientL1 Q := by
  classical
  have hP : P = ∑ β : P.support, monomial β.val (P.coeff β.val) := P.as_sum.trans (by simp [monomial])
  have hQ : Q = ∑ β : Q.support, monomial β.val (Q.coeff β.val) := Q.as_sum.trans (by simp [monomial])
  have hprod : P * Q = ∑ β : P.support × Q.support,
      monomial (β.1.val + β.2.val) (P.coeff β.1.val * Q.coeff β.2.val) := by
    calc
      _ = (∑ β : P.support, monomial β.val (P.coeff β.val)) *
          ∑ β : Q.support, monomial β.val (Q.coeff β.val) := by grind
      _ = _ := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
        rw [Fintype.sum_prod_type]
  rw [hprod]
  apply (frameCoefficientL1_sum_monomial_le _ _).trans_eq
  simp_rw [Fintype.sum_prod_type, abs_mul]
  calc
    _ = ∑ β : P.support, |P.coeff β.val| * frameCoefficientL1 Q := by
      congr! with β
      rw [← Finset.mul_sum Finset.univ
        _ _, Finset.sum_coe_sort Q.support fun γ => |Q.coeff γ|]
      rfl
    _ = _ := by
      rw [← Finset.sum_mul Finset.univ
        _ _, Finset.sum_coe_sort P.support fun β => |P.coeff β|]
      rfl

theorem frameCoefficientL1_one :
    frameCoefficientL1 (1 : MvPolynomial (Fin d) ℝ) = 1 := by
  classical
  simp [frameCoefficientL1]

theorem frameCoefficientL1_prod (s)
    (P : I → MvPolynomial (Fin d) ℝ) :
    frameCoefficientL1 (∏ i ∈ s, P i) ≤ ∏ i ∈ s, frameCoefficientL1 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frameCoefficientL1_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (frameCoefficientL1_mul _ _).trans
      (mul_le_mul_of_nonneg_left ih (frameCoefficientL1_nonneg _))

theorem frameCoefficientL1_coeff_sum_le (P)
    (s : Finset (Fin d →₀ ℕ)) :
    ∑ β ∈ s, |P.coeff β| ≤ frameCoefficientL1 P := by
  classical
  exact Eq.trans_le (by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      grind) (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (by simp))

theorem highFrameCoefficients_sum_abs_le (P) :
    ∑ γ : HighFrameIndex d D, |highFrameCoefficients P γ| ≤ frameCoefficientL1 P := by
  classical
  let e : HighFrameIndex d D → Fin d →₀ ℕ := fun γ => polynomialBoxExponent γ.val
  have he : Function.Injective e := fun γ δ h => Subtype.ext (polynomial_box_exponent_injective h)
  exact Eq.trans_le (by
      rw [Finset.sum_image]
      · rfl
      tauto) (frameCoefficientL1_coeff_sum_le _ _)
end

section
open MvPolynomial
def spatialAffineExponent (z : Fin d × Bool) :=
  if z.2 then 0 else Finsupp.single z.1 1

def spatialAffineCoefficient (x y : Covariate d) (z : Fin d × Bool) :=
  if z.2 then (y z.1 - x z.1) * y z.1 else -8 * (y z.1 - x z.1)

/-- The actual affine coefficient norm vanishes at a collision and is
controlled by squared spatial distance everywhere. -/
theorem spatial_cardinal_affine_coefficient_l1_square_le (x y : Covariate d)
    (hy : ∀ r, |y r| ≤ 2) :
    frameCoefficientL1 (spatialCardinalAffine x y) ^ 2 ≤ 100 * d * spatialSquaredDistance x y := by
  have hs := (sq_le_sq₀ (frameCoefficientL1_nonneg _) (by positivity)).mpr ((by
    rw [(by
      classical
      rw [Fintype.sum_prod_type]
      unfold spatialCardinalAffine
      congr! with r hr
      rw [Fintype.sum_bool]
      simp only [spatialAffineExponent, spatialAffineCoefficient, Bool.false_eq_true, ite_false, ite_true]
      rw [← MvPolynomial.C_apply, ← MvPolynomial.C_mul_X_eq_monomial]
      grind : spatialCardinalAffine x y =
      ∑ z : Fin d × Bool, MvPolynomial.monomial (spatialAffineExponent z) (spatialAffineCoefficient x y z))]
    apply (frameCoefficientL1_sum_monomial_le _ _).trans
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    gcongr with r hr
    simp [spatialAffineCoefficient]
    norm_num
    have h := mul_le_mul_of_nonneg_left (hy r) (abs_nonneg (y r - x r))
    linarith : frameCoefficientL1 (spatialCardinalAffine x y) ≤ 10 * ∑ r, |y r - x r|))
  have hsum := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun r => |y r - x r|)
  simp at hsum
  grind [spatialSquaredDistance]

def spatialMatrixL1 (A : HighFrameIndex d D → HighFrameIndex d D → ℝ) :=
  ∑ β, ∑ β', |A β β'|

theorem spatial_matrix_l1_nonnegative (A : HighFrameIndex d D → HighFrameIndex d D → ℝ) :
    0 ≤ spatialMatrixL1 A := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem spatial_cardinal_scale_nonnegative (i lam)
    (U : Fin n → Covariate d) (t) (ht : t ∈ Ici 0) :
    0 ≤ spatialCardinalScale lam (spatialScaleExtend i t) U i := by
  rw [spatial_cardinal_scale_product]
  exact Finset.prod_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (ht j) (sq_nonneg _)) (by positivity)

end

def anchoredPatchConfiguration (i : Fin n) (x : Covariate d)
    (Y : SpatialScaleIndex i → Covariate d) : Fin n → Covariate d :=
  fun j => if h : j ≠ i then Y ⟨j, h⟩ else x

def spatialPatchDesignMeasure (i : Fin n) (d) :
    Measure (SpatialScaleIndex i → Covariate d) :=
  Measure.pi fun _ => volume.restrict (spatialPatchBox d)

instance spatialPatchCube_finite (d : ℕ) :
    IsFiniteMeasure ((volume : Measure (Covariate d)).restrict (spatialPatchBox d)) := by
  exact isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top

instance spatialPatchDesignMeasure_finite {n : ℕ} (i : Fin n) (d : ℕ) :
    IsFiniteMeasure (spatialPatchDesignMeasure i d) := by
  unfold spatialPatchDesignMeasure
  infer_instance

def anchoredCardinalScaleWeight (i : Fin n) (lam x t) (Y : SpatialScaleIndex i → Covariate d) :=
  spatialCardinalWeight lam (spatialScaleExtend i t) (anchoredPatchConfiguration i x Y) i

theorem anchored_configuration_same (i : Fin n) (x)
    (Y : SpatialScaleIndex i → Covariate d) : anchoredPatchConfiguration i x Y i = x := by
  simp [anchoredPatchConfiguration]

theorem anchored_configuration_other (i : Fin n) (x)
    (Y : SpatialScaleIndex i → Covariate d) (j) :
    anchoredPatchConfiguration i x Y j.val = Y j := by
  simp [anchoredPatchConfiguration, j.property]

theorem anchored_cardinal_scale_product (i : Fin n) (lam x t) (Y : SpatialScaleIndex i → Covariate d) :
    anchoredCardinalScaleWeight i lam x t Y =
      ∏ j, spatialUnaryWeight lam (t j) x (Y j) := by
  unfold anchoredCardinalScaleWeight
  rw [spatial_cardinal_weight_scale_product]
  simp_rw [anchored_configuration_same, anchored_configuration_other]

/-- The tail restriction preserves genuine joint integrability. -/
theorem anchored_cardinal_tail_joint_integrable (i : Fin n)
    (hlam : 0 ≤ lam) (T x) :
    Integrable (fun z =>
      anchoredCardinalScaleWeight i lam x z.1 z.2)
      ((volume.restrict (Ici 0 \ spatialScaleDomain i T)).prod (spatialPatchDesignMeasure i d)) := ((by
        have hc : Continuous fun z : SpatialScaleVector i × (SpatialScaleIndex i → Covariate d) =>
          anchoredCardinalScaleWeight i lam x z.1 z.2 := by
          simp_rw [anchored_cardinal_scale_product]
          unfold spatialUnaryWeight spatialSquaredDistance
          fun_prop
        apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
        have anchored_cardinal_scale_integrable (Y : SpatialScaleIndex i → Covariate d) : IntegrableOn (fun t => anchoredCardinalScaleWeight i lam x t Y) (Ici 0) := spatial_cardinal_weight_orthant_integrable i lam hlam _
        exact ⟨Filter.Eventually.of_forall fun Y => anchored_cardinal_scale_integrable Y, (integrable_const _).mono'
          hc.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
          (Filter.Eventually.of_forall fun Y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have he : (fun t => ‖anchoredCardinalScaleWeight i lam x t Y‖) =ᵐ[volume.restrict (Ici 0)]
                fun t => anchoredCardinalScaleWeight i lam x t Y := by
              filter_upwards [spatial_cardinal_weight_orthant_nonnegative i lam (anchoredPatchConfiguration i x Y)] with t ht
              have hnn : 0 ≤ anchoredCardinalScaleWeight i lam x t Y := ht
              simp_all
            rw [integral_congr_ae he]
            exact spatial_cardinal_weight_orthant_integral_le_one i lam hlam _)⟩ : Integrable (fun z =>
        anchoredCardinalScaleWeight i lam x z.1 z.2)
        ((volume.restrict (Ici 0)).prod (spatialPatchDesignMeasure i d)))).mono_measure
    (Measure.prod_mono (Measure.restrict_mono_set _ Set.diff_subset) le_rfl)

def anchoredCardinalDefect (i : Fin n) (lam T x)
    (Y : SpatialScaleIndex i → Covariate d) :=
  1 - integratedCardinalWeight lam T (anchoredPatchConfiguration i x Y) i

theorem anchored_cardinal_defect_mem_unit (i : Fin n) (hlam : 0 ≤ lam)
    (T x) (Y : SpatialScaleIndex i → Covariate d) :
    anchoredCardinalDefect i lam T x Y ∈ Icc 0 1 := by
  have h := integrated_cardinal_weight_mem_unit i lam T hlam (anchoredPatchConfiguration i x Y)
  grind [anchoredCardinalDefect]

/-- The true integrated cardinal defect equals the complementary scale
integral almost everywhere under the actual Lebesgue patch design. -/
theorem anchored_cardinal_defect_ae_eq_tail (hd : 0 < d) (i : Fin n)
     (hlam : 0 < lam) (T x) :
    (fun Y => anchoredCardinalDefect i lam T x Y) =ᵐ[spatialPatchDesignMeasure i d]
      fun Y => ∫ t : SpatialScaleVector i in Ici 0 \ spatialScaleDomain i T,
        anchoredCardinalScaleWeight i lam x t Y := by
  filter_upwards [(by
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    apply ae_all_iff.mpr
    intro j
    exact Measure.ae_eval_ne (fun _ => volume.restrict (spatialPatchBox d)) j x : ∀ᵐ Y ∂spatialPatchDesignMeasure i d, ∀ j, Y j ≠ x)] with Y hY
  exact integrated_cardinal_weight_defect_eq_complement i lam T hlam _ (by
    grind [anchoredPatchConfiguration])

theorem anchored_cardinal_defect_integrable (hd : 0 < d) (i : Fin n)
     (hlam : 0 < lam) (T x) :
    Integrable (anchoredCardinalDefect i lam T x) (spatialPatchDesignMeasure i d) := ((anchored_cardinal_tail_joint_integrable i hlam.le T x).integral_prod_right).congr (anchored_cardinal_defect_ae_eq_tail hd i hlam T x).symm

/-- The actual squared interpolation-bias bound, without a desired bias or
score premise. The only parameters are the dimension, number of points, scale
cutoff and the actual fixed spatial anchor. -/
theorem anchored_cardinal_defect_square_integral_le (hd : 0 < d) (hn : 2 ≤ n)
    (i : Fin n) (x) (hx : x ∈ spatialPatchBox d) (hT : 1 ≤ T) :
    ∫ Y, anchoredCardinalDefect i (spatialInterpolationLambda d) T x Y ^ 2
      ∂spatialPatchDesignMeasure i d ≤
      (16 * spatialUnaryIntegralConstant d) ^ (n - 1) *
        T ^ (-(d : ℝ)) * (1 + Real.log T) ^ (n - 2) := by
  have hlam : 0 < spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
  calc
    _ ≤ _ :=
      integral_mono_ae ((by
        have h := anchored_cardinal_defect_integrable hd i hlam T x
        exact h.mono' (by
          fun_prop) (Filter.Eventually.of_forall fun Y => by
          have hr := anchored_cardinal_defect_mem_unit i hlam.le T x Y
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [hr.1, hr.2])))
        (anchored_cardinal_defect_integrable hd i hlam T x) (Filter.Eventually.of_forall fun Y => by
          have hr := anchored_cardinal_defect_mem_unit i hlam.le T x Y
          nlinarith [hr.1, hr.2])
    _ = _ :=
      integral_congr_ae (anchored_cardinal_defect_ae_eq_tail hd i hlam T x)
    _ ≤ _ := (by
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
      have hjoint := anchored_cardinal_tail_joint_integrable i hlam T x
      rw [(integral_prod_symm _ hjoint).symm.trans (integral_prod _ hjoint)]
      have hdom : (fun t =>
          ∫ Y, anchoredCardinalScaleWeight i (spatialInterpolationLambda d) x t Y ∂spatialPatchDesignMeasure i d) ≤ᵐ[
            volume.restrict (Ici 0 \ spatialScaleDomain i T)]
          fun t => spatialUnaryIntegralConstant d ^ Fintype.card (SpatialScaleIndex i) *
            ∏ j, (1 + t j) ^ (-(d : ℝ) / 2 - 1) := by
        filter_upwards [ae_restrict_mem (measurableSet_Ici.diff (spatial_scale_domain_isClosed i T).measurableSet)] with t ht
        rw [(by
          simp_rw [anchored_cardinal_scale_product]
          exact integral_fintype_prod_eq_prod
            _ : ∫ Y, anchoredCardinalScaleWeight i (spatialInterpolationLambda d) x t Y ∂spatialPatchDesignMeasure i d =
          ∏ j : SpatialScaleIndex i, ∫ y in spatialPatchBox d, spatialUnaryWeight (spatialInterpolationLambda d) (t j) x y)]
        have h : ∏ j : SpatialScaleIndex i, ∫ y in spatialPatchBox d,
            spatialUnaryWeight (spatialInterpolationLambda d) (t j) x y ≤
            ∏ j : SpatialScaleIndex i, spatialUnaryIntegralConstant d * (1 + t j) ^ (-(d : ℝ) / 2 - 1) := by
          apply Finset.prod_le_prod₀
          · intro j _
            apply integral_nonneg
            intro y
            have htj : 0 ≤ t j := ht.1 j
            unfold spatialUnaryWeight
            positivity
          · intro j _
            exact spatial_unary_patch_integral_decay hd _ (ht.1 j) x hx
        simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using h
      have hneg : -d / 2 = -((d : ℝ) / 2) := by ring
      rw [hneg] at hdom
      have h := integral_mono_ae hjoint.integral_prod_left ((spatial_scale_complement_power_integrable hn i
        (by positivity : 0 < (d : ℝ) / 2) T).const_mul
          (spatialUnaryIntegralConstant d ^ Fintype.card (SpatialScaleIndex i))) hdom
      rw [integral_const_mul, spatial_scale_index_card] at h
      have hh := mul_le_mul_of_nonneg_left (spatial_scale_complement_power_integral_le hn i
        (by linarith : 1 / 2 ≤ (d : ℝ) / 2) hT)
        (by unfold spatialUnaryIntegralConstant; positivity :
          0 ≤ spatialUnaryIntegralConstant d ^ Fintype.card (SpatialScaleIndex i))
      have he : -2 * (d / 2) = -(d : ℝ) := by ring
      rw [spatial_scale_index_card, he] at hh
      calc
        _ ≤ _ := h
        _ ≤ _ := by simpa [mul_pow, mul_assoc, mul_left_comm] using hh)

/-- A genuine integral inequality from pointwise squared domination;
no conclusion about an interpolation kernel is assumed. -/
theorem integral_square_le_weight_mass_mul [MeasurableSpace α]
    (μ : Measure α) (h w g : α → ℝ) (hh : Integrable h μ)
    (hw : Integrable w μ) (hg : Integrable g μ)
    (hwn : ∀ᵐ x ∂μ, 0 ≤ w x) (hgn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hdom : ∀ᵐ x ∂μ, h x ^ 2 ≤ w x * g x) :
    (∫ x, h x ∂μ) ^ 2 ≤ (∫ x, w x ∂μ) * ∫ x, g x ∂μ := by
  have hew : (fun x => Real.sqrt (w x) ^ 2) =ᵐ[μ] w := by
    filter_upwards [hwn] with x hx
    grind
  have heg : (fun x => Real.sqrt (g x) ^ 2) =ᵐ[μ] g := by
    filter_upwards [hgn] with x hx
    grind
  have hwL :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hw.aestronglyMeasurable)).mpr (hw.congr hew.symm)
  have hgL :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)).mpr (hg.congr heg.symm)
  have hprodL : MemLp _ 1 μ := hwL.fun_mul hgL
  have hcs := integral_cauchy_schwarz μ _ _ hwL hgL
  rw [integral_congr_ae hew, integral_congr_ae heg] at hcs
  have hW := integral_nonneg_of_ae hwn
  have hG := integral_nonneg_of_ae hgn
  have hbound : |∫ x, h x ∂μ| ≤ Real.sqrt (∫ x, w x ∂μ) * Real.sqrt (∫ x, g x ∂μ) := by
    calc
      _ ≤ _ := norm_integral_le_integral_norm h
      _ ≤ _ := integral_mono_ae hh.abs (memLp_one_iff_integrable.mp hprodL) (by
    filter_upwards [hwn, hgn, hdom] with x hx hy hz
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    simpa [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy] using hz)
      _ ≤ _ := le_abs_self _
      _ ≤ _ := hcs
  simpa [mul_pow, Real.sq_sqrt hW, Real.sq_sqrt hG] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hbound

abbrev CardinalBandMark (d n) := Bool × CardinalSeparatedMark d n

def cardinalBandMeasure (d n) (L T : ℝ) : Measure (CardinalBandMark d n) :=
  Measure.map (fun z => (false, z)) (cardinalSeparatedMeasure d n T) +
    Measure.map (fun z => (true, z)) (cardinalSeparatedMeasure d n (max 1 L))

def cardinalBandAmplitude (lam) (z : CardinalBandMark d n)
    (β β' : HighFrameIndex d D) :=
  if z.1 then -cardinalSeparatedAmplitude lam z.2 β β' else cardinalSeparatedAmplitude lam z.2 β β'

def cardinalBandFactor (lam) (z : CardinalBandMark d n)
    (l x) := cardinalSeparatedFactor lam z.2 l x

theorem cardinal_band_amplitude_measurable (lam) (β β' : HighFrameIndex d D) :
    Measurable fun z : CardinalBandMark d n => cardinalBandAmplitude lam z β β' := by
  apply Measurable.ite
  · measurability
  · exact ((cardinal_separated_amplitude_measurable lam β β').comp measurable_snd).neg
  · exact (cardinal_separated_amplitude_measurable lam β β').comp measurable_snd

theorem cardinal_band_integrable_of_copies (L T)
    (f : CardinalBandMark d n → ℝ) (hf : Measurable f)
    (hT : Integrable (fun z => f (false, z)) (cardinalSeparatedMeasure d n T))
    (hL : Integrable (fun z => f (true, z)) (cardinalSeparatedMeasure d n (max 1 L))) :
    Integrable f (cardinalBandMeasure d n L T) := by
  apply integrable_add_measure.mpr
  exact ⟨(integrable_map_measure hf.aestronglyMeasurable
      (by fun_prop)).mpr hT, (integrable_map_measure hf.aestronglyMeasurable
      (by fun_prop)).mpr hL⟩

theorem cardinal_band_integral_eq_copies (L T)
    (f : CardinalBandMark d n → ℝ) (hf : Measurable f)
    (hT : Integrable (fun z => f (false, z)) (cardinalSeparatedMeasure d n T))
    (hL : Integrable (fun z => f (true, z)) (cardinalSeparatedMeasure d n (max 1 L))) :
    ∫ z, f z ∂cardinalBandMeasure d n L T =
      ∫ z, f (false, z) ∂cardinalSeparatedMeasure d n T +
        ∫ z, f (true, z) ∂cardinalSeparatedMeasure d n (max 1 L) := by
  have hmF : Measurable fun z : CardinalSeparatedMark d n => (false, z) := by fun_prop
  have hmL : Measurable fun z : CardinalSeparatedMark d n => (true, z) := by fun_prop
  unfold cardinalBandMeasure
  rw [integral_add_measure ((integrable_map_measure hf.aestronglyMeasurable hmF.aemeasurable).mpr hT) ((integrable_map_measure hf.aestronglyMeasurable hmL.aemeasurable).mpr hL),
    integral_map hmF.aemeasurable hf.aestronglyMeasurable,
    integral_map hmL.aemeasurable hf.aestronglyMeasurable]

theorem cardinal_band_cost_eq (lam) (z : CardinalBandMark d n) :
    separatedMatrixCost (cardinalBandAmplitude (D := D) lam) z =
      separatedMatrixCost (cardinalSeparatedAmplitude (D := D) lam) z.2 := by
  unfold separatedMatrixCost cardinalBandAmplitude
  grind

theorem cardinal_band_cost_integrable (lam L) (hT : 1 ≤ T) :
    Integrable (separatedMatrixCost (cardinalBandAmplitude (D := D) lam)) (cardinalBandMeasure d n L T) := by
  have hm : Measurable (separatedMatrixCost (cardinalBandAmplitude (d := d) (n := n) (D := D) lam)) :=
    Finset.measurable_fun_sum _ fun β _ => Finset.measurable_fun_sum _
      fun β' _ => (cardinal_band_amplitude_measurable lam β β').abs
  apply cardinal_band_integrable_of_copies L T _ hm
  · exact cardinal_separated_cost_integrable lam hT
  · simpa [cardinal_band_cost_eq] using cardinal_separated_cost_integrable lam (by simp)

/-- Actual positive representation of E_T minus E_(max(1,L)), with
symmetric marks and the true permutation-averaged packet factors. -/
theorem integrated_cardinal_band_separated_exact (lam) (hlam : 0 ≤ lam)
    (L) (hT : 1 ≤ T) (U) (hU : ∀ l r, |U l r| ≤ 2)
    (β β' : HighFrameIndex d D) :
    integratedCardinalMatrix lam T U β β' - integratedCardinalMatrix lam (max 1 L) U β β' =
      ∫ z, cardinalSeparatedSymmetricFactor lam z.2 U * cardinalBandAmplitude lam z β β'
        ∂cardinalBandMeasure d n L T := by
  have hm : Measurable fun z =>
      cardinalSeparatedSymmetricFactor lam z.2 U * cardinalBandAmplitude lam z β β' :=
    ((((Finset.measurable_fun_sum _ fun τ _ => Finset.measurable_fun_prod _
        fun l _ => cardinal_separated_factor_measurable lam l _).div_const _)).comp measurable_snd).mul
      (cardinal_band_amplitude_measurable lam β β')
  rw [cardinal_band_integral_eq_copies L T _ hm (cardinal_separated_symmetric_entry_integrable lam hT U hU β β') (by
    have hh := (cardinal_separated_symmetric_entry_integrable lam (le_max_left 1 L) U hU β β').neg
    change Integrable (fun z => -(cardinalSeparatedSymmetricFactor lam z U *
      cardinalSeparatedAmplitude lam z β β')) (cardinalSeparatedMeasure d n (max 1 L)) at hh
    grind [cardinalBandAmplitude])]
  simp [cardinalBandAmplitude, integral_neg]
  rw [← integrated_cardinal_symmetric_separated_exact lam hlam hT U hU β β',
    ← integrated_cardinal_symmetric_separated_exact lam hlam (by simp) U hU β β']
  ring

theorem spatial_scale_domain_empty_below_one (i : Fin n)
    (hL : 0 < L) (hL1 : L < 1) : spatialScaleDomain i L = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hnn : 0 ≤ spatialScaleLogSum i t := by
    apply Finset.sum_nonneg
    intro j hj
    exact Real.log_nonneg (by simp)
  have hl := Real.log_neg hL hL1
  have hc : spatialScaleLogSum i t ≤ 2 * Real.log L := ht.2
  linarith

theorem integrated_cardinal_matrix_below_one_eq_zero
    (i : Fin n) (lam) (hL : 0 < L) (hL1 : L < 1)
    (U : Fin n → Covariate d) (β β' : HighFrameIndex d D) :
    integratedCardinalMatrix lam L U β β' = 0 := by
  unfold integratedCardinalMatrix spatialScaleMeasure
  simp_rw [spatial_scale_domain_empty_below_one _ hL hL1, Measure.restrict_empty, integral_zero_measure]
  simp

theorem integrated_cardinal_matrix_max_one (hn : 2 ≤ n)
    (lam) (hL : 0 < L) (U : Fin n → Covariate d) (β β' : HighFrameIndex d D) :
    integratedCardinalMatrix lam (max 1 L) U β β' = integratedCardinalMatrix lam L U β β' := by
  by_cases hL1 : 1 ≤ L
  · grind
  · rw [max_eq_left (by linarith), integrated_cardinal_matrix_one_eq_zero hn,
      integrated_cardinal_matrix_below_one_eq_zero ⟨0, by omega⟩ lam hL (not_le.mp hL1)]
    rfl

def anchoredCardinalScale (i : Fin n) (lam x t) (Y : SpatialScaleIndex i → Covariate d) :=
  spatialCardinalScale lam (spatialScaleExtend i t) (anchoredPatchConfiguration i x Y) i

theorem anchored_cardinal_scale_product_actual (i : Fin n) (lam x t) (Y : SpatialScaleIndex i → Covariate d) :
    anchoredCardinalScale i lam x t Y = ∏ j : SpatialScaleIndex i,
      t j * lam ^ 2 * Real.exp (-(t j * lam * spatialSquaredDistance x (Y j))) := by
  unfold anchoredCardinalScale
  rw [spatial_cardinal_scale_product]
  simp_rw [anchored_configuration_same, anchored_configuration_other]

theorem anchored_cardinal_scale_continuous_actual (i : Fin n) (lam x) :
    Continuous fun z : SpatialScaleVector i × (SpatialScaleIndex i → Covariate d) =>
      anchoredCardinalScale i lam x z.1 z.2 := by
  simp_rw [anchored_cardinal_scale_product_actual]
  unfold spatialSquaredDistance
  fun_prop

theorem anchored_cardinal_band_scale_joint_integrable (i : Fin n)
    (hlam : 0 ≤ lam) (hT : 1 ≤ T) (L x) :
    Integrable (fun z =>
      anchoredCardinalScale i lam x z.1 z.2)
      ((volume.restrict (spatialScaleDomain i T \ spatialScaleDomain i L)).prod (spatialPatchDesignMeasure i d)) := by
  letI := spatial_scale_measure_finite i T hT
  have hμ : volume.restrict (spatialScaleDomain i T \ spatialScaleDomain i L) ≤ spatialScaleMeasure i T :=
    Measure.restrict_mono_set volume Set.diff_subset
  letI : IsFiniteMeasure (volume.restrict _) :=
    isFiniteMeasure_of_le _ hμ
  apply Integrable.of_bound (anchored_cardinal_scale_continuous_actual i lam x).aestronglyMeasurable
    ((T ^ 2 * lam ^ 2) ^ Fintype.card (SpatialScaleIndex i))
  have hae : ∀ᵐ z ∂(volume.restrict (spatialScaleDomain i T \ spatialScaleDomain i L)).prod
      (spatialPatchDesignMeasure i d), z.1 ∈ spatialScaleDomain i T := by
    apply (Measure.ae_prod_iff_ae_ae ((spatial_scale_domain_isClosed i T).measurableSet.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem ((spatial_scale_domain_isClosed i T).measurableSet.diff
      (spatial_scale_domain_isClosed i L).measurableSet)] with t ht
    simp_all
  filter_upwards [hae] with z hz
  simpa using (by
    have anchored_cardinal_scale_nonnegative_actual : 0 ≤ anchoredCardinalScale i lam x z.1 z.2 := spatial_cardinal_scale_nonnegative i lam _ z.1 hz.1
    rw [abs_of_nonneg (anchored_cardinal_scale_nonnegative_actual),
      anchored_cardinal_scale_product_actual]
    calc
      _ ≤ ∏ _j : SpatialScaleIndex i, T ^ 2 * lam ^ 2 := by
        apply Finset.prod_le_prod₀
        · intro j hj
          exact mul_nonneg (mul_nonneg (hz.1 j) (sq_nonneg _)) (by positivity)
        · intro j hj
          have htj := hz.1 j
          have hdist : 0 ≤ spatialSquaredDistance x (z.2 j) := Finset.sum_nonneg fun r _ => sq_nonneg _
          have he : Real.exp (-(z.1 j * lam * spatialSquaredDistance x _)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg htj hlam) hdist))
          have hsmall := (spatial_scale_domain_subset_box i T hT hz).2 j
          exact (mul_le_mul_of_nonneg_left he (mul_nonneg htj (sq_nonneg _))).trans
            (by nlinarith)
      _ = _ := by simp)

def spatialScaleIntegralConstant (d) :=
  spatialInterpolationLambda d ^ 2 * Real.exp (1 / 2) *
    Real.sqrt (2 * Real.pi / spatialInterpolationLambda d) ^ d

theorem anchored_cardinal_scale_spatial_integral_decay (hd : 0 < d) (i : Fin n)
    (x) (hx : x ∈ spatialPatchBox d) (t) (ht : t ∈ Ici 0) :
    ∫ Y, anchoredCardinalScale i (spatialInterpolationLambda d) x t Y ∂spatialPatchDesignMeasure i d ≤
      spatialScaleIntegralConstant d ^ Fintype.card (SpatialScaleIndex i) *
        ∏ j, (1 + t j) ^ (1 - (d : ℝ) / 2) := by
  have anchored_cardinal_scale_spatial_integral_product (lam) : ∫ Y, anchoredCardinalScale i lam x t Y ∂spatialPatchDesignMeasure i d =
    ∏ j : SpatialScaleIndex i, lam ^ 2 * ∫ y in spatialPatchBox d,
      t j * Real.exp (-(t j * lam * spatialSquaredDistance x y)) := by
    simp_rw [anchored_cardinal_scale_product_actual]
    unfold spatialPatchDesignMeasure
    rw [integral_fintype_prod_eq_prod
      fun j y =>
        t j * lam ^ 2 * Real.exp (-(t j * lam * spatialSquaredDistance x y))]
    congr! with j hj
    rw [← integral_const_mul]
    ring
  rw [anchored_cardinal_scale_spatial_integral_product]
  have h : ∏ j : SpatialScaleIndex i, spatialInterpolationLambda d ^ 2 *
      ∫ y in spatialPatchBox d, t j * Real.exp (-(t j * spatialInterpolationLambda d * spatialSquaredDistance x y)) ≤
      ∏ j : SpatialScaleIndex i, spatialScaleIntegralConstant d * (1 + t j) ^ (1 - (d : ℝ) / 2) := by
    apply Finset.prod_le_prod₀
    · intro j hj
      apply mul_nonneg (sq_nonneg _)
      apply integral_nonneg
      intro y
      exact mul_nonneg (ht j) (by positivity)
    · intro j hj
      have spatial_scale_exponential_patch_integral_decay (t) (ht : 0 ≤ t) : ∫ y in spatialPatchBox d,
        t * Real.exp (-(t * spatialInterpolationLambda d * spatialSquaredDistance x y)) ≤
        Real.exp (1 / 2) * Real.sqrt (2 * Real.pi / spatialInterpolationLambda d) ^ d *
          (1 + t) ^ (1 - (d : ℝ) / 2) := by
        let lam := spatialInterpolationLambda d
        let b := lam * (1 + t) / 2
        let A := t * Real.exp (1 / 2)
        have hlam : 0 < lam := by unfold lam spatialInterpolationLambda; positivity
        have hs : 0 < 1 + t := by linarith
        have hInt := (radial_gaussian_integrable b (by positivity) x).const_mul A
        have hBound y (hy : y ∈ spatialPatchBox d) :
            t * Real.exp (-(t * lam * spatialSquaredDistance x y)) ≤
            A * Real.exp (-b * spatialSquaredDistance x y) := by
          have ha := spatial_patch_alpha_bounds hd x y hx hy
          have he : -(t * lam * spatialSquaredDistance x y) ≤
              1 / 2 + -b * spatialSquaredDistance x y := by
            unfold b
            nlinarith
          have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) ht
          rw [Real.exp_add] at h
          linarith
        calc
          _ ≤ _ :=
            setIntegral_mono_on (by
          apply ContinuousOn.integrableOn_compact isCompact_Icc
          unfold spatialSquaredDistance
          fun_prop) hInt.integrableOn measurableSet_Icc hBound
          _ ≤ _ :=
            integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun y => by positivity) hInt
          _ = _ := by rw [integral_const_mul, radial_gaussian_integral]
          _ = A * Real.sqrt (2 * Real.pi / lam) ^ d * (1 + t) ^ (-(d : ℝ) / 2) := by
            grind [radial_gaussian_scale_normalization]
          _ ≤ _ := by
            rw [Real.rpow_sub hs, Real.rpow_one]
            have h := mul_le_mul_of_nonneg_right (show t ≤ 1 + t by linarith)
              (by positivity : 0 ≤ Real.exp (1 / 2) * Real.sqrt (2 * Real.pi / lam) ^ d /
                (1 + t) ^ ((d : ℝ) / 2))
            rw [show -d / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hs.le]
            grind
      simpa only [spatialScaleIntegralConstant, mul_assoc] using mul_le_mul_of_nonneg_left
        (spatial_scale_exponential_patch_integral_decay _ (ht j))
        (sq_nonneg (spatialInterpolationLambda d))
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using h

section
open MvPolynomial
/-- Coefficients of any finite polynomial product vary continuously
when each factor coefficient does; the antidiagonal convolution is
finite and independent of the parameter. -/
theorem mvpolynomial_product_coefficients_continuous {α κ σ }
    [TopologicalSpace α] [DecidableEq σ] (s)
    (P : κ → α → MvPolynomial σ ℝ)
    (hP : ∀ k ∈ s, ∀ β, Continuous fun x => (P k x).coeff β) :
    ∀ β, Continuous fun x => (∏ k ∈ s, P k x).coeff β := by
  classical
  induction s using Finset.induction_on with
  | empty => fun_prop
  | @insert k s hk ih =>
    intro β
    simp only [Finset.prod_insert hk, coeff_mul]
    apply continuous_finsetSum
    intro w _
    exact (hP k (Finset.mem_insert_self _ _) w.1).mul
      (ih (fun j hj => hP j (Finset.mem_insert_of_mem hj)) w.2)

theorem spatial_cardinal_polynomial_coefficients_continuous
    (i β) :
    Continuous fun U : Fin n → Covariate d => (spatialCardinalPolynomial U i).coeff β := by
  have hcoeff j δ :
      Continuous fun U : Fin n → Covariate d => (spatialCardinalAffine (U i) (U j)).coeff δ := by
    simp only [spatialCardinalAffine, coeff_sum, coeff_sub, coeff_C_mul]
    apply continuous_finsetSum
    intro r _
    apply Continuous.sub
    · by_cases hδ : 0 = δ
      · simp only [coeff_C, hδ, ite_true]; fun_prop
      · simp only [coeff_C, hδ, ite_false]; fun_prop
    fun_prop
  exact mvpolynomial_product_coefficients_continuous
    _
    _
    (by fun_prop) β
end

def centeredCardinalBandMatrix (i lam L T)
    (U : Fin n → Covariate d) (β β' : HighFrameIndex d D) :=
  ∫ t : SpatialScaleVector i in spatialScaleDomain i T \ spatialScaleDomain i L,
    spatialCenteredCardinalMatrix i lam U t β β'

theorem spatial_centered_matrix_cost_integrable (i lam)
     (hT : 1 ≤ T) (U : Fin n → Covariate d) :
    Integrable (fun t => spatialMatrixL1 (spatialCenteredCardinalMatrix (D := D) i lam U t))
      (spatialScaleMeasure i T) := integrable_finsetSum _ fun β _ => integrable_finsetSum _
    fun β' _ => (spatial_centered_cardinal_matrix_integrable i lam T hT U β β').abs

/-- The squared actual centered band matrix is bounded by its actual
scale kernel integral; no desired norm bound is a premise. -/
theorem centered_cardinal_band_matrix_l1_square_le (i)
    (hlam : 0 ≤ lam) (L) (hT : 1 ≤ T)
    (U : Fin n → Covariate d) (hU : ∀ l r, |U l r| ≤ 2) :
    spatialMatrixL1 (centeredCardinalBandMatrix (D := D) i lam L T U) ^ 2 ≤
      (100 * d) ^ (2 * Fintype.card (SpatialScaleIndex i)) *
        ∫ t : SpatialScaleVector i in spatialScaleDomain i T \ spatialScaleDomain i L,
          spatialCardinalScale lam (spatialScaleExtend i t) U i := by
  let s := spatialScaleDomain i T \ spatialScaleDomain i L
  let C := (100 * (d : ℝ)) ^ (2 * Fintype.card (SpatialScaleIndex i))
  have hs : s ⊆ Ici 0 := fun t ht => ht.1.1
  have hμ : volume.restrict s ≤ spatialScaleMeasure i T := Measure.restrict_mono_set volume Set.sdiff_subset
  have hh := (spatial_centered_matrix_cost_integrable (D := D) i lam hT U).mono_measure hμ
  have hw : Integrable _ (volume.restrict s) :=
    (spatial_cardinal_weight_orthant_integrable i lam hlam U).mono_measure
      (by gcongr)
  have hscale : Integrable (fun t => spatialCardinalScale lam (spatialScaleExtend i t) U i) (volume.restrict s) := by
    exact ((spatial_centered_cardinal_scale_continuous i lam U).continuousOn.integrableOn_compact
        (spatial_scale_domain_isCompact i T hT)).mono_set Set.sdiff_subset
  have hnn : ∀ᵐ t ∂volume.restrict s, 0 ≤ spatialCardinalScale lam (spatialScaleExtend i t) U i := by
    filter_upwards [ae_restrict_mem ((spatial_scale_domain_isClosed i T).measurableSet.diff
      (spatial_scale_domain_isClosed i L).measurableSet)] with t ht
    exact spatial_cardinal_scale_nonnegative i lam U t ht.1.1
  have hwn : ∀ᵐ t ∂volume.restrict s, 0 ≤ spatialCardinalWeight lam _ U i :=
    (spatial_cardinal_weight_orthant_nonnegative i lam U).filter_mono
      (by gcongr)
  have hdom : ∀ᵐ t ∂volume.restrict s,
      spatialMatrixL1 (spatialCenteredCardinalMatrix (D := D) i lam U t) ^ 2 ≤
        spatialCardinalWeight lam (spatialScaleExtend i t) U i *
          (C * spatialCardinalScale lam (spatialScaleExtend i t) U i) := by
    filter_upwards [ae_restrict_mem ((spatial_scale_domain_isClosed i T).measurableSet.diff
      (spatial_scale_domain_isClosed i L).measurableSet)] with t ht
    have hn := spatial_cardinal_scale_nonnegative i lam U t ht.1.1
    have hb := ((sq_le_sq₀ (by positivity)
      (frameCoefficientL1_nonneg _)).mpr (highFrameCoefficients_sum_abs_le (D := D) (spatialCardinalPolynomial U i))).trans ((by
        rw [(by
          unfold spatialCardinalPolynomial
          rw [Finset.prod_subtype (p := fun j => j ≠ i) _
            (by simp) _] : spatialCardinalPolynomial U i = ∏ j : SpatialScaleIndex i, spatialCardinalAffine (U i) (U j.val))]
        have hp := frameCoefficientL1_prod Finset.univ fun j : SpatialScaleIndex i => spatialCardinalAffine (U i) (U j.val)
        calc
          _ ≤ _ := (sq_le_sq₀ (frameCoefficientL1_nonneg _) (Finset.prod_nonneg fun _ _ => frameCoefficientL1_nonneg _)).mpr hp
          _ = _ := by rw [Finset.prod_pow]
          _ ≤ ∏ j : SpatialScaleIndex i, 100 * d * spatialSquaredDistance (U i) (U j.val) :=
            Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
              (by grind [spatial_cardinal_affine_coefficient_l1_square_le])
          _ = _ := by rw [Finset.prod_mul_distrib]; simp : frameCoefficientL1 (spatialCardinalPolynomial U i) ^ 2 ≤
        (100 * d) ^ Fintype.card (SpatialScaleIndex i) *
          ∏ j : SpatialScaleIndex i, spatialSquaredDistance (U i) (U j.val)))
    rw [(by
      unfold spatialMatrixL1 spatialCenteredCardinalMatrix
      simp_rw [abs_mul]
      rw [show ∑ β : HighFrameIndex d D, ∑ β' : HighFrameIndex d D,
          |spatialCardinalScale lam _ U i| *
            |highFrameCoefficients _ β| *
            |highFrameCoefficients _ β'| =
          |spatialCardinalScale lam _ U i| *
            (∑ β : HighFrameIndex d D, |highFrameCoefficients _ β|) *
            ∑ β : HighFrameIndex d D, |highFrameCoefficients _ β| by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]]
      ring : spatialMatrixL1 (spatialCenteredCardinalMatrix (D := D) i lam U t) =
      |spatialCardinalScale lam (spatialScaleExtend i t) U i| *
        (∑ β : HighFrameIndex d D, |highFrameCoefficients (spatialCardinalPolynomial U i) β|) ^ 2), abs_of_nonneg hn]
    have hprod : 0 ≤ ∏ j : SpatialScaleIndex i, spatialSquaredDistance (U i) (U j.val) :=
      Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun r _ => sq_nonneg _
    apply ((sq_le_sq₀ (mul_nonneg hn (sq_nonneg _)) (mul_nonneg hn (mul_nonneg (by positivity) hprod))).mpr
      (mul_le_mul_of_nonneg_left hb hn)).trans_eq
    rw [(by
      rw [spatial_cardinal_weight_scale_product, spatial_cardinal_scale_product, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      grind [spatialUnaryWeight] : spatialCardinalWeight lam (spatialScaleExtend i t) U i =
      spatialCardinalScale lam (spatialScaleExtend i t) U i *
        (∏ j : SpatialScaleIndex i, spatialSquaredDistance (U i) (U j.val)) ^ 2)]
    ring
  have hmass : ∫ t in s, spatialCardinalWeight lam _ U i ≤ 1 :=
    (integral_mono_measure (by gcongr)
      (spatial_cardinal_weight_orthant_nonnegative i lam U)
      (spatial_cardinal_weight_orthant_integrable i lam hlam U)).trans
        (spatial_cardinal_weight_orthant_integral_le_one i lam hlam U)
  have hnonneg : 0 ≤ ∫ t in s, C * spatialCardinalScale lam _ U i :=
    integral_nonneg_of_ae (hnn.mono fun t ht => by positivity)
  have hbound := (integral_square_le_weight_mass_mul _ _ _ _ hh hw (hscale.const_mul C)
    hwn (hnn.mono fun t ht => by positivity) hdom).trans (by nlinarith)
  have hnCost : 0 ≤ ∫ t in s, spatialMatrixL1 (spatialCenteredCardinalMatrix (D := D) i lam U t) :=
    integral_nonneg fun _ => spatial_matrix_l1_nonnegative _
  exact ((sq_le_sq₀ (spatial_matrix_l1_nonnegative _) hnCost).mpr
    ((by
      have hμ : volume.restrict (spatialScaleDomain i T \ spatialScaleDomain i L) ≤ spatialScaleMeasure i T :=
        Measure.restrict_mono_set volume Set.sdiff_subset
      have hi (β β' : HighFrameIndex d D) :=
        (spatial_centered_cardinal_matrix_integrable i lam T hT U β β').mono_measure hμ
      unfold spatialMatrixL1 centeredCardinalBandMatrix
      rw [integral_finsetSum _ (by fun_prop)]
      gcongr with β hβ
      rw [integral_finsetSum _ (by fun_prop)]
      exact Finset.sum_le_sum fun β' _ => norm_integral_le_integral_norm
          fun t => spatialCenteredCardinalMatrix i lam U t β β'))).trans (by simpa only [integral_const_mul] using hbound)

def anchoredCenteredCardinalBandMatrix (i : Fin n) (lam L T : ℝ) (x : Covariate d)
    (Y : SpatialScaleIndex i → Covariate d) : HighFrameIndex d D → HighFrameIndex d D → ℝ :=
  centeredCardinalBandMatrix i lam L T (anchoredPatchConfiguration i x Y)

theorem anchored_centered_band_matrix_entry_measurable (i : Fin n) (lam L T x) (β β' : HighFrameIndex d D) :
    Measurable fun Y => anchoredCenteredCardinalBandMatrix i lam L T x Y β β' := (((by
      have hc (γ : HighFrameIndex d D) :
          Continuous fun z : SpatialScaleVector i × (SpatialScaleIndex i → Covariate d) =>
            highFrameCoefficients _ γ :=
        (spatial_cardinal_polynomial_coefficients_continuous i _).comp
          (((by
            apply continuous_pi
            intro l
            unfold anchoredPatchConfiguration
            split_ifs <;> fun_prop : Continuous (anchoredPatchConfiguration i x))).comp continuous_snd)
      exact ((anchored_cardinal_scale_continuous_actual i lam x).mul (hc β)).mul (hc β') : Continuous fun z : SpatialScaleVector i × (SpatialScaleIndex i → Covariate d) =>
      spatialCenteredCardinalMatrix i lam (anchoredPatchConfiguration i x z.2) z.1 β β')).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (spatialScaleDomain i T \ spatialScaleDomain i L))).measurable

theorem anchored_patch_configuration_in_box_ae (i : Fin n) (x)
    (hx : x ∈ spatialPatchBox d) :
    ∀ᵐ Y ∂spatialPatchDesignMeasure i d, ∀ l r, |anchoredPatchConfiguration i x Y l r| ≤ 2 := by
  have hae : ∀ᵐ Y ∂spatialPatchDesignMeasure i d, ∀ j : SpatialScaleIndex i, Y j ∈ spatialPatchBox d := by
    apply ae_all_iff.mpr
    intro j
    exact Measure.tendsto_eval_ae_ae
      (i := j).eventually (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hae] with Y hY
  intro l r
  by_cases hl : l ≠ i
  · have hh := hY ⟨l, hl⟩
    simp [anchoredPatchConfiguration, dite_eq_left hl]
    apply (abs_le.mpr ⟨hh.1 r, hh.2 r⟩).trans
    norm_num
  · have hli := not_ne_iff.mp hl
    subst l
    rw [anchored_configuration_same]
    exact (abs_le.mpr ⟨hx.1 r, hx.2 r⟩).trans (by norm_num)

theorem anchored_centered_band_matrix_l1_square_integrable (i : Fin n)
     (hlam : 0 ≤ lam) (hT : 1 ≤ T) (L x) (hx : x ∈ spatialPatchBox d) :
    Integrable (fun Y => spatialMatrixL1 (anchoredCenteredCardinalBandMatrix (D := D) i lam L T x Y) ^ 2)
      (spatialPatchDesignMeasure i d) := by
  apply ((anchored_cardinal_band_scale_joint_integrable i hlam hT L x).integral_prod_right.const_mul
    ((100 * d) ^ (2 * Fintype.card (SpatialScaleIndex i)))).mono' (((Finset.measurable_fun_sum _ fun β _ => Finset.measurable_fun_sum _
        fun β' _ => (anchored_centered_band_matrix_entry_measurable i lam L T x β β').abs).pow_const 2)).aestronglyMeasurable
  filter_upwards [anchored_patch_configuration_in_box_ae i x hx] with Y hY
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact centered_cardinal_band_matrix_l1_square_le i hlam L hT _ hY

/-- Actual fixed-head spatial L² bound for the centered cardinal band.
The constant is explicit and depends only on dimension. -/
theorem anchored_centered_band_matrix_l1_square_integral_le (hd : 5 ≤ d) (hn : 2 ≤ n)
    (i : Fin n) (x) (hx : x ∈ spatialPatchBox d) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    ∫ Y, spatialMatrixL1 (anchoredCenteredCardinalBandMatrix (D := D) i (spatialInterpolationLambda d) L T x Y) ^ 2
      ∂spatialPatchDesignMeasure i d ≤
      ((100 * d) ^ 2 * 16 * spatialScaleIntegralConstant d) ^ (n - 1) *
        L ^ (4 - (d : ℝ)) * (1 + Real.log L) ^ (n - 2) := by
  have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
  have hdom : (fun Y => spatialMatrixL1 (anchoredCenteredCardinalBandMatrix (D := D) i (spatialInterpolationLambda d) L T x Y) ^ 2)
      ≤ᵐ[spatialPatchDesignMeasure i d]
      fun Y => (100 * d) ^ (2 * Fintype.card (SpatialScaleIndex i)) *
        ∫ t in spatialScaleDomain i T \ spatialScaleDomain i L,
          anchoredCardinalScale i (spatialInterpolationLambda d) x t Y := by
    filter_upwards [anchored_patch_configuration_in_box_ae i x hx] with Y hY
    exact centered_cardinal_band_matrix_l1_square_le i hlam L hT _ hY
  have hfirst := integral_mono_ae (anchored_centered_band_matrix_l1_square_integrable i hlam hT L x hx) ((anchored_cardinal_band_scale_joint_integrable i hlam hT L x).integral_prod_right.const_mul
    ((100 * d) ^ (2 * Fintype.card (SpatialScaleIndex i)))) hdom
  rw [integral_const_mul, spatial_scale_index_card] at hfirst
  have htail := mul_le_mul_of_nonneg_left ((by
    have hdR : (5 : ℝ) ≤ d := by simp_all
    let b := ((d : ℝ) - 4) / 2
    have hb : 1 / 2 ≤ b := by grind
    have hpos : 0 < b := by linarith
    have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
    have hjoint := anchored_cardinal_band_scale_joint_integrable i hlam hT L x
    rw [(integral_prod_symm _ hjoint).symm.trans (integral_prod _ hjoint)]
    have hsub : spatialScaleDomain i T \ spatialScaleDomain i L ⊆ Ici 0 \ spatialScaleDomain i L :=
      fun t ht => ⟨ht.1.1, ht.2⟩
    have hμ := Measure.restrict_mono_set volume hsub
    have hpowint := spatial_scale_complement_power_integrable hn i hpos L
    have hpowint' : Integrable _
        _ := hpowint
    have hdom : (fun t : SpatialScaleVector i =>
        ∫ Y, anchoredCardinalScale i (spatialInterpolationLambda d) x t Y ∂spatialPatchDesignMeasure i d) ≤ᵐ[
          volume.restrict (spatialScaleDomain i T \ spatialScaleDomain i L)]
        (fun t => (spatialScaleIntegralConstant d) ^ Fintype.card (SpatialScaleIndex i) *
          ∏ j, (1 + t j) ^ (-b - 1 : ℝ)) := by
      filter_upwards [ae_restrict_mem ((spatial_scale_domain_isClosed i T).measurableSet.diff
        (spatial_scale_domain_isClosed i L).measurableSet)] with t ht
      grind [anchored_cardinal_scale_spatial_integral_decay]
    have hnn : ∀ᵐ t ∂volume.restrict (Ici 0 \ spatialScaleDomain i L),
        0 ≤ ∏ j : SpatialScaleIndex i, (1 + t j) ^ (-b - 1) := by
      filter_upwards [ae_restrict_mem (measurableSet_Ici.diff (spatial_scale_domain_isClosed i L).measurableSet)] with t ht
      apply Finset.prod_nonneg
      intro j hj
      exact Real.rpow_nonneg (by have htj : 0 ≤ t j := ht.1 j; linarith) _
    have hC : 0 ≤ spatialScaleIntegralConstant d ^ Fintype.card (SpatialScaleIndex i) := by
      unfold spatialScaleIntegralConstant
      positivity
    have hfirst := integral_mono_ae hjoint.integral_prod_left ((hpowint'.mono_measure hμ).const_mul _) hdom
    rw [integral_const_mul] at hfirst
    have hfull := hfirst.trans ((mul_le_mul_of_nonneg_left (integral_mono_measure hμ hnn hpowint) hC).trans (mul_le_mul_of_nonneg_left (spatial_scale_complement_power_integral_le hn i hb hL) hC))
    rw [spatial_scale_index_card, show -2 * b = 4 - d by ring] at hfull
    simpa [mul_pow, mul_assoc, mul_left_comm] using hfull : ∫ Y, (∫ t : SpatialScaleVector i in spatialScaleDomain i T \ spatialScaleDomain i L,
    anchoredCardinalScale i (spatialInterpolationLambda d) x t Y) ∂spatialPatchDesignMeasure i d ≤
    (16 * spatialScaleIntegralConstant d) ^ (n - 1) *
      L ^ (4 - (d : ℝ)) * (1 + Real.log L) ^ (n - 2)))
    (by positivity : 0 ≤ (100 * (d : ℝ)) ^ (2 * (n - 1)))
  simpa [mul_pow, ← pow_mul, mul_assoc, mul_comm, mul_left_comm] using hfirst.trans htail

end NearlyMinimax
