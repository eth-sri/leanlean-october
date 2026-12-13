module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open MeasureTheory Set Filter
open scoped Convolution BoundedContinuousFunction ENNReal

/-- Squaring the dimensionless frequency cube root gives the kinetic frequency scale. -/
theorem exitFrequency_square {R n : ℝ} (hR : 0 ≤ R) (hn : 0 ≤ n) :
    ((R ^ 3 * n) ^ (1 / 3 : ℝ)) ^ 2 = R ^ 2 * n ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_mul_natCast (mul_nonneg (pow_nonneg hR _) hn)]
  norm_num only
  rw [Real.mul_rpow (pow_nonneg hR _) hn, ← Real.rpow_natCast_mul hR]
  norm_num

/-- High frequencies have a positive optimizing step strictly below the maximal horizon.
The factor sixteen treats equality at dimensionless frequency one without a limiting step. -/
theorem exitFrequency_optimizing_step {R n : ℝ} (hR : 0 < R) (hn : 0 ≤ n)
    (hhigh : 1 ≤ R ^ 3 * n) :
    let y := (R ^ 3 * n) ^ (1 / 3 : ℝ)
    let h := R ^ 2 / (16 * y)
    1 ≤ y ∧ 0 < h ∧ h < R ^ 2 / 8 ∧
      R ^ 2 / h = 16 * y ∧ h * n ^ (2 / 3 : ℝ) = y / 16 := by
  let y := (R ^ 3 * n) ^ (1 / 3 : ℝ)
  have hy : 1 ≤ y := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow zero_le_one hhigh (by norm_num : 0 ≤ (1 / 3 : ℝ))
  have hyp := zero_lt_one.trans_le hy
  have hR2 := sq_pos_of_pos hR
  have hh : R ^ 2 / (16 * y) ≤ R ^ 2 / 16 := by
    apply div_le_div_of_nonneg_left hR2.le (by norm_num)
    nlinarith only [hy]
  refine ⟨hy, div_pos hR2 (mul_pos (by norm_num) hyp),
    hh.trans_lt (by linarith only [hR2]), ?_, ?_⟩
  · field_simp
  · have hs := exitFrequency_square hR.le hn
    change y ^ 2 = R ^ 2 * n ^ (2 / 3 : ℝ) at hs
    calc
      R ^ 2 / (16 * y) * n ^ (2 / 3 : ℝ) =
          (R ^ 2 * n ^ (2 / 3 : ℝ)) / (16 * y) := by ring
      _ = y ^ 2 / (16 * y) := by rw [← hs]
      _ = y / 16 := by field_simp

/-- A pair of exponential bounds collapses at a step with the two exact frequency identities. -/
theorem exitFrequency_exponential_pair {C c y h R n : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hfirst : R ^ 2 / h = 16 * y) (hsecond : h * n ^ (2 / 3 : ℝ) = y / 16) :
    C * (Real.exp (-c * R ^ 2 / h) + Real.exp (-c * h * n ^ (2 / 3 : ℝ))) ≤
      2 * C * Real.exp (-(c / 16) * y) := by
  have h1 : -c * R ^ 2 / h = -c * (16 * y) := by rw [← hfirst]; ring
  have h2 : -c * h * n ^ (2 / 3 : ℝ) = -c * (y / 16) := by rw [← hsecond]; ring
  have ha : Real.exp (-c * (16 * y)) ≤ Real.exp (-(c / 16) * y) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hc hy]
  have hb : Real.exp (-c * (y / 16)) = Real.exp (-(c / 16) * y) := by congr 1; ring
  rw [h1, h2, hb]
  calc
    _ ≤ C * (Real.exp (-(c / 16) * y) + Real.exp (-(c / 16) * y)) :=
      mul_le_mul_of_nonneg_left (add_le_add ha le_rfl) hC
    _ = _ := by ring

/-- Unit variation supplies the same exponential estimate throughout the low-frequency range. -/
theorem exitFrequency_low_bound {A c y : ℝ} (hA : 1 ≤ A) (hc : 0 ≤ c) (hy : y ≤ 1) :
    1 ≤ (A * Real.exp c) * Real.exp (-c * y) := by
  rw [mul_assoc, ← Real.exp_add]
  have hs : 0 ≤ c + -c * y := by
    have h := mul_nonneg hc (sub_nonneg.mpr hy)
    linarith only [h]
  calc
    1 ≤ Real.exp (c + -c * y) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hs
    _ ≤ A * Real.exp (c + -c * y) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le

/-- Enlarging the prefactor and decreasing the positive exponential rate combines
both estimates with one pair of structural constants. -/
theorem ballExit_combine_exponentials {A a B b x y : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A * Real.exp (-a * x) + B * Real.exp (-b * y) ≤
      max A B * (Real.exp (-min a b * x) + Real.exp (-min a b * y)) := by
  have ha := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left a b)) hx)
  have hb := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right a b)) hy)
  have h1 := mul_le_mul (le_max_left A B) ha (Real.exp_pos _).le
    (hA.trans (le_max_left A B))
  have h2 := mul_le_mul (le_max_right A B) hb (Real.exp_pos _).le
    (hB.trans (le_max_right A B))
  exact (add_le_add h1 h2).trans_eq (mul_add _ _ _).symm

/-- Every convolution derivative is bounded by the corresponding density derivative integral. -/
theorem convolution_iteratedFDeriv_bound
    {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure V) [μ.IsAddHaarMeasure] [μ.IsNegInvariant]
    (f : V → E) (hf : LocallyIntegrable f μ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y, ‖f y‖ ≤ M) (n : ℕ)
    {E' F : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] E' →L[ℝ] F) (g : V → E')
    (hc : HasCompactSupport g) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : V) :
    ‖iteratedFDeriv ℝ n (f ⋆[L, μ] g) x‖ ≤
      ‖L‖ * M * ∫ y, ‖iteratedFDeriv ℝ n g y‖ ∂μ := by
  induction n generalizing E' F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    calc
      ‖(f ⋆[L, μ] g) x‖ ≤ ∫ y, ‖L (f y) (g (x - y))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (‖L‖ * M) * ‖g (x - y)‖ ∂μ := by
        apply integral_mono
        · exact (hc.convolutionExists_right L hf hg.continuous x).norm
        · exact ((hg.continuous.integrable_of_hasCompactSupport hc).norm.comp_sub_left x)
            |>.const_mul _
        · intro y
          exact (L.le_opNorm₂ _ _).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg L)) (norm_nonneg _))
      _ = ‖L‖ * M * ∫ y, ‖g y‖ ∂μ := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_left_eq_self (fun y => ‖g y‖) μ x
  | succ n ih =>
    have hgd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right (by simp)
    have hdf : fderiv ℝ (f ⋆[L, μ] g) = f ⋆[L.precompR V, μ] fderiv ℝ g := by
      funext y
      exact (hc.hasFDerivAt_convolution_right L hf (hg.of_le (by simp)) y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hdf]
    have hi := ih (L.precompR V) (fderiv ℝ g) (hc.fderiv ℝ) hgd
    simp only [norm_iteratedFDeriv_fderiv] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (L.norm_precompR_le V) hM)
      (integral_nonneg fun _ => norm_nonneg _))

/-- Compact continuous real data extend compactly without increasing a prescribed norm bound. -/
theorem spatialData_compact_extension
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hK : IsCompact K) (f : E → ℝ) (hf : ContinuousOn f K)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x ∈ K, ‖f x‖ ≤ M) :
    ∃ H : E → ℝ, Continuous H ∧ HasCompactSupport H ∧
      (∀ x, ‖H x‖ ≤ M) ∧ ∀ x ∈ K, H x = f x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨fun x => f x, hf.domRestrict⟩
  have hF : ‖F‖ ≤ M := (BoundedContinuousFunction.norm_le hM).mpr fun x => hb x x.2
  obtain ⟨G, hG, he⟩ := F.exists_norm_eq_domRestrict_eq_of_closed hK.isClosed
  obtain ⟨χ, hχ, hc, _hs, hχb, hχone⟩ :=
    exists_smooth_bump_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  refine ⟨fun x => χ x * G x, hχ.continuous.mul G.continuous,
    hc.mul_right (f' := fun x => G x), fun x => ?_, fun x hx => ?_⟩
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχb x).1]
    exact (mul_le_mul_of_nonneg_right (hχb x).2 (norm_nonneg _)).trans
      (by simpa only [one_mul] using (G.norm_coe_le_norm x).trans (hG.trans_le hF))
  · change χ x * G x = f x
    rw [hχone x hx, one_mul]
    exact congrArg (fun g : K →ᵇ ℝ => g ⟨x, hx⟩) he

/-- Uniformly continuous bounded joint data vary continuously in the bounded-function norm. -/
def spatialDataCurry {V Z : Type} [PseudoMetricSpace V] [PseudoMetricSpace Z]
    (H : V × Z → ℝ) (hH : UniformContinuous H) (M : ℝ)
    (hb : ∀ p, ‖H p‖ ≤ M) (x : V) : Z →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => H (x, z))
    (hH.continuous.comp (continuous_const.prodMk continuous_id)) M (fun z => hb (x, z))

/-- Currying uniformly continuous bounded data is continuous for the sup norm. -/
theorem continuous_spatialDataCurry {V Z : Type} [PseudoMetricSpace V] [PseudoMetricSpace Z]
    (H : V × Z → ℝ) (hH : UniformContinuous H) (M : ℝ) (hb : ∀ p, ‖H p‖ ≤ M) :
    Continuous (spatialDataCurry H hH M hb) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hH (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  apply lt_of_le_of_lt (BoundedContinuousFunction.dist_le (by positivity) |>.mpr ?_)
    (half_lt_self hε)
  intro z
  apply (hd ?_).le
  simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)] using hy

section
variable {Z : Type}

/-- The bounded-data/L1 pairing, using the real scalar action on complex densities. -/
def spatialDensityPairing [MeasurableSpace Z] (μ : Measure Z) :
    Lp ℝ ∞ μ →L[ℝ] Lp ℂ 1 μ →L[ℝ] ℂ :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).lpPairing μ ∞ 1

/-- The pairing equals its ordinary Bochner integral. -/
theorem spatialDensityPairing_apply [MeasurableSpace Z]
    (μ : Measure Z) (f : Lp ℝ ∞ μ) (g : Lp ℂ 1 μ) :
    spatialDensityPairing μ f g = ∫ z, f z • g z ∂μ := by
  exact (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).lpPairing_eq_integral f g

/-- Pairing the two data classes obeys the sharp Holder norm estimate. -/
theorem spatialDensityPairing_bound [MeasurableSpace Z] (μ : Measure Z)
    (f : Lp ℝ ∞ μ) (g : Lp ℂ 1 μ) :
    ‖spatialDensityPairing μ f g‖ ≤ ‖f‖ * ‖g‖ := by
  have he : spatialDensityPairing μ f g = L1.integral (f • g : Lp ℂ 1 μ) := by
    rw [spatialDensityPairing_apply, L1.integral_eq_integral]
    exact integral_congr_ae (Lp.coeFn_lpSMul f g).symm
  rw [he]
  exact (L1.norm_integral_le _).trans (Lp.norm_smul_le f g)

/-- The pairing has norm at most one independently of the marginal measure. -/
theorem spatialDensityPairing_norm_le [MeasurableSpace Z] (μ : Measure Z) :
    ‖spatialDensityPairing μ‖ ≤ 1 := by
  refine (spatialDensityPairing μ).opNorm_le_bound₂ zero_le_one ?_
  intro f g
  simpa only [one_mul] using spatialDensityPairing_bound μ f g

/-- Passing a bounded continuous function to L-infinity does not increase its norm. -/
theorem spatialData_toLp_norm_le [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (μ : Measure Z) [IsFiniteMeasure μ] (f : Z →ᵇ ℝ) :
    ‖BoundedContinuousFunction.toLp ∞ μ ℝ f‖ ≤ ‖f‖ := by
  have h := BoundedContinuousFunction.toLp_norm_le (E := ℝ) (p := ∞) (𝕜 := ℝ) μ
  simp only [ENNReal.toReal_top, inv_zero, Real.rpow_zero] at h
  exact (ContinuousLinearMap.le_opNorm _ f).trans
    ((mul_le_mul_of_nonneg_right h (norm_nonneg f)).trans_eq (one_mul _))

end

/-- A nonnegative joint density reconstructs the integral of bounded boundary data via L1. -/
theorem spatialDensity_integral
    {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    (dy : Measure Y) (dz : Measure Z) [SFinite dy] [SFinite dz]
    (ν : Measure (Y × Z)) (g : Y × Z → ℝ) (hg : Measurable g)
    (hn : ∀ᵐ p ∂dy.prod dz, 0 ≤ g p)
    (he : ν = (dy.prod dz).withDensity (fun p => ENNReal.ofReal (g p)))
    (G : Y → Lp ℂ 1 dz) (hG : ∀ y, (G y : Z → ℂ) =ᵐ[dz] fun z => (g (y, z) : ℂ))
    (F : Y × Z → ℝ) (hF : Integrable (fun p => (F p : ℂ)) ν)
    (f : Y → Lp ℝ ∞ dz) (hf : ∀ y, (f y : Z → ℝ) =ᵐ[dz] fun z => F (y, z)) :
    (∫ p, (F p : ℂ) ∂ν) = ∫ y, spatialDensityPairing dz (f y) (G y) ∂dy := by
  let ρ : Y × Z → ℝ≥0∞ := fun p => ENNReal.ofReal (g p)
  have hm : Measurable ρ := hg.ennreal_ofReal
  have ht : ∀ᵐ p ∂dy.prod dz, ρ p < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hn' : (fun p => (ρ p).toReal • (F p : ℂ)) =ᵐ[dy.prod dz]
      fun p => g p • (F p : ℂ) := by
    filter_upwards [hn] with p hp
    rw [ENNReal.toReal_ofReal hp]
  have hi : Integrable (fun p => g p • (F p : ℂ)) (dy.prod dz) := by
    apply Integrable.congr ((integrable_withDensity_iff_integrable_smul' hm ht).mp ?_) hn'
    simpa only [he] using hF
  rw [he, integral_withDensity_eq_integral_toReal_smul hm ht]
  rw [integral_congr_ae hn', integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [spatialDensityPairing_apply]
  apply integral_congr_ae
  filter_upwards [hf y, hG y] with z hz hz'
  rw [hz, hz']
  simp only [Complex.real_smul]
  exact mul_comm _ _

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
