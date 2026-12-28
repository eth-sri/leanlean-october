module

public import DOZZ.Correlations.Symmetry.InversionSwap
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.ShiftEquations.Strip.SmallPower
import DOZZ.GMC.SharpMoments.ReverseJensen
import DOZZ.GMC.Construction.GMCGeneralTiltLimit
public import DOZZ.GMC.Moments.InversionMixedCovariance
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.ShiftEquations.Gluing.CoefficientAlgebra
public import DOZZ.ShiftEquations.Mobius.RepinGMC
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Coupling, finite roots, finite charges and the charge at infinity. -/
abbrev ContinuityCoulombParameter (N : ℕ) := ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ)

/-- The real finite-chart cutoff test, including its partition weight. -/
def continuityFiniteCutoffTest {N : ℕ} (partition : GMCChartPartition)
    (r : ℝ) (c : ContinuityCoulombParameter N) (x : ℂ) : ℝ :=
  (partition.finiteWeight x : ℝ) *
    (∏ k, (normPlus x / (‖x - c.2.1 k‖ + Real.exp (-r))) ^ (c.1 * c.2.2.1 k)) *
      normPlus x ^ (c.1 * c.2.2.2)

/-- The real inverted-chart cutoff test, including its partition weight. -/
def continuityInfinityCutoffTest {N : ℕ} (partition : GMCChartPartition)
    (r : ℝ) (c : ContinuityCoulombParameter N) (u : ℂ) : ℝ :=
  (partition.infinityWeight u : ℝ) *
    (∏ k, (normPlus u / (‖1 - c.2.1 k * u‖ + Real.exp (-r))) ^ (c.1 * c.2.2.1 k)) *
      (normPlus u / (‖u‖ + Real.exp (-r))) ^ (c.1 * c.2.2.2)

variable {T Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [TopologicalSpace T] {P : Measure Ω}
  {X : Ω → Distr} {S : Set T} {γ : ℝ} (partition : GMCChartPartition) {M : Ω → Measure ℂ}
  (r b : ℝ) (hγ : 0 < γ) (hX : IsEquatorGFF P X) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M) (x : ℂ)
  (c : ContinuityCoulombParameter N)

theorem continuityFiniteCutoffTest_nonneg :
    0 ≤ continuityFiniteCutoffTest partition r c x := by
  unfold continuityFiniteCutoffTest normPlus
  positivity

theorem continuityInfinityCutoffTest_nonneg :
    0 ≤ continuityInfinityCutoffTest partition r c x := by
  unfold continuityInfinityCutoffTest normPlus
  positivity

theorem continuityFiniteCutoffTest_continuous :
    Continuous  fun p : ContinuityCoulombParameter N × ℂ =>
      continuityFiniteCutoffTest partition r p.1 p.2  := by
  have hn : Continuous  fun p : ContinuityCoulombParameter N × ℂ => normPlus p.2  := by
    unfold normPlus
    fun_prop
  exact ((NNReal.continuous_coe.comp (partition.finiteWeight.continuous.comp continuous_snd)).mul (continuous_finsetProd _ fun k _ =>  (hn.div (by fun_prop) fun p => (add_pos_of_nonneg_of_pos (norm_nonneg _)
                                                                                                                                   (Real.exp_pos _)).ne').rpow (by fun_prop) fun p => Or.inl
                                                                                                                                     (div_pos (lt_of_lt_of_le zero_lt_one  one_le_normPlus )
                                                                                                                                       (by positivity)).ne' )).mul (hn.rpow (by fun_prop) fun p => Or.inl
                                                                                                                                            (lt_of_lt_of_le zero_lt_one  one_le_normPlus ).ne')

theorem continuityInfinityCutoffTest_continuous :
    Continuous  fun p : ContinuityCoulombParameter N × ℂ =>
      continuityInfinityCutoffTest partition r p.1 p.2  := by
  have hn : Continuous  fun p : ContinuityCoulombParameter N × ℂ => normPlus p.2  := by
    unfold normPlus
    fun_prop
  exact ((NNReal.continuous_coe.comp (partition.infinityWeight.continuous.comp continuous_snd)).mul (continuous_finsetProd _ fun k _ =>  (hn.div (by fun_prop) fun p => (add_pos_of_nonneg_of_pos (norm_nonneg _)
                                                                                                                                     (Real.exp_pos _)).ne').rpow (by fun_prop) fun p => Or.inl
                                                                                                                                       (div_pos (lt_of_lt_of_le zero_lt_one  one_le_normPlus )
                                                                                                                                         (by positivity)).ne' )).mul ((hn.div (by fun_prop) fun p => (add_pos_of_nonneg_of_pos (norm_nonneg _)
                                                                                                                                              (Real.exp_pos _)).ne').rpow (by fun_prop) fun p => Or.inl
                                                                                                                                                (div_pos (lt_of_lt_of_le zero_lt_one  one_le_normPlus )
                                                                                                                                                  (by positivity)).ne')

/-- Compact parameters and a common compact spatial support give one test bound. -/
theorem continuity_compact_support_bound (hS : IsCompact S) {K : Set ℂ} (hK : IsCompact K) {F : T × ℂ → ℝ} (hF : Continuous F) (hz : ∀ c x, x ∉ K → F (c, x) = 0) :
    ∃ L , 0 ≤ L ∧ ∀ c ∈ S, ∀ x, |F (c, x)| ≤ L := by
  obtain ⟨L, hL⟩ := (hS.prod hK).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max L 0, by positivity, fun c hc x => ?_⟩
  by_cases hx : x ∈ K
  · simp_all
  grind

/-- Both softened chart tests are uniformly bounded on a compact parameter set,
including charges of either sign. -/
theorem continuityCutoffTests_uniform_bound {S : Set (ContinuityCoulombParameter N)} (hS : IsCompact S) :
    ∃ L , 0 ≤ L ∧ ∀ c ∈ S, ∀ x,
      |continuityFiniteCutoffTest partition r c x| ≤ L ∧
      |continuityInfinityCutoffTest partition r c x| ≤ L := by
  obtain ⟨Lf, hLf, hf⟩ := continuity_compact_support_bound hS partition.finite_hasCompactSupport.isCompact (continuityFiniteCutoffTest_continuous partition r) fun c x hx => by
     simp [continuityFiniteCutoffTest, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨Li, hLi, hi⟩ := continuity_compact_support_bound hS partition.infinity_hasCompactSupport.isCompact (continuityInfinityCutoffTest_continuous partition r) fun c x hx => by
     simp [continuityInfinityCutoffTest, image_eq_zero_of_notMem_tsupport hx]
  grind

/-- Passing from real chart tests to the extended weight `coulombCutoffWeight` is exact. -/
theorem coulombCutoffWeight_eq_ofReal_continuityCutoffTest :
    coulombCutoffWeight partition c.1 c.2.2.1 c.2.1 c.2.2.2 r x =
      ENNReal.ofReal (continuityFiniteCutoffTest partition r c x +
        continuityInfinityCutoffTest partition r c x⁻¹) := by
  have hnorm x : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (one_le_normPlus (x := x))
  rw [coulombCutoffWeight, show coulombCutoffFiniteWeight c.1 c.2.2.1 c.2.1 c.2.2.2 r x =
      ENNReal.ofReal ((∏ k, (normPlus x / (‖x - c.2.1 k‖ + Real.exp (-r))) ^
        (c.1 * c.2.2.1 k)) * normPlus x ^ (c.1 * c.2.2.2)) by
      unfold coulombCutoffFiniteWeight
      simp_rw [(coulombWeight_rpow_ofReal _ (div_pos (hnorm x)
        (add_pos_of_nonneg_of_pos (norm_nonneg _) (Real.exp_pos _)))),
        (coulombWeight_rpow_ofReal _ (hnorm x))]
      rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => Real.rpow_nonneg (by unfold normPlus; positivity) _,
        ← ENNReal.ofReal_mul (by unfold normPlus; positivity)], show coulombCutoffInfinityWeight c.1 c.2.2.1 c.2.1 c.2.2.2 r _ =
      ENNReal.ofReal ((∏ k, (normPlus x⁻¹ / (‖1 - c.2.1 k * x⁻¹‖ + Real.exp (-r))) ^
        (c.1 * c.2.2.1 k)) * (normPlus x⁻¹ / (‖x⁻¹‖ + Real.exp (-r))) ^ (c.1 * c.2.2.2)) by
      unfold coulombCutoffInfinityWeight
      simp_rw [(coulombWeight_rpow_ofReal _ (div_pos (hnorm _)
        (add_pos_of_nonneg_of_pos (norm_nonneg _) (Real.exp_pos _))))]
      rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => Real.rpow_nonneg (by unfold normPlus; positivity) _,
        ← ENNReal.ofReal_mul (by unfold normPlus; positivity)], ENNReal.ofReal_add
    (continuityFiniteCutoffTest_nonneg partition r x c)
    (continuityInfinityCutoffTest_nonneg partition r _ c)]
  congr 1
  · simp only [continuityFiniteCutoffTest, mul_assoc,
      ENNReal.ofReal_mul (partition.finiteWeight x).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · simp only [continuityInfinityCutoffTest, mul_assoc,
      ENNReal.ofReal_mul (partition.infinityWeight x⁻¹).coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Total zero-mode exponent, including the charge at infinity. -/
def residueTotalSExp {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (αinf : ℝ) : ℝ :=
  ((∑ k, α k) + αinf - 2 * Q γ) / γ

include hγ hX hγ2 hM in
/-- **Coulomb moments under affine maps**:
`E[I_{ψz}^{-s}] = |a|^{γ (Σα-α∞) s/2} E[I_z^{-s}]`, including the charge at infinity. -/
theorem residue_coulombMass_affine_moment (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ) (a b : ℂ) (ha : a ≠ 0) :
    ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α (fun k => a * z k + b) αinf) (-residueTotalSExp γ α αinf) ∂P =
      ENNReal.ofReal (‖a‖ ^ (γ * ( ∑ k, α k  - αinf) * residueTotalSExp γ α αinf / 2)) *
        ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) (-residueTotalSExp γ α αinf) ∂P := by
  obtain ⟨hMfin, Xc, hXc, hconv⟩ := id hM
  set s := residueTotalSExp γ α αinf with hs
  set S := (∑ k, α k) - αinf with hS
  set L : Ω → ℝ := fun ω => Xc ω b (-Real.log ‖a‖) with hLdef
  set VL : ℝ := ∫ ω, L ω ^ 2 ∂P with hVLdef
  set κ := repinKappa a b with hκ
  have hapos  := norm_pos_iff.mpr ha
  set J : Measure ℂ → ℝ≥0∞ := fun μ => ∫⁻ x, coulombWeight γ α z αinf (affineInv a b x) *
    ENNReal.ofReal (Real.exp (γ ^ 2 * repinPotential a b x) * repinWeight a b x) ∂μ with hJ
  have hcw : Measurable fun x => coulombWeight γ α z αinf (affineInv a b x) :=
    (measurable_coulombWeight α γ z αinf).comp (continuous_affineInv (a := a) b).measurable
  have hc := continuous_repinPotential (a := a) b ha
  have hw := continuous_repinWeight (a := a) b ha
  have hlaw := equatorGFF_GMC_law_transport (P := P) (X := X) (P' := P) (X' := repinField X L a b) (γ := γ) (M := M) (M' := repinChaos M L a b γ VL) hX (isEquatorGFF_repinField P X Xc a b hX hXc ha) hM (isGMCOf_repinChaos (P := P) (X := X) (M := M) (Xc := Xc) (a := a) hX γ hXc b ha hMfin hconv) hγ hγ2 (fun _ μ => ENNReal.rpow (∫⁻ x, coulombWeight γ α z αinf x ∂μ) (-s)) (by
      simp only [ENNReal.rpow_eq_pow]
      exact ((Measure.measurable_lintegral (measurable_coulombWeight α γ z αinf)).comp
        measurable_snd).pow_const _)
  -- Step 2: the repinned mass is a random multiple of `J M`
  set L2 : Ω → ℝ := fun ω => γ * s * L ω with hL2def
  have hL2 : IsGaussianL2Limit P X L2 :=
    IsGaussianL2Limit.const_mul (γ * s) (isCircleAverage_isGaussianL2Limit (P := P) (X := X) (Xc := Xc) hX hXc b (-Real.log ‖a‖))
  have hVar2 : gaussianVariance P L2 = (γ * s) ^ 2 * VL := by
    grind [gaussianVariance, gaussianCovariance, integral_const_mul]
  obtain ⟨B, hB⟩ := exists_abs_repinPotential_le (a := a) b ha
  set c2 : BoundedContinuousFunction ℂ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => γ * s * repinPotential a b x) (continuous_const.mul hc) (|γ * s| * B)
    (fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      bound) with hc2def
  have hc2x : ∀ x, c2 x = γ * s * repinPotential a b x := fun x => rfl
  have hK : ∀ r x, gaussianCovariance P (fun ω => Xc ω x r) L2 =
      γ * s * repinPotentialAvg a b r x := by
    intro r x
    have h := isCircleAverage_covariance (P := P) (X := X) (Xc := Xc) hX x hXc r b (-Real.log ‖a‖)
    simp only [gaussianCovariance] at h ⊢
    rw [show repinPotentialAvg a b r x =
        ∫ u, ∫ v, gffKernel u v ∂circleMeasure b (-Real.log ‖a‖) ∂circleMeasure x r from rfl,
      ← h, ← integral_const_mul]
    grind
  have hc2 : TendstoUniformly (fun (r : ℝ) (x : ℂ) =>
      gaussianCovariance P (fun ω => Xc ω x r) L2) c2 atTop := by
    simp_rw [hK]
    have hu := tendstoUniformly_repinPotential (a := a) b ha
    rw [Metric.tendstoUniformly_iff] at hu ⊢
    intro ε hε
    have hpos : 0 < |γ * s| + 1 := by positivity
    filter_upwards [hu (ε / (|γ * s| + 1)) (by positivity)] with r hr x
    have h1 := hr x
    rw [Real.dist_eq] at h1 ⊢
    rw [hc2x, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)).trans_lt (by
            rw [mul_div_assoc', div_lt_iff₀ hpos]
            linarith)
  have hH : Measurable fun q : (TestFn → ℝ) × Measure ℂ => ENNReal.rpow (J q.2) (-s) := by
    measurability
  have htilt := equatorGFF_GMC_tilt (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (L := L2) (c := c2) (H := fun _ μ => ENNReal.rpow (J μ) (-s)) hX hXc hM hL2 hγ hγ2 hc2 hH
  -- Step 4: the tilted reweighted mass is a constant multiple of the Coulomb mass at `ψ z`
  set K : ℝ := ‖a‖ ^ (γ * S / 2) * Real.exp (γ ^ 2 * (1 + s) * κ) with hKdef
  have hKpos : 0 < K := by positivity
  have h4 : ∀ᵐ ω ∂P, J ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ * c2 x))) =
      ENNReal.ofReal K * coulombMass γ (M ω) α (fun k => a * z k + b) αinf := by
    have hatoms : ∀ᵐ ω ∂P, ∀ k, M ω {a * z k + b} = 0 :=
      ae_all_iff.2 fun k => gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM _
    filter_upwards [hatoms] with ω hω
    have hD : Measurable fun x => ENNReal.ofReal (Real.exp (γ * c2 x)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hI : Measurable fun x => coulombWeight γ α z αinf (affineInv a b x) *
        ENNReal.ofReal (Real.exp (γ ^ 2 * repinPotential a b x) * repinWeight a b x) :=
      hcw.mul (by fun_prop)
    simp only [hJ]
    rw [lintegral_withDensity_eq_lintegral_mul _ hD hI,
      coulombMass_eq_lintegral_coulombWeight, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    have hnull  := measure_iUnion_null hω
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    have hxk : ∀ k, x ≠ a * z k + b := fun k h => hx (Set.mem_iUnion.2 ⟨k, h⟩)
    rw [hKdef, ← show coulombWeight γ α z αinf (affineInv a b x) * ENNReal.ofReal (Real.exp (γ ^ 2 * (1 + residueTotalSExp γ α αinf) * repinPotential a b x) * repinWeight a b x) = ENNReal.ofReal (‖a‖ ^ (γ * ((∑ k, α k) - αinf) / 2) * Real.exp (γ ^ 2 * (1 + residueTotalSExp γ α αinf) * repinKappa a b)) * coulombWeight γ α (fun k => a * z k + b) αinf x by
        set y := affineInv a b x with hydef
        have hxy  := (affine_affineInv (a := a) b ha x).symm
        have hexp : γ ^ 2 * (1 + residueTotalSExp γ α αinf) + 4 =
            γ * ( ∑ k, α k  + αinf) := by
          unfold residueTotalSExp Q
          grind
        rw [hxy, show coulombWeight γ α (fun k => a * z k + b) αinf (a * y + b) = ENNReal.ofReal (Real.exp (γ * ((∑ k, α k) + αinf) * affineDefect a b y - γ * ((∑ k, α k) - αinf) * Real.log ‖a‖ / 2)) * coulombWeight γ α z αinf y by
            have hy := normPlus_pos y
            have hψ := normPlus_pos (a * y + b)
            have hsplit zs x : coulombWeight γ α zs αinf x =
                coulombWeight γ α zs 0 x * ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * αinf) := by
              unfold coulombWeight
              simp
            rw [hsplit, coulombWeight_affine (γ := γ) (z := z) (a := a) b ha α (fun k h => hxk k (by grind) : ∀ k, y ≠ z k), show ENNReal.rpow _ _ =
                ENNReal.ofReal (Real.exp (γ * αinf * (affineDefect a b y + Real.log ‖a‖ / 2))) *
                  ENNReal.rpow (ENNReal.ofReal (normPlus y)) (γ * αinf) by
                rw [ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow,
                  ENNReal.ofReal_rpow_of_pos hψ, ENNReal.ofReal_rpow_of_pos hy,
                  ← ENNReal.ofReal_mul (by positivity),
                  Real.rpow_def_of_pos hψ, Real.rpow_def_of_pos hy, ← Real.exp_add]
                congr 2
                unfold affineDefect
                ring, hsplit]
            calc _ =  ENNReal.ofReal (Real.exp (γ * (∑ k, α k) *
                    (affineDefect a b y - Real.log ‖a‖ / 2))) *
                  ENNReal.ofReal (Real.exp (γ * αinf * (affineDefect a b y + Real.log ‖a‖ / 2)))  *
                  (coulombWeight γ α z 0 y * ENNReal.rpow (ENNReal.ofReal (normPlus y)) (γ * αinf)) := by ring
              _ = _ := by
                rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
                ring_nf,
          repinPotential_affine (a := a) b ha y, repinWeight_affine (a := a) (y := y) b ha,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          mul_comm _ (coulombWeight _ _ _ _ _)]
        congr 2
        rw [Real.rpow_def_of_pos (norm_pos_iff.mpr ha), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        grind]
    simp only [Pi.mul_apply, hc2x]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.exp_add]
    congr 4
    ring
  -- Step 5: collect the constants
  have hmain : ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) (-s) ∂P =
      ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
        (ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
          (ENNReal.rpow (ENNReal.ofReal K) (-s) *
            ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α (fun k => a * z k + b) αinf) (-s) ∂P)) := by
    calc ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) (-s) ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
            (ENNReal.ofReal (Real.exp (γ * s * L ω)) * ENNReal.rpow (J (M ω)) (-s)) ∂P := hlaw.trans (by simp_rw [show ∀ ω, ENNReal.rpow (∫⁻ x, coulombWeight γ α z αinf x ∂repinChaos M L a b γ VL ω) (-s) =
      ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
        (ENNReal.ofReal (Real.exp (γ * s * L ω)) * ENNReal.rpow (J (M ω)) (-s)) by
                                                                                                             intro ω
                                                                                                             rw [show ∫⁻ x, coulombWeight γ α z αinf x ∂repinChaos M L a b γ VL ω = ENNReal.ofReal (Real.exp (-γ * L ω - γ ^ 2 / 2 * VL)) * ∫⁻ x, coulombWeight γ α z αinf (affineInv a b x) * ENNReal.ofReal (Real.exp (γ ^ 2 * repinPotential a b x) * repinWeight a b x) ∂M ω by
                                                                                                                 have hc := continuous_repinPotential (a := a) b ha
                                                                                                                 have hw := continuous_repinWeight (a := a) b ha
                                                                                                                 unfold repinChaos
                                                                                                                 have hcw : Measurable fun x => coulombWeight γ α z αinf _ :=
                                                                                                                   (measurable_coulombWeight α γ z αinf).comp (continuous_affineInv (a := a) b).measurable
                                                                                                                 rw [lintegral_map (measurable_coulombWeight α γ z αinf) (continuous_affineInv (a := a) b).measurable,
                                                                                                                   lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hcw,
                                                                                                                   ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                                                                                                                 congr 1
                                                                                                                 funext x
                                                                                                                 simp only [Pi.mul_apply]
                                                                                                                 rw [Real.exp_add, mul_assoc, ENNReal.ofReal_mul (by positivity)]
                                                                                                                 ring, ENNReal.rpow_eq_pow, inversionMoment_mul_rpow
                                                                                                               (by positivity) ENNReal.ofReal_ne_top,
                                                                                                               ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← mul_assoc,
                                                                                                               ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ENNReal.rpow_eq_pow]
                                                                                                             grind])
      _ = ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
            (ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
              ∫⁻ ω, ENNReal.ofReal (Real.exp (L2 ω - gaussianVariance P L2 / 2)) *
                ENNReal.rpow (J (M ω)) (-s) ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          simp_rw [show ∀ ω, ENNReal.ofReal (Real.exp (γ * s * L ω)) =
      ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
        ENNReal.ofReal (Real.exp (L2 ω - gaussianVariance P L2 / 2)) by
              intro ω
              rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, hVar2]
              congr 2
              ring, mul_assoc]
          grind [lintegral_const_mul', ENNReal.ofReal_ne_top]
      _ = _ := by
          rw [htilt]
          congr 2
          rw [← lintegral_const_mul' _ _ (by
              rw [ENNReal.rpow_eq_pow]
              exact ENNReal.rpow_ne_top_of_ne_zero (by positivity)
                ENNReal.ofReal_ne_top)]
          apply lintegral_congr_ae
          filter_upwards [h4] with ω hω
          rw [hω, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow,
            inversionMoment_mul_rpow (by positivity) ENNReal.ofReal_ne_top]
  have hconst : ENNReal.ofReal (‖a‖ ^ (γ * S * s / 2)) *
      (ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
        (ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
          ENNReal.rpow (ENNReal.ofReal K) (-s))) = 1 := by
    rw [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos hKpos,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    rw [Real.rpow_def_of_pos hapos, Real.rpow_def_of_pos hKpos, show Real.log K = γ * S / 2 * Real.log ‖a‖ + γ ^ 2 * (1 + s) * κ by
        rw [hKdef, Real.log_mul (by positivity) (by positivity),
          Real.log_rpow hapos, Real.log_exp], ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff, show VL = 2 * κ by
        have h := isCircleAverage_covariance (P := P) (X := X) (Xc := Xc) hX b hXc (-Real.log ‖a‖) b (-Real.log ‖a‖)
        rw [repin_selfEnergy (a := a) b ha] at h
        simp_all [gaussianCovariance, pow_two]]
    ring
  calc ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α (fun k => a * z k + b) αinf) (-s) ∂P
      = (ENNReal.ofReal (‖a‖ ^ (γ * S * s / 2)) *
          (ENNReal.ofReal (Real.exp (s * (γ ^ 2 / 2 * VL))) *
            (ENNReal.ofReal (Real.exp ((γ * s) ^ 2 * VL / 2)) *
              ENNReal.rpow (ENNReal.ofReal K) (-s)))) *
          ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α (fun k => a * z k + b) αinf) (-s) ∂P := by
        rw [hconst, one_mul]
    _ = ENNReal.ofReal (‖a‖ ^ (γ * S * s / 2)) *
          ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) (-s) ∂P := by
        rw [hmain]
        ring

/-- The canonical three-point exponent includes the infinity charge. -/
theorem residueTotalSExp_two (a c : ℝ) :
    residueTotalSExp γ ![a, b] c = sExp γ a b c := by
  unfold residueTotalSExp sExp
  simp

include hγ hX hγ2 hM

/-- Move the two finite insertions from 0,1 to 3,7. Both are outside the equator and their
separation is four, so the exact local-tail domains hold. -/
theorem residue_unitVolume_finite_chart (a : ℝ) {c : ℝ} :
    unitVolumeStructureConstant P M γ a b c =
      2 / γ * 4 ^ (-(γ * (a + b - c) * sExp γ a b c / 2)) *
        (∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![a, b] ![3, 7] c)
          (-sExp γ a b c) ∂P).toReal := by
  have hchart := residue_coulombMass_affine_moment hγ hX hγ2 hM ![a, b] ![0, 1] c 4 3 (by norm_num)
  rw [show (fun k  => (4 : ℂ) *  ![0, 1] k  + 3) = ![3, 7] by ext k; fin_cases k <;> norm_num, residueTotalSExp_two] at hchart
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hchart
  norm_num only [Complex.norm_ofNat] at hchart
  have hr := congrArg ENNReal.toReal hchart
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← show  ∫⁻ ω, ENNReal.rpow (rho γ (M ω) a b c) _ ∂P  =
      ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![a, b] ![0, 1] c) _ ∂P by
      apply lintegral_congr_ae
      filter_upwards [ (gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0).and
                         (gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1) ] with ω hω
      rw [show rho γ _ a b c = coulombMass γ _ ![a, b] ![0, 1] c by
          rw [coulombMass_eq_lintegral_coulombWeight]
          apply lintegral_congr_ae
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp hω.1, measure_eq_zero_iff_ae_notMem.mp hω.2]
            with x hx0 hx1
          have hn := normPlus_pos x
          have h0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have h1  := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
          unfold coulombWeight
          simp
          rw [ENNReal.ofReal_rpow_of_pos (by positivity),
            ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hn,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), Real.div_rpow hn.le h0.le,
            Real.div_rpow hn.le h1.le]
          congr 1
          rw [show γ * (a + b + c) = γ * a + γ * b + γ * c by ring,
            Real.rpow_add hn, Real.rpow_add hn]
          ring]] at hr
  unfold unitVolumeStructureConstant
  rw [hr, Real.rpow_neg (by positivity)]
  field_simp
  rfl

end DOZZ.Proofs
