module

public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.ShiftEquations.Strip.OriginLimit
import Mathlib.Tactic
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Hypergeom.PhysicalRange
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Hypergeom.ODE.ConnectionAnalyticContinuation
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.FourPoint.ReflectedOuter.ZeroMassRelations
public import DOZZ.FourPoint.Reflected.SourceLateralWitness
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Correlations.Symmetry.SymmetricExtended
public import DOZZ.FourPoint.BPZ.DegenerateFourPointBPZ
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.FourPoint.BPZ.GammaHalfFullUnreflectedFormula
public import DOZZ.Hypergeom.GaussConnectionMinus
import DOZZ.FourPoint.Diagonal.Assembly
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
import DOZZ.FourPoint.ReflectedOuter.GammaHalfReflectedOuterLittleO
import DOZZ.FourPoint.Reflected.InnerLimit
public import DOZZ.Hypergeom.ODE.CutPlanePathIndependence
public import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
public import DOZZ.GMC.SharpMoments.SeibergWeight
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import DOZZ.Correlations.Tails.OriginPolarMass
public import DOZZ.GMC.SharpMoments.SeibergMomentBound
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.SharpMoments.SeibergPieces
import Mathlib.Topology.Sequences
public import DOZZ.GMC.SharpMoments.SeibergMoment

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} {X : Ω → Distr} {μ : ℝ} (a : ℝ)
  {M : Ω → Measure ℂ} {ε : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (b : ℝ) (hX : IsEquatorGFF P X) (c : ℝ)
  (hμ : 0 < μ) (hM : IsGMCOf P X γ M) (ha : a < Q γ) (z : ℂ) (hb : b < Q γ) (hc : c < Q γ)
  (hz : ‖z‖ ≤ 1) (s : ℝ)

/-- On real inputs the planar Gauss constant is a real l-ratio, including its
totalized values. -/
theorem crossing_planarGauss_real :
    (planarGaussConstant (γ ^ 2 / 2) (γ * ε)).re =
      Real.pi / (lR (γ * ε / 2) * lR (- γ ^ 2  / 4) *
        lR (2 + γ ^ 2 / 4 - γ * ε / 2)) := by
  unfold planarGaussConstant
  rw [show -(γ ^ 2 / 2) / 2 = - γ ^ 2  / 4 by ring, show 2 - γ * ε / 2 + γ ^ 2 / 2 / 2 = 2 + γ ^ 2 / 4 - γ * ε / 2 by ring]
  simp only [lFun_ofReal_eq_lR, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_re]

include hγ hγ2 ha hc in
/-- The strict crossing hypotheses discharge both integer exclusions and the explicit `K₂ ≠ 0`
requirement (erratum K27, see docs/ERRATA-AND-DEVIATIONS.md) via
`gauss_physical_parameter_range`. -/
theorem crossing_gammaHalf_parameter_guards (hε : ε < 2 / γ) (hs : 2 * Q γ < c + a + ε - γ / 2) :
    let A := gaussParameterA γ (γ / 2) a ε c
    let B := gaussParameterB γ (γ / 2) a ε c
    let C := gaussParameterC γ (γ / 2) a
    (∀ n : ℤ, C ≠ n) ∧
      (∀ n : ℤ, C - A - B ≠ n) ∧ gaussK₂ A B C ≠ 0 := by
  have hεQ : ε < Q γ := by unfold Q; linarith
  have hsum : 2 * Q γ + γ / 2 < a + ε + c := by linarith
  obtain ⟨hA, hAB, hBC, hC, hδ, hδ1, _, hK₂⟩ :=
    gauss_physical_parameter_range hγ hγ2 (Or.inl rfl) hsum ha hεQ hc
  refine ⟨?_, ?_, hK₂.ne'⟩
  · intro n hn
    have hpos : 0 < gaussParameterC γ _ a := lt_trans (by linarith) hBC
    have hn0 : (0 : ℤ) < n := by exact_mod_cast  hn ▸ hpos 
    have hn1 : n < (1 : ℤ) := by exact_mod_cast  hn ▸ hC 
    omega
  · intro n hn
    have hn0 : (0 : ℤ) < n := by exact_mod_cast  hn ▸ hδ 
    have hn1 : n < (1 : ℤ) := by exact_mod_cast  hn ▸ hδ1 
    omega

/-- Swapping the last two finite roots also swaps their charges. -/
theorem crossing_mass_swap_last (ν : Measure ℂ) (w : ℂ) :
    coulombMass γ ν ![-γ / 2, a, b] ![w, 1, 0] c =
      coulombMass γ ν ![-γ / 2, b, a] ![w, 0, 1] c := by
  unfold coulombMass
  apply lintegral_congr
  intro x
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one]
  ring

/-- The exact unreflected formula in the epsilon channel transfers to the
original one-channel basis by the affine moment identity. -/
theorem gammaHalf_one_channel_of_full_unreflected {Ω : Type*} [MeasurableSpace Ω]
    (H : ℂ → ℂ → ℂ → ℂ → ℂ)
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ a ε c : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hformula :
      let A := gaussParameterA γ (γ / 2) ε a c
      let B := gaussParameterB γ (γ / 2) ε a c
      let C := gaussParameterC γ (γ / 2) ε
      ∀ w ∈ gaussCutPlane, fourPointT P M γ μ (-γ / 2) ε a c w =
        structureConstant P M γ μ (ε - γ / 2) a c * ‖gaussFMinus H A B C w‖ ^ 2 +
         -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * ε)).re  *
          structureConstant P M γ μ (ε + γ / 2) a c * ‖gaussFPlus H A B C w‖ ^ 2) :
    let A := gaussParameterA γ (γ / 2) a ε c
    let B := gaussParameterB γ (γ / 2) a ε c
    let C := gaussParameterC γ (γ / 2) a
    ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-γ / 2) a ε c z =
      structureConstant P M γ μ (ε - γ / 2) a c * ‖gaussGMinus H A B C z‖ ^ 2 +
       -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * ε)).re  *
        structureConstant P M γ μ (ε + γ / 2) a c * ‖gaussGPlus H A B C z‖ ^ 2 := by
  dsimp only at hformula ⊢
  have hCC :  gaussParameterC γ (γ / 2) ε  =
      1 +  gaussParameterA γ (γ / 2) a ε c  +
         gaussParameterB γ (γ / 2) a ε c  - (gaussParameterC γ (γ / 2) a : ℂ) := by
    exact_mod_cast   by
        unfold gaussParameterA gaussParameterB gaussParameterC Q
        field_simp
        ring  
  intro z hz
  rw [show fourPointT .. = fourPointT P M γ μ (-γ / 2) ε a c (1 - z) by
      have hm := coulombMass_affine_moment_inf hγ ![-γ / 2, a, ε] hX hγ2 hM c ![z, 0, 1] (-1) 1 (by norm_num)
      rw [show (fun k : Fin 3 => (-1 : ℂ) * (![z, 0, 1] : Fin 3 → ℂ) k + 1) =
          ![1 - z, 1, 0] by
          funext k
          fin_cases k
          · change (-1 : ℂ) * z + 1 = 1 - z
            ring
          · simp
          · simp, show infSExp .. = fourPointSExp γ (-γ / 2) a ε c by
          unfold infSExp fourPointSExp
          simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
            Fin.sum_univ_zero, add_zero]
          congr 1
          ring] at hm
      simp only [norm_neg, norm_one, Real.one_rpow, ENNReal.ofReal_one, one_mul] at hm
      simp_rw [crossing_mass_swap_last] at hm
      grind [fourPointSExp, fourPointT],
    hformula (1 - z) (one_sub_gaussCutPlane_subset_gaussCutPlane hz), show gaussParameterA .. = gaussParameterA γ (γ / 2) a ε c by
      unfold gaussParameterA
      ring, show gaussParameterB .. = gaussParameterB γ (γ / 2) a ε c by
      unfold gaussParameterB
      ring]
  unfold gaussFMinus gaussFPlus gaussGMinus gaussGPlus
  grind

include hz

/-- Removing the bounded negative-charge factor yields a fixed three-point majorant. -/
theorem crossing_coulombWeight_le (x : ℂ) (hxz : x ≠ z) :
    coulombWeight γ ![-γ / 2, a, b] ![z, 0, 1] c x ≤
      ENNReal.ofReal ((1 / 2) ^ (γ * (-γ / 2))) *
        coulombWeight γ ![a, b] ![0, 1] c x := by
  simp only [coulombWeight, Fin.prod_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul' (by
      have hd  := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
      rw [ fun e => coulombWeight_rpow_ofReal e (div_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..) : 0 < normPlus x) hd) ]
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by
          rw [le_div_iff₀ hd]
          have hh := norm_sub_le x z
          grind [normPlus]) (by nlinarith only [sq_nonneg γ])) le_rfl

include hγ hγ2 ha hc hX hM hb

/-- The unrooted collision masses are finite almost surely, including at the
coincident configuration where generic injective-root lemmas do not apply. -/
theorem crossing_collision_mass_finite_ae :
    ∀ᵐ ω ∂P, coulombMass γ (M ω) ![-γ / 2, a, b] ![z, 0, 1] c ≠ ⊤ := by
  filter_upwards [coulomb_mass_pos_finite_ae hX hγ hγ2 hM ![0, 1] (by simp) ![a, b] (by simp_all) hc,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z] with ω hf hatom
  exact (lt_of_le_of_lt (by
      simp only [coulombMass_eq_lintegral_coulombWeight]
      rw [← lintegral_const_mul _ (measurable_coulombWeight ..)]
      apply lintegral_mono_ae
      exact (show ∀ᵐ x ∂ M ω , x ≠ z by rw [ae_iff]; simpa using hatom).mono (crossing_coulombWeight_le  a b c z hz))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.lt_top)).ne

omit hz

omit ha hc hb in
/-- All inverse orders are uniformly bounded as the negative insertion moves. -/
theorem crossing_collision_inverse_uniform (hs : s ≤ 0) :
    ∃ C , C < ⊤ ∧ ∀ z , ‖z‖ ≤ 1 →
       ∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, a, b] ![z, 0, 1] c ^ s ∂P  ≤ C := by
  let A := |γ / 2| + |a| + |b| + |c|
  obtain ⟨C, hC, hbound⟩ := coulombMass_moment_uniform_nonpos (N := 3) (Rr := 2) hX hγ hγ2 hM (by norm_num) A hs
  refine ⟨C, hC, ?_⟩
  intro z hz
  apply hbound _ ![-γ / 2, a, b] ..
  · intro j
    fin_cases j
    · bound
    · norm_num
    simp
  · intro j
    fin_cases j
    · change |_ / 2| ≤ A
      grind
    · change |a| ≤ A
      grind
    · change |b| ≤ A
      grind
  · grind
  · linarith
  assumption

/-- Inverse moments converge at the collision along every sequence in the unit disk. -/
theorem crossing_collision_inverse_expectation_seq {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 0)) (hz1 : ∀ n, ‖z n‖ ≤ 1) (hs : s < 0) :
    Tendsto (fun n => ∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, a, b] ![z n, 0, 1] c ^ s ∂P)
      atTop (𝓝 (∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, a, b] ![0, 0, 1] c ^ s ∂P)) := by
  let _  := hX.1
  let f (n : ℕ) (ω : Ω) := coulombMass γ (M ω) ![-γ / 2, a, b] ![z n, 0, 1] c
  have hf n : AEMeasurable (f n) P := gmc_coulombMass_aemeasurable hX hγ hγ2 hM _ _ _
  have hgfin  :=
    crossing_collision_mass_finite_ae a hγ hγ2 b hX c hM ha 0 hb hc (by simp)
  obtain ⟨C, hC, hbound⟩ := crossing_collision_inverse_uniform a hγ hγ2 b hX c hM (2 * s) (by linarith)
  exact lintegral_rpow_tendsto_of_uniform_moment hgfin hC.ne hf (gmc_coulombMass_aemeasurable hX hγ hγ2 hM _ _ _) (fun n =>
                         crossing_collision_mass_finite_ae a hγ hγ2 b hX c hM ha _ hb hc (hz1 n)) (tendstoInMeasure_of_tendsto_ae
                                                                                                         (fun n => (ENNReal.measurable_toReal.comp_aemeasurable (hf n)).aestronglyMeasurable) (by
                                                                                                           filter_upwards [(by
                                                                                                               filter_upwards [coulomb_mass_pos_finite_ae hX hγ hγ2 hM ![0, 1] (by simp) ![a, b] (by simp_all) hc,
                                                                                                                 gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
                                                                                                                 gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1,  ae_all_iff.mpr fun n => gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (z n) ] with ω hf h0 h1 hnω
                                                                                                               show Tendsto (fun n => coulombMass γ (M ω) ![-γ / 2, a, b] ![z n, 0, 1] c) atTop (𝓝 (coulombMass γ (M ω) ![-γ / 2, a, b] ![0, 0, 1] c))
                                                                                                               let C := ENNReal.ofReal ((1 / 2) ^ (γ * (-γ / 2)))
                                                                                                               refine tendsto_lintegral_of_dominated_convergence
                                                                                                                 (fun x => C * coulombWeight γ ![a, b] ![0, 1] c x)
                                                                                                                 (fun n => measurable_coulombWeight ..) ?_ ?_ ?_
                                                                                                               · intro n
                                                                                                                 have ha : ∀ᵐ x ∂(M ω), x ≠ z n := by rw [ae_iff]; simpa using hnω n
                                                                                                                 exact ha.mono (crossing_coulombWeight_le  a b c _ (hz1 n))
                                                                                                               · rw [lintegral_const_mul C (measurable_coulombWeight ..)]
                                                                                                                 exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.lt_top).ne
                                                                                                               · have ha : ∀ᵐ x ∂(M ω), x ≠ (0 : ℂ) := by rw [ae_iff]; simpa using h0
                                                                                                                 have ha1 : ∀ᵐ x ∂(M ω), x ≠ (1 : ℂ) := by rw [ae_iff]; simpa using h1
                                                                                                                 filter_upwards [ha, ha1] with x hx hx1
                                                                                                                 simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one]
                                                                                                                 have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left ..)
                                                                                                                 have hx0p : 0 < ‖x - 0‖ := by simp_all
                                                                                                                 have hr : ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - 0‖)) (γ * a) *
                                                                                                                     ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - 1‖)) (γ * b) *
                                                                                                                     ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * c) ≠ ⊤ := by
                                                                                                                   rw [(fun e => coulombWeight_rpow_ofReal e (div_pos hp hx0p)),
                                                                                                                     (fun e => coulombWeight_rpow_ofReal e (div_pos hp (norm_pos_iff.mpr (sub_ne_zero.mpr hx1)))), (fun e => coulombWeight_rpow_ofReal e hp)]
                                                                                                                   grind [ENNReal.mul_ne_top, ENNReal.ofReal_ne_top]
                                                                                                                 simp only [mul_assoc] at hr ⊢
                                                                                                                 exact ENNReal.Tendsto.mul_const ((show ContinuousAt (fun w : ℂ =>
                                                                                                                     ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - w‖)) ..) 0 by
                                                                                                                     change ContinuousAt (fun w : ℂ =>
                                                                                                                       (ENNReal.ofReal _) ^ (γ * _)) 0
                                                                                                                     apply ENNReal.continuous_rpow_const.continuousAt.comp
                                                                                                                     apply ENNReal.continuous_ofReal.continuousAt.comp
                                                                                                                     apply ContinuousAt.div continuousAt_const
                                                                                                                     · fun_prop
                                                                                                                     simp_all).tendsto.comp hz) (Or.inr hr)), hgfin] with ω hω hωfin
                                                                                                           exact (ENNReal.continuousAt_toReal hωfin).tendsto.comp hω)) (Or.inr ⟨by linarith, hs⟩) fun n => hbound _ (hz1 n)

include hμ

/-- The half-charge specialization of physical classification follows from the
literal BPZ conclusion; its probabilistic normalization has no remaining input. -/
theorem gammaHalf_zero_channel_of_gauss_solution {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H) (hs : 2 * Q γ + γ / 2 < a + b + c) (hT : IsRealGaussSolution (gaussParameterA γ (γ / 2) a b c)
      (gaussParameterB γ (γ / 2) a b c) (gaussParameterC γ (γ / 2) a)
       fun z => fourPointT P M γ μ (-γ / 2) a b c z ) :
    let A := gaussParameterA γ (γ / 2) a b c
    let B := gaussParameterB γ (γ / 2) a b c
    let C := gaussParameterC γ (γ / 2) a
    ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-γ / 2) a b c z =
      structureConstant P M γ μ (a - γ / 2) b c *
        (‖gaussFMinus H A B C z‖ ^ 2 + gaussCoefficientRatio A B C * ‖gaussFPlus H A B C z‖ ^ 2) := by
  have hs0 : 2 * Q γ < a + b + c - γ / 2 := by linarith only [hs]
  have hlim : Tendsto (fourPointT P M γ μ (-γ / 2) a b c) (𝓝 0) (𝓝 (structureConstant P M γ μ (a - γ / 2) b c)) := by
      rw [← fourPointT_zero_eq_structureConstant γ a hγ hγ2 hμ (by linarith only [ha, hγ]) hb hc hs0 hX hM]
      have hp : 0 < fourPointSExp γ (-γ / 2) a b c := by
        unfold fourPointSExp
        apply div_pos _ hγ
        linarith only [hs0]
      have ht : Tendsto (fun z => ∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, a, b] ![z, 0, 1] c ^ (-fourPointSExp γ (-γ / 2) a b c) ∂P) (𝓝 0) (𝓝 (∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, a, b] ![0, 0, 1] c ^ (-fourPointSExp γ (-γ / 2) a b c) ∂P)) := by
          apply tendsto_iff_seq_tendsto.mpr
          intro z hz
          obtain ⟨N, hN⟩ := eventually_atTop.mp (by
              have ht := continuous_norm.continuousAt.tendsto.comp hz
              simp at ht
              exact (ht.eventually_lt_const zero_lt_one).mono fun _ h => h.le)
          apply (tendsto_add_atTop_iff_nat N).mp
          exact crossing_collision_inverse_expectation_seq a hγ hγ2 b hX c hM ha hb hc _ (hz.comp (tendsto_add_atTop_nat N)) (fun n => hN _ (by linarith)) (neg_neg_of_pos hp)
      obtain ⟨C, hC, hbound⟩ := crossing_collision_inverse_uniform a hγ hγ2 b hX c hM (-fourPointSExp ..) (neg_nonpos.mpr hp.le)
      unfold fourPointT
      simpa only [ENNReal.rpow_eq_pow, neg_div, Function.comp_def] using
        ((ENNReal.continuousAt_toReal (lt_of_le_of_lt (hbound 0 (by simp)) hC).ne).tendsto.comp ht).const_mul _
  dsimp only
  intro z hz
  have hzrep := real_gauss_solution_physical_normalization hH hγ hγ2 (Or.inl rfl) hs ha hb hc hT (continuousAt_of_tendsto_nhds hlim) z hz
  simp only [neg_div] at hzrep ⊢
  rw [fourPointT_zero_eq_structureConstant γ a hγ hγ2 hμ (by linarith only [ha, hγ]) hb hc hs0 hX hM] at hzrep
  exact hzrep

omit hγ2 ha hc hb

/-- Unconditional crossing theorem, with precisely the statement of `DOZZ.gammaHalf_crossing`. -/
theorem gammaHalf_crossing {α' α : ℝ} (hγ₂ : γ < 2) (hεlo : γ / 2 < ε) (hεhi : ε < 2 / γ) (hα : α < Q γ) (hα' : α' < Q γ) (hs : 2 * Q γ < α + α' + ε - γ / 2) :
    structureConstant P M γ μ (α' - γ / 2) ε α =
        gammaHalfCrossingMultiplier γ μ α' ε α *
          structureConstant P M γ μ α' (ε + γ / 2) α ∧
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α := by
  obtain ⟨H, hH⟩ := gauss_hypergeometric_exists
  have hbpz := degenerateFourPoint_BPZ (α₂ := ε) hγ (Or.inl rfl) hγ₂ hμ hα' (by unfold Q; linarith) hα (by linarith) hX hM
  have hdiag := gammaHalf_zero_channel_of_gauss_solution α' hγ hγ₂ ε hX α hμ hM hα' (by grind [Q]) hα hH (by linarith only [hs]) (by grind)
  let a := gaussParameterA γ (γ / 2) α' ε α
  let b := gaussParameterB γ (γ / 2) α' ε α
  let c := gaussParameterC γ (γ / 2) α'
  let d₀ := structureConstant P M γ μ (α' - γ / 2) ε α
  let d₁ := d₀ * gaussCoefficientRatio a b c
  let u := Real.Gamma c * Real.Gamma (c - a - b) *
    (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
  let w := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
    (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
  let x := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
  let e₁ :=  -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * ε)).re  * structureConstant P M γ μ (ε + γ / 2) α' α
  obtain ⟨ha, hab, hbc, hc1, hδ, hδ1, _, hK₂⟩ :=
    gauss_physical_parameter_range (α₂ := ε) hγ hγ₂ (Or.inl rfl) (by linarith) hα' (by unfold Q; linarith) hα
  obtain ⟨hcn, hδn, _⟩ := crossing_gammaHalf_parameter_guards α' hγ hγ₂ α hα' hα hεhi hs
  have hratio := gaussCoefficientRatio_mul_K₂_add_K₁_eq_zero c hK₂.ne'
  have htransfer := gauss_diagonal_one_basis_of_constraint hH d₀ d₁ hcn hδn (by grind)
  have hone := gammaHalf_one_channel_of_full_unreflected H P X M γ μ α' ε α hγ hγ₂ hX hM (gammaHalf_full_unreflected_formula hH α' α hγ hμ hγ₂ hX hεlo hεhi hα' hα (by linarith) hM)
  have hex := crossing_diagonal_coefficient_extraction a b c d₀ d₁ e₁
    ha (by linarith) (lt_trans ha hab) (by linarith) (by linarith) hc1 hδ hδ1 hcn hδn (by
      grind [gaussK₁, gaussK₂]) (crossing_one_channel_coefficients_unique hH (d₀ * u ^ 2 + d₁ * w ^ 2) (structureConstant P M γ μ (ε - γ / 2) α' α) e₁ hδn (by grind)).2.symm
  have hfull : structureConstant P M γ μ (α' - γ / 2) ε α =
      gammaHalfCrossingMultiplier γ μ α' ε α *
        structureConstant P M γ μ α' (ε + γ / 2) α := by
    dsimp [e₁] at hex
    rw [show structureConstant P M γ μ _ α' α =
      structureConstant P M γ μ α' (ε + γ / 2) α by
        rw [residue_structureConstant_eq_unitVolume, residue_structureConstant_eq_unitVolume]
        have heS : sExp γ (ε + γ / 2) α' α = sExp γ α' (ε + γ / 2) α := by
          unfold sExp
          ring
        have hpQ : ε + γ / 2 < Q γ := by unfold Q; linarith
        have hsym := unitVolumeStructureConstant_symmetric_extended hX α' α hγ hγ₂ hM (by
            refine ⟨hpQ, hα', hα, ?_⟩
            apply lt_trans (neg_neg_of_pos (by
                unfold sExp
                bound))
            positivity)
        grind, ← mul_assoc, show  lR _ * lR _ / (lR _ * lR _)  * (-μ * (planarGaussConstant _ _).re) = gammaHalfCrossingMultiplier γ μ α' ε α by
        grind [gammaHalfCrossingMultiplier, crossing_planarGauss_real, lFun_ofReal_re_eq_lR]] at hex
    assumption
  exact ⟨hfull, by
      let s := sExp γ (α' - γ / 2) ε α
      have hr : sExp γ α' (ε + γ / 2) α = s + 1 := by
        grind [sExp]
      have hleft : (α + α' + ε - γ / 2 - 2 * Q γ) / γ = s := by
        grind [sExp]
      have hright : (α + α' + ε + γ / 2 - 2 * Q γ) / γ = s + 1 := by
        grind
      have hG  := (Real.Gamma_pos_of_pos (div_pos (by linarith only [hs]) hγ : 0 < s)).ne'
      have hp  := (Real.rpow_pos_of_pos hμ (-s)).ne'
      have hpow : μ ^ (-(s + 1)) = μ ^ (-s) * μ⁻¹ := by
        rw [show -(s + 1) = -s + -1 by ring, Real.rpow_add hμ, Real.rpow_neg_one]
      rw [residue_structureConstant_eq_unitVolume,
        residue_structureConstant_eq_unitVolume, hr, hpow] at hfull
      grind [gammaHalfUnitCrossingMultiplier]⟩

end DOZZ.Proofs
