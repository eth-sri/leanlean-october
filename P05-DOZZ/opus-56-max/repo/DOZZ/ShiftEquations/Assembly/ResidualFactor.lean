module

public import DOZZ.ShiftEquations.Gluing.ReflectedWrapper
public import DOZZ.ShiftEquations.FirstStrip.Closed
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.ShiftEquations.Residual.Calibration
import DOZZ.Roots.CubeContinuation
import DOZZ.ShiftEquations.Strip.SmallPower
import DOZZ.Brownian.Lateral.ReflectionJointLaw
import DOZZ.Complex.Basic
import DOZZ.ShiftEquations.Strip.Representative
import DOZZ.ShiftEquations.Strip.CoulombBounds
import DOZZ.ShiftEquations.Shift.Reflection
import DOZZ.ShiftEquations.Shift.ShiftGluing
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Topology.DiscreteSubset
public import DOZZ.Brownian.Reflection.RtheorIdentification
public import DOZZ.Roots.Normalization
public import DOZZ.ShiftEquations.Residual.Slice
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.ShiftEquations.DualFirstCase.Assembly
public import DOZZ.ShiftEquations.Shifts.Seeds.Continuation
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.ShiftEquations.Strip.OriginLimit
import DOZZ.FourPoint.Reflected.Normalization
import DOZZ.FourPoint.Reflected.SourceLateralWitness
import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
import DOZZ.Correlations.Symmetry.SymmetricExtended
import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
import DOZZ.Hypergeom.ODE.CutPlanePathIndependence
import DOZZ.Hypergeom.ODE.ConnectionAnalyticContinuation
import DOZZ.Hypergeom.GaussConnectionMinus
import DOZZ.Hypergeom.PhysicalRange
import DOZZ.FourPoint.Diagonal.Assembly
import Mathlib.Tactic
public import DOZZ.ShiftEquations.Reflection.RbarContinuity
public import DOZZ.Statements.FourPoint.FourPointT
import DOZZ.Correlations.Tails.IndependentProductLaw
public import DOZZ.FourPoint.Crossing.GammaHalfCrossing
public import DOZZ.FourPoint.Dual.FullFusion
public import DOZZ.FourPoint.SeedOne.Assembly
public import DOZZ.ShiftEquations.Shifts.Rtheor

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal
universe u

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {γ : ℝ}
  {M : Ω → Measure ℂ} {α μ ε η α' : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hα : α < Q γ)
  (hε : ε < Q γ) (hα' : α' < Q γ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
  (hs : 2 * Q γ + 2 / γ < α + ε + α')

include hγ hγ2 hμ hX hM

/-- **The reflected shift and gluing from the γ/2 crossing.** `hCross` is the unit-volume conjunct
of `gammaHalf_crossing`. -/
theorem structureConstant_reflected_shift_and_gluing_of_crossing (hη : 0 < η ∧ Q γ - 2 * η > γ) {α₂ α₃ : ℝ} (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ) (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ) (hCross : ∀ μ α' ε α , 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α , γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h , 0 < h ∧ ∃ C R ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α , 2 * η < α → α < Q γ →
                C (α : ℂ) =
                  (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α , γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ,
                C z = R z * C (2 * Q γ - z)) ∧
               ∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)  :=
  structureConstant_reflected_shift_and_gluing_of_shifts hγ hγ2 hμ hη hX hM hα₂ hα₃ (reflectionR_first_shift_meromorphic_of_crossing hγ hγ2 hμ hX hM hCross) (structureConstant_first_shift_strip_unconditional hγ hγ2 hμ hX hM hη α₃ hα₂ hα₃)

/-- **The residual factor from the first structure shift and the first-case dual structure shift.**
`hFirstStrip` is the conclusion of `DOZZ.structureConstant_first_shift_strip` at the given field, chaos and
coupling; `hDualStripFirstCase` is the first case `η ≤ γ/4` of the dual structure shift
(`structureConstant_dual_shift_strip_first_case`), restricted to its structure-constant clauses. -/
theorem unitVolume_residual_factor_eq_one_of_shifts {U : ℂ → ℂ} (hγirr : Irrational (γ ^ 2)) (hη : 0 < η ∧ Q γ - 2 * η > γ ∧ 3 * η < Q γ) (hU : IsUpsilon γ U) (hFirstStrip : ∀ η' ,  0 < η' ∧ Q γ - 2 * η' > γ  → ∀ α₂ α₃ ,
       Q γ - η' < α₂ ∧ α₂ < Q γ  →  Q γ - η' < α₃ ∧ α₃ < Q γ  →
      ∃ h , 0 < h ∧ ∃ C ,
        MeromorphicOn C {z | |z.im| < h} ∧
        (∀ α , 2 * η' < α → α < Q γ →
          C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
        ∀ᶠ z in codiscrete ℂ,
          C (z + γ / 2) =
            -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
              C (z - γ / 2)) (hDualStripFirstCase : ∀ η' ,  0 < η' ∧ Q γ - 2 * η' > γ  → η' ≤ γ / 4 → ∀ α₂ α₃ ,
       Q γ - η' < α₂ ∧ α₂ < Q γ  →  Q γ - η' < α₃ ∧ α₃ < Q γ  →
      ∃ h , 0 < h ∧ ∃ C ,
        MeromorphicOn C {z | |z.im| < h} ∧
        (∀ α , 2 * η' < α → α < Q γ →
          C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
        ∀ᶠ z in codiscrete ℂ,
          C (z + 2 / γ) =
            -(1 / (Real.pi * dualMu γ μ)) *
              shiftCoeffA γ (2 / γ) z α₂ α₃ * C (z - 2 / γ)) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ cγ , cγ = 1 ∧
              ∀ α₁ α₂ α₃ ,
                Q γ - η < α₁ → α₁ < Q γ →
                Q γ - η < α₂ → α₂ < Q γ →
                Q γ - η < α₃ → α₃ < Q γ →
                   unitVolumeStructureConstant P M γ α₁ α₂ α₃  =
                    cγ * (μ ^  (sExp γ α₁ α₂ α₃ : ℂ)  /
                      Complex.Gamma (sExp γ α₁ α₂ α₃) *
                        dozzFormula γ μ U α₁ α₂ α₃) := by
  obtain ⟨hη0, hηγ, hη3⟩ := hη
  -- the small cube
  set η₀ : ℝ := min η (γ / 4) with hη₀
  have hη₀le : η₀ ≤ η := min_le_left ..
  have hη₀0 : 0 < η₀ := lt_min hη0 (by positivity)
  obtain ⟨A, hXcA, hAm, hA0, hBf, hBb, hInd, hLm, hIndL, hLat⟩ :=
    equatorGFF_lateral_GMC_decomposition hX hγ hγ2 hM
  have hSLP : IsSourceLateralProjection .. :=
    ⟨hX, hM, A, hXcA, hAm, hA0, hBf, hBb, hInd, hLm, hIndL, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨B, hB⟩ := exists_reflectionData_family hSLP hLat
  refine ⟨B, fun ω => lateralProjectedGMC .., hSLP, fun α _ => hB α, 1, rfl,
    fun α₁ α₂ α₃ h1 h2 h3 h4 h5 h6 => ?_⟩
  have hs : 0 < sExp γ α₁ α₂ α₃ := by
    unfold sExp
    apply div_pos <;> grind
  rw [one_mul]
  exact roots_unitVolume_of_cube hγ hγ2 hμ hη₀0 (by linarith) hU hX hM (by
      intro a b c ha1 ha2 hb1 hb2 hc1 hc2
      obtain ⟨c₀, hc₀⟩ := slice_constant_of_joint P M hγ hγ2 hγirr hμ ⟨hη₀0, (by linarith)⟩
        ⟨hb1, hb2⟩ ⟨hc1, hc2⟩ hU (by
          obtain ⟨h₁, hh₁, C₁, hC₁m, hC₁v, hC₁s⟩ := (hFirstStrip η₀ ⟨hη₀0, (by linarith)⟩ b c ⟨hb1, hb2⟩ ⟨hc1, hc2⟩)
          obtain ⟨h₂, hh₂, C₂, hC₂m, hC₂v, hC₂s⟩ := (hDualStripFirstCase η₀ ⟨hη₀0, (by linarith)⟩ (min_le_right ..) b c ⟨hb1, hb2⟩ ⟨hc1, hc2⟩)
          set h := min h₁ h₂ with hhdef
          have hh : 0 < h := lt_min hh₁ hh₂
          have hC₁m' : MeromorphicOn C₁ (horizontalStrip h) := fun z hz =>
            hC₁m z (lt_of_lt_of_le (show _ < h from hz) (min_le_left ..))
          set x₀ : ℝ := (2 * η₀ + Q γ) / 2 with hx₀
          have hgerm : ∀ w ∈ horizontalStrip h, C₁ =ᶠ[𝓝[≠] w] C₂ := fun w hw =>
            ShiftGluing.meromorphicOn_eventuallyEq_of_frequently hC₁m' (fun z hz =>
                     hC₂m z (show |z.im| < h₂ from lt_of_lt_of_le (hz) (min_le_right _ _)))
              (isPreconnected_horizontalStrip ) (by
              change _ < h
              simpa using hh) hw
              ((tendsto_ofReal_nhdsNE x₀).frequently (eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
                                                              fun t ht => (hC₁v t ht.1 ht.2).trans (hC₂v t ht.1 ht.2).symm)).frequently)
          -- the first shift near every point, in translation form
          have hdual : ∀ w ∈ horizontalStrip h, ∀ᶠ z in 𝓝[≠] w,
              C₁ (z + (2 / γ : ℝ)) = (-(1 / (Real.pi * dualMu γ μ)) *
                shiftCoeffA γ (2 / γ) z b c) * C₁ (z + ((-(2 / γ)) : ℝ)) := by
            intro w hw
            filter_upwards [(ShiftGluing.eventually_comp_add (z := w) (hgerm _ (add_ofReal_mem_horizontalStrip (2 / γ) hw))), (ShiftGluing.eventually_comp_add (z := w) (hgerm _ (add_ofReal_mem_horizontalStrip (-(2 / γ)) hw))), (eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hC₂s) w]
              with z h1 h2 h3
            aesop
          refine ⟨h / 2, half_pos hh, cutoffStrip _ C₁,
            meromorphicOn_cutoffStrip hC₁m' (half_le_self hh.le), fun α h1 h2 => ?_, ?_, ?_⟩
          · rw [cutoffStrip_of_lt (by simpa using half_pos hh)]
            exact hC₁v α h1 h2
          · refine (cutoff_relation_codiscrete hh (fun w _ => ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hC₁s) w).mono
                                                                        fun z hz => by
                                                                          aesop : ∀ w ∈ horizontalStrip h, ∀ᶠ z in 𝓝[≠] w,
              C₁ (z + (γ / 2 : ℝ)) = (-(1 / (Real.pi * μ)) *
                shiftCoeffA γ (γ / 2) z b c) * C₁ (z + (-(γ / 2) : ℝ)))).mono fun z hz => ?_
            rwa [show z + γ / 2 = z + ((γ / 2 : ℝ) : ℂ) by push_cast; ring,
              show z - γ / 2 = z + ((-(γ / 2) : ℝ) : ℂ) by push_cast; ring]
          · refine (cutoff_relation_codiscrete hh hdual).mono fun z hz => ?_
            rwa [show z + 2 / γ = z + ((2 / γ : ℝ) : ℂ) by push_cast; ring,
              show z - 2 / γ = z + ((-(2 / γ)) : ℝ) by push_cast; ring])
      exact slice_identity_calibrated P M hγ hγ2 hU ⟨hη₀0, (by linarith)⟩ ⟨hb1, hb2⟩ ⟨hc1, hc2⟩ hμ hX hM hc₀ a (by linarith) ha2) (roots_extended_cube hγ hη3 h1 h2 h3 h4 h5 h6) fun n hn => by
     grind

omit hγ hγ2 hμ hX hM

/-- Connection entry `u`: the coefficient of `G₋` in `F₋`. -/
def dualConnU (a b c : ℝ) : ℝ :=
  Real.Gamma c * Real.Gamma (c - a - b) * (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹

/-- Connection entry `v`: the coefficient of `G₊` in `F₋`. -/
def dualConnV (a b c : ℝ) : ℝ :=
  Real.Gamma c * Real.Gamma (a + b - c) * (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹

/-- Connection entry `w`: the coefficient of `G₋` in `F₊`. -/
def dualConnW (a b c : ℝ) : ℝ :=
  Real.Gamma (2 - c) * Real.Gamma (c - a - b) * (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹

/-- Connection entry `x`: the coefficient of `G₊` in `F₊`. -/
def dualConnX (a b c : ℝ) : ℝ :=
  Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹

include hγ hγ2 hμ hX hM hα hε hα' hs in
/-- **The two dual channels** (shared by both seeds). At a point of the seed domain, with `a, b, c`
the dual Gauss parameters of `(α, ε, α')`, `d₀ = C(α - 2/γ, ε, α')`, `d₁ = d₀ r(a, b, c)`,
`e₀ = C(ε - 2/γ, α, α')` and `e₁ = e₀ r'` (`r'` the ratio of [KRV, (Fundrelation)] for
`(ε, α, α')`): the mixed term of the transformed diagonal form vanishes and its two diagonal entries
are `e₀` and `e₁`. -/
theorem dual_two_channel_extraction :
    let a := gaussParameterA γ (2 / γ) α ε α'
    let b := gaussParameterB γ (2 / γ) α ε α'
    let c := gaussParameterC γ (2 / γ) α
    let d₀ := structureConstant P M γ μ (α - 2 / γ) ε α'
    let d₁ := d₀ * gaussCoefficientRatio a b c
    let e₀ := structureConstant P M γ μ (ε - 2 / γ) α α'
    let e₁ := e₀ * gaussCoefficientRatio (gaussParameterA γ (2 / γ) ε α α')
      (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε)
    d₀ * dualConnU a b c * dualConnV a b c + d₁ * dualConnW a b c * dualConnX a b c = 0 ∧
      e₀ = d₀ * dualConnU a b c ^ 2 + d₁ * dualConnW a b c ^ 2 ∧
      e₁ = d₀ * dualConnV a b c ^ 2 + d₁ * dualConnX a b c ^ 2 := by
  intro a b c d₀ d₁ e₀ e₁
  obtain ⟨H, hH⟩ := gauss_hypergeometric_exists
  obtain ⟨ha, hab, hbc, hc1, hδ, hδ1, -, hK₂⟩ :=
    gauss_physical_parameter_range hγ hγ2 (Or.inr rfl) hs hα hε hα'
  have hδn (n : ℤ) : c - a - b ≠ n := fun hn => seeds_ne_int_of_mem_Ioo hδ hδ1 n (by exact_mod_cast hn)
  -- the single-valuedness constraint and the vanishing mixed term
  have hratio := gaussCoefficientRatio_mul_K₂_add_K₁_eq_zero c hK₂.ne'
  have hcross : d₀ * dualConnU a b c * dualConnV a b c +
      d₁ * dualConnW a b c * dualConnX a b c = 0 := by
    grind [gaussK₁, gaussK₂, dualConnU, dualConnV, dualConnW, dualConnX]
  have htransfer := gauss_diagonal_one_basis_of_constraint hH d₀ d₁ (fun n hn => seeds_ne_int_of_mem_Ioo (by linarith) hc1 n (by exact_mod_cast hn)) hδn (by grind)
  -- the classification in the two channel orders
  have hclass₀ := degenerateFourPoint_diagonal_classification hH hγ hγ2 hμ (Or.inr rfl) hα hε hα' hs hX hM
  have he : ∀ z _,
      (d₀ * dualConnU a b c ^ 2 + d₁ * dualConnW a b c ^ 2) * _ +
        (d₀ * dualConnV a b c ^ 2 + d₁ * dualConnX a b c ^ 2) * _ =
          _ := fun z hz => ((htransfer z hz).symm.trans (by grind)).trans ((show ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(2 / γ)) α ε α' z =
      e₀ * ‖gaussGMinus H a b c z‖ ^ 2 + e₁ * ‖gaussGPlus H a b c z‖ ^ 2 by
      intro z hz
      obtain ⟨hm, hp⟩ := (show gaussFMinus H (gaussParameterA γ (2 / γ) ε α α') (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε) (1 - z) = gaussGMinus H (gaussParameterA γ (2 / γ) α ε α') (gaussParameterB γ (2 / γ) α ε α') (gaussParameterC γ (2 / γ) α) z ∧ gaussFPlus H (gaussParameterA γ (2 / γ) ε α α') (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε) (1 - z) = gaussGPlus H (gaussParameterA γ (2 / γ) α ε α') (gaussParameterB γ (2 / γ) α ε α') (gaussParameterC γ (2 / γ) α) z by
          have hA : gaussParameterA γ (2 / γ) ε α α' = gaussParameterA γ (2 / γ) α ε α' := by
            unfold gaussParameterA
            ring
          have hB : gaussParameterB γ (2 / γ) ε α α' = gaussParameterB γ (2 / γ) α ε α' := by
            unfold gaussParameterB
            ring
          have hCC :  gaussParameterC γ (2 / γ) ε  =
              1 +  gaussParameterA γ (2 / γ) α ε α'  +
                 gaussParameterB γ (2 / γ) α ε α'  - (gaussParameterC γ (2 / γ) α : ℂ) := by
            rw [dual_seed_channel_parameter α ε α' hγ.ne']
            push_cast
            ring
          unfold gaussFMinus gaussFPlus gaussGMinus gaussGPlus
          grind)
      grind [dual_fourPoint_reflection, degenerateFourPoint_diagonal_classification, one_sub_gaussCutPlane_subset_gaussCutPlane]) z hz)
  have huniq := crossing_one_channel_coefficients_unique hH _ e₀ e₁ hδn he
  grind

/-- **The dual reflection identity on the whole seed domain**, for every witness of `R(α₁)`, from
the complete statement of `dual_full_fusion_and_asymptotic` at universe `u`: near `Q` by the fusion
and the classification, then continued in the first charge. -/
theorem dual_reflection_identity_of_fusion
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ)
    (γ μ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : IsReflectionData P γ α₁ B Z)
    (hFusion : ∀ {Ω : Type u} [MeasurableSpace Ω]
      {H : ℂ → ℂ → ℂ → ℂ → ℂ}
      (_hH : IsGaussHypergeometricFamily H)
      P M X
      γ μ α₁ α₂ α₃ η ξ
      (_hγ : 0 < γ) (_hγ₂ : γ < 2) (_hμ : 0 < μ)
      (_hη : 0 < η) (_hη₂ : η < γ / 2) (_hξ : 0 < ξ) (_hξ₂ : ξ < 1)
      (_hαlo : Q γ - η < α₁) (_hαhi : α₁ < Q γ)
      (_hα₂ : α₂ < Q γ) (_hα₃ : α₃ < Q γ)
      (_hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
      (_hslack₁ :  4 / γ  * (Q γ - α₁) < ξ)
      (_hslack₂ :  4 / γ  * (Q γ - α₁) <
        (1 - ξ) * (4 - γ * α₁ - 2 * γ * η))
      (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
        ∃ Z ,
          IsSourceLateralProjection P X γ M Z ∧
          IsReflectionData P γ α₁ (B α₁) Z ∧
          let a := gaussParameterA γ (2 / γ) α₁ α₂ α₃
          let b := gaussParameterB γ (2 / γ) α₁ α₂ α₃
          let c := gaussParameterC γ (2 / γ) α₁
          let κ :=  4 / γ  * (Q γ - α₁)
          (∃ r : ℂ → ℝ,
            (∀ z, fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
              structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ +
                reflectionR P γ μ α₁ (B α₁) Z *
                  structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                     ‖z‖ ^ κ  + r z) ∧
              Tendsto (fun z => r z / ‖z‖ ^ κ)
                (nhdsWithin 0 {z  | z ≠ 0}) (nhds 0)) ∧
             ∀ z ∈ gaussCutPlane,
              fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
                structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
                    ‖gaussFMinus H a b c z‖ ^ 2 +
                  reflectionR P γ μ α₁ (B α₁) Z *
                    structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                      ‖gaussFPlus H a b c z‖ ^ 2 ) :
    structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) α₁ α₂ α₃)
          (gaussParameterB γ (2 / γ) α₁ α₂ α₃) (gaussParameterC γ (2 / γ) α₁) =
      reflectionR P γ μ α₁ B Z * structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ :=
  dual_reflection_identity_continuation hγ hγ2 hμ hα₂ hα₃ hX hM (fun β h1 h2 h3 B' Z' hB' => dual_reflection_identity_near_Q P X M γ μ β α₂ α₃ hγ hγ2 hμ
      h1 h2 hα₂ hα₃ h3 hX hM B' Z' hB' hFusion) hα₁ hs hB

include hγ hγ2 hα hε hα' hs

/-- **The second dual multiplier.** On the seed domain, `x det / u` is `dualCrossingL`
(`C₁ = 1 - δ`). -/
theorem dual_seed_two_multiplier :
    let a := gaussParameterA γ (2 / γ) α ε α'
    let b := gaussParameterB γ (2 / γ) α ε α'
    let c := gaussParameterC γ (2 / γ) α
    dualConnX a b c * (dualConnU a b c * dualConnX a b c - dualConnV a b c * dualConnW a b c) /
        dualConnU a b c = dualCrossingL γ ε α α' := by
  intro a b c
  obtain ⟨ha, hab, hbc, hc1, hδ, hδ1, -⟩ :=
    gauss_physical_parameter_range     hγ hγ2 (Or.inr rfl) hs hα hε hα'
  have hc : 0 < c := lt_trans (by linarith) hbc
  have hdet : dualConnU a b c * dualConnX .. - dualConnV .. * dualConnW .. =
      _ := crossing_connection_det_real  c b fun n hn => by
                                        have h := seeds_ne_int_of_mem_Ioo hc hc1 n
                                        simp_all fun n hn => seeds_ne_int_of_mem_Ioo hδ hδ1 n (by exact_mod_cast hn)
  -- the Gamma values in `u` and `x`
  rw [hdet, show dualConnX a b c * ((c - 1) / (c - a - b)) / dualConnU a b c =
       (c - 1) / (c - a - b)  * (Real.Gamma (2 - c) / Real.Gamma c) *
        (Real.Gamma (-(c - a - b)) / Real.Gamma (c - a - b)) * lR (c - a) * lR (c - b) by
      unfold dualConnX dualConnU lR
      grind, show  (c - 1) / (c - a - b)  * (Real.Gamma _ / Real.Gamma c) * (Real.Gamma _ / Real.Gamma _) * lR _ * lR _ = lR (-(c - a - b)) * lR (2 - c) / (lR (1 - c + b) * lR (1 - c + a)) by
      rw [dual_connection_second_multiplier_base (δ := c - a - b) c hc hc1 hδ hδ1, show 1 - c + b = 1 - (c - b) by ring,
        show 1 - c + a = 1 - (c - a) by ring,
        dual_lR_one_sub_eq_inv, dual_lR_one_sub_eq_inv]
      field_simp]
  -- `dualCrossingL`, with `C₁ = 1 + a + b - c`
  have hC := dual_seed_channel_parameter  α ε α' hγ.ne'
  unfold dualCrossingL
  simp only [lFun_ofReal_re_eq_lR]
  grind

include hμ hX hM in
/-- **The second dual crossing identity on the whole seed domain**, given the dual reflection
identity at the first charges `α` and `ε`. -/
theorem dual_seed_two_identity {Bε Bα : Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ} (hRIα : structureConstant P M γ μ (α - 2 / γ) ε α' *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) α ε α')
          (gaussParameterB γ (2 / γ) α ε α') (gaussParameterC γ (2 / γ) α) =
      reflectionR P γ μ α Bα Z * structureConstant P M γ μ (2 * Q γ - α - 2 / γ) ε α') (hRIε : structureConstant P M γ μ (ε - 2 / γ) α α' *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) ε α α')
          (gaussParameterB γ (2 / γ) ε α α') (gaussParameterC γ (2 / γ) ε) =
      reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α') :
    reflectionR P γ μ ε Bε Z *
        structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
      dualCrossingL γ ε α α' *
        reflectionR P γ μ α Bα Z *
          structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α' := by
  obtain ⟨hcross, -, hE⟩ := dual_two_channel_extraction hγ hγ2 hμ hα hε hα' hX hM hs
  have hL  :=
    dual_seed_two_multiplier hγ hγ2 hα hε hα' hs
  obtain ⟨ha, hab, hbc, hc1, hδ, -⟩ :=
    gauss_physical_parameter_range hγ hγ2 (Or.inr rfl) hs hα hε hα'
  have hu : dualConnU .. ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
                                       (by positivity)) (inv_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'))
                                       (by positivity)
  have hswap : structureConstant P M γ μ ( 2 * Q γ - α - 2 / γ  : ℝ) ε α' = structureConstant P M γ μ ε ( 2 * Q γ - α - 2 / γ  : ℝ) α' := by
      grind [sExp, residue_structureConstant_eq_unitVolume, unitVolumeStructureConstant_symmetric_extended, seeds_reflected_triple]
  -- `e₁ = d₁ x det / u = L d₁`
  grind

omit hγ hγ2 hα hε hα' hs

/-- **The second dual crossing seed** from the statement of the dual fusion
(`dual_full_fusion_and_asymptotic`, quantified over `Ω : Type u`). The conclusion is that of
`dual_crossing_seed_two`. -/
theorem dual_crossing_seed_two_of_fusion
    (hFusion : ∀ {Ω : Type u} [MeasurableSpace Ω]
      {H : ℂ → ℂ → ℂ → ℂ → ℂ}
      (_hH : IsGaussHypergeometricFamily H)
      (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
      (γ μ α₁ α₂ α₃ η ξ : ℝ)
      (_hγ : 0 < γ) (_hγ₂ : γ < 2) (_hμ : 0 < μ)
      (_hη : 0 < η) (_hη₂ : η < γ / 2) (_hξ : 0 < ξ) (_hξ₂ : ξ < 1)
      (_hαlo : Q γ - η < α₁) (_hαhi : α₁ < Q γ)
      (_hα₂ : α₂ < Q γ) (_hα₃ : α₃ < Q γ)
      (_hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
      (_hslack₁ : (4 / γ) * (Q γ - α₁) < ξ)
      (_hslack₂ : (4 / γ) * (Q γ - α₁) <
        (1 - ξ) * (4 - γ * α₁ - 2 * γ * η))
      (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
        ∃ Z : Ω → Measure ℝ,
          IsSourceLateralProjection P X γ M Z ∧
          IsReflectionData P γ α₁ (B α₁) Z ∧
          let a := gaussParameterA γ (2 / γ) α₁ α₂ α₃
          let b := gaussParameterB γ (2 / γ) α₁ α₂ α₃
          let c := gaussParameterC γ (2 / γ) α₁
          let κ := (4 / γ) * (Q γ - α₁)
          (∃ r : ℂ → ℝ,
            (∀ z, fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
              structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ +
                reflectionR P γ μ α₁ (B α₁) Z *
                  structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                    (‖z‖ ^ κ : ℝ) + r z) ∧
              Tendsto (fun z => r z / ‖z‖ ^ κ)
                (nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0}) (nhds 0)) ∧
            (∀ z ∈ gaussCutPlane,
              fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
                structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
                    ‖gaussFMinus H a b c z‖ ^ 2 +
                  reflectionR P γ μ α₁ (B α₁) Z *
                    structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                      ‖gaussFPlus H a b c z‖ ^ 2))
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α ε α' : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hα : α < Q γ) (hε : ε < Q γ) (hα' : α' < Q γ)
    (hs : 2 * Q γ + 2 / γ < α + ε + α')
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ Bε Bα ,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ ε Bε Z ∧
        IsReflectionData P γ α Bα Z ∧
        reflectionR P γ μ ε Bε Z *
            structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
          dualCrossingL γ ε α α' *
            reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α' := by
  obtain ⟨B, Z, hSLP, hB⟩ := exists_source_reflection_witness γ hγ hγ₂ hX hM
  exact ⟨B ε, B α, Z, hSLP, hB ε hε, hB α hα, dual_seed_two_identity hγ hγ₂ hμ hα hε hα' hX hM hs (dual_reflection_identity_of_fusion P X M γ μ α ε α' hγ hγ₂ hμ hα hε hα' hs hX hM
                                             _ Z (hB α hα) hFusion) (dual_reflection_identity_of_fusion P X M γ μ ε α α' hγ hγ₂ hμ hε hα hα' (by linarith)
                                             hX hM _ Z (hB ε hε) hFusion)⟩

theorem unitVolume_residual_factor_eq_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ) (U : ℂ → ℂ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hγirr : Irrational (γ ^ 2)) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ ∧ 3 * η < Q γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hU : IsUpsilon γ U) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ cγ , cγ = 1 ∧
              ∀ α₁ α₂ α₃ ,
                Q γ - η < α₁ → α₁ < Q γ →
                Q γ - η < α₂ → α₂ < Q γ →
                Q γ - η < α₃ → α₃ < Q γ →
                   unitVolumeStructureConstant P M γ α₁ α₂ α₃  =
                    cγ * (μ ^  (sExp γ α₁ α₂ α₃ : ℂ)  /
                      Complex.Gamma (sExp γ α₁ α₂ α₃) *
                        dozzFormula γ μ U α₁ α₂ α₃) := by
  refine unitVolume_residual_factor_eq_one_of_shifts hγ hγ2 hμ hX hM hγirr hη hU (fun η' hη' α₂ α₃ =>
      structureConstant_first_shift_strip_unconditional hγ hγ2 hμ hX hM hη' α₃) fun η' hη' hsmall α₂ α₃ hα₂ hα₃ => ?_
  obtain ⟨-, -, -, -, h, hh, C, -, hCm, -, hCv, -, -, -, hs⟩ :=
    structureConstant_dual_shift_strip_first_case γ μ hγirr hμ hγ hη' hγ2 hX hM hα₂ hsmall hα₃ (fun P M X γ μ α ε α' hγ hγ₂ hμ hα hε hα' hs => dual_crossing_seed_one M hγ hγ₂ hμ hα hε hα' hs) (fun P M X γ μ α ε α' hγ hγ₂ hμ hα hε hα' hs hX hM => dual_crossing_seed_two_of_fusion (fun hH P M X γ μ α₁ α₂ α₃ η ξ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hX => (fun hM => dual_full_fusion_and_asymptotic hH M α₁ h2 α₂ h1 α₃ h3 hX h10 h11 hM h12 h4 h5 h6 h7 h8 h9 h13 h14)) P M X γ μ α ε α' hγ hγ₂ hμ hα hε hα' hs hX hM) (fun P X M γ μ η hγ hγ2 hμ hη hX hM α₂ α₃ hα₂ hα₃ =>
        structureConstant_reflected_shift_and_gluing_of_crossing hγ hγ2 hμ hX hM hη hα₂ hα₃ fun μ' α' ε α hμ' h1 h2 h3 h4 h5 =>
           ((fun P X M γ μ α' ε α hγ hγ₂ hμ h1 h2 h3 h4 h5 hX => (fun hM => gammaHalf_crossing  hγ hX hμ hM hγ₂ h1 h2 h3 h4 h5)) P X M γ μ' α' ε α hγ hγ2 hμ' h1 h2 h3 h4 h5 hX hM).2) fun P γ μ α hγ hγ2 hμ hα hPole B Z => reflection_Rtheor_off_poles_of_seedTwo  hγ hγ2 hμ Z (fun P M X γ μ α ε α' hγ hγ₂ hμ hα hε hα' hs hX hM => dual_crossing_seed_two_of_fusion (fun hH P M X γ μ α₁ α₂ α₃ η ξ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hX => (fun hM => dual_full_fusion_and_asymptotic hH M α₁ h2 α₂ h1 α₃ h3 hX h10 h11 hM h12 h4 h5 h6 h7 h8 h9 h13 h14)) P M X γ μ α ε α' hγ hγ₂ hμ hα hε hα' hs hX hM) hα hPole B
  exact ⟨h, hh, C, hCm, hCv, hs⟩

end DOZZ.Proofs
