module

public import DOZZ.GMC.Construction.GMCGeneralTilt
public import DOZZ.GMC.Construction.RootedContinuousCutoff
public import Mathlib.MeasureTheory.Constructions.Projective
import DOZZ.GFFStructure.GaussianClosure
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.Construction.CircleAverageJointVersion
import DOZZ.GMC.Moments.InversionKernelLaw
import DOZZ.GMC.FiniteGaussianTilt
import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.Statements.GMC.GmcRootedMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.CompactOpen
import Mathlib.MeasureTheory.Measure.WithDensity
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace DOZZ.Proofs

abbrev RootedPair := (TestFn → ℝ) × C(ℂ, ℝ)

def rootedPairPath (q : RootedPair) : ℂ ⊕ TestFn → ℝ := fun i =>
  match i with
  | Sum.inl x => q.2 x
  | Sum.inr f => q.1 f

def continuousCircleProfileShift {Ω : Type*} (Z : Ω → C(ℂ, ℝ))
    (v : ℂ → ℝ) (hv : Continuous v) (t : ℝ) : Ω → C(ℂ, ℝ) := fun ω =>
  ⟨fun x => Z ω x + t * v x, (Z ω).continuous.add (continuous_const.mul hv)⟩

/-- The cutoff chaos associated with a continuous circle profile and a fixed variance function. -/
def continuousCircleCutoffMeasure (V : ℂ → ℝ) (γ : ℝ)
    (F : C(ℂ, ℝ)) : Measure ℂ :=
  volume.withDensity (fun x => ENNReal.ofReal
    (Real.exp (γ * F x - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ)))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (γ t : ℝ) {r : ℝ} {Z : Ω → C(ℂ, ℝ)}
  (hZ : Measurable Z) (hZae : ∀ x, (fun ω => Z ω x) =ᵐ[P] fun ω => Xc ω x r)

include hX hXc hZ hZae

/-- Fubini turns the coordinatewise-a.e. agreement of a continuous modification with the circle
witness into equality of their cutoff measures almost surely. -/
theorem continuousCircleCutoffMeasure_ae_eq_regularizedGMC :
    (fun ω => continuousCircleCutoffMeasure
      (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) γ (Z ω)) =ᵐ[P]
      fun ω => regularizedGMC P Xc γ r ω := by
  classical
  let _  := hX.1
  let V (x : ℂ) := ∫ ω', Xc ω' x r ^ 2 ∂P
  have hEqSet  :=
    measurableSet_eq_fun ((continuous_eval.measurable).comp (Measurable.prodMk (hZ.comp measurable_fst) measurable_snd)) (hXc.1 r)
  have hDensityProd : (fun p => ENNReal.ofReal
(Real.exp (γ * Z p.1 p.2 - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))) =ᵐ[P.prod volume]  fun p => ENNReal.ofReal
                         (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))  := by
    filter_upwards [ (Measure.ae_prod_iff_ae_ae hEqSet).2 ((Measure.ae_ae_comm hEqSet).2 (ae_of_all volume hZae)) ] with p hp
    grind
  filter_upwards [ Measure.ae_ae_of_ae_prod hDensityProd ] with ω hω
  exact withDensity_congr_ae hω

/-- A continuous profile shift multiplies its cutoff measure by the exponential of the shifted
profile. The equality is stated against the original circle witness and uses Fubini for the
coordinatewise-a.e. profile agreement. -/
theorem continuousCircleCutoffMeasure_shift_ae_eq_regularizedGMC_withDensity {v : ℂ → ℝ} (hv : Continuous v) :
    (fun ω => continuousCircleCutoffMeasure
      (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) γ
      (continuousCircleProfileShift Z v hv t ω)) =ᵐ[P]
      fun ω => (regularizedGMC P Xc γ r ω).withDensity
         fun x => ENNReal.ofReal (Real.exp (γ * t * v x))  := by
  classical
  let _  := hX.1
  let V (x : ℂ) := ∫ ω', Xc ω' x r ^ 2 ∂P
  let Zshift  := continuousCircleProfileShift Z v hv t
  let shiftDensity : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Zshift p.1 p.2 - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  let rawDensity : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  let insertWeight (x : ℂ) := ENNReal.ofReal (Real.exp (γ * t * v x))
  have hRawEval  := hXc.1 r
  have hEqSet  :=
    measurableSet_eq_fun ((continuous_eval.measurable).comp
                     (Measurable.prodMk (hZ.comp measurable_fst) measurable_snd)) hRawEval
  have hEach  :=
    ae_of_all volume hZae
  have hEqProd : ∀ᵐ p ∂P.prod volume, Z p.1 p.2 = _ :=
    (Measure.ae_prod_iff_ae_ae hEqSet).2 ((Measure.ae_ae_comm hEqSet).2 hEach)
  have hDensityProd : shiftDensity =ᵐ[P.prod volume]
      fun p => rawDensity p * insertWeight p.2 := by
    filter_upwards [hEqProd] with p hp
    have hExp : Real.exp (γ * Zshift p.1 p.2 - γ ^ 2 / 2 * V p.2) =
        Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) *
          Real.exp (γ * t * v p.2) := by
      have hlinear : γ * Zshift p.1 p.2 - γ ^ 2 / 2 * V p.2 =
           γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2  + γ * t * v p.2 := by
        rw [show Zshift p.1 p.2 = Z p.1 p.2 + t * v p.2 by
          rfl, hp]
        ring
      rw [hlinear, Real.exp_add]
    dsimp [shiftDensity, rawDensity, insertWeight]
    rw [hExp]
    exact Eq.trans (by ring_nf) (ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (le_of_lt (by unfold normPlus; positivity)) _)))
  have hDensityAE := Measure.ae_ae_of_ae_prod hDensityProd
  have hrawMeas ω : Measurable  fun x : ℂ => rawDensity (ω, x)  := by
    have hvariance : Measurable  fun x : ℂ => V x  := (show Measurable _ by fun_prop).stronglyMeasurable.integral_prod_right.measurable
    fun_prop [normPlus]
  filter_upwards [hDensityAE] with ω hω
  have hprofileMeasure  :=
    withDensity_congr_ae hω
  rw [continuousCircleCutoffMeasure, show regularizedGMC .. =
      volume.withDensity _ by rfl, Eq.symm (MeasureTheory.withDensity_mul volume (hrawMeas ω) (by fun_prop))]
  assumption

omit hX hXc hZ hZae in
theorem rootedPair_cylinder_generates :
    MeasurableSpace.generateFrom (Set.image (fun s : Set (ℂ ⊕ TestFn → ℝ) => rootedPairPath ⁻¹' s)
      (MeasureTheory.measurableCylinders (fun _ : ℂ ⊕ TestFn => ℝ))) =
    (inferInstance : MeasurableSpace RootedPair) := by
  rw [← MeasurableSpace.comap_generateFrom,
    MeasureTheory.generateFrom_measurableCylinders,
    show MeasurableSpace.comap .. = MeasurableSpace.prod .. by
      rw [MeasurableSpace.comap_process_pi, iSup_sum]
      change _ = MeasurableSpace.comap Prod.fst
          (inferInstance : MeasurableSpace (TestFn → ℝ)) ⊔
        MeasurableSpace.comap Prod.snd (borel C(ℂ, ℝ))
      simp only [rootedPairPath]
      rw [← (inferInstance : BorelSpace _).measurable_eq, MeasurableSpace.pi, ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
        Function.comp_def]
      grind]
  rfl

/-- Applying the continuous-profile law to the cutoff-measure map transports every measurable
nonnegative observable of the test field and cutoff chaos. The cutoff is represented using the
continuous modification; the preceding pair-law theorem allows its coordinates to agree only
almost surely, separately at each spatial point. -/
theorem equatorGFF_tilted_test_continuousCircle_cutoff_lintegral {L : Ω → ℝ} (hL : IsGaussianL2Limit P X L) (hcovCont : Continuous (fun x =>
      gaussianCovariance P (fun ω => Xc ω x r) L)) {H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞} (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2)) :
    (∫⁻ ω, H (fun f => X ω f)
      (continuousCircleCutoffMeasure (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) γ (Z ω))
      ∂P.withDensity (fun ω => ENNReal.ofReal (Real.exp
        (t * L ω - t ^ 2 / 2 * gaussianVariance P L)))) =
    ∫⁻ ω, H (fun f => X ω f + t * gaussianCovariance P (fun ω' => X ω' f) L)
      (continuousCircleCutoffMeasure (fun x => ∫ ω', Xc ω' x r ^ 2 ∂P) γ
        (continuousCircleProfileShift Z
          (fun x => gaussianCovariance P (fun ω' => Xc ω' x r) L) hcovCont t ω)) ∂P := by
  classical
  let _  := hX.1
  let V (x : ℂ) := ∫ ω', Xc ω' x r ^ 2 ∂P
  let cutoff  := continuousCircleCutoffMeasure V γ
  have hObs : Measurable (fun q : RootedPair => H q.1 (cutoff q.2)) :=
    hH.comp (Measurable.prodMk measurable_fst ((show Measurable (continuousCircleCutoffMeasure V γ) from (show Measurable (fun F : C(ℂ, ℝ) => volume.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * F x - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ)))) by
      have hV := (by
                  let q : ℂ → Ω → ℝ := fun x ω' => Xc ω' x r ^ 2
                  change Measurable fun x => ∫ ω', q x ω' ∂P
                  exact (show Measurable _ by
                      have hbase : Measurable _ :=
                        (hXc.1 r).comp measurable_swap
                      change Measurable fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2
                      rw [show (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) =
                          fun p => Xc p.2 p.1 r * Xc p.2 p.1 r by grind]
                      exact hbase.mul hbase).stronglyMeasurable.integral_prod_right.measurable)
      fun_prop [normPlus])).comp measurable_snd))
  let Zshift  := continuousCircleProfileShift Z (fun x =>
                          gaussianCovariance P (fun ω => Xc ..) L) hcovCont t
  let fieldShift : Ω → TestFn → ℝ := fun ω f => X ω f + t * (fun f =>
                                  gaussianCovariance P (fun ω => X ω f) L) f
  have hpairRight : Measurable (fun ω => (fieldShift ω, Zshift ω)) := by
    have hfield : Measurable fieldShift := by
      rw [measurable_pi_iff]
      intro f
      exact ((hX.2 f).1).add measurable_const
    have hZshift : Measurable Zshift := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro x
      exact ((ContinuousMap.measurable_eval x).comp hZ).add measurable_const
    fun_prop
  have hIntegral := congrArg (fun μ  =>
    ∫⁻ q, H q.1 (cutoff q.2) ∂μ) (show Measure.map (fun ω => ((fun f => X ω f), Z ω)) (P.withDensity (fun ω => ENNReal.ofReal (Real.exp (t * L ω - t ^ 2 / 2 * gaussianVariance ..))) : Measure Ω) = Measure.map (fun ω => ((fun f => X ω f + t * gaussianCovariance ..), continuousCircleProfileShift Z (fun x => gaussianCovariance P (fun ω' => Xc ..) L) hcovCont t ω)) P by
      classical
      let density : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp
        (t * L ω - t ^ 2 / 2 * gaussianVariance P L))
      let covCircle : ℂ → ℝ := fun x =>
        gaussianCovariance P (fun ω => Xc ω x r) L
      let pairLeft : Ω → RootedPair := fun ω => ((fun ω => X ω) ω, Z ω)
      let pairRight : Ω → RootedPair := fun ω => ((fun ω f => X ω f + t * (fun f =>
                                                gaussianCovariance P (fun ω => X ω f) L) f) ω, continuousCircleProfileShift Z covCircle hcovCont t ω)
      let evalOrig : Ω → ℂ ⊕ TestFn → ℝ := fun ω c =>
        testCircleCoordinate X Xc r c ω
      let evalShift : Ω → ℂ ⊕ TestFn → ℝ := fun ω c => evalOrig ω c +
        t * gaussianCovariance P (fun ω' => evalOrig ω' c) L
      let evalProfile : Ω → ℂ ⊕ TestFn → ℝ := fun ω => rootedPairPath (pairLeft ω)
      let evalProfileShift : Ω → ℂ ⊕ TestFn → ℝ := fun ω => rootedPairPath (pairRight ω)
      have hpairLeft : Measurable pairLeft := Measurable.prodMk (by
          rw [measurable_pi_iff]
          exact fun f => (hX.2 f).1) hZ
      have hpairRight : Measurable pairRight := Measurable.prodMk (by
          rw [measurable_pi_iff]
          intro f
          exact ((hX.2 f).1).add measurable_const) (by
          apply ContinuousMap.measurable_iff_eval.mpr
          intro x
          exact ((ContinuousMap.measurable_eval x).comp hZ).add measurable_const)
      have hEvalOrig : Measurable evalOrig := by
        rw [measurable_pi_iff]
        intro c
        cases c with
        | inl x => exact (hXc.1 r).comp (measurable_id.prodMk measurable_const)
        | inr f => exact (hX.2 f).1
      have hEvalShift : Measurable evalShift := by
        fun_prop
      have hLaw : Measure.map evalOrig (P.withDensity density) = Measure.map evalShift P := by
        classical
        let eval : Ω → _ := fun ω c => testCircleCoordinate X Xc r c ω
        let evalShift : Ω → _ := fun ω c => eval ω c +
          t * gaussianCovariance P (fun ω => eval ω c) L
        let density : Ω → _ := fun ω => ENNReal.ofReal (Real.exp
          (t * L ω - t ^ 2 / 2 * gaussianVariance P L))
        let μ  := Measure.map eval (P.withDensity density)
        let ν  := Measure.map evalShift P
        have hEval : Measurable eval := by
          rw [measurable_pi_iff]
          intro c
          cases c with
          | inl x =>
              exact (hXc.1 r).comp (measurable_id.prodMk measurable_const)
          | inr f => exact (hX.2 f).1
        have hEvalShift : Measurable evalShift := by
          fun_prop
        have hCylinder s S
            (hS : MeasurableSet S) :
            μ (MeasureTheory.cylinder s S) = ν (MeasureTheory.cylinder s S) := by
          let coord (i : s) := i.val
          let family : Ω → Option s → ℝ := fun ω i =>
            match i with
            | none => L ω
            | some j => eval ω (coord j)
          let project : (Option s → ℝ) → (∀ i : s, ℝ) := fun y i => y (some i)
          let F : (Option s → ℝ) → ℝ≥0∞ := S.indicator (fun _ => 1) ∘ project
          have hTilt := equatorGFF_finite_test_circle_tilt hX hXc r hL coord t F (by fun_prop)
          have hPreEval  :=
            (hS.cylinder).preimage hEval
          have hPreShift  :=
            (hS.cylinder).preimage hEvalShift
          have hLeft : μ (MeasureTheory.cylinder s S) =
              ∫⁻ ω, density ω * F (family ω) ∂P := by
            dsimp [μ]
            rw [Measure.map_apply hEval (hS.cylinder), withDensity_apply density hPreEval,
              ← lintegral_indicator hPreEval]
            apply lintegral_congr_ae
            exact ae_of_all _ fun ω => by
             have hproject : project (family ω) = s.restrict (eval ω) := by
               rfl
             by_cases hx : eval ω ∈ MeasureTheory.cylinder s S
             · simp_all [F]
             simp_all [F]
          have hRight : ν (MeasureTheory.cylinder s S) =
              ∫⁻ ω, F (fun i => family ω i + match i with
                | none => t * gaussianVariance P L
                | some j => t * gaussianCovariance P (fun ω => eval ω (coord j)) L) ∂P := by
            dsimp [ν]
            rw [Measure.map_apply hEvalShift (hS.cylinder)]
            calc
              _ =
                  ∫⁻ ω, (evalShift ⁻¹' MeasureTheory.cylinder s S).indicator
                    (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
                      simp_all
              _ = _ := by
                    rfl
          grind
        let C  :=
          MeasureTheory.measurableCylinders fun _ : ℂ ⊕ TestFn => ℝ
        have hCylinders : ∀ A ∈ C, μ A = ν A := by
          intro A hA
          obtain ⟨s, S, hS, rfl⟩ :=
            (MeasureTheory.mem_measurableCylinders (α := fun _ : ℂ ⊕ TestFn => ℝ) A).mp hA
          grind
        have hUnivC : Set.univ ∈ C :=
          MeasureTheory.univ_mem_measurableCylinders _
        have hνUniv : ν Set.univ = 1 := by
          simp
        exact @ext_of_generate_finite _ _ μ ν C
          ((MeasureTheory.generateFrom_measurableCylinders ).symm)
          MeasureTheory.isPiSystem_measurableCylinders ⟨by rw [show μ Set.univ = 1 by grind]; simp⟩ hCylinders (by grind)
      let μ  := Measure.map pairLeft (P.withDensity density)
      let ν  := Measure.map pairRight P
      have hCylinder s S
          (hS : MeasurableSet S) :
          μ (rootedPairPath ⁻¹' MeasureTheory.cylinder s S) =
            ν (rootedPairPath ⁻¹' MeasureTheory.cylinder s S) := by
        have hA  :=
          (hS.cylinder).preimage (show Measurable rootedPairPath by
            rw [measurable_pi_iff]
            intro i
            cases i with
            | inl x => exact (ContinuousMap.measurable_eval x).comp measurable_snd
            | inr f => exact (measurable_pi_apply f).comp measurable_fst)
        have hEventLeft :
            (evalProfile ⁻¹' MeasureTheory.cylinder s S) =ᵐ[P]
              (evalOrig ⁻¹' MeasureTheory.cylinder s S) := by
          filter_upwards [(by
              change ∀ᵐ ω ∂P,
                (fun i : s => evalProfile ω i) = (fun i : s => evalOrig ω i)
              simp only [funext_iff]
              rw [ae_all_iff]
              intro i
              cases i with
              | mk i hi =>
                  cases i with
                  | inl x =>
                      change _ =ᵐ[P] _
                      exact hZae x
                  | inr f => exact ae_of_all P fun _ => rfl)] with ω hω
          have hrestrict : s.restrict (evalProfile ω) = s.restrict (evalOrig ω) := by
            assumption
          simp_all
        have hEventRight :
            (evalProfileShift ⁻¹' MeasureTheory.cylinder s S) =ᵐ[P]
              (evalShift ⁻¹' MeasureTheory.cylinder s S) := by
          filter_upwards [(by
              change ∀ᵐ ω ∂P,
                (fun i : s => evalProfileShift ω i) = (fun i : s => evalShift ω i)
              simp only [funext_iff]
              rw [ae_all_iff]
              intro i
              cases i with
              | mk i hi =>
                  cases i with
                  | inl x =>
                      filter_upwards [hZae x] with ω hω
                      change _ + _ = Xc ω x r + t * covCircle x
                      grind
                  | inr f =>
                      exact ae_of_all P fun ω => by
                       rfl)] with ω hω
          have hrestrict : s.restrict (evalProfileShift ω) = s.restrict (evalShift ω) := by
            assumption
          simp_all
        exact ((Eq.trans (by
rw [Measure.map_apply hpairLeft hA]
rfl) (measure_congr ((withDensity_absolutelyContinuous P density).ae_le hEventLeft))).trans (by
have h := congrArg (fun m  =>
m (MeasureTheory.cylinder s S)) hLaw
rw [Measure.map_apply hEvalOrig hS.cylinder,
Measure.map_apply hEvalShift hS.cylinder] at h
assumption)).trans ((measure_congr hEventRight).symm.trans (by
rw [Measure.map_apply hpairRight hA]
rfl))
      let C  := Set.image
        (fun A  => rootedPairPath ⁻¹' A)
        (MeasureTheory.measurableCylinders fun _  => ℝ)
      have hνUniv : ν Set.univ = 1 := by
        simp
      have hμUniv : μ Set.univ = 1 := by
        have hMass : (P.withDensity density) Set.univ = P Set.univ := by
          have h := congrArg (fun m  => m Set.univ) hLaw
          rw [Measure.map_apply hEvalOrig MeasurableSet.univ,
            Measure.map_apply hEvalShift MeasurableSet.univ] at h
          assumption
        aesop
      exact @ext_of_generate_finite RootedPair _ μ ν C
        rootedPair_cylinder_generates.symm
        (by
          rintro A ⟨A', hA', rfl⟩ B ⟨B', hB', rfl⟩ hne
          refine ⟨A' ∩ B',
             MeasureTheory.isPiSystem_measurableCylinders  A' hA' B' hB' (by
              obtain ⟨q, hq⟩ := hne
              exact ⟨rootedPairPath q, hq⟩), ?_⟩
          rfl) ⟨by rw [hμUniv]; simp⟩ (by
          intro A hA
          obtain ⟨B, hB, rfl⟩ := hA
          obtain ⟨s, S, hS, rfl⟩ :=
            (MeasureTheory.mem_measurableCylinders B).mp hB
          grind) (by grind))
  rw [lintegral_map hObs (Measurable.prodMk (by
                      rw [measurable_pi_iff]
                      exact fun f => (hX.2 f).1) hZ), lintegral_map hObs hpairRight] at hIntegral
  assumption

end DOZZ.Proofs
