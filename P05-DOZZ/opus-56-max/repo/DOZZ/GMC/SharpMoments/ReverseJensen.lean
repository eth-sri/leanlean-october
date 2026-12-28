module

public import DOZZ.GMC.EquatorGFFChaosTransport
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.FiniteGaussianExponentialIntegrability
public import DOZZ.GMC.Annulus.PositiveRoot
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

abbrev GMCOpen := {U : Set ℂ // IsOpen U}

abbrev FiniteComplexMeasure := {μ : Measure ℂ // IsFiniteMeasure μ}

abbrev GMCTransportOutput := (TestFn → ℝ) × FiniteComplexMeasure

def gmcOutputCode (q : GMCTransportOutput) :
    (TestFn → ℝ) × (GMCOpen → ℝ≥0∞) :=
  (q.1, fun U => q.2.1 U.1)

variable {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
  {X : Ω → Distr} {P : Measure Ω} (hX : IsEquatorGFF P X) {ι : Type*} {P' : Measure Ω'}
  {X' : Ω' → Distr} {Φ : Ω → S → ℝ} (hX' : IsEquatorGFF P' X') (ν : Measure S) [Fintype ι]
  (hΦ : IsCenteredGaussianField P Φ) (A : Set S) {q γ : ℝ} {M : Ω → Measure ℂ} (B : Set S)
  (C : ℝ≥0) (hq : 0 < q) (hM : IsGMCOf P X γ M) {M' : Ω' → Measure ℂ} (h : S → ℝ≥0)
  (hM' : IsGMCOf P' X' γ M') (x : S) {y : S} (hx : x ∈ A) (hy : y ∉ A)

include hX hM

/-- Open-set masses of a finite chaos are measurable, by approximation with bounded continuous
distance cutoffs. -/
theorem gmc_open_mass_aemeasurable {U : Set ℂ} (hU : IsOpen U) :
    AEMeasurable (fun ω => M ω U) P := by
  classical
  rcases hM with ⟨hfinite, Xc, hXc, hconv⟩
  have hreal : AEMeasurable (fun ω => (M ω U).toReal) P := aemeasurable_of_tendsto_metrizable_ae atTop (fun n => gmc_test_integral_aemeasurable_of_IsGMCOf  γ hX ⟨hfinite, Xc, hXc, hconv⟩ ((gmcOpenApprox U hU) n)) (by
                                                 filter_upwards [] with ω
                                                 grind [gmcOpenApprox_integral_tendsto])
  rw [show (fun ω => M ω U) = fun ω => ENNReal.ofReal (M ω U).toReal by simp]
  fun_prop

include hX' hM'

/-- The open-mass finite-dimensional law extends from `Fin` to arbitrary finite index types. -/
theorem equatorGFF_GMC_open_mass_test_fintype_law {κ : Type*} [Fintype κ] {tests : ι → TestFn} {U : κ → Set ℂ} (hU : ∀ j, IsOpen (U j)) :
    Measure.map (fun ω => (fun i => X ω (tests i), fun j => M ω (U j))) P =
      Measure.map (fun ω => (fun i => X' ω (tests i), fun j => M' ω (U j))) P' := by
  classical
  let eι  := (Fintype.equivFin ι).symm
  let eκ  := (Fintype.equivFin κ).symm
  let baseX (ω : Ω) := (fun i => X ω (tests (eι i)), fun j => (M ω (U (eκ j))).toReal)
  let baseY (ω : Ω') := (fun i => X' ω (tests (eι i)), fun j => (M' ω (U (eκ j))).toReal)
  let reindex (q : (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card κ) → ℝ)) := (fun i => q.1 (eι.symm i), fun j => ENNReal.ofReal (q.2 (eκ.symm j)))
  have hbase : Measure.map baseX P = Measure.map baseY P' := by
    let toReal (q : (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card κ) → ℝ≥0∞)) := (q.1, fun j => (q.2 j).toReal)
    have htoReal : Measurable toReal := by fun_prop
    exact Eq.trans  (AEMeasurable.map_map_of_aemeasurable htoReal.aemeasurable (by
        apply (measurable_pi_iff.mpr fun i => (hX.2 (tests (eι i))).1).aemeasurable.prodMk
        apply AEMeasurable.of_eval
        intro j
        exact gmc_open_mass_aemeasurable hX hM (hU (eκ j)))).symm  ((congrArg _ (equatorGFF_GMC_open_mass_test_vector_law γ _ hX hX' hM hM' fun j => hU _)).trans (AEMeasurable.map_map_of_aemeasurable htoReal.aemeasurable (by
        apply (measurable_pi_iff.mpr fun i => (hX'.2 _).1).aemeasurable.prodMk
        apply AEMeasurable.of_eval
        intro j
        exact gmc_open_mass_aemeasurable hX' hM' (hU _))))
  have hmassX ω j : ENNReal.ofReal (M ω (U j)).toReal = M ω (U j) := by
    let  := hM.1 ω
    simp
  have hmassY ω j : ENNReal.ofReal (M' ω (U j)).toReal = M' ω (U j) := by
    let  := hM'.1 ω
    simp
  have hpost : Measurable reindex := by fun_prop
  have hmapX : Measure.map (fun ω => (fun i => X ω (tests i), fun j => M ω (U j))) P =
      (Measure.map baseX P).map reindex := by
    rw [show (fun ω => (fun i => X ω _, fun j => M ω _)) = reindex ∘ baseX by grind]
    exact (AEMeasurable.map_map_of_aemeasurable hpost.aemeasurable (by
        apply (measurable_pi_iff.mpr fun i => (hX.2 _).1).aemeasurable.prodMk
        apply AEMeasurable.of_eval
        intro j
        exact ENNReal.measurable_toReal.comp_aemeasurable
          (gmc_open_mass_aemeasurable hX hM (hU _)))).symm
  have hmapY : Measure.map (fun ω => (fun i => X' ω (tests i), fun j => M' ω (U j))) P' =
      (Measure.map baseY P').map reindex := by
    rw [show (fun ω => (fun i => X' ω _, fun j => M' ω _)) = reindex ∘ baseY by grind]
    exact (AEMeasurable.map_map_of_aemeasurable hpost.aemeasurable (by
        apply (measurable_pi_iff.mpr fun i => (hX'.2 _).1).aemeasurable.prodMk
        apply AEMeasurable.of_eval
        intro j
        exact ENNReal.measurable_toReal.comp_aemeasurable
          (gmc_open_mass_aemeasurable hX' hM' (hU _)))).symm
  grind

/-- The joint law of the distribution-valued field and its finite GMC is determined by the
finite-dimensional laws of test evaluations and open-set masses. -/
theorem equatorGFF_GMC_law_transport (hγ : 0 < γ) (hγ2 : γ < 2) (H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞) (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2)) :
    ∫⁻ ω, H (fun f => X ω f) (M ω) ∂P =
      ∫⁻ ω', H (fun f => X' ω' f) (M' ω') ∂P' := by
  classical
  rcases equatorGFF_GMC_measurable_version hX hγ hγ2 hM with
    ⟨N, hNmeas, hNfinite, hNM⟩
  rcases equatorGFF_GMC_measurable_version hX' hγ hγ2 hM' with
    ⟨N', hN'meas, hN'finite, hN'M'⟩
  have hN : IsGMCOf P X γ N := by
    rcases hM with ⟨_, Xc, hXc, hconv⟩
    refine ⟨hNfinite, Xc, hXc, fun f => ?_⟩
    exact tendstoInMeasure_integral_after_ae_measure_change _ (hNM.mono fun _ h => h.symm) (hconv f)
  have hN' : IsGMCOf P' X' γ N' := by
    rcases hM' with ⟨_, Xc, hXc, hconv⟩
    refine ⟨hN'finite, Xc, hXc, fun f => ?_⟩
    exact tendstoInMeasure_integral_after_ae_measure_change _ (hN'M'.mono fun _ h => h.symm) (hconv f)
  let Crect : Set (Set ((TestFn → ℝ) × (GMCOpen → ℝ≥0∞))) :=
    Set.image2 (· ×ˢ ·) (measurableCylinders fun _  => ℝ) (measurableCylinders fun _  => ℝ≥0∞)
  let mTarget : MeasurableSpace ((TestFn → ℝ) × (GMCOpen → ℝ≥0∞)) :=
    MeasurableSpace.pi.prod MeasurableSpace.pi
  let mOutput : MeasurableSpace GMCTransportOutput :=
    mTarget.comap gmcOutputCode
  let : MeasurableSpace GMCTransportOutput := mOutput
  let outX : Ω → GMCTransportOutput := fun ω =>
    (X ω, ⟨N ω, hNfinite ω⟩)
  let outY : Ω' → GMCTransportOutput := fun ω =>
    (X' ω, ⟨N' ω, hN'finite ω⟩)
  have hCrectGen : MeasurableSpace.generateFrom Crect = mTarget := generateFrom_eq_prod (generateFrom_measurableCylinders) (generateFrom_measurableCylinders) (by
                                                                 refine ⟨fun _ => Set.univ, ?_, ?_⟩
                                                                 · intro n
                                                                   exact univ_mem_measurableCylinders _
                                                                 · ext x
                                                                   simp) (by
                                                                 refine ⟨fun _ => Set.univ, ?_, ?_⟩
                                                                 · intro n
                                                                   exact univ_mem_measurableCylinders _
                                                                 · ext x
                                                                   simp)
  let Coutput : Set (Set GMCTransportOutput) :=
    Set.preimage gmcOutputCode '' Crect
  have hOutputGen : mOutput = MeasurableSpace.generateFrom Coutput := by
    grind [MeasurableSpace.comap_generateFrom]
  have hOutputPi : IsPiSystem Coutput := by
    intro A hA B hB hAB
    rcases hA with ⟨A', hA', rfl⟩
    rcases hB with ⟨B', hB', rfl⟩
    refine ⟨A' ∩ B', isPiSystem_measurableCylinders.prod isPiSystem_measurableCylinders A' hA' B' hB' ?_, ?_⟩
    · rcases hAB with ⟨q, hq⟩
      exact ⟨gmcOutputCode q, by assumption⟩
    rfl
  have hcode : Measurable gmcOutputCode := Measurable.of_comap_le le_rfl
  have houtX : Measurable outX := by
    rw [measurable_iff_comap_le]
    change mOutput.comap outX ≤ _
    rw [show mOutput = mTarget.comap gmcOutputCode by rfl,
      MeasurableSpace.comap_comp]
    exact (show Measurable _ by
        apply Measurable.prodMk
        · exact measurable_pi_iff.mpr fun f => (hX.2 f).1
        · apply measurable_pi_iff.mpr
          intro U
          exact (Measure.measurable_coe U.2.measurableSet).comp hNmeas).comap_le
  have houtY : Measurable outY := by
    rw [measurable_iff_comap_le]
    change mOutput.comap outY ≤ _
    rw [show mOutput = mTarget.comap gmcOutputCode by rfl,
      MeasurableSpace.comap_comp]
    exact (show Measurable _ by
        apply Measurable.prodMk
        · exact measurable_pi_iff.mpr fun f => (hX'.2 f).1
        · apply measurable_pi_iff.mpr
          intro U
          exact (Measure.measurable_coe U.2.measurableSet).comp hN'meas).comap_le
  have hforgetMeasure : Measurable (fun q : GMCTransportOutput => (q.2.1 : Measure ℂ)) := by
    let : ∀ q : GMCTransportOutput, IsFiniteMeasure q.2.1 := fun q => q.2.2
    apply Measurable.measure_of_isPiSystem (by rfl) isPiSystem_isOpen
    · intro s hs
      exact (measurable_pi_iff.mp (measurable_snd.comp hcode)) ⟨s, hs⟩
    · have h := (measurable_pi_iff.mp (measurable_snd.comp hcode))
        ⟨Set.univ, isOpen_univ⟩
      assumption
  have hHout : Measurable (fun q : GMCTransportOutput => H q.1 q.2.1) := hH.comp (by
      apply Measurable.prodMk
      · exact measurable_fst.comp hcode
      assumption)
  calc
    _ =
        ∫⁻ ω, H (X ω) (N ω) ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hNM] with ω hω
          rw [hω]
    _ = ∫⁻ q, H q.1 q.2.1 ∂(Measure.map outX P) := by
      grind [lintegral_map]
    _ = ∫⁻ q, H q.1 q.2.1 ∂(Measure.map outY P') := by rw [show Measure.map outX P = Measure.map outY P' by
                                                           let  := hX.1
                                                           let  := hX'.1
                                                           apply MeasureTheory.ext_of_generate_finite Coutput hOutputGen hOutputPi
                                                           · intro S hS
                                                             rcases hS with ⟨R, hR, rfl⟩
                                                             rcases hR with ⟨A, hA, B, hB, rfl⟩
                                                             rcases (mem_measurableCylinders A).1 hA with ⟨s, As, hAs, rfl⟩
                                                             rcases (mem_measurableCylinders B).1 hB with ⟨t, Bs, hBs, rfl⟩
                                                             let vX : Ω → (s → ℝ) × (t → ℝ≥0∞) := fun ω =>
                                                               (fun i => X ω i.1, fun j => N ω j.1.1)
                                                             let vY : Ω' → (s → ℝ) × (t → ℝ≥0∞) := fun ω =>
                                                               (fun i => X' ω i.1, fun j => N' ω j.1.1)
                                                             have hvXmeas : AEMeasurable vX P := by
                                                               apply (measurable_pi_iff.mpr fun i  => (hX.2 _).1).aemeasurable.prodMk
                                                               apply AEMeasurable.of_eval
                                                               intro j
                                                               exact gmc_open_mass_aemeasurable hX hN j.1.2
                                                             have hvYmeas : AEMeasurable vY P' := by
                                                               change AEMeasurable (fun ω =>
                                                                 _) P'
                                                               apply (measurable_pi_iff.mpr fun i : s => (hX'.2 _).1).aemeasurable.prodMk
                                                               apply AEMeasurable.of_eval
                                                               intro j
                                                               exact gmc_open_mass_aemeasurable hX' hN' j.1.2
                                                             have hAB  := hAs.prod hBs
                                                             have hprob : P (vX ⁻¹' (As ×ˢ Bs)) = P' (vY ⁻¹' (As ×ˢ Bs)) := by
                                                               have h := congrArg (fun μ  => μ (As ×ˢ Bs)) (equatorGFF_GMC_open_mass_test_fintype_law hX hX' hN hN' fun j => j.1.2 : Measure.map vX P = Measure.map ..)
                                                               grind [Measure.map_apply_of_aemeasurable]
                                                             have hSmeas : @MeasurableSet GMCTransportOutput mOutput
                                                                 (gmcOutputCode ⁻¹' (cylinder s As ×ˢ cylinder t Bs)) := by
                                                               rw [hOutputGen]
                                                               apply MeasurableSpace.measurableSet_generateFrom <;> grind
                                                             have hpreX : outX ⁻¹' (gmcOutputCode ⁻¹'
                                                                 (cylinder s As ×ˢ cylinder t Bs)) = vX ⁻¹' (As ×ˢ Bs) := by
                                                               ext ω
                                                               have hsrestrict : s.restrict (X ω) = fun i  => X ω i.1 := by
                                                                 funext i
                                                                 rfl
                                                               have htrestrict : t.restrict (fun U  => N ω U.1) =
                                                                   fun j  => N ω j.1.1 := by
                                                                 funext j
                                                                 rfl
                                                               simp [outX, gmcOutputCode, vX, hsrestrict, htrestrict]
                                                             have hpreY : outY ⁻¹' (gmcOutputCode ⁻¹'
                                                                 (cylinder s As ×ˢ cylinder t Bs)) = vY ⁻¹' (As ×ˢ Bs) := by
                                                               ext ω
                                                               have hsrestrict : s.restrict (X' ω) = fun i  => X' ω i.1 := by
                                                                 funext i
                                                                 rfl
                                                               have htrestrict : t.restrict (fun U  => N' ω U.1) =
                                                                   fun j : t => N' ω j.1.1 := by
                                                                 funext j
                                                                 rfl
                                                               simp [outY, gmcOutputCode, vY, hsrestrict, htrestrict]
                                                             simp_all
                                                           simp]
    _ = ∫⁻ ω', H (X' ω') (N' ω') ∂P' := by
      rw [lintegral_map hHout houtY]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hN'M'] with ω hω
      rw [hω]

omit hX hM hX' hM'

/-- Two independent copies of `Φ`, one on `A` and one off `A`, plus an independent common scalar. -/
def gluedField {Ω S : Type*} (Φ : Ω → S → ℝ) (A : Set S)
    (q : Ω × Ω × ℝ) (x : S) : ℝ :=
  A.indicator (Φ q.1) x + Aᶜ.indicator (Φ q.2.1) x + q.2.2

/-- A centered Gaussian scalar of arbitrary variance times fixed coefficients is a centered jointly
Gaussian family. -/
theorem gluedField_scalar_mul (c : ι → ℝ) :
    IsCenteredJointlyGaussian (gaussianReal 0 C)  fun z i => c i * z  := by
  refine ⟨inferInstance, fun i => (measurable_id.const_mul _).aemeasurable, fun a => ?_⟩
  rw [show (fun z  => ∑ i, a i * (c i * z)) = fun z => (∑ i, a i * c i) * z by
      grind [Finset.sum_mul]]
  refine ⟨(memLp_id_gaussianReal 2).const_mul _,
    ⟨.mk ((∑ i, a i * c i) ^ 2) (sq_nonneg _) * C, ?_⟩⟩
  grind [gaussianReal_map_const_mul]

include hΦ

/-- A coordinate of the field restricted to the set `B` is square-integrable. -/
theorem gluedField_memLp_indicator :
    MemLp (fun ω => B.indicator (Φ ω) x) 2 P := by
  by_cases hx : x ∈ B
  · simpa only [Set.indicator_of_mem hx] using  by simpa using ((hΦ.2 1 fun _ => x).2.2 fun _ => 1).1 
  measurability

/-- A coordinate of the field restricted to the set `B` has mean zero. -/
theorem gluedField_integral_indicator :
    ∫ ω, B.indicator (Φ ω) x ∂P = 0 := by
  by_cases hx : x ∈ B
  · simpa only [Set.indicator_of_mem hx] using  by
        obtain ⟨_, _, hmean, _⟩ :=
          coordinate_mean_variance (hΦ.2 1 fun _ => x) 0
        assumption 
  simp_all

omit hΦ

/-- A set indicator is multiplication by the indicator of the constant `1`. -/
theorem gluedField_indicator_eq_mul {S : Type*} (B : Set S) (f : S → ℝ) (x : S) :
    B.indicator f x = B.indicator (fun _ => 1) x * f x := by
  by_cases hx : x ∈ B <;> simp [hx]

/-- Reassociation of the three summands of the glued field. -/
theorem gluedField_eq_add {Ω S : Type*} (Φ : Ω → S → ℝ) (A : Set S) (q : Ω × Ω × ℝ) (x : S) :
    gluedField Φ A q x = A.indicator (Φ q.1) x + (Aᶜ.indicator (Φ q.2.1) x + q.2.2) :=
  add_assoc _ _ _

include hΦ

/-- The mixed second moment of the glued field splits into the two piece moments and the scalar
variance. -/
theorem gluedField_covariance_eq :
    ∫ q, gluedField Φ A q x * gluedField Φ A q y ∂ P.prod (P.prod (gaussianReal 0 C))  =
       ∫ ω, A.indicator (Φ ω) x * A.indicator (Φ ω) y ∂P  +
        ( ∫ ω, Aᶜ.indicator (Φ ω) x * Aᶜ.indicator (Φ ω) y ∂P  + C) := by
  have hP  := (hΦ.2 0 Fin.elim0).1
  have hmemR : ∀ t : S, MemLp (fun r  => _ + r.2) 2
      (P.prod (gaussianReal 0 C)) := fun t =>
    ((gluedField_memLp_indicator hΦ Aᶜ t).comp_fst _).add ((memLp_id_gaussianReal 2).comp_snd P)
  have hscalar : ∫ z, z * z ∂ gaussianReal 0 C  = C := by
      have h := variance_of_integral_eq_zero (X := fun z : ℝ => z) (μ := gaussianReal 0 C)
        measurable_id.aemeasurable (by simp)
      grind [variance_fun_id_gaussianReal]
  simp only [gluedField_eq_add]
  refine (gaussianCovariance_prod_add  (gluedField_memLp_indicator hΦ ..) (gluedField_memLp_indicator hΦ ..) (hmemR x) (hmemR y) (gluedField_integral_indicator hΦ ..) (gluedField_integral_indicator hΦ ..)).trans ?_
  rw [gaussianCovariance_prod_add (P₁ := P) (U₂ := fun z => z) (V₂ := fun z => z) (gluedField_memLp_indicator hΦ Aᶜ x) (gluedField_memLp_indicator hΦ Aᶜ y) (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2) (gluedField_integral_indicator hΦ Aᶜ x) (gluedField_integral_indicator hΦ Aᶜ y)]
  unfold gaussianCovariance
  grind

include hx in
/-- Inside `A`, the glued covariance is the original covariance plus the scalar variance. -/
theorem gluedField_covariance_of_mem_of_mem (hy : y ∈ A) :
    ∫ q, gluedField Φ A q x * gluedField Φ A q y ∂ P.prod (P.prod (gaussianReal 0 C))  =
       ∫ ω, Φ ω x * Φ ω y ∂P  + C := by
  rw [gluedField_covariance_eq  hΦ ..]
  simp_all

include hy

/-- Outside `A`, the glued covariance is the original covariance plus the scalar variance. -/
theorem gluedField_covariance_of_notMem_of_notMem (hx : x ∉ A) :
    ∫ q, gluedField Φ A q x * gluedField Φ A q y ∂ P.prod (P.prod (gaussianReal 0 C))  =
       ∫ ω, Φ ω x * Φ ω y ∂P  + C := by
  rw [gluedField_covariance_eq  hΦ ..]
  simp_all

include hx in
/-- Across the two pieces, the glued covariance is exactly the scalar variance. -/
theorem gluedField_covariance_of_mem_of_notMem :
    ∫ q, gluedField Φ A q x * gluedField Φ A q y ∂(P.prod (P.prod (gaussianReal 0 C))) = C := by
  rw [gluedField_covariance_eq (y := y) hΦ A C x]
  simp_all

omit hΦ hy

/-- The exponential of a sum splits off one factor from a weighted Wick density. -/
theorem gluedField_wick_factor (t : ℝ≥0∞) (a b : ℝ) :
    t * ENNReal.ofReal (Real.exp (b + a)) =
      ENNReal.ofReal (Real.exp a) * (t * ENNReal.ofReal (Real.exp b)) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ring

include hΦ

/-- Where the glued field equals a copy of `Φ` plus the scalar, its Wick density is the scalar
exponential times the Wick density of that copy. -/
theorem gluedField_wick_integrand {q : Ω × Ω × ℝ} {ω : Ω} (hg : gluedField Φ A q x = Φ ω x + q.2.2) :
     h x  * ENNReal.ofReal (Real.exp (γ * gluedField Φ A q x - γ ^ 2 / 2 *
        ∫ q', gluedField Φ A q' x ^ 2 ∂ P.prod (P.prod (gaussianReal 0 C)) )) =
      ENNReal.ofReal (Real.exp (γ * q.2.2 - γ ^ 2 / 2 * C)) *
        ( h x  * ENNReal.ofReal
          (Real.exp (γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P))) := by
  rw [hg, show ∫ q, gluedField Φ A q x ^ 2 ∂ P.prod (P.prod (gaussianReal 0 C))  =  ∫ ω, Φ ω x ^ 2 ∂P  + C by
      by_cases hx : x ∈ A
      · grind [gluedField_covariance_of_mem_of_mem]
      grind [gluedField_covariance_of_notMem_of_notMem], show γ * (Φ ω x + q.2.2) - γ ^ 2 / 2 * ( ∫ ω', Φ ω' x ^ 2 ∂P  + C) =
       γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P  + (γ * q.2.2 - γ ^ 2 / 2 * C) by ring, gluedField_wick_factor]

/-- The Wick mass of the glued field is the scalar exponential times the sum of the two
independent piece masses. -/
theorem gluedField_fieldChaosMass (hA : MeasurableSet A) (q : Ω × Ω × ℝ) :
    fieldChaosMass (P.prod (P.prod (gaussianReal 0 C))) (gluedField Φ A) ν h γ q =
      ENNReal.ofReal (Real.exp (γ * q.2.2 - γ ^ 2 / 2 * C)) *
        (fieldChaosMass P Φ (ν.restrict A) h γ q.1 +
          fieldChaosMass P Φ (ν.restrict Aᶜ) h γ q.2.1) := by
  unfold fieldChaosMass
  refine (lintegral_add_compl _ hA).symm.trans ?_
  rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  · refine setLIntegral_congr_fun hA fun x hx => ?_
    refine gluedField_wick_integrand hΦ A C h x ?_
    simp_all [gluedField]
  · refine setLIntegral_congr_fun hA.compl fun x hx => ?_
    refine gluedField_wick_integrand hΦ A C h x ?_
    simp [gluedField, Set.indicator_of_notMem  hx, Set.indicator_of_mem hx]

omit hΦ

include hq

/-- Algebraic rearrangement of the Hölder bound into the reverse Jensen inequality. -/
theorem reverseJensen_rearrange {N J I : ℝ≥0∞} (hN0 : N ≠ 0) (hNt : N ≠ ⊤) (hJt : J ≠ ⊤) (h : N ≤ J ^ (q / (q + 1)) * I ^ (1 / (q + 1))) :
    J ^ (-q) ≤ N ^ (-q - 1) * I := by
  have hq1 : 0 < q + 1 := by linarith
  have h1 : N ^ (q + 1) ≤ J ^ q * I := by
    have h2 := ENNReal.rpow_le_rpow h hq1.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hq1.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ hq1.ne', one_div_mul_cancel hq1.ne', ENNReal.rpow_one] at h2
  rw [show -q - 1 = -(q + 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
  calc _ = (N ^ (q + 1))⁻¹ * N ^ (q + 1) * (J ^ q)⁻¹ := by
        rw [ENNReal.inv_mul_cancel (by positivity) (ENNReal.rpow_ne_top_of_nonneg hq1.le hNt), one_mul]
    _ ≤ (N ^ (q + 1))⁻¹ * (J ^ q * I) * (J ^ q)⁻¹ := by gcongr
    _ = (N ^ (q + 1))⁻¹ * I * (J ^ q * (J ^ q)⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (by
                                      rintro rfl
                                      simp_all)) hJt).ne' (ENNReal.rpow_ne_top_of_nonneg hq.le hJt), mul_one]

/-- Reverse Jensen for negative powers: for a finite nonzero measure, the `(-q)`-th power of the
integral is at most `ν univ ^ (-q-1)` times the integral of the `(-q)`-th power. -/
theorem ennreal_lintegral_rpow_neg_le [IsFiniteMeasure ν] (hν : ν ≠ 0) {f : S → ℝ≥0∞} (hf : AEMeasurable f ν) :
    (∫⁻ x, f x ∂ν) ^ (-q) ≤  ν Set.univ  ^ (-q - 1) * ∫⁻ x,  f x  ^ (-q) ∂ν := by
  by_cases hI : ∫⁻ x, (f x) ^ (-q) ∂ν = ⊤
  · simp_all
  by_cases hJ : ∫⁻ x, f x ∂ν = ⊤
  · simp_all
  exact reverseJensen_rearrange hq (fun h => hν (Measure.measure_univ_eq_zero.mp h)) (by simp) hJ (lintegral_one.symm.trans_le ((lintegral_congr_ae ((show ∀ᵐ x ∂ν, f x ^ (q / (q + 1)) * (f x ^ (-q)) ^ (1 / (q + 1)) = 1 by
                                                                                                 filter_upwards [((Filter.mp_mem (ae_lt_top' (by fun_prop) hI) (Filter.univ_mem' (id fun x hx hx0 => False.elim (Eq.mp (Eq.trans (congrFun' (congrArg LT.lt (Eq.trans (congrFun' (congrArg HPow.hPow hx0) _) (ENNReal.zero_rpow_of_neg (by linarith)))) ∞) (lt_self_iff_false._simp_1 ∞)) hx)))) : ∀ᵐ x ∂ν, f x ≠ 0), (by filter_upwards [ae_lt_top' hf hJ] with x hx using hx.ne)] with x hx0 hxt
                                                                                                 rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hx0 hxt, show q / (q + 1) + -q * (1 / (q + 1)) = 0 by ring, ENNReal.rpow_zero]).mono fun _ hx => hx.symm)).trans_le (ENNReal.lintegral_mul_norm_pow_le hf (hf.pow_const _) (by positivity) (by positivity) (by field_simp))))

include hX

/-- At a fixed cutoff, every inverse moment of the cutoff mass of a set of positive finite
reference mass is bounded by the reference mass and the largest circle variance on the set. -/
theorem regularizedGMC_inverse_moment_le_variance {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (r V : ℝ) {A : Set ℂ} (hA : MeasurableSet A) (hA0 : gmcReferenceMeasure A ≠ 0) (hAtop : gmcReferenceMeasure A ≠ ⊤) (hV : ∀ x ∈ A, gaussianVariance P (fun ω => Xc ω x r) ≤ V) :
    ∫⁻ ω,  regularizedGMC P Xc γ r ω A  ^ (-q) ∂P ≤
       gmcReferenceMeasure A  ^ (-q) * ENNReal.ofReal (Real.exp (γ ^ 2 * (q ^ 2 + q) / 2 * V)) := by
  have hP  := hX.1
  calc _ ≤  gmcReferenceMeasure A  ^ (-q - 1) *
          (ENNReal.ofReal (Real.exp (γ ^ 2 * (q ^ 2 + q) / 2 * V)) * gmcReferenceMeasure A) := ((lintegral_mono (show ∀ (ω : Ω),  regularizedGMC P Xc γ r ω A  ^ (-q) ≤  gmcReferenceMeasure A  ^ (-q - 1) * ∫⁻ x in A,  gmcCircleWickDensity P Xc γ r ω x  ^ (-q) ∂gmcReferenceMeasure by
      intro ω
      have hfin : IsFiniteMeasure (gmcReferenceMeasure.restrict A) :=
        ⟨by rw [Measure.restrict_apply_univ]; grind⟩
      have hν0 : gmcReferenceMeasure.restrict A ≠ 0 := by
        simp_all
      have hW : AEMeasurable (gmcCircleWickDensity P Xc γ r ω)
          (gmcReferenceMeasure.restrict A) :=
        ((measurable_gmcCircleWickDensity hXc ..).comp
          (measurable_const.prodMk measurable_id)).aemeasurable
      grind [regularizedGMC_mass_eq_wick_lintegral, ennreal_lintegral_rpow_neg_le, Measure.restrict_apply_univ])).trans_eq (lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.mpr hA0) hAtop))).trans (by
          gcongr
          have hP  := hX.1
          have hfin : IsFiniteMeasure (gmcReferenceMeasure.restrict A) :=
            ⟨by rw [Measure.restrict_apply_univ]; grind⟩
          have hmeas : Measurable (Function.uncurry fun (ω : Ω) (x : ℂ) =>
               gmcCircleWickDensity P Xc γ r ω x  ^ (-q)) :=
            ENNReal.continuous_rpow_const.measurable.comp
              (measurable_gmcCircleWickDensity hXc ..)
          rw [lintegral_lintegral_swap hmeas.aemeasurable]
          exact LE.le.trans_eq (by
                  apply setLIntegral_mono' hA
                  intro x hx
                  rw [gmcCircleWickDensity_moment hX hXc ..]
                  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
                  rw [show γ ^ 2 * ((-q) ^ 2 - -q) / 2 = γ ^ 2 * (q ^ 2 + q) / 2 by ring]
                  grind [mul_le_mul_of_nonneg_left, mul_nonneg, sq_nonneg]) (setLIntegral_const _ _))
    _ =  gmcReferenceMeasure A  ^ (-q) *
          ENNReal.ofReal (Real.exp (γ ^ 2 * (q ^ 2 + q) / 2 * V)) := by
        rw [show  gmcReferenceMeasure A  ^ (-q) =
       gmcReferenceMeasure A  ^ (-q - 1) * gmcReferenceMeasure A by
            calc _ =  gmcReferenceMeasure A  ^ ( -q - 1  + 1) := by
                  simp
              _ = _ := (ENNReal.rpow_add _ _ hA0 hAtop).trans (by simp)]
        ring

end DOZZ.Proofs
