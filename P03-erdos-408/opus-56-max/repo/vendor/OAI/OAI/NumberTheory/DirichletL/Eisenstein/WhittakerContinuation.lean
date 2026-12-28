module

public import OAI.NumberTheory.DirichletL.Eisenstein.ScatteringCoefficients

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal RingOfIntegers Set

open scoped Topology Classical

section
variable (h : ActualEisensteinCubic.O)

lemma cuspWhittakerHeightFactor_analyticAt (s) (hs : 1<s.re) :
    AnalyticAt ℂ (fun w => cuspWhittakerHeightFactor w h) s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
  exact (show DifferentiableAt ℂ (fun w => ∫p,whittakerIntegrand (cuspFrequency h) w p∂whittakerProductVolume) w by
            let b : ℝ := (w.re+1)/2
            let ε : ℝ := (w.re-1)/4
            have hb : 1<b := by grind
            have hε : 0<ε := by positivity
            exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
                  («μ» := whittakerProductVolume) (F := whittakerIntegrand (cuspFrequency h))
                  (F' := whittakerIntegrandDeriv (cuspFrequency h))
                  (bound := fun p => ε⁻¹*(1+‖p.2‖^2)^(-b)) ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by grind))
                  (Eventually.of_forall (fun w => (whittakerIntegrand_continuous (cuspFrequency h) w).aestronglyMeasurable))
                  (whittakerIntegrand_integrable (cuspFrequency h) w hw)
                  (whittakerIntegrandDeriv_continuous (cuspFrequency h) w).aestronglyMeasurable
                  (Eventually.of_forall (fun p w hw => whittakerIntegrandDeriv_norm_bound (cuspFrequency h) w p b ε (by linarith) hε hw.le))
                  ((whittaker_bound_integrable b hb).const_mul ε⁻¹)
                  (Eventually.of_forall (fun p w _ => whittakerIntegrand_hasDerivAt (cuspFrequency h) w p))).2.differentiableAt).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with w hw
        exact (show ∫p,whittakerIntegrand (cuspFrequency h) w p∂whittakerProductVolume = ∫v in Set.Icc (5:ℝ) 6,(v:ℂ)^(-w-1)*sourceFourierKernel w (cuspFrequency h *v) by
            have hi := whittakerIntegrand_integrable (cuspFrequency h) w hw
            unfold whittakerProductVolume at hi ⊢
            rw [integral_prod _ hi]
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
            calc
              _ = _ := by
                grind [whittakerIntegrand_eq]
              _ = _ := integral_const_mul _ _).symm)

lemma kernelCuspFourierFamily_analyticAt_nonreal (a b)
    (ha : 0<a) (hab : a<b) (s) (hs : s.re≠1) (hi : s.im≠0) :
    AnalyticAt ℂ (kernelCuspFourierFamily h a b ha hab) s := (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := KernelQuotientL2) (F := ℂ)
    (kernelCuspFourier h) _).comp_of_eq
      (kernelLocalCorrectedSeed_analyticAt_nonreal kernelCuspAverageCompact
        kernelCuspAverageCompact_isCompact a b ha hab s hs hi) rfl

def nonzeroScatteringResidue  :=
  kernelCuspFourier h cubicEisensteinResidue /
    ((9*Real.sqrt 3/2:ℝ) *cuspWhittakerHeightFactor (4/3) h)

end

lemma kernelCuspFourierFamily_eq_upper (h : ActualEisensteinCubic.O) (hh : h≠0) :
    Set.EqOn (kernelCuspFourierFamily h 2 3 (by norm_num) (by norm_num))
      (fun s => ((9*Real.sqrt 3/2:ℝ):ℂ)*scatteringCoefficient s h*cuspWhittakerHeightFactor s h)
      {s : ℂ | 2<s.re ∧ 0<s.im} := by
  let domain : Set ℂ := {s | 2<s.re ∧ 0<s.im}
  have hopen : IsOpen {s : ℂ | 4<s.re ∧ 0<s.im} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  exact (show AnalyticOnNhd ℂ (kernelCuspFourierFamily h 2 3 (by norm_num) (by norm_num)) domain by
      intro s hs
      grind [kernelCuspFourierFamily_analyticAt_nonreal]).eqOn_of_preconnected_of_eventuallyEq (by
      intro s hs
      exact (analyticAt_const.mul (scatteringCoefficient_analyticOnNhd h s hs.1)).mul
        (cuspWhittakerHeightFactor_analyticAt h s (by grind))) (((convex_Ioi (2:ℝ)).linear_preimage Complex.reCLM.toLinearMap).inter
              ((convex_Ioi 0).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected (show (5+Complex.I)∈domain by norm_num [domain]) (show (kernelCuspFourierFamily h 2 3 (by norm_num) (by norm_num)) =ᶠ[𝓝 (5+Complex.I)] (fun s => (9*Real.sqrt 3/2:ℝ)*scatteringCoefficient s h*cuspWhittakerHeightFactor s h) by
      filter_upwards [hopen.mem_nhds (by norm_num)] with s hs
      exact kernelCuspFourierFamily_nonzero_of_initial_overlap h hh 2 3
        (by norm_num) (by norm_num) s (by linarith)
        (kernelEisensteinL2Correction_initial_overlap 2 3 (by norm_num) (by norm_num) s hs.1 hs.2))

section

open scoped ENNReal

theorem kernelCompact_projection_measure_bound (K) (hK : IsCompact K) :
    ∃N : ℕ,Measure.map (integralOrbitProjection globalKubotaKernel) (hyperbolicVolume.restrict K)≤
      (N:ℝ≥0∞) • integralQuotientVolume globalKubotaKernel := by
  choose e he heq using kernelQuotient_localHomeomorph
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun w => (e w).source) (fun w => (e w).open_source) (by
      intro w _
      exact Set.mem_iUnion.mpr ⟨w,he w⟩)
  have hinj (w : HyperbolicSpace) :
      Set.InjOn (integralOrbitProjection globalKubotaKernel) (e w).source := by
    rw [heq w]
    exact (e w).injOn
  refine ⟨t.card,Measure.le_iff.mpr ?_⟩
  intro B hB
  rw [Measure.map_apply (measurable_integralOrbitProjection _) hB,
    Measure.restrict_apply ((measurable_integralOrbitProjection _) hB),Measure.smul_apply]
  change hyperbolicVolume (integralOrbitProjection globalKubotaKernel ⁻¹' B ∩ K)≤
    t.card*integralQuotientVolume globalKubotaKernel B
  calc
    _ ≤ hyperbolicVolume (⋃w∈t, integralOrbitProjection globalKubotaKernel ⁻¹' B ∩ (e w).source) := by
      apply measure_mono
      rintro w ⟨hw,hK⟩
      obtain ⟨v,hv,hwv⟩ := Set.mem_iUnion₂.mp (ht hK)
      exact Set.mem_iUnion₂.mpr ⟨v,hv,hw,hwv⟩
    _ ≤ _ :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑_w∈t,integralQuotientVolume globalKubotaKernel B := by
      apply Finset.sum_le_sum
      intro w hw
      have hm := kernelProjection_measurePreserving_on (e w).source (e w).open_source.measurableSet (hinj w)
      rw [←Measure.restrict_apply ((measurable_integralOrbitProjection _) hB),
        ←Measure.map_apply (measurable_integralOrbitProjection _) hB,hm.map_eq]
      exact Measure.restrict_le_self B
    _ = _ := by simp

section

variable {α : Type*} [MeasurableSpace α] {«μ» ν : Measure α} {c : ℝ≥0∞}

variable (hc : c≠⊤) (h : ν≤c•«μ»)

def dominatedComplexL2 : Lp ℂ 2 «μ»→L[ℂ]Lp ℂ 2 ν where
  toFun := Lp.LpToLpOfMeasureLeSMul hc h
  map_add' := map_add (Lp.LpToLpOfMeasureLeSMul hc h)
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hc h (z•f),
      Lp.coeFn_LpToLpOfMeasureLeSMul hc h f,
      Lp.coeFn_smul z (Lp.LpToLpOfMeasureLeSMul hc h f),
      (Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_smul z f)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply,Pi.smul_apply] at *
    rw [h1,h3,h2,h4]
  cont := (Lp.LpToLpOfMeasureLeSMul hc h).continuous

variable (f : Lp ℂ 2 «μ»)

lemma dominatedComplexL2_ae :
    dominatedComplexL2 hc h f=ᵐ[ν]f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul hc h f

lemma dominatedComplexL2_norm_le :
    ‖dominatedComplexL2 hc h f‖≤c.toReal^((1:ℝ)/2)*‖f‖ := by
  apply ((Lp.LpToLpOfMeasureLeSMul hc h).le_opNorm f).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa  using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℂ) (p := 2) hc h

end

section
variable (K : Set HyperbolicSpace) (hK : IsCompact K)

def kernelCompactMultiplicity  :=
  (kernelCompact_projection_measure_bound K hK).choose

lemma kernelCompactMultiplicity_spec :
    Measure.map (integralOrbitProjection globalKubotaKernel) (hyperbolicVolume.restrict K)≤
      (kernelCompactMultiplicity K hK:ℝ≥0∞) • integralQuotientVolume globalKubotaKernel :=
  (kernelCompact_projection_measure_bound K hK).choose_spec

def kernelCompactPullbackCLM :
    KernelQuotientL2→L[ℂ]Lp ℂ 2 (hyperbolicVolume.restrict K) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (integralOrbitProjection globalKubotaKernel)
    ⟨measurable_integralOrbitProjection _,rfl⟩).toContinuousLinearMap.comp
      (dominatedComplexL2 (by simp : (kernelCompactMultiplicity K hK:ℝ≥0∞)≠⊤)
        (kernelCompactMultiplicity_spec K hK))

theorem kernelCompactPullbackCLM_ae
    (F) :
    kernelCompactPullbackCLM K hK F=ᵐ[hyperbolicVolume.restrict K]
      fun w => F (integralOrbitProjection globalKubotaKernel w) := by
  have hm : MeasurePreserving (integralOrbitProjection globalKubotaKernel)
      (hyperbolicVolume.restrict K)
      (Measure.map (integralOrbitProjection globalKubotaKernel) (hyperbolicVolume.restrict K)) :=
    ⟨measurable_integralOrbitProjection _,rfl⟩
  have he := dominatedComplexL2_ae
    (by simp : (kernelCompactMultiplicity K hK:ℝ≥0∞)≠⊤) (kernelCompactMultiplicity_spec K hK) F
  exact (Lp.coeFn_compMeasurePreserving _ hm).trans (hm.quasiMeasurePreserving.ae_eq_comp he)

end

lemma whittaker_bound_integrable_finite («μ») [IsFiniteMeasure «μ»]
    (b : ℝ) (hb : 1<b) :
    Integrable (fun p : ℝ × ℂ => (1+‖p.2‖^2)^(-b)) («μ».prod volume) := by
  have hv : Integrable (fun _ : ℝ => (1:ℝ)) «μ» := integrable_const _
  simpa  using hv.mul_prod (show Integrable (fun z : ℂ => (1+‖z‖^2)^(-b)) by
      convert (hyperbolicKernel_integrable (b:ℂ) hb).norm using 1
      funext z
      simp only [hyperbolicKernel,Complex.norm_cpow_eq_rpow_re_of_pos
        (by positivity : 0<1+‖z‖^2),Complex.neg_re,Complex.ofReal_re])

lemma scaledWhittakerIntegrand_integrable («μ») [IsFiniteMeasure «μ»]
    (ρ : BoundedContinuousFunction ℝ ℂ) (c) (freq s) (hs : 1<s.re) :
    Integrable (fun p : ℝ × ℂ => ρ p.1*whittakerIntegrand freq s (c*p.1,p.2)) («μ».prod volume) := by
  apply ((whittaker_bound_integrable_finite _ s.re hs).const_mul ‖ρ‖).mono'
  · exact ((ρ.continuous.comp continuous_fst).mul
      ((whittakerIntegrand_continuous freq s).comp (by fun_prop))).aestronglyMeasurable
  · exact Eventually.of_forall (fun p => by
      rw [norm_mul]
      exact mul_le_mul (ρ.norm_coe_le_norm p.1)
        (whittakerIntegrand_norm_bound freq s (c*p.1,p.2) s.re (by linarith) le_rfl)
        (norm_nonneg _) (norm_nonneg _))

lemma scaledWhittakerProduct_differentiableAt («μ») [IsFiniteMeasure «μ»]
    (ρ : BoundedContinuousFunction ℝ ℂ) (c) (freq s) (hs : 1<s.re) :
    DifferentiableAt ℂ
      (fun w => ∫p : ℝ × ℂ,ρ p.1*whittakerIntegrand freq w (c*p.1,p.2)∂«μ».prod volume) s := by
  let b : ℝ := (s.re+1)/2
  let ε : ℝ := (s.re-1)/4
  have hb : 1<b := by grind
  have hε : 0<ε := by positivity
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        («μ» := «μ».prod volume)
        (F := fun w (p : ℝ × ℂ) => ρ p.1*whittakerIntegrand freq w (c*p.1,p.2))
        (F' := fun w (p : ℝ × ℂ) => ρ p.1*whittakerIntegrandDeriv freq w (c*p.1,p.2))
        (bound := fun p => ‖ρ‖*(ε⁻¹*(1+‖p.2‖^2)^(-b))) (show {w : ℂ | b+ε<w.re}∈𝓝 s from (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by grind))
        (Eventually.of_forall (fun w =>
          ((ρ.continuous.comp continuous_fst).mul
            ((whittakerIntegrand_continuous freq w).comp (by fun_prop))).aestronglyMeasurable))
        (scaledWhittakerIntegrand_integrable «μ» ρ c freq s hs)
        ((ρ.continuous.comp continuous_fst).mul
          ((whittakerIntegrandDeriv_continuous freq s).comp (by fun_prop))).aestronglyMeasurable
        (Eventually.of_forall (fun p w hw => by
          rw [norm_mul]
          exact mul_le_mul (ρ.norm_coe_le_norm p.1)
            (whittakerIntegrandDeriv_norm_bound freq w (c*p.1,p.2) b ε (by linarith) hε hw.le)
            (norm_nonneg _) (norm_nonneg _)))
        (((whittaker_bound_integrable_finite _ b hb).const_mul ε⁻¹).const_mul ‖ρ‖)
        (Eventually.of_forall (fun p w _ =>
          (whittakerIntegrand_hasDerivAt freq w (c*p.1,p.2)).const_mul (ρ p.1)))).2.differentiableAt

lemma whittakerIntegrand_scale (c v : ℝ) (hc : 0<c) (hv : 0<v) (hcv : 5≤c*v)
    (freq s z) :
    c ^(s+1)*whittakerIntegrand (freq/c) s (c*v,z)=
      v ^(-s-1)*(hyperbolicKernel s z*ShortDraftTrace.breveE (-(freq*v)*z)) := by
  have hcn : (c:ℂ)≠0 := by exact_mod_cast hc.ne'
  rw [whittakerIntegrand_eq (freq/c) s (c*v) hcv z,Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hc.le hv.le]
  have he : -(freq/(c:ℂ)*((c:ℂ)*v))*z=-(freq*v)*z := by field_simp
  rw [he]
  have hp : (c:ℂ)^(s+1)*c^(-s-1)=1 := by
    rw [←Complex.cpow_add _ _ hcn,show s+1+(-s-1)=0 by ring,Complex.cpow_zero]
  grind

theorem cuspWeightedWhittakerInterval_differentiableAt (ρ : BoundedContinuousFunction ℝ ℂ)
    (a b : ℝ) (ha : 0<a) (freq s) (hs : 1<s.re) :
    DifferentiableAt ℂ
      (fun w => ∫v in Set.Icc a b,ρ v*(v:ℂ)^(-w-1)*sourceFourierKernel w (freq*v)) s := by
  have hc : ((5/a:ℝ):ℂ)≠0 := by exact_mod_cast show (5/a:ℝ)≠0 by positivity
  have hd := ((differentiableAt_id.add_const (1:ℂ)).const_cpow (Or.inl hc)).mul
    (scaledWhittakerProduct_differentiableAt (volume.restrict (Set.Icc a b)) ρ (5/a) (freq/(5/a:ℝ)) s hs)
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
  exact (show ((5/a:ℝ):ℂ)^(w+1)* ∫p : ℝ × ℂ,ρ p.1*whittakerIntegrand (freq/(5/a:ℝ)) w (5/a *p.1,p.2) ∂(volume.restrict (Set.Icc a b)).prod volume = ∫v in Set.Icc a b,ρ v*(v:ℂ)^(-w-1)*sourceFourierKernel w (freq*v) by
      rw [integral_prod _ (scaledWhittakerIntegrand_integrable (volume.restrict (Set.Icc a b)) ρ (5/a) (freq/(5/a:ℝ)) w hw),←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      have hvp : 0<v := ha.trans_le hv.1
      rw [←integral_const_mul]
      calc
        _ = ∫z : ℂ, ρ v*v^(-w-1) *
            (hyperbolicKernel w z*ShortDraftTrace.breveE (-(freq*v)*z)) := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun z => by
            dsimp only
            calc
              _ = ρ v*((5/a:ℝ)^(w+1)*whittakerIntegrand (freq/(5/a:ℝ)) w (5/a *v,z)) := by ring
              _ = _ := by rw [whittakerIntegrand_scale (5/a) v (by positivity) hvp (by
                  calc
                    5=_ := by field_simp
                    _ ≤ _ := mul_le_mul_of_nonneg_left hv.1 (by positivity)) freq w z]; ring)
        _ = _ := integral_const_mul _ _).symm

end

variable (ρ : BoundedContinuousFunction ℝ ℂ) (h : ActualEisensteinCubic.O)

def cuspWeightedFourierPhase (w)  :=
  ρ (hyperbolicHeight w)*cuspFourierPhase h w

lemma cuspWeightedFourierPhase_continuous :
    Continuous (cuspWeightedFourierPhase ρ h) :=
  (ρ.continuous.comp hyperbolicHeight_continuous).mul (cuspFourierPhase_continuous h)

lemma cuspWeightedFourierPhase_bound (w) :
    ‖cuspWeightedFourierPhase ρ h w‖≤‖ρ‖ := by
  rw [cuspWeightedFourierPhase,norm_mul,cuspFourierPhase_norm,mul_one]
  exact ρ.norm_coe_le_norm _
