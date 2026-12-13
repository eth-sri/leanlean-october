module

public import PDEFoundation.Sobolev.W1p.ConvexApprox.SmoothRepresentative

/-!
# Affine transport for convex-domain smoothing

Precomposition by each fixed convex-approximation sampling map transports weak
partial derivatives and weak gradients with the exact affine factor `1 - ε`.
-/

@[expose] public noncomputable section

open scoped Pointwise

/-!
# Averaging weak derivatives over a convex smoothing kernel

Compact local integrability and Fubini give the exact smoothing derivative identity.
-/

open scoped Pointwise

namespace PDE

private theorem integrableOn_comp_smul_add_for_weakSmoothing
    {d} {K} {u : Vec d → ℝ}
    {a : ℝ} (ha : 0 < a) b
    (hK : MeasurableSet K)
    (hu : MeasureTheory.IntegrableOn u
      (translateSet b (a • K)) MeasureTheory.volume) :
    MeasureTheory.IntegrableOn
      (fun x => u (a • x + b)) K MeasureTheory.volume := by
  have haNe := ha.ne'
  let V := translateSet b (a • K)
  have hV : MeasurableSet V := by
    have hpre :
        ⇑(Homeomorph.subRight b) ⁻¹' (a • K) = V := by
      ext x
      simp [V, mem_translateSet_iff_sub_mem]
    rw [← hpre]
    exact
      (Homeomorph.subRight b).toMeasurableEquiv.measurableSet_preimage.2
        ((Homeomorph.smulOfNeZero a haNe).toMeasurableEquiv.measurableSet_image.2
          hK)
  have hTranslated := (MeasureTheory.measurePreserving_add_right
        MeasureTheory.volume b).integrable_comp_of_integrable
            (hu.integrable_indicator hV)
  have hIndicatorEq :
      Set.indicator K (fun x => u (a • x + b)) =
        fun x => Set.indicator V u (a • x + b) := by
    funext x
    by_cases hx : x ∈ K
    · have hyV : a • x + b ∈ V :=
        ⟨a • x, Set.smul_mem_smul_set hx, rfl⟩
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hyV]
    · have hyV : a • x + b ∉ V := by
        intro hyV
        rcases hyV with ⟨w, hw, hyw⟩
        rcases Set.mem_smul_set.mp hw with
          ⟨x', hx', rfl⟩
        exact hx ((by
          simpa only [add_sub_cancel_right, smul_smul,
            inv_mul_cancel₀ haNe, one_smul] using congrArg
              (fun q => a⁻¹ • (q - b)) hyw) ▸ hx')
      simp only [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem hyV]
  refine
    (MeasureTheory.integrable_indicator_iff hK).1 ?_
  refine hIndicatorEq ▸ ?_
  exact hTranslated.comp_smul haNe

private theorem
    integrableOn_comp_convexApproxSample_of_locallyIntegrableOn_for_weakSmoothing
    {d} {U K}
    (hU : IsOpenBoundedConvexDomain U)
    {u : Vec d → ℝ}
    (hu : MeasureTheory.LocallyIntegrableOn
      u U MeasureTheory.volume)
    (hKU : K ⊆ U) (hK : IsCompact K)
    {x0 z} {r ε}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 ≤ r) (hz : ‖z‖ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    MeasureTheory.IntegrableOn
      (fun x => u (convexApproxSample x0 z r ε x))
      K MeasureTheory.volume := by
  let a := 1 - ε
  let b := ε • (x0 - r • z)
  let V := translateSet b (a • K)
  have hV : IsCompact V := by
    have hImage :
        (a • · + b) '' K = V := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact
          ⟨a • x, Set.smul_mem_smul_set hx, rfl⟩
      · rintro ⟨w, hw, hyw⟩
        aesop
    rw [← hImage]
    exact
      hK.image (by fun_prop)
  have huV :=
    hu.integrableOn_compact_subset (by
      intro y hy
      rcases hy with ⟨w, hw, hyw⟩
      rcases Set.mem_smul_set.mp hw with ⟨x, hx, rfl⟩
      rw [hyw]
      exact (convexApproxSample_mapsTo_of_isOpenBoundedConvexDomain
          hU hball hr hz hε0 hε1.le) (hKU hx)) hV
  exact integrableOn_comp_smul_add_for_weakSmoothing (by linarith) b
      hK.measurableSet huV

private theorem
    integrableOn_kernel_mul_indicator_comp_convexApproxSample_mul
    {d} {U K}
    (hU : IsOpenBoundedConvexDomain U)
    {u ρ ψ : Vec d → ℝ}
    (hu : MeasureTheory.LocallyIntegrableOn
      u U MeasureTheory.volume)
    (hψ : Continuous ψ) (hKU : K ⊆ U)
    (hK : IsCompact K)
    {x0 z} {r ε}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 ≤ r) (hz : ‖z‖ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    MeasureTheory.IntegrableOn
      (fun x =>
        ρ z *
          Set.indicator U u
            (convexApproxSample x0 z r ε x) *
          ψ x)
      K MeasureTheory.volume := by
  have hmul :=
    (integrableOn_comp_convexApproxSample_of_locallyIntegrableOn_for_weakSmoothing
      hU hu hKU hK hball hr hz hε0 hε1).mul_continuousOn hψ.continuousOn hK
  have hIndicator :
      MeasureTheory.IntegrableOn
        (fun x =>
          Set.indicator U u
              (convexApproxSample x0 z r ε x) *
            ψ x)
        K MeasureTheory.volume := by
    rw [MeasureTheory.IntegrableOn] at hmul ⊢
    refine hmul.congr ?_
    filter_upwards
      [MeasureTheory.ae_restrict_mem hK.measurableSet]
        with x hx
    rw [Set.indicator_of_mem ((convexApproxSample_mapsTo_of_isOpenBoundedConvexDomain
      hU hball hr hz hε0 hε1.le) (hKU hx))]
  rw [MeasureTheory.IntegrableOn]
  simpa [mul_assoc] using
    hIndicator.integrable.const_mul (ρ z)

private theorem
    aestronglyMeasurable_kernel_mul_indicator_comp_convexApproxSample_prod_mul
    {d} {U}
    (hU : MeasurableSet U)
    {u ρ ψ}
    (hu : MeasureTheory.LocallyIntegrableOn
      u U MeasureTheory.volume)
    (hρ : IsConvexApproxKernel ρ)
    (hψ : Continuous ψ) (hψU : tsupport ψ ⊆ U)
    {x0} {r ε} (hε1 : ε < 1) :
    MeasureTheory.AEStronglyMeasurable
      (fun p : Vec d × Vec d =>
        ρ p.2 *
          Set.indicator U u
            (convexApproxSample x0 p.2 r ε p.1) *
          ψ p.1)
      ((MeasureTheory.volume.restrict (tsupport ψ)).prod
        (MeasureTheory.volume.restrict (tsupport ρ))) := by
  let μψ :=
    MeasureTheory.volume.restrict (tsupport ψ)
  let μρ :=
    MeasureTheory.volume.restrict (tsupport ρ)
  have huIndicator := (aestronglyMeasurable_indicator_iff
        hU).2 hu.aestronglyMeasurable
  have hbase := huIndicator.comp_quasiMeasurePreserving
        (show MeasureTheory.Measure.QuasiMeasurePreserving (fun p => convexApproxSample x0 p.2 r ε p.1) ((MeasureTheory.volume.restrict U).prod (MeasureTheory.volume.restrict (tsupport ρ))) MeasureTheory.volume from by
            refine
              MeasureTheory.QuasiMeasurePreserving.prod_of_left
                ?_ ?_
            · unfold convexApproxSample
              fun_prop
            · refine Filter.Eventually.of_forall ?_
              intro z
              have hsmul :
                  MeasureTheory.Measure.QuasiMeasurePreserving
                    (fun x : Vec d => (1 - ε) • x)
                    MeasureTheory.volume MeasureTheory.volume :=
                MeasureTheory.Measure.quasiMeasurePreserving_smul
                  (μ := MeasureTheory.volume) (by
                    linarith)
              have hsample :
                  MeasureTheory.Measure.QuasiMeasurePreserving
                    (convexApproxSample x0 z r ε)
                    MeasureTheory.volume MeasureTheory.volume := by
                have h := (MeasureTheory.measurePreserving_add_right
                  MeasureTheory.volume (ε • (x0 - r • z))).quasiMeasurePreserving.comp hsmul
                convert h using 1
                funext x
                rfl
              exact
                hsample.mono_left
                  MeasureTheory.Measure.absolutelyContinuous_restrict)
  have hμψ :=
    MeasureTheory.Measure.restrict_mono_set
      MeasureTheory.volume hψU
  have hprod :
      μψ.prod μρ ≤
        (MeasureTheory.volume.restrict U).prod μρ := by
    gcongr
  have h := ((hρ.continuous.comp continuous_snd).aestronglyMeasurable).mul ((hbase.mono_measure hprod).mul ((hψ.comp continuous_fst).aestronglyMeasurable))
  convert h using 1
  funext p
  simp [Pi.mul_apply, mul_assoc]

private theorem integrableOn_comp_convexApproxSample_for_weakSmoothing
    {d} {U}
    (hU : IsOpenBoundedConvexDomain U)
    {u : Vec d → ℝ}
    (hu : MeasureTheory.IntegrableOn
      u U MeasureTheory.volume)
    {x0 z} {r ε}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 ≤ r) (hz : ‖z‖ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    MeasureTheory.IntegrableOn
      (fun x => u (convexApproxSample x0 z r ε x))
      U MeasureTheory.volume := by
  let a := 1 - ε
  let b := ε • (x0 - r • z)
  let V := translateSet b (a • U)
  exact integrableOn_comp_smul_add_for_weakSmoothing (by linarith) b
      hU.measurableSet
        (hu.mono_set (translateSet_smul_subset_of_convexApproxSample_mapsTo (convexApproxSample_mapsTo_of_isOpenBoundedConvexDomain
          hU hball hr hz hε0 hε1.le)))

private theorem
    integrable_kernel_mul_indicator_comp_convexApproxSample_prod_mul_of_integrableOn
    {d} {U}
    (hU : IsOpenBoundedConvexDomain U)
    {u ρ ψ}
    (hu : MeasureTheory.IntegrableOn
      u U MeasureTheory.volume)
    (hρ : IsConvexApproxKernel ρ)
    (hψ : Continuous ψ)
    (hψCompact : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U)
    {x0} {r ε}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 ≤ r) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    MeasureTheory.Integrable
      (fun p : Vec d × Vec d =>
        ρ p.2 *
          Set.indicator U u
            (convexApproxSample x0 p.2 r ε p.1) *
          ψ p.1)
      ((MeasureTheory.volume.restrict (tsupport ψ)).prod
        (MeasureTheory.volume.restrict (tsupport ρ))) := by
  let μψ :=
    MeasureTheory.volume.restrict (tsupport ψ)
  let μρ :=
    MeasureTheory.volume.restrict (tsupport ρ)
  let a := 1 - ε
  have ha : 0 < a := by linarith
  have huLoc :=
    hu.locallyIntegrableOn
  have hmeas :
      MeasureTheory.AEStronglyMeasurable
        (fun p =>
          ρ p.2 *
            Set.indicator U u
              (convexApproxSample x0 p.2 r ε p.1) *
            ψ p.1)
        (μψ.prod μρ) := aestronglyMeasurable_kernel_mul_indicator_comp_convexApproxSample_prod_mul
        hU.measurableSet huLoc hρ hψ hψU hε1
  refine (MeasureTheory.integrable_prod_iff' hmeas).2 ?_
  constructor
  · filter_upwards
      [MeasureTheory.ae_restrict_mem
        hρ.compactSupport.isCompact.measurableSet]
        with z hz
    have hzNorm := by
      simpa using
          hρ.support_subset_closedBall hz
    exact (integrableOn_kernel_mul_indicator_comp_convexApproxSample_mul
        hU huLoc hψ hψU hψCompact.isCompact
        hball hr hzNorm hε0 hε1).integrable
  · obtain ⟨C0, hC0⟩ :=
      hψCompact.exists_bound_of_continuous hψ
    let Cψ := max C0 0
    have hCψNonneg : 0 ≤ Cψ := by positivity
    have hψBound : ∀ x, ‖ψ x‖ ≤ Cψ := by
      intro x
      grind
    let Cu :=
      ∫ y in U, |u y| ∂MeasureTheory.volume
    let bound :=
      fun z => ρ z * (Cψ * ((a ^ d)⁻¹ * Cu))
    refine
      MeasureTheory.Integrable.mono
        (by
          have hboundVolume :
              MeasureTheory.Integrable
                bound MeasureTheory.volume := by
            exact
              (hρ.continuous.mul continuous_const).integrable_of_hasCompactSupport hρ.compactSupport.mul_right
          exact MeasureTheory.Integrable.restrict hboundVolume) hmeas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards with z
    by_cases hzρ : z ∈ tsupport ρ
    · let V :=
        translateSet
          (ε • (x0 - r • z)) (a • U)
      have hzNorm := by
        simpa using
            hρ.support_subset_closedBall hzρ
      have hmap :=
        convexApproxSample_mapsTo_of_isOpenBoundedConvexDomain
          hU hball hr hzNorm hε0 hε1.le
      have hsampleψ :
          MeasureTheory.IntegrableOn
            (fun x =>
              |u (convexApproxSample x0 z r ε x)|)
            (tsupport ψ) MeasureTheory.volume := by
        have huNorm :
            MeasureTheory.IntegrableOn
              (fun y => ‖u y‖) U
              MeasureTheory.volume :=
          hu.norm
        simpa using
          integrableOn_comp_convexApproxSample_of_locallyIntegrableOn_for_weakSmoothing
            hU huNorm.locallyIntegrableOn hψU
            hψCompact.isCompact hball hr hzNorm
            hε0 hε1
      have hsampleU := by
        have huNorm :=
          hu.norm
        exact integrableOn_comp_convexApproxSample_for_weakSmoothing
            hU huNorm hball hr hzNorm hε0 hε1
      have hdom := (hsampleψ.integrable.mul_const Cψ).const_mul
            (ρ z)
      have hinner :
          MeasureTheory.Integrable
            (fun x =>
              ρ z *
                Set.indicator U u
                  (convexApproxSample x0 z r ε x) *
                ψ x)
            μψ := (integrableOn_kernel_mul_indicator_comp_convexApproxSample_mul
            hU huLoc hψ hψU hψCompact.isCompact
            hball hr hzNorm hε0 hε1).integrable
      have hpointwise :
          (fun x =>
            ‖ρ z *
              Set.indicator U u
                (convexApproxSample x0 z r ε x) *
              ψ x‖) ≤ᵐ[μψ]
            (fun x =>
              ρ z *
                (|u (convexApproxSample x0 z r ε x)| *
                  Cψ)) := by
        filter_upwards
          [MeasureTheory.ae_restrict_mem
            hψCompact.isCompact.measurableSet]
            with x hx
        calc
          ‖ρ z *
              Set.indicator U u
                (convexApproxSample x0 z r ε x) *
              ψ x‖ =
              ρ z *
                (|u (convexApproxSample x0 z r ε x)| *
                  ‖ψ x‖) := by
            rw [Set.indicator_of_mem (hmap (hψU hx))]
            simp [Real.norm_eq_abs, norm_mul, abs_of_nonneg (hρ.nonneg z)]
            ring
          _ ≤ ρ z *
              (|u (convexApproxSample x0 z r ε x)| *
                Cψ) := by
            refine mul_le_mul_of_nonneg_left ?_
              (hρ.nonneg z)
            exact mul_le_mul_of_nonneg_left
              (hψBound x) (abs_nonneg _)
      show
        ‖∫ x,
            ‖ρ z *
              Set.indicator U u
                (convexApproxSample x0 z r ε x) *
              ψ x‖ ∂μψ‖ ≤
          ‖bound z‖
      calc
        ‖∫ x,
            ‖ρ z *
              Set.indicator U u
                (convexApproxSample x0 z r ε x) *
              ψ x‖ ∂μψ‖ =
            ∫ x,
              ‖ρ z *
                Set.indicator U u
                  (convexApproxSample x0 z r ε x) *
                ψ x‖ ∂μψ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg_of_ae
            (Filter.Eventually.of_forall
              fun x => norm_nonneg _))]
        _ ≤ ∫ x,
            ρ z *
              (|u (convexApproxSample x0 z r ε x)| *
                Cψ) ∂μψ :=
          MeasureTheory.integral_mono_ae
            hinner.norm hdom hpointwise
        _ = ρ z *
            (Cψ *
              ∫ x,
                |u (convexApproxSample x0 z r ε x)|
                ∂μψ) := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_mul_const]
          ring
        _ ≤ ρ z * (Cψ * ((a ^ d)⁻¹ * Cu)) := by
          refine mul_le_mul_of_nonneg_left ?_
            (hρ.nonneg z)
          refine mul_le_mul_of_nonneg_left
            ?_ hCψNonneg
          have hmono := MeasureTheory.setIntegral_mono_set
                hsampleU
                (Filter.Eventually.of_forall
                  fun x => abs_nonneg _)
                (Filter.Eventually.of_forall hψU)
          have hVU :=
            translateSet_smul_subset_of_convexApproxSample_mapsTo hmap
          have hchange := setIntegral_comp_smul_add_of_pos ha
                (ε • (x0 - r • z)) U
                (|u ·|)
          have hVBound := MeasureTheory.setIntegral_mono_set
                hu.norm
                (Filter.Eventually.of_forall
                  fun y => abs_nonneg _)
                (Filter.Eventually.of_forall hVU)
          calc
            (∫ x,
                |u (convexApproxSample x0 z r ε x)|
                ∂μψ) =
                ∫ x in tsupport ψ,
                  |u (convexApproxSample x0 z r ε x)|
                  ∂MeasureTheory.volume := rfl
            _ ≤ ∫ x in U,
                |u (convexApproxSample x0 z r ε x)|
                ∂MeasureTheory.volume :=
              hmono
            _ = (a ^ d)⁻¹ *
                ∫ y in V, |u y|
                  ∂MeasureTheory.volume :=
              hchange
            _ ≤ (a ^ d)⁻¹ * Cu := mul_le_mul_of_nonneg_left
                hVBound (by positivity)
        _ = bound z := rfl
        _ = ‖bound z‖ := by
          have hboundNonneg : 0 ≤ bound z := by
            refine               mul_nonneg (hρ.nonneg z)
                (mul_nonneg hCψNonneg
                  (mul_nonneg (by positivity) ?_))
            exact MeasureTheory.integral_nonneg_of_ae
              (Filter.Eventually.of_forall fun y => abs_nonneg _)
          rw [Real.norm_eq_abs,
            abs_of_nonneg hboundNonneg]
    · simp only [bound, image_eq_zero_of_notMem_tsupport hzρ, zero_mul, norm_zero,
        MeasureTheory.integral_zero]
      exact le_rfl

private theorem
    integrable_kernel_mul_indicator_comp_convexApproxSample_prod_mul
    {d} {U}
    (hU : IsOpenBoundedConvexDomain U)
    {u ρ ψ}
    (hu : MeasureTheory.LocallyIntegrableOn
      u U MeasureTheory.volume)
    (hρ : IsConvexApproxKernel ρ)
    (hψ : Continuous ψ)
    (hψCompact : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U)
    {x0} {r ε}
    (hball : Metric.closedBall x0 r ⊆ U)
    (hr : 0 ≤ r) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    MeasureTheory.Integrable
      (fun p : Vec d × Vec d =>
        ρ p.2 *
          Set.indicator U u
            (convexApproxSample x0 p.2 r ε p.1) *
          ψ p.1)
      ((MeasureTheory.volume.restrict (tsupport ψ)).prod
        (MeasureTheory.volume.restrict (tsupport ρ))) := by
  let W :=
    (fun p =>
      convexApproxSample x0 p.2 r ε p.1) '' (tsupport ψ ×ˢ tsupport ρ)
  let uW := Set.indicator W u
  have hK :=
    hψCompact.isCompact.prod hρ.compactSupport.isCompact
  have hW : IsCompact W :=
    hK.image (by
      unfold convexApproxSample
      fun_prop)
  have hWU : W ⊆ U := by
    rintro y ⟨p, hp, rfl⟩
    exact
      convexApproxSample_mem_of_isOpenBoundedConvexDomain
        hU (hψU hp.1) hball hr (by
          simpa using
              hρ.support_subset_closedBall hp.2) hε0 hε1.le
  refine (integrable_kernel_mul_indicator_comp_convexApproxSample_prod_mul_of_integrableOn
    hU ((hu.integrableOn_compact_subset hWU hW).integrable_indicator hW.measurableSet).integrableOn hρ hψ hψCompact hψU
    hball hr hε0 hε1).congr ?_
  rw [MeasureTheory.Measure.prod_restrict]
  exact
    (MeasureTheory.ae_restrict_iff' hK.measurableSet).2
      (Filter.Eventually.of_forall fun p hp => by
        let y :=
          convexApproxSample x0 p.2 r ε p.1
        have hyW :=
          Set.mem_image_of_mem
            (fun q =>
              convexApproxSample x0 q.2 r ε q.1) hp
        have hyU := hWU hyW
        have hleft :
            Set.indicator U uW y = u y := by
          rw [Set.indicator_of_mem hyU]
          exact Set.indicator_of_mem (f := u) hyW
        change
          ρ p.2 * Set.indicator U uW y * ψ p.1 =
            ρ p.2 * Set.indicator U u y * ψ p.1
        rw [hleft, Set.indicator_of_mem (f := u) hyU])

namespace HasWeakPartialDerivOn

section
variable {d : ℕ} {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U) {i : Fin d}
  {u gi ρ : Vec d → ℝ} (huLoc : MeasureTheory.LocallyIntegrableOn u U MeasureTheory.volume)
  (hgiLoc : MeasureTheory.LocallyIntegrableOn gi U MeasureTheory.volume)
  (hu : HasWeakPartialDerivOn U i u gi) (hρ : IsConvexApproxKernel ρ) {x0 : Vec d} {r ε : ℝ}
  (hball : Metric.closedBall x0 r ⊆ U)
include hU huLoc hgiLoc hu hρ hball

/-- Convex-domain smoothing commutes with a weak partial derivative, with the
exact factor `1 - ε` contributed by the affine sampling map. -/
theorem convexApproxSmoothing
    (hr : 0 ≤ r) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    HasWeakPartialDerivOn U i
      (PDE.convexApproxSmoothing ρ u x0 r ε)
      (fun x =>
        (1 - ε) *
          PDE.convexApproxSmoothing ρ gi x0 r ε x) := by
  intro φ hφSmooth hφCompact hφU
  let dφ : Vec d → ℝ :=
    fun x => (fderiv ℝ φ x) (basisVec i)
  let F :=
    fun x z =>
      ρ z *
        Set.indicator U u
          (convexApproxSample x0 z r ε x) *
        dφ x
  let G :=
    fun x z =>
      ρ z *
        Set.indicator U gi
          (convexApproxSample x0 z r ε x) *
        φ x
  have hdφContinuous : Continuous dφ := (hφSmooth.continuous_fderiv (by simp)).clm_apply
        continuous_const
  have hdφCompact := hφCompact.fderiv_apply
        (𝕜 := ℝ) (basisVec i)
  have hdφU : tsupport dφ ⊆ U :=
    (closure_minimal (by
      intro x hx
      apply support_fderiv_subset (𝕜 := ℝ)
      intro hzero
      apply hx
      simp [dφ, hzero])
      (isClosed_tsupport (f := φ))).trans hφU
  have hprodLeft := integrable_kernel_mul_indicator_comp_convexApproxSample_prod_mul
        hU huLoc hρ hdφContinuous hdφCompact
        hdφU hball hr hε0 hε1
  have hprodRight := integrable_kernel_mul_indicator_comp_convexApproxSample_prod_mul
        hU hgiLoc hρ hφSmooth.continuous hφCompact
        hφU hball hr hε0 hε1
  have hswapLeft := MeasureTheory.integral_integral_swap
        (μ := MeasureTheory.volume.restrict
          (tsupport dφ))
        (ν := MeasureTheory.volume.restrict
          (tsupport ρ))
        (f := F) hprodLeft
  have hrestrict :
      ∀ v ψ,
        tsupport ψ ⊆ U →
        (∫ x in U,
            PDE.convexApproxSmoothing ρ v x0 r ε x * ψ x
              ∂MeasureTheory.volume) =
          ∫ x in tsupport ψ,
            PDE.convexApproxSmoothing ρ v x0 r ε x * ψ x
              ∂MeasureTheory.volume := by
    intro v ψ hψU
    exact
      MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hU.measurableSet hψU (fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx.2, mul_zero])
  have hinner :
      ∀ v ψ,
        tsupport ψ ⊆ U →
        (∫ x in tsupport ψ,
            PDE.convexApproxSmoothing ρ v x0 r ε x * ψ x
              ∂MeasureTheory.volume) =
          ∫ x in tsupport ψ,
            ∫ z in tsupport ρ,
              ρ z *
                Set.indicator U v
                  (convexApproxSample x0 z r ε x) *
                ψ x
              ∂MeasureTheory.volume
            ∂MeasureTheory.volume := by
    intro v ψ hψU
    refine MeasureTheory.setIntegral_congr_fun
      (isClosed_tsupport (f := ψ)).measurableSet ?_
    intro x hx
    have hsample :
        ∀ z ∈ tsupport ρ,
          convexApproxSample x0 z r ε x ∈ U := by
      intro z hz
      exact
        convexApproxSample_mem_of_isOpenBoundedConvexDomain
          hU (hψU hx) hball hr (by
            simpa using
                hρ.support_subset_closedBall hz) hε0 hε1.le
    calc
      PDE.convexApproxSmoothing ρ v x0 r ε x * ψ x =
          (∫ z in tsupport ρ,
            ρ z *
              v (convexApproxSample x0 z r ε x)
              ∂MeasureTheory.volume) * ψ x := rfl
      _ = ∫ z in tsupport ρ,
            ρ z *
              v (convexApproxSample x0 z r ε x) *
              ψ x
            ∂MeasureTheory.volume := by
        rw [← MeasureTheory.integral_mul_const]
      _ = ∫ z in tsupport ρ,
            ρ z *
              Set.indicator U v
                (convexApproxSample x0 z r ε x) *
              ψ x
            ∂MeasureTheory.volume := by
        refine MeasureTheory.setIntegral_congr_fun
          hρ.compactSupport.isCompact.measurableSet ?_
        intro z hz
        simp [*]
  have hfactor :
      ∀ v ψ z,
        tsupport ψ ⊆ U →
        z ∈ tsupport ρ →
        (∫ x in tsupport ψ,
            ρ z *
              Set.indicator U v
                (convexApproxSample x0 z r ε x) *
              ψ x
              ∂MeasureTheory.volume) =
          ρ z *
            ∫ x in U,
              v (convexApproxSample x0 z r ε x) *
                ψ x
              ∂MeasureTheory.volume := by
    intro v ψ z hψU hz
    calc
      (∫ x in tsupport ψ,
          ρ z *
            Set.indicator U v
              (convexApproxSample x0 z r ε x) *
            ψ x
            ∂MeasureTheory.volume) =
          ∫ x in U,
            ρ z *
              Set.indicator U v
                (convexApproxSample x0 z r ε x) *
              ψ x
            ∂MeasureTheory.volume := by
        symm
        exact
          MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
            hU.measurableSet hψU (fun x hx => by
              simp [image_eq_zero_of_notMem_tsupport hx.2, mul_zero])
      _ = ∫ x in U,
            ρ z *
              (v (convexApproxSample x0 z r ε x) *
                ψ x)
            ∂MeasureTheory.volume := by
        refine MeasureTheory.setIntegral_congr_fun
          hU.measurableSet ?_
        intro x hx
        change
          ρ z *
              Set.indicator U v
                (convexApproxSample x0 z r ε x) *
              ψ x =
            _
        rw [Set.indicator_of_mem ((convexApproxSample_mapsTo_of_isOpenBoundedConvexDomain
          hU hball hr (by
            simpa using
                hρ.support_subset_closedBall hz) hε0 hε1.le) hx)]
        ring
      _ = ρ z *
          ∫ x in U,
            v (convexApproxSample x0 z r ε x) *
              ψ x
            ∂MeasureTheory.volume := by
        rw [MeasureTheory.integral_const_mul]
  have hfixed :
      ∀ z ∈ tsupport ρ,
        (∫ x in tsupport dφ, F x z
            ∂MeasureTheory.volume) =
          -(1 - ε) *
            ∫ x in tsupport φ, G x z
              ∂MeasureTheory.volume := by
    intro z hz
    have hscaled :
        (∫ x in U,
            (1 - ε) *
                gi (convexApproxSample x0 z r ε x) *
              φ x
            ∂MeasureTheory.volume) =
          (1 - ε) *
            ∫ x in U,
              gi (convexApproxSample x0 z r ε x) *
                φ x
              ∂MeasureTheory.volume := by
      calc
        (∫ x in U,
            (1 - ε) *
                gi (convexApproxSample x0 z r ε x) *
              φ x
            ∂MeasureTheory.volume) =
            ∫ x in U,
              (1 - ε) *
                (gi (convexApproxSample x0 z r ε x) *
                  φ x)
              ∂MeasureTheory.volume := by
          ring
        _ = (1 - ε) *
            ∫ x in U,
              gi (convexApproxSample x0 z r ε x) *
                φ x
              ∂MeasureTheory.volume := by
          rw [MeasureTheory.integral_const_mul]
    calc
      (∫ x in tsupport dφ, F x z
          ∂MeasureTheory.volume) =
          ρ z *
            ∫ x in U,
              u (convexApproxSample x0 z r ε x) *
                dφ x
              ∂MeasureTheory.volume := hfactor u dφ z hdφU hz
      _ = ρ z *
          (-((1 - ε) *
            ∫ x in U,
              gi (convexApproxSample x0 z r ε x) *
                φ x
              ∂MeasureTheory.volume)) := by
        have comp_convexApproxSample :
          HasWeakPartialDerivOn U i
          (fun x => u (convexApproxSample x0 z r ε x))
          (fun x =>
            (1 - ε) * gi (convexApproxSample x0 z r ε x)) := by
          let a := 1 - ε
          let b := ε • (x0 - r • z)
          let V := translateSet b (a • U)
          have ha : 0 < a := by linarith
          have hmap :=
            convexApproxSample_mapsTo_of_isOpenBoundedConvexDomain
              hU hball hr (Eq.mp (Eq.trans Metric.mem_closedBall._simp_1 (congrFun' (congrArg LE.le (dist_zero_right z)) 1)) (hρ.support_subset_closedBall hz)) hε0 hε1.le
          have hTranslated := by
            simpa [V, translateSet_translateSet, add_neg_cancel, translateSet_zero, sub_neg_eq_add] using
              (hu.restrict ((show IsOpenBoundedConvexDomain (a • U) from by
                  refine ⟨hU.isOpen.smul₀ ha.ne', ?_, hU.convex.smul a⟩
                  rcases hU.isBoundedDomain with ⟨R, hRpos, hR⟩
                  refine ⟨a * R, mul_pos ha hRpos, ?_⟩
                  intro x hx i
                  rcases Set.mem_smul_set.mp hx with ⟨y, hy, rfl⟩
                  simpa [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha] using
                    mul_le_mul_of_nonneg_left (hR y hy i) ha.le).translateSet b).isOpen (translateSet_smul_subset_of_convexApproxSample_mapsTo hmap)).translate (-b)
          have hDilated := by
            simpa [inv_inv, smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using hTranslated.dilate_of_pos (inv_pos.mpr ha)
          have hScaled := hDilated.smul a
          change
            HasWeakPartialDerivOn U i
              (fun x => a * (a⁻¹ * u (a • x + b)))
              (fun x => a * gi (a • x + b)) at hScaled
          simpa [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, a, b,
            convexApproxSample] using hScaled
        rw [comp_convexApproxSample φ hφSmooth hφCompact hφU, hscaled]
      _ = -(1 - ε) *
          (ρ z *
            ∫ x in U,
              gi (convexApproxSample x0 z r ε x) *
                φ x
              ∂MeasureTheory.volume) := by
        ring
      _ = -(1 - ε) *
          ∫ x in tsupport φ, G x z
            ∂MeasureTheory.volume := by
        rw [← hfactor gi φ z hφU hz]
  have hintegrated :
      (∫ z in tsupport ρ,
          ∫ x in tsupport dφ, F x z
            ∂MeasureTheory.volume
          ∂MeasureTheory.volume) =
        ∫ z in tsupport ρ,
          -(1 - ε) *
            ∫ x in tsupport φ, G x z
              ∂MeasureTheory.volume
          ∂MeasureTheory.volume := by
    refine MeasureTheory.setIntegral_congr_fun
      hρ.compactSupport.isCompact.measurableSet ?_
    exact hfixed
  calc
    (∫ x in U,
        PDE.convexApproxSmoothing ρ u x0 r ε x *
          (fderiv ℝ φ x) (basisVec i)
        ∂MeasureTheory.volume) =
        ∫ x in U,
          PDE.convexApproxSmoothing ρ u x0 r ε x * dφ x
          ∂MeasureTheory.volume := rfl
    _ = ∫ x in tsupport dφ,
          PDE.convexApproxSmoothing ρ u x0 r ε x * dφ x
          ∂MeasureTheory.volume :=
      hrestrict u dφ hdφU
    _ = ∫ x in tsupport dφ,
          ∫ z in tsupport ρ, F x z
            ∂MeasureTheory.volume
          ∂MeasureTheory.volume := hinner u dφ hdφU
    _ = ∫ z in tsupport ρ,
          ∫ x in tsupport dφ, F x z
            ∂MeasureTheory.volume
          ∂MeasureTheory.volume :=
      hswapLeft
    _ = ∫ z in tsupport ρ,
          -(1 - ε) *
            ∫ x in tsupport φ, G x z
              ∂MeasureTheory.volume
          ∂MeasureTheory.volume :=
      hintegrated
    _ = -(1 - ε) *
        ∫ z in tsupport ρ,
          ∫ x in tsupport φ, G x z
            ∂MeasureTheory.volume
          ∂MeasureTheory.volume := by
      rw [MeasureTheory.integral_const_mul]
    _ = -(1 - ε) *
        ∫ x in tsupport φ,
          ∫ z in tsupport ρ, G x z
            ∂MeasureTheory.volume
          ∂MeasureTheory.volume := by
      rw [← MeasureTheory.integral_integral_swap
        (f := G) hprodRight]
    _ = -(1 - ε) *
        ∫ x in tsupport φ,
          PDE.convexApproxSmoothing ρ gi x0 r ε x * φ x
          ∂MeasureTheory.volume := by
      rw [← hinner gi φ hφU]
    _ = -(1 - ε) *
        ∫ x in U,
          PDE.convexApproxSmoothing ρ gi x0 r ε x * φ x
          ∂MeasureTheory.volume := by
      rw [← hrestrict gi φ hφU]
    _ = -∫ x in U,
        (1 - ε) *
            PDE.convexApproxSmoothing ρ gi x0 r ε x *
          φ x
        ∂MeasureTheory.volume := by
      have hscale :
          (∫ x in U,
            (1 - ε) *
                PDE.convexApproxSmoothing ρ gi x0 r ε x *
              φ x
            ∂MeasureTheory.volume) =
            (1 - ε) *
              ∫ x in U,
                PDE.convexApproxSmoothing ρ gi x0 r ε x * φ x
                ∂MeasureTheory.volume := by
        calc
          (∫ x in U,
              ((1 - ε) *
                  PDE.convexApproxSmoothing ρ gi x0 r ε x) *
                φ x
              ∂MeasureTheory.volume) =
              ∫ x in U,
                (1 - ε) *
                  (PDE.convexApproxSmoothing ρ gi x0 r ε x * φ x)
                ∂MeasureTheory.volume := by
            ring
          _ = (1 - ε) *
              ∫ x in U,
                PDE.convexApproxSmoothing ρ gi x0 r ε x * φ x
                ∂MeasureTheory.volume := by
            rw [MeasureTheory.integral_const_mul]
      rw [hscale]
      ring

/-- The globally smooth representative has the same weak partial derivative
as convex-approximation smoothing on the domain. -/
theorem convexApproxSmoothRepresentative
    (hr : 0 < r) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    HasWeakPartialDerivOn U i
      (PDE.convexApproxSmoothRepresentative U ρ u x0 r ε)
      (fun x =>
        (1 - ε) *
          PDE.convexApproxSmoothRepresentative
            U ρ gi x0 r ε x) := by
  intro φ hφSmooth hφCompact hφU
  have hweak :=
    hu.convexApproxSmoothing
      hU huLoc hgiLoc hρ hball hr.le hε0.le hε1
  have hleft :
      (∫ x in U,
          PDE.convexApproxSmoothRepresentative
              U ρ u x0 r ε x *
            (fderiv ℝ φ x) (basisVec i)
          ∂MeasureTheory.volume) =
        ∫ x in U,
          PDE.convexApproxSmoothing ρ u x0 r ε x *
            (fderiv ℝ φ x) (basisVec i)
          ∂MeasureTheory.volume := by
    refine MeasureTheory.setIntegral_congr_fun
      hU.measurableSet ?_
    intro x hx
    change
      PDE.convexApproxSmoothRepresentative
            U ρ u x0 r ε x *
          (fderiv ℝ φ x) (basisVec i) =
        _
    rw [
      convexApproxSmoothRepresentative_eq_convexApproxSmoothing_of_mem
        hU hρ hx hball hr hε0 hε1]
  have hright :
      (∫ x in U,
          (1 - ε) *
              PDE.convexApproxSmoothing ρ gi x0 r ε x *
            φ x
          ∂MeasureTheory.volume) =
        ∫ x in U,
          (1 - ε) *
              PDE.convexApproxSmoothRepresentative
                U ρ gi x0 r ε x *
            φ x
          ∂MeasureTheory.volume := by
    refine MeasureTheory.setIntegral_congr_fun
      hU.measurableSet ?_
    intro x hx
    change
      _ =
        (1 - ε) *
            PDE.convexApproxSmoothRepresentative
              U ρ gi x0 r ε x *
          φ x
    rw [
      convexApproxSmoothRepresentative_eq_convexApproxSmoothing_of_mem
        hU hρ hx hball hr hε0 hε1]
  calc
    (∫ x in U,
        PDE.convexApproxSmoothRepresentative U ρ u x0 r ε x *
          (fderiv ℝ φ x) (basisVec i)
        ∂MeasureTheory.volume) =
        ∫ x in U,
          PDE.convexApproxSmoothing ρ u x0 r ε x *
            (fderiv ℝ φ x) (basisVec i)
          ∂MeasureTheory.volume :=
      hleft
    _ = -∫ x in U,
          (1 - ε) *
              PDE.convexApproxSmoothing ρ gi x0 r ε x *
            φ x
          ∂MeasureTheory.volume :=
      hweak φ hφSmooth hφCompact hφU
    _ = -∫ x in U,
          (1 - ε) *
              PDE.convexApproxSmoothRepresentative
                U ρ gi x0 r ε x *
            φ x
          ∂MeasureTheory.volume := by
      rw [hright]

end

end HasWeakPartialDerivOn

end PDE
