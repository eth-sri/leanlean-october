module

public import HypoellipticAleksandrov.Parabolic.ParabolicMorreyReferenceCollarCutoff
public import Mathlib.Analysis.Convolution

/-!
# Global extension of cutoff-selected parabolic weak jets

This module transports all selected representatives of a compactly cutoff
local weak jet to the full time--velocity space.  The transport uses the
actual support of every product representative; it is not a generic extension
operator.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

section
variable {d : ℕ}

/-- Support localization for extension to the full spacetime carrier. -/
theorem tsupport_mul_timeDeriv_subset
    (b u du : TimeVelocity d → ℝ) :
    tsupport (fun z => b z * du z + u z * timeDerivative b z) ⊆ tsupport b := by
  refine (tsupport_add _ _).trans (union_subset ?_ ?_)
  · exact tsupport_mul_subset_left
  · exact (tsupport_mul_subset_right (f := u) (g := timeDerivative b)).trans
      (timeDerivative_tsupport b)

/-- Support localization for extension to the full spacetime carrier. -/
theorem tsupport_mul_velocityGrad_subset {i}
    (b u dui : TimeVelocity d → ℝ) :
    tsupport (fun z => b z * dui z + u z * velocityGradient b z i) ⊆ tsupport b := by
  refine (tsupport_add _ _).trans (union_subset ?_ ?_)
  · exact tsupport_mul_subset_left
  · exact (tsupport_mul_subset_right (f := u) (g := fun z => velocityGradient b z i)).trans
      (velocityGradient_tsupport b)

/-- Support localization for extension to the full spacetime carrier. -/
theorem tsupport_mul_velocityHessian_subset {i j}
    (b u dui duj duij : TimeVelocity d → ℝ) :
    tsupport (fun z => b z * duij z + velocityGradient b z j * dui z +
      duj z * velocityGradient b z i + u z * velocityHessian b z i j) ⊆ tsupport b := by
  refine (tsupport_add _ _).trans (union_subset ?_ ?_)
  refine (tsupport_add _ _).trans (union_subset ?_ ?_)
  refine (tsupport_add _ _).trans (union_subset ?_ ?_)
  · exact tsupport_mul_subset_left
  · exact (tsupport_mul_subset_left (f := fun z => velocityGradient b z j) (g := dui)).trans
      (velocityGradient_tsupport b)
  · exact (tsupport_mul_subset_right (f := duj) (g := fun z => velocityGradient b z i)).trans
      (velocityGradient_tsupport b)
  · exact (tsupport_mul_subset_right (f := u) (g := fun z => velocityHessian b z i j)).trans
      (velocityHessian_tsupport_subset b)

/-- Support localization for extension to the full spacetime carrier. -/
theorem parabolicMemLpOn_univ_of_support_subset {U} {p}
    {f : TimeVelocity d → ℝ}
    (hU : MeasurableSet U) (hf : ParabolicMemLpOn U p f)
    (hsupp : Function.support f ⊆ U) :
    ParabolicMemLpOn Set.univ p f := by
  change MemLp f p _
  rw [← Set.indicator_eq_self.mpr hsupp, memLp_indicator_iff_restrict hU]
  simpa using hf

/-- Support localization for extension to the full spacetime carrier. -/
theorem HasWeakTimeDerivOn.univ_of_compact_tsupport_subset {U K} {u du : TimeVelocity d → ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : HasWeakTimeDerivOn U u du)
    (huK : tsupport u ⊆ K) (hduK : tsupport du ⊆ K) :
    HasWeakTimeDerivOn Set.univ u du := by
  intro φ hφ hφCompact _
  obtain ⟨a, ha, haOne, haU⟩ := exists_smooth_cutoff_tsupport_subset hK hU hKU
  obtain ⟨O, hOOpen, hKO, haO⟩ := eventually_nhdsSet_iff_exists.mp haOne
  have hlocal := hu (a * φ) (ha.mul hφ) (hφCompact.mul_left) ((tsupport_mul_subset_left (f := a) (g := φ)).trans haU)
  have hleft : EqOn (fun z => u z * timeDerivative φ z)
      (fun z => u z * timeDerivative (a * φ) z) U := by
    intro z hzU
    by_cases hzK : z ∈ K
    · have hza : a * φ =ᶠ[𝓝 z] φ := by
        filter_upwards [hOOpen.mem_nhds (hKO hzK)] with y hy
        simp [haO y hy]
      have hderiv : timeDerivative (a * φ) z = timeDerivative φ z := by
        unfold timeDerivative
        rw [hza.fderiv_eq]
      exact congrArg (u z * ·) hderiv.symm
    · simp [image_eq_zero_of_notMem_tsupport (fun htz => hzK (huK htz))]
  have hright : EqOn (fun z => du z * φ z) (fun z => du z * (a * φ) z) U := by
    intro z hzU
    by_cases hzK : z ∈ K
    · have hza : a * φ =ᶠ[𝓝 z] φ := by
        filter_upwards [hOOpen.mem_nhds (hKO hzK)] with y hy
        simp [haO y hy]
      exact congrArg (du z * ·) hza.eq_of_nhds.symm
    · simp [image_eq_zero_of_notMem_tsupport (fun htz => hzK (hduK htz))]
  have hvalueZero : ∀ z, z ∉ U → u z * timeDerivative φ z = 0 := by
    intro z hzU
    simp [image_eq_zero_of_notMem_tsupport (fun htz => hzU (hKU (huK htz)))]
  have hderivZero : ∀ z, z ∉ U → du z * φ z = 0 := by
    intro z hzU
    simp [image_eq_zero_of_notMem_tsupport (fun htz => hzU (hKU (hduK htz)))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvalueZero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hderivZero,
    setIntegral_congr_fun hU.measurableSet hleft,
    setIntegral_congr_fun hU.measurableSet hright]
  simpa using hlocal

/-- Support localization for extension to the full spacetime carrier. -/
theorem HasWeakVelocityPartialDerivOn.univ_of_compact_tsupport_subset {U K} {i : Fin d}
    {u dui}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : HasWeakVelocityPartialDerivOn U i u dui)
    (huK : tsupport u ⊆ K) (hduiK : tsupport dui ⊆ K) :
    HasWeakVelocityPartialDerivOn Set.univ i u dui := by
  intro φ hφ hφCompact _
  obtain ⟨a, ha, haOne, haU⟩ := exists_smooth_cutoff_tsupport_subset hK hU hKU
  obtain ⟨O, hOOpen, hKO, haO⟩ := eventually_nhdsSet_iff_exists.mp haOne
  have hlocal := hu (a * φ) (ha.mul hφ) (hφCompact.mul_left) ((tsupport_mul_subset_left (f := a) (g := φ)).trans haU)
  have hleft : EqOn (fun z => u z * velocityGradient φ z i)
      (fun z => u z * velocityGradient (a * φ) z i) U := by
    intro z hzU
    by_cases hzK : z ∈ K
    · have hza : a * φ =ᶠ[𝓝 z] φ := by
        filter_upwards [hOOpen.mem_nhds (hKO hzK)] with y hy
        simp [haO y hy]
      have hderiv : velocityGradient (a * φ) z i = velocityGradient φ z i := by
        unfold velocityGradient
        rw [hza.fderiv_eq]
      exact congrArg (u z * ·) hderiv.symm
    · simp [image_eq_zero_of_notMem_tsupport (fun htz => hzK (huK htz))]
  have hright : EqOn (fun z => dui z * φ z) (fun z => dui z * (a * φ) z) U := by
    intro z hzU
    by_cases hzK : z ∈ K
    · have hza : a * φ =ᶠ[𝓝 z] φ := by
        filter_upwards [hOOpen.mem_nhds (hKO hzK)] with y hy
        simp [haO y hy]
      exact congrArg (dui z * ·) hza.eq_of_nhds.symm
    · simp [image_eq_zero_of_notMem_tsupport (fun htz => hzK (hduiK htz))]
  have hvalueZero : ∀ z, z ∉ U → u z * velocityGradient φ z i = 0 := by
    intro z hzU
    simp [image_eq_zero_of_notMem_tsupport (fun htz => hzU (hKU (huK htz)))]
  have hderivZero : ∀ z, z ∉ U → dui z * φ z = 0 := by
    intro z hzU
    simp [image_eq_zero_of_notMem_tsupport (fun htz => hzU (hKU (hduiK htz)))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvalueZero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hderivZero,
    setIntegral_congr_fun hU.measurableSet hleft,
    setIntegral_congr_fun hU.measurableSet hright]
  simpa using hlocal

end

namespace ParabolicW12Function

/-- A selected weak jet multiplied by an actual smooth compact cutoff supported
in its open domain is a global selected weak jet. -/
def mulContDiffHasCompactSupport_univ {d : ℕ} {U : Set (TimeVelocity d)} {p : ℝ≥0∞}
    (w : ParabolicW12Function d U p) (hp : 1 ≤ p)
    {b : TimeVelocity d → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hbCompact : HasCompactSupport b) (hU : IsOpen U)
    (hbU : tsupport b ⊆ U) :
    ParabolicW12Function d Set.univ p := by
  let jet := w.mulContDiffHasCompactSupport hp hb hbCompact
  have hKCompact : IsCompact (tsupport b) := hbCompact
  have hvalueK : tsupport jet.toFun ⊆ tsupport b := by
    simpa only [jet, mulContDiffHasCompactSupport_toFun] using
      (tsupport_mul_subset_left (f := b) (g := w.toFun))
  have htimeK : tsupport jet.timeDeriv ⊆ tsupport b := by
    simpa only [jet, mulContDiffHasCompactSupport_timeDeriv] using
      (tsupport_mul_timeDeriv_subset b w.toFun w.timeDeriv)
  have hgradK : ∀ i : Fin d, tsupport (fun z => jet.velocityGrad z i) ⊆ tsupport b := by
    intro i
    simpa only [jet, mulContDiffHasCompactSupport_velocityGrad] using
      (tsupport_mul_velocityGrad_subset (i := i) b w.toFun (fun z => w.velocityGrad z i))
  have hhessianK : ∀ i j : Fin d,
      tsupport (fun z => jet.velocityHessian z i j) ⊆ tsupport b := by
    intro i j
    simpa only [jet, mulContDiffHasCompactSupport_velocityHessian] using
      (tsupport_mul_velocityHessian_subset (i := i) (j := j) b w.toFun
        (fun z => w.velocityGrad z i) (fun z => w.velocityGrad z j)
        (fun z => w.velocityHessian z i j))
  refine
    { toFun := jet.toFun
      timeDeriv := jet.timeDeriv
      velocityGrad := jet.velocityGrad
      velocityHessian := jet.velocityHessian
      memLp := parabolicMemLpOn_univ_of_support_subset hU.measurableSet jet.memLp
        (subset_closure.trans (hvalueK.trans hbU))
      timeDeriv_memLp := parabolicMemLpOn_univ_of_support_subset hU.measurableSet
        jet.timeDeriv_memLp (subset_closure.trans (htimeK.trans hbU))
      velocityGrad_memLp := fun i => parabolicMemLpOn_univ_of_support_subset hU.measurableSet
        (jet.velocityGrad_memLp i)
          (subset_closure.trans ((hgradK i).trans hbU))
      velocityHessian_memLp := fun i j =>
        parabolicMemLpOn_univ_of_support_subset hU.measurableSet
          (jet.velocityHessian_memLp i j)
          (subset_closure.trans ((hhessianK i j).trans hbU))
      hasWeakTimeDeriv := HasWeakTimeDerivOn.univ_of_compact_tsupport_subset hU hKCompact hbU
        jet.hasWeakTimeDeriv hvalueK htimeK
      hasWeakVelocityPartialDeriv := fun i =>
        HasWeakVelocityPartialDerivOn.univ_of_compact_tsupport_subset hU hKCompact hbU
          (jet.hasWeakVelocityPartialDeriv i) hvalueK (hgradK i)
      hasWeakVelocitySecondPartialDeriv := fun i j =>
        HasWeakVelocityPartialDerivOn.univ_of_compact_tsupport_subset hU hKCompact hbU
          (jet.hasWeakVelocitySecondPartialDeriv i j) (hgradK i) (hhessianK i j) }

end ParabolicW12Function

end HypoellipticAleksandrov.Parabolic

/-!
# Convolution of selected parabolic weak jets

This module smooths a global selected weak jet by right convolution against one
smooth compactly supported scalar kernel.  It records only the selected time,
velocity-gradient, and ordered velocity-Hessian commutations.
-/

namespace HypoellipticAleksandrov.Parabolic

open MeasureTheory
open scoped Convolution ENNReal Topology

section
variable {d : ℕ}

/-- Right convolution on time--velocity space against its literal product volume. -/
def parabolicConvolution
    (f rho : TimeVelocity d -> Real) : TimeVelocity d -> Real :=
  f ⋆[ContinuousLinearMap.mul Real Real, (volume : Measure (TimeVelocity d))] rho

section
variable {rho : TimeVelocity d -> Real}

private theorem contDiff_translatedKernel
    (hrho : ContDiff Real (⊤ : ℕ∞) rho) z :
    ContDiff Real (⊤ : ℕ∞) (fun y => rho (z - y)) := by fun_prop

private theorem fderiv_translatedKernel_apply
    (hrho : ContDiff Real (⊤ : ℕ∞) rho) z y q :
    fderiv Real (fun x => rho (z - x)) y q = -fderiv Real rho (z - y) q := by
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] using
    congrArg (· q)
      ((hrho.differentiable (by simp) (z - y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).neg.const_add z)).fderiv

end

private theorem fderiv_parabolicConvolution_eq
    {u du rho}
    {D : (TimeVelocity d -> Real) -> TimeVelocity d -> Real} q
    (hweak : forall phi,
      ContDiff Real (⊤ : ℕ∞) phi ->
      HasCompactSupport phi ->
      (∫ y, u y * D phi y) = -∫ y, du y * phi y)
    (hD : forall z y,
      D (fun x => rho (z - x)) y = -fderiv Real rho (z - y) q)
    (huLoc : LocallyIntegrable u volume)
    (hduLoc : LocallyIntegrable du volume)
    (hrho : ContDiff Real (⊤ : ℕ∞) rho)
    (hrhoCompact : HasCompactSupport rho) z :
    fderiv Real (parabolicConvolution u rho) z q = parabolicConvolution du rho z := by
  let _ := hduLoc
  let phi := fun y => rho (z - y)
  have hleft := by
    calc
      (∫ y, u y * D phi y) =
          ∫ y, -(u y * fderiv Real rho (z - y) q) := by
        apply integral_congr_ae
        filter_upwards with y
        rw [hD]
        ring
      _ = -(∫ y, u y * fderiv Real rho (z - y) q) := by
        rw [integral_neg]
  have hright : (∫ y, du y * phi y) = parabolicConvolution du rho z := by
    calc
      (∫ y, du y * phi y) = ∫ y, du y * rho (z - y) := rfl
      _ = parabolicConvolution du rho z := rfl
  have hconv := hrhoCompact.hasFDerivAt_convolution_right
    (ContinuousLinearMap.mul Real Real) huLoc (hrho.of_le (by simp)) z
  calc
    fderiv Real (parabolicConvolution u rho) z q =
        ((u ⋆[ContinuousLinearMap.precompR (TimeVelocity d)
          (ContinuousLinearMap.mul Real Real),
          volume] fderiv Real rho) z) q := congrArg (· q) hconv.fderiv
    _ = (u ⋆[ContinuousLinearMap.mul Real Real, volume]
        fun a => fderiv Real rho a q) z := convolution_precompR_apply (ContinuousLinearMap.mul Real Real) huLoc
        (hrhoCompact.fderiv Real) (hrho.continuous_fderiv (by simp)) z q
    _ = ∫ y, u y * fderiv Real rho (z - y) q := convolution_def (ContinuousLinearMap.mul Real Real)
    _ = -(-(∫ y, u y * fderiv Real rho (z - y) q)) := by ring
    _ = -(∫ y, u y * D phi y) := by rw [hleft]
    _ = ∫ y, du y * phi y := by simp [hweak phi (contDiff_translatedKernel hrho z) (hrhoCompact.comp_homeomorph (Homeomorph.subLeft z)),
                                  neg_neg]
    _ = parabolicConvolution du rho z := hright

/-- Convolution by a smooth compactly supported kernel is globally smooth. -/
theorem contDiff_parabolicConvolution {f rho}
    (hf : LocallyIntegrable f (volume : Measure (TimeVelocity d)))
    (hrho : ContDiff Real (⊤ : ℕ∞) rho)
    (hrhoCompact : HasCompactSupport rho) :
    ContDiff Real (⊤ : ℕ∞) (parabolicConvolution f rho) := hrhoCompact.contDiff_convolution_right (ContinuousLinearMap.mul Real Real) hf hrho

/-- Right convolution commutes with the selected global weak time derivative. -/
theorem timeDerivative_parabolicConvolution {u du rho}
    (hu : HasWeakTimeDerivOn Set.univ u du)
    (huLoc : LocallyIntegrable u volume)
    (hduLoc : LocallyIntegrable du (volume : Measure (TimeVelocity d)))
    (hrho : ContDiff Real (⊤ : ℕ∞) rho)
    (hrhoCompact : HasCompactSupport rho) :
    timeDerivative (parabolicConvolution u rho) = parabolicConvolution du rho := by
  funext z
  apply fderiv_parabolicConvolution_eq (1, 0)
    (D := timeDerivative) ?_ ?_ huLoc hduLoc hrho hrhoCompact z
  · intro phi hphi hphiCompact
    simpa using hu phi hphi hphiCompact (Set.subset_univ _)
  · exact fun x y => fderiv_translatedKernel_apply hrho x y (1, 0)

/-- Right convolution commutes with every selected global weak velocity derivative. -/
theorem velocityGradient_parabolicConvolution {u dui rho} {i}
    (hu : HasWeakVelocityPartialDerivOn Set.univ i u dui)
    (huLoc : LocallyIntegrable u volume)
    (hduiLoc : LocallyIntegrable dui (volume : Measure (TimeVelocity d)))
    (hrho : ContDiff Real (⊤ : ℕ∞) rho)
    (hrhoCompact : HasCompactSupport rho) :
    (fun z => velocityGradient (parabolicConvolution u rho) z i) =
      parabolicConvolution dui rho := by
  funext z
  apply fderiv_parabolicConvolution_eq
    (0, Pi.single i 1) (D := fun f z => velocityGradient f z i) ?_ ?_ huLoc hduiLoc hrho
      hrhoCompact z
  · intro phi hphi hphiCompact
    simpa using hu phi hphi hphiCompact (Set.subset_univ _)
  · exact fun x y => fderiv_translatedKernel_apply hrho x y (0, Pi.single i 1)

theorem fderiv_velocityGradient_apply {f : TimeVelocity d -> Real}
    (hf : ContDiff Real 2 f) z qi qj :
    fderiv Real (fun x => fderiv Real f x qi) z qj =
      fderiv Real (fderiv Real f) z qj qi := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z) (differentiableAt_const (c := qi))]
  simp

private theorem velocityHessian_eq_fderiv_velocityGradient
    {f} {i j} (hf : ContDiff Real 2 f)
    (z : TimeVelocity d) :
    velocityHessian f z i j =
      fderiv Real (fun x => velocityGradient f x i) z (0, Pi.single j 1) := by
  let qi : TimeVelocity d := (0, Pi.single i 1)
  let qj : TimeVelocity d := (0, Pi.single j 1)
  calc
    velocityHessian f z i j = velocityHessian f z j i := (congrFun (congrFun (velocityHessian_isSymm hf z).eq i) j).symm
    _ = fderiv Real (fderiv Real f · qi) z qj := (fderiv_velocityGradient_apply hf z qi qj).symm
    _ = fderiv Real (velocityGradient f · i) z (0, Pi.single j 1) := rfl

/-- Right convolution commutes with the ordered selected global velocity Hessian. -/
theorem velocityHessian_parabolicConvolution {u dui duij rho} {i j}
    (hui : HasWeakVelocityPartialDerivOn Set.univ i u dui)
    (huij : HasWeakVelocityPartialDerivOn Set.univ j dui duij)
    (huLoc : LocallyIntegrable u volume)
    (hduiLoc : LocallyIntegrable dui volume)
    (hduijLoc : LocallyIntegrable duij (volume : Measure (TimeVelocity d)))
    (hrho : ContDiff Real (⊤ : ℕ∞) rho)
    (hrhoCompact : HasCompactSupport rho) :
    (fun z => velocityHessian (parabolicConvolution u rho) z i j) =
      parabolicConvolution duij rho := by
  funext z
  rw [velocityHessian_eq_fderiv_velocityGradient
    ((contDiff_parabolicConvolution huLoc hrho hrhoCompact).of_le
      (WithTop.coe_le_coe.mpr le_top))]
  rw [velocityGradient_parabolicConvolution hui huLoc hduiLoc hrho hrhoCompact]
  exact congrFun (velocityGradient_parabolicConvolution huij hduiLoc hduijLoc hrho hrhoCompact) z

end

namespace ParabolicW12Function

section
variable {d : ℕ} {p : ENNReal} (w : ParabolicW12Function d Set.univ p) (hp : 1 <= p)
  (rho : TimeVelocity d -> Real) (hrho : ContDiff Real (⊤ : ℕ∞) rho)
  (hrhoCompact : HasCompactSupport rho)
include hp hrho hrhoCompact

/-- The convolution of a global selected jet value is smooth. -/
theorem contDiff_convolution :
    ContDiff Real (⊤ : ℕ∞) (parabolicConvolution w.toFun rho) := by
  apply contDiff_parabolicConvolution ?_ hrho hrhoCompact
  exact locallyIntegrableOn_univ.mp (w.memLp.locallyIntegrableOn hp)

/-- The convolution of a global selected jet commutes with its time representative. -/
theorem timeDerivative_convolution :
    timeDerivative (parabolicConvolution w.toFun rho) = parabolicConvolution w.timeDeriv rho := by
  apply timeDerivative_parabolicConvolution w.hasWeakTimeDeriv ?_ ?_ hrho hrhoCompact
  · exact locallyIntegrableOn_univ.mp (w.memLp.locallyIntegrableOn hp)
  · exact locallyIntegrableOn_univ.mp (w.timeDeriv_memLp.locallyIntegrableOn hp)

/-- The convolution of a global selected jet commutes with each velocity gradient. -/
theorem velocityGradient_convolution i :
    (fun z => velocityGradient (parabolicConvolution w.toFun rho) z i) =
      parabolicConvolution (fun y => w.velocityGrad y i) rho := by
  apply velocityGradient_parabolicConvolution (w.hasWeakVelocityPartialDeriv i) ?_ ?_
    hrho hrhoCompact
  · exact locallyIntegrableOn_univ.mp (w.memLp.locallyIntegrableOn hp)
  · exact locallyIntegrableOn_univ.mp ((w.velocityGrad_memLp i).locallyIntegrableOn hp)

/-- The convolution of a global selected jet commutes with its ordered velocity Hessian. -/
theorem velocityHessian_convolution i j :
    (fun z => HypoellipticAleksandrov.Parabolic.velocityHessian
        (parabolicConvolution w.toFun rho) z i j) =
      parabolicConvolution (fun y => w.velocityHessian y i j) rho := by
  apply velocityHessian_parabolicConvolution
    (w.hasWeakVelocityPartialDeriv i) (w.hasWeakVelocitySecondPartialDeriv i j) ?_ ?_ ?_
    hrho hrhoCompact
  · exact locallyIntegrableOn_univ.mp (w.memLp.locallyIntegrableOn hp)
  · exact locallyIntegrableOn_univ.mp ((w.velocityGrad_memLp i).locallyIntegrableOn hp)
  · exact locallyIntegrableOn_univ.mp ((w.velocityHessian_memLp i j).locallyIntegrableOn hp)

end

end ParabolicW12Function

end HypoellipticAleksandrov.Parabolic
