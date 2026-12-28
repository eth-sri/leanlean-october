module

public import DOZZ.FourPoint.Dual.FullSeparatedLimit
import Mathlib.Tactic
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.FourPoint.Dual.SourceDecouplingBound
public import DOZZ.FourPoint.Dual.SourceRadialMoments
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
public import DOZZ.FourPoint.Reflected.SourceParetoWeights
public import Mathlib.MeasureTheory.Integral.Prod
public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.FourPoint.Reflected.OuterMassLimit
public import DOZZ.FourPoint.Reflected.FreezingInput
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.FourPoint.GammaHalfMoment

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω Λ Ξ α : Type*} (A : TwoSidedPath) [MeasurableSpace Ω] {β : Type*} {p : ℝ}
  [MeasurableSpace Λ] (γ : ℝ) [MeasurableSpace Ξ] {P : Measure Ω} [MeasurableSpace α]
  [MeasurableSpace β] [IsProbabilityMeasure P] {t : ℝ} (α₂ : ℝ) (hp : 0 ≤ p) {R : Measure Ξ}
  [IsProbabilityMeasure R] (z : ℂ) {F : Ω → α} {G : Λ → α} {Z : Ξ → β} (hF : AEMeasurable F P)
  (hZ : AEMeasurable Z R)

/-- Almost-sure equality of the lateral plane carriers preserves the full copied observable. -/
theorem dual_copied_inverse_moment_congr {Xc : Ω → ℂ → ℝ → ℝ} (hAr : AEMeasurable (originRadialPath Xc) P) {N₁ N₂ : Ω → Measure ℂ} (he : N₁ =ᵐ[P] N₂) (α₁ α₃ q s r : ℝ) :
    dualCopiedSeparatedInverseMoment P Xc N₁ γ α₁ α₂ α₃ q z s r =
      dualCopiedSeparatedInverseMoment P Xc N₂ γ α₁ α₂ α₃ q z s r := by
  let _  :=
    (Measure.isProbabilityMeasure_map_iff hAr).mpr inferInstance
  have hpair : ∀ᵐ v  ∂P.prod P, N₁ v.1 = N₂ v.1 ∧ N₁ v.2 = N₂ v.2 := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae he,
      measurePreserving_snd.quasiMeasurePreserving.ae he] with v h₁ h₂
    grind
  have hwhole := (measurePreserving_snd (μ := P.map (originRadialPath Xc))
    (ν := P.prod P)).quasiMeasurePreserving.ae hpair
  apply lintegral_congr_ae
  filter_upwards [hwhole] with v hv
  grind

/-- Reinsertion followed by radial projection recovers the logarithmic pushforward of the
lateral plane carrier. The only excluded mass is its null origin. -/
theorem reflected_reinserted_lateral_projection {N : Measure ℂ} (h0 : N {0} = 0) :
    lateralProjectedGMC γ A (N.withDensity
       fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x) ) =
        N.map  fun x => -Real.log ‖x‖  := by
  have hL : Measurable (lateralRadialWeight γ A) := by
    change Measurable ((fun p : _ =>
      lateralRadialWeight p.1.1 p.1.2 p.2) ∘ fun x : ℂ => ((γ, A), x))
    exact measurable_lateralRadialWeight.comp (measurable_const.prodMk measurable_id)
  have hW : Measurable  fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)  :=
    ((reflected_global_reinsertionWeight_measurable γ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  change ((N.withDensity _).withDensity
      (lateralRadialWeight γ A)).map _ = _
  rw [show (N.withDensity _).withDensity _ =
      (N.withDensity (lateralRadialWeight γ A)).withDensity
        _ by
      rw [← withDensity_mul N hW hL, ← withDensity_mul N hL hW]
      congr 1
      grind, reflected_global_reinsertion_measure]
  have hrest : N.restrict _ᶜ = N :=
    Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp h0)
  grind

omit [IsProbabilityMeasure P] in
/-- The actual removed plane carrier projects to the source lateral GMC on one common
full-measure event; its plane origin has zero mass on that event. -/
theorem reflected_removed_carrier_projection {A : Ω → TwoSidedPath} {M N : Ω → Measure ℂ} (heq : N =ᵐ[P]  fun ω => (M ω).withDensity (lateralRadialWeight γ (A ω)) ) :
    ∀ᵐ ω ∂P, N ω {0} = 0 ∧
      (N ω).map (fun x => -Real.log ‖x‖) = lateralProjectedGMC γ (A ω) (M ω) := by
  filter_upwards [heq] with ω hω
  rw [hω]
  constructor
  · rw [withDensity_apply _ (measurableSet_singleton _)]
    exact Eq.trans (by
            apply setLIntegral_congr_fun (measurableSet_singleton _)
            intro x hx
            grind [lateralRadialWeight_zero]) lintegral_zero
  rfl

include hF hZ

/-- Equality of the full exterior/path laws remains valid after adding an independent
inner carrier and applying any measurable signed observable. -/
theorem dual_joint_law_independent_inner_integral {Q : Measure Λ} [IsProbabilityMeasure Q] (hG : AEMeasurable G Q) (hlaw : P.map F = Q.map G) (H : α × β → ℝ) (hH : Measurable H) :
     ∫ ω , H (F ω.1,Z ω.2) ∂P.prod R  =
      ∫ ω , H (G ω.1,Z ω.2) ∂Q.prod R := by
  simp_all [← integral_map (hF.comp_fst.prodMk hZ.comp_snd) hH.aestronglyMeasurable, ← integral_map (hG.comp_fst.prodMk hZ.comp_snd) hH.aestronglyMeasurable, dual_independent_copy_map_law hF hZ, dual_independent_copy_map_law hG hZ]

/-- Almost-sure properties also survive addition of an independent inner carrier.
This transports finiteness before any real-valued mass conversion. -/
theorem dual_joint_law_independent_inner_ae {Q : Measure Λ} [IsProbabilityMeasure Q] (hG : AEMeasurable G Q) (hlaw : P.map F = Q.map G) {E : α × β → Prop} (hE : MeasurableSet {v | E v}) :
    (∀ᵐ ω  ∂P.prod R, E (F ω.1,Z ω.2)) ↔
      ∀ᵐ ω  ∂Q.prod R, E (G ω.1,Z ω.2) := by
  simp_all [← ae_map_iff (hF.comp_fst.prodMk hZ.comp_snd) hE, ← ae_map_iff (hG.comp_fst.prodMk hZ.comp_snd) hE, dual_independent_copy_map_law hF hZ, dual_independent_copy_map_law hG hZ]

omit hF hZ

/-- Evaluate the inward/outward pair without imposing a matching endpoint on arbitrary inputs. -/
def dualPastRadialValue (p : BrownianPath × BrownianPath) (t : ℝ) : ℝ :=
  if 0 ≤ t then p.1 (Real.toNNReal t) else p.2 (Real.toNNReal (-t))

/-- The past-pair evaluation is jointly measurable in paths and signed time. -/
theorem dual_past_radial_value_measurable :
    Measurable  fun p : (BrownianPath × BrownianPath) × ℝ => dualPastRadialValue p.1 p.2  := Measurable.ite (by measurability) (by fun_prop) (by fun_prop)

/-- The stopped inward path together with the full outward path recovers every radial value
at a signed time before the restart. -/
theorem dual_past_radial_value_eq {T : ℝ≥0} (ht : t ≤ T) :
    dualPastRadialValue (stopBrownianPath (radialPositiveHalf A) T, radialNegativeHalf A) t = A t := by
  unfold dualPastRadialValue
  by_cases ht0 : 0 ≤ t
  · rw [ite_eq_left ht0]
    simp only [stopBrownianPath, ContinuousMap.coe_mk, min_eq_left ((Real.toNNReal_le_iff_le_coe).mpr ht),
      radialPositiveHalf, ContinuousMap.comp_apply]
    change A (Real.toNNReal t : ℝ) = _
    rw [Real.coe_toNNReal t ht0]
  · rw [ite_eq_right ht0]
    have hneg : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht0)
    simp only [radialNegativeHalf, ContinuousMap.comp_apply]
    change A (-_) = _
    simp_all

/-- The literal radial Wick factor evaluated on a past pair. -/
def dualPastReinsertionWeight (γ : ℝ) (p : BrownianPath × BrownianPath) (x : ℂ) : ℝ :=
  if ‖x‖ = 0 then 0 else Real.exp
    (γ*dualPastRadialValue p (-Real.log ‖x‖)-γ*Q γ*|Real.log ‖x‖|)

/-- Lateral plane measures finite on compact subsets away from the origin. -/
abbrev DualLocalPlaneMeasure := {μ : Measure ℂ //
  ∀ K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → μ K < ⊤}

/-- The copied exterior mass evaluated from stopped radial data. -/
def dualPastExteriorMass (γ α₁ α₂ α₃ : ℝ) (z : ℂ) (r : ℝ)
    (p : (BrownianPath × BrownianPath) × DualLocalPlaneMeasure) : ℝ≥0∞ :=
  ∫⁻ x in ({0} : Set ℂ)ᶜ,
    (reflected_outerRegion r).indicator
      (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) *
        ENNReal.ofReal (dualPastReinsertionWeight γ p.1 x)) x ∂p.2.val

omit [IsProbabilityMeasure P] in
/-- Lifting an independent variable to a subtype with the induced sigma algebra preserves
independence; no measurable-set assumption on the subtype predicate is needed. -/
theorem dual_indepFun_subtype_lift {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {f : Ω → A} {g : Ω → B} {S : B → Prop} (hg : ∀ ω, S (g ω)) (hi : IndepFun f g P) :
    IndepFun f (fun ω => (⟨g ω, hg ω⟩ : Subtype S)) P := by
  rw [IndepFun_iff_Indep] at hi ⊢
  change Indep _
    (MeasurableSpace.comap _
      (MeasurableSpace.comap ..)) P
  rw [MeasurableSpace.comap_comp]
  assumption

/-- The dual restart likelihood evaluated solely at the terminal stopped-past value. -/
def dualPastRestartWeight (γ ν : ℝ) (T : ℝ≥0) (z : ℂ)
    (p : BrownianPath × BrownianPath) : ℝ :=
  ‖z‖ ^ (2 : ℝ) * Real.exp (γ * (p.1 T - ν * T))

include hp

/-- A nonnegative inner addition bounds the entire signed increment by the retained
inverse power, uniformly in the added mass. -/
theorem dual_negative_increment_abs_le {A : ℝ} (hA : 0 < A) (ht : 0 ≤ t) :
    |(A+t)^(-p)-A^(-p)| ≤ A^(-p) := by
  have hu : (A+t)^(-p) ≤ _ :=
    Real.rpow_le_rpow_of_nonpos hA (by linarith) (neg_nonpos.mpr hp)
  grind [Real.rpow_nonneg]

/-- No moment of the inner mass is needed for integrability of the signed increment
when the retained inverse moment is finite. -/
theorem dual_negative_increment_integrable {R : Measure Λ} [IsProbabilityMeasure R] {A b : Ω → ℝ} {S : Λ → ℝ} (hA : ∀ᵐ ω ∂P, 0 < A ω) (hb : ∀ᵐ ω ∂P, 0 ≤ b ω) (hS : ∀ᵐ v ∂R, 0 ≤ S v) (hAm : AEMeasurable A P) (hbm : AEMeasurable b P) (hSm : AEMeasurable S R) (hInv : Integrable (fun ω =>  A ω ^(-p)) P) :
    Integrable (fun v  =>
      (A v.1+b v.1*S v.2)^(-p)- A v.1 ^(-p)) (P.prod R) := by
  apply (hInv.comp_fst R).mono' (by fun_prop)
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hA,
    measurePreserving_fst.quasiMeasurePreserving.ae hb,
    measurePreserving_snd.quasiMeasurePreserving.ae hS] with v hAv hbv hSv
  grind [Real.norm_eq_abs, dual_negative_increment_abs_le, mul_nonneg]

omit hp

/-- On the small annulus separated from the moving insertion, the literal kernel bounds the
radial freezing weight from below, uniformly in the annular radius. -/
theorem reflected_outer_annular_kernel_lower (α₁ α₃ : ℝ) {x : ℂ} (hx : 0 < ‖x‖) (hxh : ‖x‖ < 1 / 2) (hz : ‖z‖ ≤ ‖x‖ / 2) :
     (1 / 2) ^ (γ ^ 2 / 2) * 2 ^ (-|γ * α₂|)  *
      ‖x‖ ^ (-(γ * (α₁ - γ / 2))) ≤ gammaHalfKernel γ α₁ α₂ α₃ z x := by
  have hk : 0 ≤ γ ^ 2 / 2 := by positivity
  have hd : ‖x‖ / 2 ≤ ‖x - z‖ := by
    grind [norm_sub_norm_le]
  have hd1 : (2 : ℝ)⁻¹ ≤ ‖x - 1‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) x
    grind [norm_one, norm_sub_rev]
  have hb := coulombWeight_le_rpow   (by norm_num) hd1 (by
      grind [norm_sub_le, norm_one]) (-γ * α₂)
  have hpow := Real.rpow_le_rpow (by positivity) hd hk
  rw [div_eq_mul_inv, mul_comm _, Real.mul_rpow (by positivity)
    hx.le] at hpow
  rw [show gammaHalfKernel .. =
      ‖x - z‖ ^ (γ ^ 2 / 2) * ‖x‖ ^ (-(γ * α₁)) * ‖x - 1‖ ^ (-(γ * α₂)) by
      unfold gammaHalfKernel normPlus
      rw [max_eq_left (by linarith), Real.one_rpow, mul_one,
        Real.rpow_neg hx.le, Real.rpow_neg (by positivity)]
      ring, ← show ‖x‖ ^ (γ ^ 2 / 2) * ‖x‖ ^ (-(γ * α₁)) =
      ‖x‖ ^ (-(γ * (α₁ - γ / 2))) by
      rw [← Real.rpow_add hx]
      ring_nf]
  have hb' : (2 : ℝ) ^ (-|γ * α₂|) ≤ ‖x - 1‖ ^ (-(γ * α₂)) := by
    grind
  have hh := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx.le (-(γ * α₁)))
  have hh' := mul_le_mul hh hb'
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by positivity)
  linarith

end DOZZ.Proofs
