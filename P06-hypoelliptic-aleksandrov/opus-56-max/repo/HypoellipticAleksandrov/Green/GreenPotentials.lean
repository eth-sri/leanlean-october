module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Occupation.PotentialEqIntegralIoi
public import HypoellipticAleksandrov.Evolution.IntegralRegularizedAdjointOfJets
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Decay.ComparisonClosureForwardCylinderEq
public import HypoellipticAleksandrov.Decay.InfinityBarrier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import HypoellipticAleksandrov.Occupation.ElapsedQuery
public import HypoellipticAleksandrov.Occupation.GreenPhase
public import HypoellipticAleksandrov.Maximum.AffineMemEuclideanClosedBallIffOfPos
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import HypoellipticAleksandrov.Maximum.TruncLe
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal ProbabilityTheory Topology MatrixOrder ContDiff Matrix.Norms.Elementwise NNReal Pointwise Convolution CompactlySupported BoundedContinuousFunction

namespace KineticAleksandrovChallenge

/-- Compact interior source support allows integration over every later source time. -/
theorem duhamelPotential_eq_integral_Ioi {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (T : ℝ)
    (hU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T) (p : KineticPoint d) :
    duhamelPotential K T g p = ∫ r in Ioi p.time, duhamelIntegrand K g p r := by
  symm
  -- Source integrands vanish at all source times at or beyond the terminal face.
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self (fun r hr => by
        unfold duhamelIntegrand
        split
        · unfold duhamelSourceIntegral
          have hz : ∀ w : EvolutionAmbientState d, g ⟨r, w.1, w.2⟩ = 0 := by
            intro w
            apply image_eq_zero_of_notMem_tsupport
            intro h
            exact absurd (hU h).1 (not_lt.2 (not_lt.1 fun h => hr.2 ⟨hr.1, h.le⟩))
          simp [hz, integral_zero]
        · rfl)

/-- The kinetic source potential satisfies the exact full adjoint distributional identity. -/
theorem duhamel_weak_identity {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (T : ℝ)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) :
    (∫ x, duhamelPotential K T g (evolutionHomeomorph d x) * transportedAdjoint B b ψ x) =
      -∫ x, g (evolutionHomeomorph d x) * ψ x := by
  obtain ⟨a, b₀, -, hab⟩ := exists_time_window_of_hasCompactSupport g hgc
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hgb p : g p ≤ C := (le_abs_self _).trans (by simpa using hC p)
  have hC0 : 0 ≤ C := (hgn ⟨0, 0, 0⟩).trans (hgb _)
  have hO := isOpen_duhamelCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ
  choose V hV hVe using exists_duhamelSlice_solution hΩ B b S K hreal g hg hgc hgs T hgU
  have hint r := duhamelIntegrand_eq_slice_solution hΩa K g r (V r) (hV r).2.2.2.2.2 (hVe r)
  have h := weak_identity_of_slices hB hBs hb ((hO T).preimage (evolutionHomeomorph d).continuous)
    (I := fun x r => duhamelIntegrand K g (evolutionHomeomorph d x) r)
    (g := g ∘ evolutionHomeomorph d) (hg.comp (evolutionHomeomorph d).continuous)
    ((measurable_duhamelIntegrand K hΩ hγ g hg.measurable).comp
      (((evolutionHomeomorph d).continuous.measurable.comp measurable_fst).prodMk measurable_snd))
    hC0 (fun x r => by
      rw [abs_of_nonneg (duhamelIntegrand_nonneg K g hgn _ r)]
      exact duhamelIntegrand_le K g hgn C hC0 hgb _ r)
    (fun r hr x => duhamelIntegrand_eq_zero_of_time_not_mem K g a b₀ hab _ _ hr) (fun r => ?_)
    (fun r w hp => ?_) hψ hc hψs
  · simpa only [duhamelPotential_eq_integral_Ioi K g T hgU, time_evolutionHomeomorph,
      Function.comp_apply] using h
  · have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (V r ∘ evolutionHomeomorph d)
        (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ r) :=
      (hV r).2.2.1.comp (evolutionProdCLE d).contDiff.contDiffOn fun x hx => hx
    refine ⟨_, (hsm.of_le (by simp)).mono fun x hx => ⟨hx.2, hx.1.2⟩, fun x hx => ?_⟩
    have hx' : x ∈ evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ r := ⟨hx.2, hx.1.2⟩
    refine ⟨?_, hint r _ ⟨hx'.1.le, subset_closure hx'.2⟩⟩
    rw [transportedOperator_comp ((hsm.contDiffAt (((hO r).preimage
      (evolutionHomeomorph d).continuous).mem_nhds hx')).of_le (by simp))]
    exact (hV r).2.2.2.1 _ hx'
  · simp only [duhamel_homeomorph_packQ, mem_preimage, Function.comp_apply] at hp ⊢
    have hmap : Continuous fun t : ℝ => KineticPoint.mk t w.1 w.2 :=
      KineticPoint.continuous_mk continuous_id continuous_const continuous_const
    have hev : ∀ᶠ t in 𝓝[<] r, KineticPoint.mk t w.1 w.2 ∈ evolutionPastClosedCylinder Ω γ r := by
      filter_upwards [(hmap.continuousAt.eventually ((hO T).mem_nhds hp)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht2
      exact ⟨le_of_lt ht2, subset_closure ht.2⟩
    have h1 := ((hV r).2.1 _ ⟨le_rfl, subset_closure hp.2⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(hmap.tendsto r).mono_left nhdsWithin_le_nhds, hev⟩)
    rw [(hV r).2.2.2.2.1 ⟨r, w.1, w.2⟩ ⟨rfl, subset_closure hp.2⟩] at h1
    exact h1.congr' (hev.mono fun t ht => (hint r _ ht).symm)

/-- Hörmander gives pointwise interior smoothness of the continuous kinetic source potential. -/
theorem duhamelPotential_contDiffOn {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (T : ℝ)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T)
    {lam Lam m : ℝ} (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (duhamelPotential K T g ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) ∧
    ∀ p ∈ evolutionPastOpenCylinder Ω γ T,
      transportedForwardOperator B b (duhamelPotential K T g) p = -g p := by
  have hU := (isOpen_duhamelCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T).preimage
    (evolutionHomeomorph d).continuous
  have hWc := (continuousOn_duhamelPotential hΩa hΩ hγ B b S K hreal g hgn hg hgc hgs T hgU).mono
    (fun p (hp : p ∈ evolutionPastOpenCylinder Ω γ T) => ⟨hp.1.le, subset_closure hp.2⟩)
  obtain ⟨hs, he⟩ := contDiffOn_of_weak hlam hB hBs hell hb hm hcoerc hU
    (hWc.comp (evolutionHomeomorph d).continuous.continuousOn fun x hx => hx)
    (f := fun x => -g (evolutionHomeomorph d x))
    ((hgs.comp (evolutionProdCLE d).contDiff).neg).contDiffOn fun ψ hψ hc hs => by
      simpa only [Function.comp_apply, neg_mul, integral_neg] using
        duhamel_weak_identity hΩa hΩ hγ B b S K hreal hB hBs hb g hgn hg hgc hgs T hgU hψ hc hs
  refine ⟨hs, fun p hp => ?_⟩
  have hx : (evolutionHomeomorph d).symm p ∈
      evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T := by simpa using hp
  have key := he _ hx
  rw [transportedOperator_comp ((hs.contDiffAt (hU.mem_nhds hx)).of_le (by simp))] at key
  simpa using key

/-- The total classical kinetic operator depends only on a neighbourhood of its point. -/
theorem forwardKineticOperator_eq_of_eventuallyEq {d : ℕ}
    (A : FullKineticCoefficient d) {u v : KineticPoint d → ℝ} {P : KineticPoint d}
    (h : u =ᶠ[𝓝 P] v) : forwardKineticOperator A u P = forwardKineticOperator A v P := by
  have hgrad : kineticPositionGradient u P = kineticPositionGradient v P := by
    ext i
    exact congrArg (fun L => L (basisVec i)) ((h.comp_tendsto (by
      simpa using (KineticPoint.continuous_mk continuous_const continuous_id
        continuous_const).continuousAt.tendsto )).fderiv_eq (𝕜 := ℝ))
  have hvg : (classicalGradient (fun y => u ⟨P.time, P.position, y⟩))
      =ᶠ[𝓝 P.velocity]
      (classicalGradient (fun y => v ⟨P.time, P.position, y⟩)) := by
    filter_upwards [(h.comp_tendsto (by
      simpa using (KineticPoint.continuous_mk continuous_const continuous_const
        continuous_id).continuousAt.tendsto )).fderiv (𝕜 := ℝ)] with w hw
    ext i
    exact congrArg (fun L => L (basisVec i)) hw
  have hh : kineticVelocityHessian u P = kineticVelocityHessian v P := by
    ext i j
    exact congrArg (fun L => L (basisVec i) j) (hvg.fderiv_eq (𝕜 := ℝ))
  rw [forwardKineticOperator_apply, forwardKineticOperator_apply, hgrad, hh]
  have htime : kineticTimeDerivative u P = kineticTimeDerivative v P := (h.comp_tendsto (by
      simpa using (KineticPoint.continuous_mk continuous_id continuous_const
        continuous_const).continuousAt.tendsto )).deriv_eq
  linarith

/-- A kinetic point `(s,X,v)` read as the Section 2 point `(σ,v,z) = (s,v,X)`. -/
def sectionTwoPoint {d : ℕ} (P : KineticPoint d) : KineticPoint d :=
  ⟨P.time, P.velocity, P.position⟩

/-- The Section 2 coordinate permutation is continuous in the fixed kinetic topology. -/
theorem continuous_sectionTwoPoint (d : ℕ) : Continuous (sectionTwoPoint (d := d)) :=
  KineticPoint.continuous_mk continuous_time continuous_velocity continuous_position

/-- The coordinate swap is an involution. -/
theorem sectionTwoPoint_involutive {d : ℕ} :
    Function.Involutive (sectionTwoPoint (d := d)) := fun _ => rfl

/-- The Section 2 coordinate permutation is a homeomorphism with its own inverse. -/
def sectionTwoHomeomorph (d : ℕ) : KineticPoint d ≃ₜ KineticPoint d where
  toFun := sectionTwoPoint
  invFun := sectionTwoPoint
  left_inv := sectionTwoPoint_involutive
  right_inv := sectionTwoPoint_involutive
  continuous_toFun := continuous_sectionTwoPoint d
  continuous_invFun := continuous_sectionTwoPoint d

/-- Swapping position and velocity preserves compact support. -/
theorem hasCompactSupport_sectionTwoPoint {d : ℕ} {g : KineticPoint d → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (g ∘ sectionTwoPoint) :=
  hg.comp_homeomorph (sectionTwoHomeomorph d)

/-- (6.3) is (2.3) with `z = X`, `b(v) = v` and the same time-velocity coefficient. -/
theorem forwardKineticOperator_eq_lop_identity {d : ℕ} (B : CoefficientField d)
    (U : KineticPoint d → ℝ) (P : KineticPoint d) :
    forwardKineticOperator (ofTimeVelocityCoefficient B) U P =
      lop B (identityDrift d) (U ∘ sectionTwoPoint) (sectionTwoPoint P) := by
  rw [lop,
    transportedForwardOperatorOfTimeDiffusedCoefficient_apply]
  have h3 : kineticVelocityGradient (U ∘ sectionTwoPoint) (sectionTwoPoint P) =
      kineticPositionGradient U P := rfl
  rw [h3]
  exact add_right_comm _ _ _

/-- A translation of the elapsed-time interval. -/
theorem integral_Ioo_shift (f : ℝ → ℝ) (s L : ℝ) (hL : 0 ≤ L) :
    ∫ x in Ioo 0 L, f (s + x) = ∫ r in Ioc s (s + L), f r := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_comp_add_left f s, intervalIntegral.integral_of_le (by linarith)]
  simp

/-- The kinetic Duhamel potential equals the supplied Green integral in absolute time. -/
theorem duhamelPotential_eq_green {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (hγ : Continuous γ) (T : ℝ) (g : KineticPoint d → ℝ)
    (hg0 : ∀ q, 0 ≤ g q) (hgm : Measurable g) {C : ℝ} (hgb : ∀ q, g q ≤ C)
    (s : ℝ) (hs : s < T) (p : EvolutionState Ω γ s)
    (Γ : Measure (ElapsedTime (ENNReal.ofReal (T - s)) × EvolutionAmbientState d))
    (hΓ : IsGreenMeasure K s (ENNReal.ofReal (T - s)) (Measure.dirac p) Γ) :
    duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ =
      ∫ q, g ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂Γ := by
  have hLpos := sub_pos.2 hs
  let p0 := p
  let F : ElapsedTime (ENNReal.ofReal (T - s)) × EvolutionAmbientState d → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (g ⟨s + q.1.1, q.2.1, q.2.2⟩)
  have hFm : Measurable (fun q : ElapsedTime (ENNReal.ofReal (T - s)) ×
      EvolutionAmbientState d => g ⟨s + q.1.1, q.2.1, q.2.2⟩) := by
    apply hgm.comp
    exact (KineticPoint.measurable_equivProd_symm d).comp
      ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk
        measurable_snd)
  have hΓF := hΓ F (ENNReal.measurable_ofReal.comp hFm)
  rw [lintegral_dirac] at hΓF
  have hin : ∀ τ ,
      ∫⁻ w, F (τ, w) ∂K.master (elapsedQuery s p0 τ) =
        ENNReal.ofReal (duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + τ.1)) := by
    intro τ
    have hint : Integrable (fun w => g ⟨s + τ.1, w.1, w.2⟩)
        (K.master (elapsedQuery s p0 τ)) := by
      refine Integrable.mono' (integrable_const (max C 0))
        ((hgm.comp ((KineticPoint.measurable_equivProd_symm d).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (hg0 _)]
      exact (hgb _).trans (le_max_left _ _)
    rw [(ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w => hg0 _)).symm]
    congr 1
    unfold duhamelIntegrand
    rw [dite_eq_left (⟨le_add_of_nonneg_right τ.2.1.le, p.2.1⟩)]
    rfl
  have hfm : Measurable (fun x => duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + x)) := by
    have := measurable_duhamelIntegrand K hΩ hγ g hgm
    fun_prop
  have hfin : IsFiniteMeasure (elapsedVolume (ENNReal.ofReal (T - s))) :=
    ⟨by rw [elapsedVolume_univ _ hLpos]; exact ENNReal.ofReal_lt_top⟩
  have hnn : ∀ x, 0 ≤ duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + x) := fun x =>
    duhamelIntegrand_nonneg K g hg0 _ _
  have hfi : Integrable (fun τ =>
      duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + τ.1))
      (elapsedVolume (ENNReal.ofReal (T - s))) := by
    refine Integrable.mono' (integrable_const (max C 0))
      (hfm.comp measurable_subtype_coe).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
    exact (duhamelIntegrand_le K g hg0 C ((hg0 ⟨0, 0, 0⟩).trans (hgb _)) hgb _ _).trans (le_max_left _ _)
  have hlint : ∫⁻ q, F q ∂Γ = ENNReal.ofReal
      (duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩) := by
    rw [hΓF, lintegral_congr hin]
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun τ => hnn τ.1)]
    congr 1
    rw [integral_elapsed_eq (T - s) hLpos _ hfm, integral_Ioo_shift (duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩) s (T - s) hLpos.le]
    unfold duhamelPotential
    simp
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => hg0 _)
    hFm.aestronglyMeasurable]
  have hn : 0 ≤ duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ :=
    integral_nonneg (duhamelIntegrand_nonneg K g hg0 ⟨s, p.1.1, p.1.2⟩)
  rw [hlint, ENNReal.toReal_ofReal hn]

/-- The Green source integral has the regularity, sign and equation required by abstract ABP. -/
theorem green_potentials {d : ℕ}
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSmoothCoefficient B)
    (hBs : IsSymmetricCoefficient B) (hlo : HasLowerEllipticity lam B)
    (hhi : HasUpperEllipticity Lam B)
    (S : TerminalOperatorFamily (wholeSpace d) (fun _ => 0))
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => 0)
      MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (g : KineticPoint d → ℝ)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun z => g ((KineticPoint.equivProd d).symm z)))
    (hgc : HasCompactSupport g) (hgQ : tsupport g ⊆ forwardCylinder Z₀ R hR)
    (hg0 : ∀ P, 0 ≤ g P) :
    IsKineticC112On (fun P => ∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P)
        (forwardCylinder Z₀ R hR) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR,
        0 ≤ ∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR,
        forwardKineticOperator (ofTimeVelocityCoefficient B)
          (fun P => ∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P) P = -g P) := by
  let T := Z₀.time + R ^ 2
  let g₂ := g ∘ sectionTwoPoint
  let W := duhamelPotential K T g₂
  let V := W ∘ sectionTwoPoint
  let F := fun P => ∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P
  have hg : Continuous g := by
    have heq : (fun P => g ((KineticPoint.equivProd d).symm
        ((KineticPoint.homeomorphProd d) P))) = g := by
      rfl
    rw [← heq]
    exact hgs.continuous.comp (KineticPoint.homeomorphProd d).continuous
  have hg₂ := hg.comp (continuous_sectionTwoPoint d)
  have hgc₂ := hasCompactSupport_sectionTwoPoint hgc
  -- A smooth test source remains smooth after the Section 2 permutation.
  have hgs₂ := by exact hgs.comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))
  have hg₂0 : ∀ P, 0 ≤ g₂ P := fun P => hg0 _
  have hgU : tsupport g₂ ⊆ evolutionPastOpenCylinder (wholeSpace d) (fun _ => 0) T := fun P hP => ⟨((mem_forwardCylinder_iff _ _ _ hR).1 (hgQ ((tsupport_comp_subset_preimage g (continuous_sectionTwoPoint d)) hP))).2.1, by simp [movingDomain_wholeSpace]⟩
  obtain ⟨hfull, hsym, hell⟩ := sectionTwoCoefficient_fullBounds lam Lam B ⟨hlam, hLam, isSmoothFullKineticCoefficient_zIndependent hB, hBs, hlo, hhi⟩
  -- Interior source integrals are exactly the Section 2 Duhamel potentials.
  have heq :=
    fun P hP => (by
        classical
        rw [cylinderGreenMeasure, dite_eq_left hP]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
          image_eq_zero_of_notMem_tsupport (fun h => hz (hgQ h)))]
        rw [(measurableEmbedding_greenKineticPoint d P.time _).integral_map]
        symm
        obtain ⟨C, hC⟩ := hg.bddAbove_range_of_hasCompactSupport hgc
        exact duhamelPotential_eq_green K MeasurableSet.univ continuous_const
          (Z₀.time + R ^ 2) (g ∘ sectionTwoPoint) (fun q => hg0 _) (hg.comp (continuous_sectionTwoPoint d)).measurable (fun q => hC (mem_range_self _)) P.time hP
          (kineticStartState d P) _
          (greenMeasure_spec K P.time _ _ (Measure.dirac (kineticStartState d P))) : (∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P) =
            duhamelPotential K (Z₀.time + R ^ 2) (g ∘ sectionTwoPoint) (sectionTwoPoint P))
  have hQt : ∀ P ∈ forwardCylinder Z₀ R hR, P.time < T :=
    fun P hP => ((mem_forwardCylinder_iff _ _ _ hR).1 hP).2.1
  let swap := fun x =>
    packPoint (evolutionTimeCoord d x) (transportedCoord d x) (diffusedCoord d x)
  have hmap : MapsTo swap (evolutionHomeomorph d ⁻¹' forwardCylinder Z₀ R hR)
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder (wholeSpace d) (fun _ => 0) T) := by
    intro x hx
    refine ⟨?_, by simp [movingDomain_wholeSpace]⟩
    simpa [swap] using hQt _ hx
  have hV : ContDiffOn ℝ (⊤ : ℕ∞) (V ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' forwardCylinder Z₀ R hR) := by
    convert ((duhamelPotential_contDiffOn (wholeSpace_admissible d)
    MeasurableSet.univ continuous_const (zIndependentCoefficient B) (identityDrift d)
    S K hreal hfull hsym (identityDrift_smooth d) g₂ hg₂0 hg₂ hgc₂ hgs₂ T hgU
    hlam (by norm_num) hell (identityDrift_bounds d).2).1.comp ((evolutionProdCLE d).symm.contDiff.comp
      ((evolutionTimeCoord d).contDiff.prodMk
        ((transportedCoord d).contDiff.prodMk (diffusedCoord d).contDiff))).contDiffOn hmap) using 1
    funext x
    simp [evolutionHomeomorph_apply,
      transportedCoord_packPoint]
    rfl
  refine ⟨isKineticC112On_of_contDiffOn (isOpen_forwardCylinder Z₀ R hR) (hV.congr (fun x hx => heq _ (hQt _ hx))), ?_, ?_⟩
  · intro P hP
    exact integral_nonneg hg0
  · intro P hP
    have hn : F =ᶠ[𝓝 P] V := by
      filter_upwards [((isOpen_lt continuous_time continuous_const).mem_nhds (hQt P hP))]
        with z hz
      grind
    rw [forwardKineticOperator_eq_of_eventuallyEq _ hn,
      forwardKineticOperator_eq_lop_identity]
    have hw : V ∘ sectionTwoPoint = W := by
      rfl
    rw [hw]
    exact (duhamelPotential_contDiffOn (wholeSpace_admissible d)
    MeasurableSet.univ continuous_const (zIndependentCoefficient B) (identityDrift d)
    S K hreal hfull hsym (identityDrift_smooth d) g₂ hg₂0 hg₂ hgc₂ hgs₂ T hgU
    hlam (by norm_num) hell (identityDrift_bounds d).2).2 _ ⟨hQt P hP, by simp [movingDomain_wholeSpace]⟩

end KineticAleksandrovChallenge
