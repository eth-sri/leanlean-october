module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExternalRegularity
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.PastGluingLocality
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TerminalPointValue
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyTruncation
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierFinite
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriersTerminal
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitClassical
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.HormanderBridgeOperator
import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open Set

variable {n : ℕ}

section
open HypoellipticAleksandrov MeasureTheory Evolution
/-- The exact product-coordinate interior is the image of the kinetic interior. -/
theorem evolutionPastInteriorRaw_eq_image (Ω : Set (Vec n))
    (γ : ℝ → Vec n) (τ : ℝ) :
    evolutionPastInteriorRaw Ω γ τ =
      KineticPoint.equivProd n '' evolutionPastOpenCylinder Ω γ τ := by
  ext q
  constructor
  · intro hq
    exact ⟨⟨q.1, q.2.1, q.2.2⟩, hq, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact hp

/-- The past kinetic interior is open for an open domain and a continuous curve. -/
theorem isOpen_evolutionPastOpenCylinder {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) (τ : ℝ) :
    IsOpen (evolutionPastOpenCylinder Ω γ τ) := by
  exact (isOpen_evolutionPastInteriorRaw hΩ hγ τ).preimage
    (KineticPoint.homeomorphProd n).continuous

/-- A classical viscous terminal solution satisfies the literal weak adjoint equation. -/
theorem classical_viscous_terminalSolution_isWeak {Ω : Set (Vec n)}
    (hΩ : IsOpen Ω) {γ : ℝ → Vec n} (hγ : Continuous γ)
    {B : FullKineticCoefficient n} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B) {b : Vec n → Vec n}
    (hb : IsSmoothDrift b) {ε τ : ℝ} {F : BoundedBorel (EvolutionAmbientState n)}
    {u : KineticPoint n → ℝ}
    (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u) :
    IsKineticWeakRegularizedSolution B b ε (evolutionPastOpenCylinder Ω γ τ) u
      (fun _ => 0) := by
  let U := evolutionPastOpenCylinder Ω γ τ
  have hU := isOpen_evolutionPastOpenCylinder hΩ hγ τ
  have hP := (evolutionHomeomorph n).continuous.isOpen_preimage U hU
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph n)
      (evolutionHomeomorph n ⁻¹' U) := by
    apply contDiffOn_comp_evolutionHomeomorph_iff.mpr
    change ContDiffOn ℝ (⊤ : ℕ∞) _
      (KineticPoint.equivProd n '' evolutionPastOpenCylinder Ω γ τ)
    rw [← evolutionPastInteriorRaw_eq_image]
    exact hu.2.2.1
  apply (isWeakRegularizedSolution_comp_iff B b ε U u (fun _ => 0)).mp
  refine ⟨hs.continuousOn.locallyIntegrableOn hP.measurableSet, ?_⟩
  intro ψ hψ hc hsupport
  rw [integral_regularizedAdjoint_contDiffOn hP hB hBs hb ε hs ψ hψ hc hsupport]
  have heq : (∫ x in evolutionHomeomorph n ⁻¹' U,
      regularizedOperator B b ε (u ∘ evolutionHomeomorph n) x * ψ x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [regularizedOperator_comp ε ((hs.contDiffAt (hP.mem_nhds hx)).of_le (by simp))]
    change viscousTransportedOperator B b ε u (evolutionHomeomorph n x) * ψ x = 0
    rw [hu.2.2.2.1 _ hx, zero_mul]
  rw [heq]
  simp only [Function.comp_apply, zero_mul, integral_zero]
end

section
open HypoellipticAleksandrov Filter Classical
open scoped Topology
/-- An interior continuous function extends continuously when its boundary traces converge
uniformly to a supplied continuous boundary function. -/
theorem continuousOn_interior_patch {α : Type*} [TopologicalSpace α]
    (U S : Set α) (hU : IsOpen U) (hUS : U ⊆ S) (V w : α → ℝ)
    (hV : ContinuousOn V U) (hw : ContinuousOn w S)
    (htrace : ∀ p ∈ S, p ∉ U → ∀ η : ℝ, 0 < η →
      ∃ O : Set α, IsOpen O ∧ p ∈ O ∧ ∀ q ∈ O ∩ U, |V q - w p| ≤ η) :
    ContinuousOn (fun p => if p ∈ U then V p else w p) S := by
  classical
  intro p hp
  by_cases hi : p ∈ U
  · have he : (fun q => if q ∈ U then V q else w q) =ᶠ[𝓝 p] V := by
      filter_upwards [hU.mem_nhds hi] with q hq
      simp only [ite_eq_left hq]
    exact ((hV p hi).continuousAt (hU.mem_nhds hi)).continuousWithinAt.congr_of_eventuallyEq
      (he.filter_mono nhdsWithin_le_nhds) (by simp [hi])
  · have _hUS := hUS
    change Tendsto _ (𝓝[S] p) (𝓝 _)
    simp only [ite_eq_right hi]
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨O, hO, hpO, hbound⟩ := htrace p hp hi (η / 2) (by positivity)
    have hw' := Metric.tendsto_nhds.mp (hw p hp) η hη
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hpO), hw'] with q hq hqw
    by_cases hqi : q ∈ U
    · rw [ite_eq_left hqi, Real.dist_eq]
      exact (hbound q ⟨hq, hqi⟩).trans_lt (by linarith)
    · simpa only [ite_eq_right hqi] using hqw
end

section
open Filter HypoellipticAleksandrov.Parabolic
open scoped Topology
section
variable {d : ℕ} {U : Set (TimeVelocity d)} {u : TimeVelocity d → ℝ} (hU : IsOpen U) (hu : IsScalarC12On u U) {z : TimeVelocity d} (hz : z ∈ U)
include hU hu hz

/-- The joint first derivative of an anisotropic scalar C1,2 function. -/
theorem scalarC12_hasFDerivAt :
    HasFDerivAt u
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (scalarTimeDerivative u z)).coprod
        (fderiv ℝ (fun y => u (z.1, y)) z.2)) z := by
  let T (t : ℝ) (x : Vec d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (scalarTimeDerivative u (t, x))
  let S (t : ℝ) (x : Vec d) := fderiv ℝ (fun y => u (t, y)) x
  have hT : ContinuousOn (fun q : TimeVelocity d => T q.1 q.2) U := by
    apply continuousOn_clm_apply.mpr
    intro w
    exact (continuousOn_const.mul hu.continuousOn_scalarTimeDerivative)
  have hS : ContinuousOn (fun q : TimeVelocity d => S q.1 q.2) U := by
    apply continuousOn_clm_apply.mpr
    intro w
    have he : (fun q : TimeVelocity d => S q.1 q.2 w) =
        fun q => vecDot (scalarSpatialGradient u q) w := by
      funext q
      exact fderiv_apply_eq_vecDot_classicalGradient _ _ _
    rw [he]
    unfold vecDot
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hu.continuousOn_scalarSpatialGradient).mul
        continuousOn_const
  have hdT : ∀ᶠ q : TimeVelocity d in nhds z,
      HasFDerivAt (fun t => u (t, q.2)) (T q.1 q.2) q.1 := by
    filter_upwards [hU.mem_nhds hz] with q hq
    exact (hu.timeSlice_hasDerivAt hq).hasFDerivAt
  have hdS : ∀ᶠ q : TimeVelocity d in nhds z,
      HasFDerivAt (fun x => u (q.1, x)) (S q.1 q.2) q.2 := by
    filter_upwards [hU.mem_nhds hz] with q hq
    exact ((hu.spatialSlice_contDiffAt hq).differentiableAt (by norm_num)).hasFDerivAt
  exact (hasStrictFDerivAt_uncurry_coprod
    (f := fun t x => u (t, x)) (f₁ := T) (f₂ := S) (u := z) hdT hdS
    (hT.continuousAt (hU.mem_nhds hz)) (hS.continuousAt (hU.mem_nhds hz))).hasFDerivAt

/-- An anisotropic scalar C1,2 function on an open set is jointly differentiable. -/
theorem scalarC12_differentiableAt : DifferentiableAt ℝ u z :=
  (scalarC12_hasFDerivAt hU hu hz).differentiableAt
end

end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped Topology
/-- The actual scalar Dirichlet solution transfers to a slice-regular kinetic solution
on its finite open cylinder; no Hörmander or joint C2 premise is needed. -/
theorem straightenedPullback_dirichlet_sliceRegular {D : Set (Vec (n + n))} (hD : IsOpen D)
    {g : ℝ → Vec n} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {B : FullKineticCoefficient n} {b : Vec n → Vec n} {ε a τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u : TimeVelocity (n + n) → ℝ}
    (hu : IsClassicalBackwardDirichletSolution a τ D
      (straightenedCoefficient B g ε) (straightenedDrift b g)
      (fun _ _ => 0) (fun _ _ => 0) (fun x => F (g τ + spatialY x, spatialZ x))
      (fun _ => 0) u) :
    ∀ p ∈ straightenedPoint g ⁻¹' scalarParabolicOpenCylinder a τ D,
      IsSliceRegularAt (straightenedPullback g u) p ∧
      viscousTransportedOperator B b ε (straightenedPullback g u) p = 0 := by
  intro p hp
  have ho : IsOpen (scalarParabolicOpenCylinder a τ D) := isOpen_Ioo.prod hD
  have hd := scalarC12_differentiableAt ho hu.2.1 hp
  have hs := hu.2.1.spatialSlice_contDiffAt hp
  have hgd := (hg.differentiable (by simp)) p.time
  refine ⟨isSliceRegularAt_straightenedPullback hgd hd hs, ?_⟩
  rw [viscousTransportedOperator_straightenedPullback hgd hd hs]
  simpa using hu.2.2.1 _ hp

/-- The straightening map, with its explicit inverse, is a homeomorphism on the literal
kinetic and scalar time-spatial carriers. -/
def straightenedPointHomeomorph (g : ℝ → Vec n) (hg : Continuous g) :
    KineticPoint n ≃ₜ TimeVelocity (n + n) where
  toFun := straightenedPoint g
  invFun q := ⟨q.1, g q.1 + spatialY q.2, spatialZ q.2⟩
  left_inv p := by
    ext <;> simp [straightenedPoint]
  right_inv q := by
    rcases q with ⟨t, x⟩
    simp [straightenedPoint]
  continuous_toFun := continuous_straightenedPoint hg
  continuous_invFun := KineticPoint.continuous_mk continuous_fst
    ((hg.comp continuous_fst).add
      ((contDiff_spatialY (m := 0)).continuous.comp continuous_snd))
    ((contDiff_spatialZ (m := 0)).continuous.comp continuous_snd)

/-- A bounded finite spatial cylinder remains compact in absolute moving coordinates. -/
theorem isCompact_straightened_closedCylinder {D : Set (Vec (n + n))}
    (hD : Bornology.IsBounded D) {g : ℝ → Vec n} (hg : Continuous g) (a τ : ℝ) :
    IsCompact (straightenedPoint g ⁻¹' scalarParabolicClosedCylinder a τ D) :=
  (straightenedPointHomeomorph g hg).isCompact_preimage.mpr
    (isCompact_Icc.prod hD.isCompact_closure)
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter
open scoped Topology
/-- The closed straightened ellipsoid lies in the closed diffused block ball. -/
theorem vecNormSq_spatialY_le_of_mem_closure_straightenedEllipsoid {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {x : Vec (n + n)}
    (hx : x ∈ closure (openEllipsoid (straightenedEllipsoidMatrix n r R))) :
    vecNormSq (spatialY x) ≤ r ^ 2 := by
  have hc : IsClosed {x : Vec (n + n) | vecNormSq (spatialY x) ≤ r ^ 2} :=
    isClosed_le (continuous_vecNormSq.comp (contDiff_spatialY (m := 0)).continuous)
      continuous_const
  apply closure_minimal (s := openEllipsoid (straightenedEllipsoidMatrix n r R)) ?_ hc hx
  intro y hy
  have hsum := (straightenedEllipsoid_characterization n r R hr hR).2 y |>.mp hy
  have hZ := div_nonneg (vecNormSq_nonneg (spatialZ y)) (sq_nonneg R)
  exact ((div_lt_one (sq_pos_of_pos hr)).mp (by linarith)).le

/-- Future neighbourhoods of active finite-cylinder points remain in the closed cylinder. -/
theorem eventually_future_mem_straightened_closedCylinder {D : Set (Vec (n + n))} (hD : IsOpen D)
    {g : ℝ → Vec n} (hg : Continuous g) {α τ : ℝ} {p : KineticPoint n}
    (hp : (straightenedPoint g p).1 ∈ Ico α τ ∧ (straightenedPoint g p).2 ∈ D) :
    ∀ᶠ q in 𝓝 p, p.time ≤ q.time →
      q ∈ straightenedPoint g ⁻¹' scalarParabolicClosedCylinder α τ D := by
  have ht := hp.1.2
  have ho :=
    hD.preimage ((continuous_straightenedPoint hg).snd)
  have he := ho.mem_nhds hp.2
  have ht' :=
    (isOpen_lt continuous_time continuous_const).mem_nhds ht
  filter_upwards [he, ht'] with q hq hqt hpq
  exact ⟨⟨hp.1.1.trans hpq, hqt.le⟩, subset_closure hq⟩
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter
open scoped Topology MatrixOrder
/-- The actual finite Dirichlet solution obeys the collar estimate uniformly in the
transported truncation radius. The lower comparison time is strictly inside its slab. -/
theorem abs_le_collar_straightened_dirichlet {lam Lam : ℝ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    {a α τ r R d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
    (hr : 0 < r) (hR : 0 < R) (hd : 0 < d) (hdr : d < r)
    {g : ℝ → Vec n} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hL : 0 ≤ L)
    (hgL : ∀ s t, vecEuclideanNorm (g s - g t) ≤ L * |s - t|)
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      2 * d ≤ r - vecEuclideanNorm (q.1 - g τ))
    (u : TimeVelocity (n + n) → ℝ)
    (hu : IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R))
      (straightenedCoefficient B g ε) (straightenedDrift b g)
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g τ + spatialY x, spatialZ x)) (fun _ => 0) u) :
    ∀ p ∈ straightenedPoint g ⁻¹' scalarParabolicClosedCylinder α τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R)),
      (r - d) ^ 2 ≤ centreSq 0 g p →
      |straightenedPullback g u p| ≤ collarSupersolution 0 r d L lam C g p := by
  let D := openEllipsoid (straightenedEllipsoidMatrix n r R)
  let K := (straightenedPoint g ⁻¹' scalarParabolicClosedCylinder α τ D) ∩
    {p | (r - d) ^ 2 ≤ centreSq 0 g p}
  let A := {p : KineticPoint n | p.time ∈ Ico α τ ∧ (straightenedPoint g p).2 ∈ D} ∩
    {p | (r - d) ^ 2 < centreSq 0 g p}
  let v := straightenedPullback g u
  let G := collarSupersolution 0 r d L lam C g
  have hDo := isOpen_straightenedEllipsoid n hr hR
  have hκ : 0 < collarKappa L lam := div_pos (by linarith) hlam
  have hcoef : 0 ≤ C / barrierW (collarKappa L lam) d :=
    div_nonneg hC (barrierW_pos hκ hd).le
  have hKc : IsCompact K :=
    (isCompact_straightened_closedCylinder (isBounded_straightenedEllipsoid n hr hR)
      hg.continuous α τ).inter_right
      (isClosed_le continuous_const (continuous_centreSq 0 hg.continuous))
  have hsub (p : KineticPoint n) (hp : p ∈ K) :
      straightenedPoint g p ∈ scalarParabolicClosedCylinder a τ D :=
    ⟨⟨haα.le.trans hp.1.1.1, hp.1.1.2⟩, hp.1.2⟩
  have hv :=
    hu.1.comp (continuous_straightenedPoint hg.continuous).continuousOn hsub
  have hbound (p : KineticPoint n) (hp : p ∈ K) : |v p| ≤ C :=
    abs_le_straightened_dirichlet hlam hB hBs hbs (haα.trans hατ) hr hR hg hε
      F u hu hC hFC _ (hsub p hp)
  have hGn (p : KineticPoint n) (hp : p ∈ K) : 0 ≤ G p := by
    have hY := vecNormSq_spatialY_le_of_mem_closure_straightenedEllipsoid hr hR hp.1.2
    have hS : centreSq 0 g p ≤ r ^ 2 := by
      simpa only [centreSq, straightenedPoint, spatialY_spatialPack, add_zero] using hY
    exact mul_nonneg hcoef (collarBarrier_nonneg hκ hr.le hS)
  have hreg (p : KineticPoint n) (hp : p ∈ A) :=
    straightenedPullback_dirichlet_sliceRegular hDo hg hu p
      ⟨⟨haα.trans_le hp.1.1.1, hp.1.1.2⟩, hp.1.2⟩
  have hSpos (p : KineticPoint n) (hp : p ∈ A) :
      0 < vecNormSq (p.position - (g p.time + 0)) :=
    lt_of_le_of_lt (sq_nonneg _) hp.2
  have hGreg (p : KineticPoint n) (hp : p ∈ A) : IsSliceRegularAt G p :=
    (isSliceRegularAt_collarBarrier (collarKappa L lam) r
      (((hg.differentiable (by simp)) p.time).add_const 0) (hSpos p hp)).const_mul _
  have hGop (p : KineticPoint n) (hp : p ∈ A) :
      viscousTransportedOperator B b ε G p ≤ 0 := by
    have hgd := (hg.differentiable (by simp)) p.time
    have hm := hgd.hasDerivAt.add_const (0 : Vec n)
    have hmL := vecEuclideanNorm_le_of_hasDerivAt_lipschitz hL hgd.hasDerivAt hgL
    have hn := viscousTransportedOperator_collarBarrier_nonpos (b := b) ε hκ hlam.le
      (div_mul_cancel₀ _ hlam.ne') r hm hmL (hSpos p hp) (hB _ _ _).1
    change viscousTransportedOperator B b ε
      (fun q => C / barrierW (collarKappa L lam) d *
        collarBarrier (collarKappa L lam) r (fun t => g t + 0) q) p ≤ 0
    rw [viscousTransportedOperator_const_mul _
      (isSliceRegularAt_collarBarrier (collarKappa L lam) r hm.differentiableAt (hSpos p hp))]
    exact mul_nonpos_of_nonneg_of_nonpos hcoef hn
  have side (s : ℝ) (hs : s = 1 ∨ s = -1) : ∀ p ∈ K, s * v p ≤ G p := by
    have hmax := le_zero_of_viscous_nonneg_compact (B := B) (b := b) (ε := ε)
      (K := K) (D := A) (w := fun p => s * v p - G p) (T := τ) hε hKc
      (fun p hp => hp.1.1.2)
      ((hv.const_smul s).sub
        (continuous_collarSupersolution 0 r d L lam C hg.continuous).continuousOn) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have := hmax p hp
      linarith
    · intro p hp
      have hf := eventually_future_mem_straightened_closedCylinder hDo hg.continuous hp.1
      have ho : ∀ᶠ q in 𝓝 p, (r - d) ^ 2 < centreSq 0 g q :=
        (isOpen_lt continuous_const (continuous_centreSq 0 hg.continuous)).mem_nhds hp.2
      filter_upwards [hf, ho] with q hq hqS hqt
      exact ⟨hq hqt, hqS.le⟩
    · intro p hp
      exact ((hreg p hp).1.const_mul s).sub (hGreg p hp)
    · intro p _
      exact posSemidef_of_hasEverywhereLoewnerBounds hlam.le hB _ _ _
    · intro p hp
      rw [viscousTransportedOperator_sub ((hreg p hp).1.const_mul s) (hGreg p hp),
        viscousTransportedOperator_const_mul s (hreg p hp).1, (hreg p hp).2, mul_zero]
      exact sub_nonneg.mpr (hGop p hp)
    · intro p hp hn
      by_cases ht : p.time = τ
      · have hz := hu.2.2.2.1 (straightenedPoint g p).2 hp.1.2
        have he : v p = F (p.position, p.velocity) := by
          simpa only [v, straightenedPullback, straightenedPoint, ht,
            spatialY_spatialPack, spatialZ_spatialPack, add_sub_cancel] using hz
        have hF0 := terminalDatum_eq_zero_of_collar hd hdr
          (by simpa only [add_zero] using hsupp) ht hp.2
        rw [he, hF0, mul_zero]
        exact sub_nonpos.mpr (hGn p hp)
      by_cases hx : (straightenedPoint g p).2 ∈ D
      · have hS : centreSq 0 g p = (r - d) ^ 2 :=
          le_antisymm (not_lt.mp (fun h => hn
            ⟨⟨⟨hp.1.1.1, lt_of_le_of_ne hp.1.1.2 ht⟩, hx⟩, h⟩)) hp.2
        have he : G p = C := collarSupersolution_inner hdr hκ hd hS
        have hb := hbound p hp
        rw [he]
        rcases hs with rfl | rfl <;> linarith [le_abs_self (v p), neg_le_abs (v p)]
      · have hfr : (straightenedPoint g p).2 ∈ frontier D := by
          rw [hDo.frontier_eq]
          exact ⟨hp.1.2, hx⟩
        have hz := hu.2.2.2.2 (straightenedPoint g p)
          ⟨⟨haα.le.trans hp.1.1.1, hp.1.1.2⟩, hfr⟩
        change v p = 0 at hz
        rw [hz, mul_zero]
        exact sub_nonpos.mpr (hGn p hp)
  intro p hp hS
  have h1 := side 1 (Or.inl rfl) p ⟨hp, hS⟩
  have h2 := side (-1) (Or.inr rfl) p ⟨hp, hS⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped MatrixOrder
/-- The actual finite Dirichlet solution obeys the full minimum-form collar bound on
its entire inset closed cylinder, uniformly in the transported truncation radius. -/
theorem abs_le_min_collar_straightened_dirichlet {lam Lam : ℝ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    {a α τ r R d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
    (hr : 0 < r) (hR : 0 < R) (hd : 0 < d) (hdr : d < r)
    {g : ℝ → Vec n} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hL : 0 ≤ L)
    (hgL : ∀ s t, vecEuclideanNorm (g s - g t) ≤ L * |s - t|)
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      2 * d ≤ r - vecEuclideanNorm (q.1 - g τ))
    (u : TimeVelocity (n + n) → ℝ)
    (hu : IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R))
      (straightenedCoefficient B g ε) (straightenedDrift b g)
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g τ + spatialY x, spatialZ x)) (fun _ => 0) u) :
    ∀ p ∈ straightenedPoint g ⁻¹' scalarParabolicClosedCylinder α τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R)),
      |straightenedPullback g u p| ≤ C * min 1
        (barrierW (collarKappa L lam) (r - vecEuclideanNorm (p.position - g p.time)) /
          barrierW (collarKappa L lam) d) := by
  intro p hp
  have hκ : 0 < collarKappa L lam := div_pos (by linarith) hlam
  have hW := barrierW_pos hκ hd
  have hbound := abs_le_straightened_dirichlet hlam hB hBs hbs (haα.trans hατ) hr hR
    hg hε F u hu hC hFC (straightenedPoint g p)
    ⟨⟨haα.le.trans hp.1.1, hp.1.2⟩, hp.2⟩
  by_cases hratio : 1 ≤
      barrierW (collarKappa L lam) (r - vecEuclideanNorm (p.position - g p.time)) /
        barrierW (collarKappa L lam) d
  · rw [min_eq_left hratio, mul_one]
    exact hbound
  · have hw : barrierW (collarKappa L lam) (r - vecEuclideanNorm (p.position - g p.time)) ≤
        barrierW (collarKappa L lam) d := by
      exact (div_le_one hW).mp (le_of_lt (not_le.mp hratio))
    have hd' := le_of_barrierW_le hκ hw
    have hn : r - d ≤ vecEuclideanNorm (p.position - g p.time) := by linarith
    have hS : (r - d) ^ 2 ≤ centreSq 0 g p := by
      have he := pow_le_pow_left₀ (by linarith : 0 ≤ r - d) hn 2
      simpa only [vecEuclideanNorm_sq, centreSq, add_zero] using he
    have he := abs_le_collar_straightened_dirichlet hlam hB hBs hbs haα hατ hr hR hd hdr
      hg hL hgL hε hC F hFC hsupp u hu p hp hS
    rw [min_eq_right (le_of_lt (not_le.mp hratio))]
    simpa only [collarSupersolution, collarBarrier, collarProfile, barrierW, add_zero,
      vecEuclideanNorm, mul_div_assoc, div_mul_eq_mul_div] using he
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
/-- A common bounded inner cylinder lies strictly inside a finite ellipsoid whenever
the explicit block-radius inequality holds. -/
theorem mem_straightenedEllipsoid_of_common_innerCylinder {Γ g : ℝ → Vec n} {α τ ρ η S r R : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R)
    (hclose : ∀ s ∈ Icc α τ, vecEuclideanNorm (g s - Γ s) ≤ η)
    (hsize : (ρ + η) ^ 2 / r ^ 2 + S ^ 2 / R ^ 2 < 1)
    {p : KineticPoint n}
    (hp : p ∈ movingClosedSlab (euclideanBall 0 ρ) Γ α τ ∩
      {q | radialSq q ≤ S ^ 2}) :
    (straightenedPoint g p).2 ∈ openEllipsoid (straightenedEllipsoidMatrix n r R) := by
  have hc := hclose p.time ⟨hp.1.1, hp.1.2.1⟩
  have hsq := vecNormSq_le_of_mem_closure_movingDomain hp.1.2.2
  have hnorm : vecEuclideanNorm (p.position - Γ p.time) ≤ ρ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hρ.le, by simpa only [add_zero] using hsq⟩
  have hng := vecEuclideanNorm_sub_add_le (c := (0 : Vec n)) hc p.position
  simp only [add_zero] at hng
  have hng' :=
    hng.trans (add_le_add hnorm (le_refl η))
  have hY : vecNormSq (p.position - g p.time) ≤ (ρ + η) ^ 2 := by
    have he := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hng' 2
    rwa [vecEuclideanNorm_sq] at he
  have hZ : vecNormSq p.velocity ≤ S ^ 2 := by
    have hb : vecNormSq p.position + vecNormSq p.velocity ≤ S ^ 2 := hp.2
    linarith [vecNormSq_nonneg p.position]
  rw [(straightenedEllipsoid_characterization n r R hr hR).2]
  simp only [straightenedPoint, spatialY_spatialPack, spatialZ_spatialPack]
  exact lt_of_le_of_lt
    (add_le_add (div_le_div_of_nonneg_right hY (sq_nonneg r))
      (div_le_div_of_nonneg_right hZ (sq_nonneg R))) hsize

/-- On the common diffused lateral face, the distance to any approximating ball boundary
is at most the common collar error, independently of the transported radius. -/
theorem distance_to_approximating_boundary_le_of_common_frontier {Γ g : ℝ → Vec n} {ρ r r0 η : ℝ} (hρ : 0 < ρ) (hr : r ≤ r0)
    {p : KineticPoint n} (hc : vecEuclideanNorm (g p.time - Γ p.time) ≤ η)
    (hp : p.position ∈ frontier (movingDomain (euclideanBall 0 ρ) Γ p.time)) :
    r - vecEuclideanNorm (p.position - g p.time) ≤ r0 - ρ + η := by
  have hs := vecNormSq_eq_of_mem_frontier_movingDomain hp
  have hn : vecEuclideanNorm (p.position - Γ p.time) = ρ := by
    unfold vecEuclideanNorm
    simp only [add_zero] at hs
    rw [hs, Real.sqrt_sq hρ.le]
  have hc' : vecEuclideanNorm (Γ p.time - g p.time) ≤ η := by
    rwa [vecEuclideanNorm_sub_comm]
  have hb := vecEuclideanNorm_sub_add_le (c := (0 : Vec n)) hc' p.position
  simp at hb
  linarith
end

end HypoellipticAleksandrov.KineticAleksandrov
