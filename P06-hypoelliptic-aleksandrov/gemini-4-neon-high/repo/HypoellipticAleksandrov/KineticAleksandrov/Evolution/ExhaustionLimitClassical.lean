module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.HormanderBridgeOperator
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.HormanderBridgeCoord
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BracketHormander
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExternalRegularity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution
open PDE Finset
open HypoellipticAleksandrov
open MeasureTheory Set

section
variable {n : ℕ}

/-- Multiplication by a compactly supported test is integrable locally. -/
theorem integrable_evolution_mul_test {U : Set (EvolutionVec n)} {f ψ : EvolutionVec n → ℝ}
    (hf : ContinuousOn f U) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ U) : Integrable (fun z => f z * ψ z) := by
  have hK : IntegrableOn f (tsupport ψ) volume :=
    (hf.mono hsub).integrableOn_compact hc.isCompact
  have hprod := hK.mul_continuousOn hψ.continuousOn hc.isCompact
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hprod
  intro z hz
  exact tsupport_mul_subset_right (subset_closure hz)

/-- Local continuous line derivatives give integration by parts against a compact smooth test. -/
theorem setIntegral_mul_evolution_directional_test {U : Set (EvolutionVec n)} {f df φ : EvolutionVec n → ℝ}
    (hf : ContinuousOn f U) (hdf : ContinuousOn df U) (v : EvolutionVec n)
    (hd : ∀ z ∈ U, HasLineDerivAt ℝ f (df z) z v)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) :
    (∫ z in U, f z * fderiv ℝ φ z v) = -∫ z in U, df z * φ z := by
  have hDcont : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDcompact := hc.fderiv_apply (𝕜 := ℝ) v
  have hDsub : tsupport (fun z => fderiv ℝ φ z v) ⊆ tsupport φ := by
    refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
    intro z hz
    rw [Function.mem_support] at hz ⊢
    intro hzero
    exact hz (by simp [hzero])
  have hglobal := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (integrable_evolution_mul_test hdf hφ.continuous hc hsub)
    (integrable_evolution_mul_test hf hDcont hDcompact (hDsub.trans hsub))
    (integrable_evolution_mul_test hf hφ.continuous hc hsub)
    (fun z hz => hd z (hsub hz))
    (fun z _ => (hφ.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt v)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_)]
  · exact hglobal
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hsub h)), mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz ((hDsub.trans hsub) h)), mul_zero]

/-- A directional derivative does not enlarge the support of a smooth test. -/
theorem tsupport_evolution_fderiv_apply (φ : EvolutionVec n → ℝ)
    (v : EvolutionVec n) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
  refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
  intro x hx
  rw [Function.mem_support] at hx ⊢
  intro hz
  exact hx (by simp [hz])

/-- Two compactly supported integrations by parts transfer two spatial derivatives. -/
theorem setIntegral_mul_evolution_second_test {U : Set (EvolutionVec n)} {f df ddf φ : EvolutionVec n → ℝ}
    (hf : ContinuousOn f U) (hdf : ContinuousOn df U) (hddf : ContinuousOn ddf U)
    (v w : EvolutionVec n)
    (hd : ∀ x ∈ U, HasLineDerivAt ℝ f (df x) x v)
    (hdd : ∀ x ∈ U, HasLineDerivAt ℝ df (ddf x) x w)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) :
    (∫ x in U, f x * fderiv ℝ (fun y => fderiv ℝ φ y w) x v) =
      ∫ x in U, ddf x * φ x := by
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ φ y w) :=
    (hφ.fderiv_right (by simp)).clm_apply (contDiff_const (c := w))
  rw [setIntegral_mul_evolution_directional_test hf hdf v hd hD
    (hc.fderiv_apply (𝕜 := ℝ) w) ((tsupport_evolution_fderiv_apply φ w).trans hsub),
    setIntegral_mul_evolution_directional_test hdf hddf w hdd hφ hc hsub, neg_neg]

/-- Integration against the formal adjoint equals integration of the corresponding
continuous anisotropic jet. Every derivative relation is used in integration by parts. -/
theorem integral_regularizedAdjoint_of_jets {U : Set (EvolutionVec n)}
    (B : FullKineticCoefficient n) (b : Vec n → Vec n) (ε : ℝ)
    (hB : IsSmoothFullKineticCoefficient B) (hb : IsSmoothDrift b)
    (u T : EvolutionVec n → ℝ) (V Z : Fin n → EvolutionVec n → ℝ)
    (H : Fin n → Fin n → EvolutionVec n → ℝ) (K : Fin n → EvolutionVec n → ℝ)
    (hu : ContinuousOn u U) (hT : ContinuousOn T U)
    (hV : ∀ i, ContinuousOn (V i) U) (hZ : ∀ i, ContinuousOn (Z i) U)
    (hH : ∀ i j, ContinuousOn (H i j) U) (hK : ∀ i, ContinuousOn (K i) U)
    (hdT : ∀ x ∈ U, HasLineDerivAt ℝ u (T x) x basisT)
    (hdV : ∀ i x, x ∈ U → HasLineDerivAt ℝ u (V i x) x (basisV i))
    (hdZ : ∀ i x, x ∈ U → HasLineDerivAt ℝ u (Z i x) x (basisZ i))
    (hdH : ∀ i j x, x ∈ U → HasLineDerivAt ℝ (V i) (H i j x) x (basisV j))
    (hdK : ∀ i x, x ∈ U → HasLineDerivAt ℝ (Z i) (K i x) x (basisZ i))
    (ψ : EvolutionVec n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x in U, u x * regularizedAdjoint B b ε ψ x) =
      ∫ x in U, (T x +
        (∑ i, ∑ j, B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j * H i j x) +
        (∑ i, b (diffusedCoord n x) i * Z i x) + ε * ∑ i, K i x) * ψ x := by
  let A i j (x : EvolutionVec n) :=
    B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j
  let β i (x : EvolutionVec n) := b (diffusedCoord n x) i
  let D (v : EvolutionVec n) (φ : EvolutionVec n → ℝ) (x : EvolutionVec n) :=
    fderiv ℝ φ x v
  have hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (A i j) := fun i j =>
    (hB i j).comp (evolutionProdCLE n).contDiff
  have hβ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (β i) := fun i =>
    (contDiff_pi.mp hb i).comp (diffusedCoord n).contDiff
  have hD : ∀ v φ, ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) (D v φ) :=
    fun v φ hφ => (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hDc : ∀ v φ, HasCompactSupport φ → HasCompactSupport (D v φ) :=
    fun v φ hφ => hφ.fderiv_apply (𝕜 := ℝ) v
  have hDs : ∀ v φ, tsupport (D v φ) ⊆ tsupport φ :=
    fun v φ => tsupport_evolution_fderiv_apply φ v
  have eqT : (∫ x in U, u x * D basisT ψ x) = -∫ x in U, T x * ψ x :=
    setIntegral_mul_evolution_directional_test hu hT basisT hdT hψ hc hs
  have eqH : ∀ i j,
      (∫ x in U, u x * D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) =
        ∫ x in U, (A i j x * H i j x) * ψ x := by
    intro i j
    have h := setIntegral_mul_evolution_second_test hu (hV i) (hH i j)
      (basisV i) (basisV j) (hdV i) (hdH i j) ((hA i j).mul hψ)
      hc.mul_left (tsupport_mul_subset_right.trans hs)
    convert h using 1
    congr 1
    funext x
    ring
  have eqZ : ∀ i, (∫ x in U, u x * (β i x * D (basisZ i) ψ x)) =
      -∫ x in U, (β i x * Z i x) * ψ x := by
    intro i
    have he : D (basisZ i) (fun y => β i y * ψ y) =
        fun x => β i x * D (basisZ i) ψ x := by
      funext x
      dsimp only [D]
      rw [fderiv_fun_mul ((hβ i).differentiable (by simp) x)
        (hψ.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      change β i x * fderiv ℝ ψ x (basisZ i) +
        ψ x * fderiv ℝ (fun y => b (diffusedCoord n y) i) x (basisZ i) = _
      rw [fderiv_drift_transported_zero hb, mul_zero, add_zero]

    have h := setIntegral_mul_evolution_directional_test hu (hZ i) (basisZ i)
      (hdZ i) ((hβ i).mul hψ) hc.mul_left (tsupport_mul_subset_right.trans hs)
    change (∫ z in U, u z * D (basisZ i) (fun y => β i y * ψ y) z) = _ at h
    rw [he] at h
    convert h using 1
    congr 2
    funext x
    ring
  have eqK : ∀ i, (∫ x in U, u x * D (basisZ i) (D (basisZ i) ψ) x) =
      ∫ x in U, K i x * ψ x := fun i =>
    setIntegral_mul_evolution_second_test hu (hZ i) (hK i) (basisZ i) (basisZ i)
      (hdZ i) (hdK i) hψ hc hs
  have iT : IntegrableOn (fun x => u x * D basisT ψ x) U volume :=
    (integrable_evolution_mul_test hu (hD basisT ψ hψ).continuous
      (hDc basisT ψ hc) ((hDs basisT ψ).trans hs)).integrableOn
  have iH : ∀ i j, IntegrableOn (fun x =>
      u x * D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) U volume := by
    intro i j
    exact (integrable_evolution_mul_test hu
      (hD _ _ (hD _ _ ((hA i j).mul hψ))).continuous
      (hDc _ _ (hDc _ _ hc.mul_left))
      ((hDs _ _).trans ((hDs _ _).trans (tsupport_mul_subset_right.trans hs)))).integrableOn
  have iZ : ∀ i, IntegrableOn (fun x => u x * (β i x * D (basisZ i) ψ x)) U volume :=
    fun i => (integrable_evolution_mul_test hu
      ((hβ i).continuous.mul (hD _ _ hψ).continuous)
      (hDc _ _ hc).mul_left (tsupport_mul_subset_right.trans ((hDs _ _).trans hs))).integrableOn
  have iK : ∀ i, IntegrableOn (fun x => u x * D (basisZ i) (D (basisZ i) ψ) x) U volume :=
    fun i => (integrable_evolution_mul_test hu (hD _ _ (hD _ _ hψ)).continuous
      (hDc _ _ (hDc _ _ hc)) ((hDs _ _).trans ((hDs _ _).trans hs))).integrableOn
  have jT : IntegrableOn (fun x => T x * ψ x) U volume :=
    (integrable_evolution_mul_test hT hψ.continuous hc hs).integrableOn
  have jH : ∀ i j, IntegrableOn (fun x => (A i j x * H i j x) * ψ x) U volume :=
    fun i j => (integrable_evolution_mul_test ((hA i j).continuous.continuousOn.mul (hH i j))
      hψ.continuous hc hs).integrableOn
  have jZ : ∀ i, IntegrableOn (fun x => (β i x * Z i x) * ψ x) U volume :=
    fun i => (integrable_evolution_mul_test ((hβ i).continuous.continuousOn.mul (hZ i))
      hψ.continuous hc hs).integrableOn
  have jK : ∀ i, IntegrableOn (fun x => K i x * ψ x) U volume :=
    fun i => (integrable_evolution_mul_test (hK i) hψ.continuous hc hs).integrableOn
  have sumInt {ι : Type} [Fintype ι] (f : ι → EvolutionVec n → ℝ)
      (hf : ∀ i, IntegrableOn (f i) U volume) :
      IntegrableOn (fun x => ∑ i, f i x) U volume :=
    integrable_finsetSum _ (fun i _ => hf i)
  change (∫ x in U, u x * (-D basisT ψ x +
    (∑ i, ∑ j, D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) -
    (∑ i, β i x * D (basisZ i) ψ x) + ε * ∑ i, D (basisZ i) (D (basisZ i) ψ) x)) =
    ∫ x in U, (T x + (∑ i, ∑ j, A i j x * H i j x) +
      (∑ i, β i x * Z i x) + ε * ∑ i, K i x) * ψ x
  have hleft : (fun x => u x * (-D basisT ψ x +
      (∑ i, ∑ j, D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) -
      (∑ i, β i x * D (basisZ i) ψ x) + ε * ∑ i, D (basisZ i) (D (basisZ i) ψ) x)) =
      fun x => -(u x * D basisT ψ x) +
        (∑ i, ∑ j, u x * D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) -
        (∑ i, u x * (β i x * D (basisZ i) ψ x)) +
        ε * ∑ i, u x * D (basisZ i) (D (basisZ i) ψ) x := by
    funext x
    simp only [mul_add, mul_sub, mul_neg, mul_sum]
    congr 1
    simp only [mul_left_comm]
  rw [hleft]
  erw [integral_add ((iT.neg.add (sumInt _ (fun i => sumInt _ (iH i)))).sub
    (sumInt _ iZ)) ((sumInt _ iK).const_mul ε),
    integral_sub (iT.neg.add (sumInt _ (fun i => sumInt _ (iH i)))) (sumInt _ iZ),
    integral_add iT.neg (sumInt _ (fun i => sumInt _ (iH i))), integral_neg,
    integral_const_mul]
  erw [integral_finsetSum _ (fun i _ => sumInt _ (iH i))]
  simp_rw [integral_finsetSum _ (fun j _ => iH _ j)]
  erw [integral_finsetSum _ (fun i _ => iZ i),
    integral_finsetSum _ (fun i _ => iK i)]
  simp_rw [eqT, eqH, eqZ, eqK]
  simp only [neg_neg, sum_neg_distrib, sub_neg_eq_add]
  have hright : (fun x => (T x + (∑ i, ∑ j, A i j x * H i j x) +
      (∑ i, β i x * Z i x) + ε * ∑ i, K i x) * ψ x) =
      fun x => T x * ψ x + (∑ i, ∑ j, (A i j x * H i j x) * ψ x) +
        (∑ i, (β i x * Z i x) * ψ x) + ε * ∑ i, K i x * ψ x := by
    funext x
    simp only [add_mul, sum_mul, mul_assoc, mul_sum]
  rw [hright]
  erw [integral_add ((jT.add (sumInt _ (fun i => sumInt _ (jH i)))).add
    (sumInt _ jZ)) ((sumInt _ jK).const_mul ε),
    integral_add (jT.add (sumInt _ (fun i => sumInt _ (jH i)))) (sumInt _ jZ),
    integral_add jT (sumInt _ (fun i => sumInt _ (jH i))), integral_const_mul]
  erw [integral_finsetSum _ (fun i _ => sumInt _ (jH i))]
  simp_rw [integral_finsetSum _ (fun j _ => jH _ j)]
  erw [integral_finsetSum _ (fun i _ => jZ i), integral_finsetSum _ (fun i _ => jK i)]

private theorem smooth_direction {U : Set (EvolutionVec n)} (hU : IsOpen U)
    {u : EvolutionVec n → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (v : EvolutionVec n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ u x v) U :=
  (hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- The regularized kinetic operator of a smooth function is smooth on an open set. -/
theorem contDiffOn_regularizedOperator {U : Set (EvolutionVec n)} (hU : IsOpen U)
    {B : FullKineticCoefficient n} (hB : IsSmoothFullKineticCoefficient B)
    {b : Vec n → Vec n} (hb : IsSmoothDrift b) (ε : ℝ)
    {u : EvolutionVec n → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (regularizedOperator B b ε u) U := by
  have hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x : EvolutionVec n =>
      B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j) :=
    fun i j => (hB i j).comp (evolutionProdCLE n).contDiff
  have hβ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x : EvolutionVec n => b (diffusedCoord n x) i) :=
    fun i => (contDiff_pi.mp hb i).comp (diffusedCoord n).contDiff
  unfold regularizedOperator transportedOperator
  refine (((smooth_direction hU hu basisT).add ?_).add ?_).add ?_
  · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hA i j).contDiffOn.mul
      (smooth_direction hU (smooth_direction hU hu (basisV j)) (basisV i))
  · exact ContDiffOn.sum fun i _ => (hβ i).contDiffOn.mul
      (smooth_direction hU hu (basisZ i))
  · exact contDiffOn_const.mul (ContDiffOn.sum fun i _ =>
      smooth_direction hU (smooth_direction hU hu (basisZ i)) (basisZ i))

/-- Integration against the regularized adjoint equals integration of the classical
operator for an actually smooth interior function. -/
theorem integral_regularizedAdjoint_contDiffOn {U : Set (EvolutionVec n)}
    (hU : IsOpen U) {B : FullKineticCoefficient n} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B) {b : Vec n → Vec n}
    (hb : IsSmoothDrift b) (ε : ℝ) {u : EvolutionVec n → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (ψ : EvolutionVec n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x in U, u x * regularizedAdjoint B b ε ψ x) =
      ∫ x in U, regularizedOperator B b ε u x * ψ x := by
  let D (v : EvolutionVec n) (f : EvolutionVec n → ℝ) (x : EvolutionVec n) :=
    fderiv ℝ f x v
  have hd : ∀ v, ContDiffOn ℝ (⊤ : ℕ∞) (D v u) U :=
    fun v => smooth_direction hU hu v
  have hdd : ∀ v w, ContDiffOn ℝ (⊤ : ℕ∞) (D w (D v u)) U :=
    fun v w => smooth_direction hU (hd v) w
  have hline : ∀ v x, x ∈ U → HasLineDerivAt ℝ u (D v u x) x v := by
    intro v x hx
    exact ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      ).hasFDerivAt.hasLineDerivAt v
  have hline2 : ∀ v w x, x ∈ U →
      HasLineDerivAt ℝ (D v u) (D w (D v u) x) x w := by
    intro v w x hx
    exact (((hd v).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      ).hasFDerivAt.hasLineDerivAt w
  have key := integral_regularizedAdjoint_of_jets B b ε hB hb u (D basisT u)
    (fun i => D (basisV i) u) (fun i => D (basisZ i) u)
    (fun i j => D (basisV j) (D (basisV i) u))
    (fun i => D (basisZ i) (D (basisZ i) u))
    hu.continuousOn (hd basisT).continuousOn
    (fun i => (hd (basisV i)).continuousOn) (fun i => (hd (basisZ i)).continuousOn)
    (fun i j => (hdd (basisV i) (basisV j)).continuousOn)
    (fun i => (hdd (basisZ i) (basisZ i)).continuousOn)
    (hline basisT) (fun i => hline (basisV i)) (fun i => hline (basisZ i))
    (fun i j => hline2 (basisV i) (basisV j))
    (fun i => hline2 (basisZ i) (basisZ i)) ψ hψ hc hs
  refine key.trans (setIntegral_congr_fun hU.measurableSet fun x _ => ?_)
  congr 1
  dsimp only [D, regularizedOperator, transportedOperator]
  congr 1
  congr 1
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  exact congrFun (congrFun (hBs (timeCoord n x) (diffusedCoord n x)
    (transportedCoord n x)) i) j

/-- A smooth regularized weak solution satisfies its zero-source equation pointwise. -/
theorem regularizedOperator_eq_zero_of_smooth_weak {U : Set (EvolutionVec n)}
    (hU : IsOpen U) {B : FullKineticCoefficient n} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B) {b : Vec n → Vec n}
    (hb : IsSmoothDrift b) (ε : ℝ) {u : EvolutionVec n → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (hw : IsWeakRegularizedSolution B b ε U u (fun _ => 0)) :
    ∀ x ∈ U, regularizedOperator B b ε u x = 0 := by
  have hop := (contDiffOn_regularizedOperator hU hB hb ε hu).continuousOn
  have hae0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hop.locallyIntegrableOn hU.measurableSet) (fun ψ hψ hc hs => by
      have h1 := integral_regularizedAdjoint_contDiffOn hU hB hBs hb ε hu ψ hψ hc hs
      have h2 := hw.2 ψ hψ hc hs
      have hEq : (∫ x in U, regularizedOperator B b ε u x * ψ x) = 0 := by
        rw [← h1, h2]
        simp only [zero_mul, integral_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero])] at hEq
      simpa only [smul_eq_mul, mul_comm] using hEq)
  have hae1 :=
    (ae_restrict_iff' hU.measurableSet).2 hae0
  have heq := Measure.eqOn_open_of_ae_eq hae1 hU hop continuousOn_const
  exact fun x hx => heq hx

end

end HypoellipticAleksandrov.KineticAleksandrov.Evolution
