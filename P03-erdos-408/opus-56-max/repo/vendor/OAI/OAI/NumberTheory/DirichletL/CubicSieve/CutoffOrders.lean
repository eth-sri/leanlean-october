module

public import OAI.NumberTheory.DirichletL.Eisenstein.BarrierPotential
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

open scoped Topology Classical ContDiff

namespace CanonicalUnitEuler

open CompletedGauss (actualSextic)

open ConcreteTraceCRT (eisEmbedding)

theorem sixth_roots_reduce_injective (P : Ideal ActualEisensteinCubic.O) [P.IsMaximal]
    (hg : lambda∉P) (hc : ringChar (ActualEisensteinCubic.O⧸P)≠2) {x y }
    (hx : x^6=1) (hy : y^6=1)
    (hxy : Ideal.Quotient.mk P x=Ideal.Quotient.mk P y) : x=y := by
  let : Field (ActualEisensteinCubic.O⧸P) := Ideal.Quotient.field P
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (show x^2=y^2 from cubic_roots_reduce_injective P hg
        (by grind)
        (by grind)
        (by grind)) with h|h
  · exact h
  · have he : - Ideal.Quotient.mk P y =Ideal.Quotient.mk P y := by
      grind
    exact False.elim ((Ring.two_ne_zero hc) ((mul_eq_zero.mp (by linear_combination -he)).resolve_right (by
        intro hz
        have he := congrArg (Ideal.Quotient.mk P) hy
        simp only [map_pow,map_one,hz,zero_pow (by decide : (6:ℕ)≠0)] at he
        exact zero_ne_one he)))

lemma unit_pow_six (u : ActualEisensteinCubic.Oˣ) : (u.val : ActualEisensteinCubic.O)^6=1 := by
  have h := pow_card_eq_one' (x:=u)
  rw [PrimaryIdealUnitReindex.card_units_eq_six] at h
  exact congrArg Units.val h

theorem actualSextic_unit_euler (P : Ideal ActualEisensteinCubic.O) [P.IsMaximal]
    (hg : lambda∉P) (hc : ringChar (ActualEisensteinCubic.O⧸P)≠2) (u : ActualEisensteinCubic.Oˣ) :
    actualSextic P hg (Ideal.Quotient.mk P u.val) =
      eisEmbedding (u.val^((Nat.card (ActualEisensteinCubic.O⧸P)-1)/6)) := by
  let : Field (ActualEisensteinCubic.O⧸P) := Ideal.Quotient.field P
  have hdata : ∃χ : MulChar (ActualEisensteinCubic.O⧸P) ActualEisensteinCubic.O,
      actualSextic P hg=χ.ringHomComp eisEmbedding ∧ χ^6=1 ∧
      ∀v : (ActualEisensteinCubic.O⧸P)ˣ,Ideal.Quotient.mk P (χ v)=v.val^((Nat.card (ActualEisensteinCubic.O⧸P)-1)/6) := by
    refine ⟨_,rfl,(sexticChar_powers P hg).2.2,?_⟩
    exact sexticChar_reduce_unit P hg hc
  obtain ⟨χ,hχ,hχ6,hreduce⟩ := hdata
  let v : (ActualEisensteinCubic.O⧸P)ˣ := Units.map (Ideal.Quotient.mk P).toMonoidHom u
  have he : χ v.val=u.val^((Nat.card (ActualEisensteinCubic.O⧸P)-1)/6) :=
    sixth_roots_reduce_injective P hg hc (by
        rw [←MulChar.pow_apply' _ (by decide),hχ6]
        exact MulChar.one_apply v.isUnit) (by rw [←pow_mul,Nat.mul_comm, pow_mul,unit_pow_six,one_pow]) (by simpa [v] using hreduce v)
  rw [hχ]
  change eisEmbedding (χ v.val)=_
  grind

end CanonicalUnitEuler

namespace CubicEisenstein

lemma kernel_mass_le_weighted_mass_add_core
    (K : Set KernelQuotient) (hK : MeasurableSet K) (C)
    (V : KernelQuotient→ℝ) (hV : Continuous V)
    (hlow : ∀q,1-C*(K.indicator (fun _ => (1:ℝ))) q≤V q)
    (f) :
    ‖kernelSmoothTestsToL2 f‖^2≤
      ∫q,V q*‖f.1 q‖^2∂integralQuotientVolume globalKubotaKernel +
        C*‖kernelMassRestrictionCLM K hK (kernelSmoothTestsToL2 f)‖^2 := by
  have hi := (kernelSmoothTests_memLp f).norm.integrable_sq
  have hki := hi.indicator hK
  have hh := integral_mono (hi.sub (hki.const_mul C)) (by
      apply (hV.mul (f.2.1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      apply HasCompactSupport.of_support_subset_isCompact f.2.2
      intro q hq
      by_contra hn
      apply hq
      change V q*‖f.1 q‖^2=0
      rw [image_eq_zero_of_notMem_tsupport hn,norm_zero,zero_pow (by decide),mul_zero]) (show ∀q,‖f.1 q‖^2-C*(K.indicator (fun q => ‖f.1 q‖^2)) q≤V q*‖f.1 q‖^2 by
      intro q
      have hh := mul_le_mul_of_nonneg_right (hlow q) (sq_nonneg ‖f.1 q‖)
      by_cases hq : q∈K
      · simp only [Set.indicator_of_mem hq] at hh ⊢
        nlinarith
      · simp only [Set.indicator_of_notMem hq,mul_zero,sub_zero,one_mul] at hh ⊢
        exact hh)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub hi (hki.const_mul C),integral_const_mul,integral_indicator hK,
    ←kernelSmoothTestsToL2_norm_sq,←kernelMassRestriction_smooth_norm_sq K hK] at hh
  linarith

lemma kernel_compact_coercivity_extend
    (K) (hK : MeasurableSet K) (C)
    (hcore : ∀f,‖kernelSmoothTestsToL2 f‖^2≤kernelDirichletEnergy f+
      C*‖kernelMassRestrictionCLM K hK (kernelSmoothTestsToL2 f)‖^2)
    (u) :
    ‖kernelEnergyMass u‖^2≤‖kernelEnergyGradient u‖^2+C*‖kernelEnergyMassRestriction K hK u‖^2 := kernelEnergyGraphCore_dense.induction_on u
    (isClosed_le (by fun_prop) (by fun_prop)) (fun f => by
      change ‖kernelSmoothTestsToL2 f‖^2≤‖kernelGradientToL2 f‖^2+
        C*‖kernelMassRestrictionCLM K hK (kernelSmoothTestsToL2 f)‖^2
      rw [kernelGradientToL2_norm_sq]
      exact hcore f)

open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ground_state_fderiv_inequality (f : E → ℂ) (u : E → ℝ) (x v : E)
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (hux : u x ≠ 0) :
    fderiv ℝ u x v * fderiv ℝ (fun y => ‖f y‖^2/u y) x v ≤ ‖fderiv ℝ f x v‖^2 := by
  rw [show fderiv ℝ (fun y => ‖f y‖^2/u y) x v = (2*(conj (f x)*fderiv ℝ f x v).re*u x - ‖f x‖^2*fderiv ℝ u x v)/ u x ^2 by
      have hc : HasDerivAt (fun t : ℝ => x+t•v) v 0 := by
        simpa only [zero_add,one_smul,Pi.add_apply,id_eq] using!
          (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const v)
      have hx : (fun t : ℝ => x+t•v) 0 = x := by simp
      have hzero : (fun t : ℝ => u (x+t•v)) 0 ≠ 0 := by simpa using hux
      have hdiff : DifferentiableAt ℝ (fun y => ‖f y‖^2/u y) x := by
        simpa only [div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply] using! (hf.norm_sq (𝕜 := ℂ)).mul (hu.inv hux)
      simpa only [zero_smul,add_zero,real_inner_eq_re_inner ℂ,RCLike.inner_apply',RCLike.re_to_complex] using (show HasDerivAt (fun t : ℝ => ‖f (x+t•v)‖^2/u (x+t•v)) (fderiv ℝ (fun y => ‖f y‖^2/u y) x v) 0 by simpa only [Function.comp_def] using! (show HasFDerivAt (fun y => ‖f y‖^2/u y) (fderiv ℝ (fun y => ‖f y‖^2/u y) x) (x+(0:ℝ)•v) by simpa using hdiff.hasFDerivAt).comp_hasDerivAt 0 hc).unique ((show HasDerivAt (fun t : ℝ => f (x+t•v)) (fderiv ℝ f x v) 0 by simpa only [Function.comp_def] using! (show HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ)•v) by simpa using hf.hasFDerivAt).comp_hasDerivAt 0 hc).norm_sq.div (by simpa only [Function.comp_def] using! (show HasFDerivAt u (fderiv ℝ u x) (x+(0:ℝ)•v) by simpa using hu.hasFDerivAt).comp_hasDerivAt 0 hc) hzero)]
  nlinarith [show ‖(fderiv ℝ f x v)‖^2 - fderiv ℝ u x v *((2*(conj (f x)* fderiv ℝ f x v).re* u x - ‖(f x)‖^2* fderiv ℝ u x v)/ u x ^2) = ‖ fderiv ℝ f x v - (fderiv ℝ u x v / u x : ℝ)*(f x)‖^2 by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      field_simp
      ring]

end CubicEisenstein

open scoped Manifold

namespace CubicEisenstein

def kernelGroundStateTest (φ : KernelQuotient → ℝ)
    (hφ : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ φ)
    (hpos : ∀ q, 0 < φ q) (f : kernelSmoothTests) : kernelSmoothTests := by
  have hn : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ (fun q => ‖f.1 q‖^2) :=
    (contDiff_norm_sq ℂ).contMDiff.comp f.2.1
  have hg := hn.div₀ hφ (fun q => (hpos q).ne')
  refine ⟨fun q => ((‖f.1 q‖^2/φ q : ℝ) : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hg, ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact f.2.2
  intro q hq
  by_contra hh
  have hz : f.1 q = 0 := image_eq_zero_of_notMem_tsupport hh
  exact hq (by simp [hz])

@[simp] theorem kernelGroundStateTest_apply (φ : KernelQuotient → ℝ)
    (hφ : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ φ)
    (hpos : ∀ q, 0 < φ q) (f : kernelSmoothTests) (q : KernelQuotient) :
    (kernelGroundStateTest φ hφ hpos f).1 q = ((‖f.1 q‖^2/φ q : ℝ) : ℂ) := rfl

theorem kernelGroundStateTest_tsupport (φ)
    (hφ : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ φ)
    (hpos : ∀ q, 0 < φ q) (f) :
    tsupport (kernelGroundStateTest φ hφ hpos f).1 ⊆ tsupport f.1 := by
  apply closure_minimal _ (isClosed_tsupport f.1)
  intro q hq
  by_contra hh
  exact hq (by simp [image_eq_zero_of_notMem_tsupport hh])

def kernelTruncatedWeight (χ φ : KernelQuotient → ℝ)
    (hχ : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ χ) (hχK : HasCompactSupport χ)
    (hφ : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ φ) : kernelSmoothTests := by
  refine ⟨fun q => ((χ q*φ q : ℝ) : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp (hχ.mul hφ), ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact hχK
  intro q hq
  by_contra hh
  have hz : χ q = 0 := image_eq_zero_of_notMem_tsupport hh
  exact hq (by simp [hz])

@[simp] theorem kernelTruncatedWeight_apply (χ φ : KernelQuotient → ℝ)
    (hχ : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ χ) (hχK : HasCompactSupport χ)
    (hφ : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ φ) (q : KernelQuotient) :
    (kernelTruncatedWeight χ φ hχ hχK hφ).1 q = ((χ q*φ q : ℝ) : ℂ) := rfl

theorem kernelTruncatedWeight_field_eq (χ φ)
    (hχ : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ χ) (hχK : HasCompactSupport χ)
    (hφ : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ φ)
    (p) (hp : 0 < p 2)
    (hχone : χ =ᶠ[𝓝 (kernelEuclideanProjection p)] fun _ => 1) :
    kernelTestField (kernelTruncatedWeight χ φ hχ hχK hφ) =ᶠ[𝓝 p]
      fun q => (φ (kernelEuclideanProjection q)) := by
  have he := hχone.comp_tendsto (show ContinuousAt kernelEuclideanProjection p from (continuous_integralOrbitProjection globalKubotaKernel).continuousAt.comp
      (euclideanToHyperbolic_contMDiffAt p hp).continuousAt)
  filter_upwards [he] with q hq
  change ((χ (kernelEuclideanProjection q)*φ (kernelEuclideanProjection q) : ℝ) : ℂ) = _
  grind

theorem ground_state_ofReal_fderiv {E } [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (x v) (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (fun y => (u y : ℂ)) x v = (fderiv ℝ u x v : ℂ) := by
  change fderiv ℝ (Complex.ofRealCLM ∘ u) x v = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv]
  rfl

theorem ground_state_self_product (z : ℂ) : (star z*z).re = ‖z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.star_def,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

theorem kernelGroundState_pair_le
    (χ φ)
    (hχ : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ χ) (hχK : HasCompactSupport χ)
    (hφ : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ φ)
    (hpos : ∀ q, 0 < φ q) (f)
    (hχone : ∀ q ∈ tsupport f.1, χ =ᶠ[𝓝 q] fun _ => 1) (q) :
    (kernelDirichletPairDensity (kernelTruncatedWeight χ φ hχ hχK hφ)
      (kernelGroundStateTest φ hφ hpos f) q).re ≤ kernelQuotientEnergyDensity f q := by
  by_cases hq : q ∈ tsupport f.1
  · induction q using Quotient.inductionOn with
    | _ w =>
      have he : kernelEuclideanProjection (hyperbolicEuclideanCoordinates w) =
          integralOrbitProjection globalKubotaKernel w := by
        simp only [kernelEuclideanProjection,Function.comp_apply,euclideanToHyperbolic_coordinates]
      have hh := show (kernelDirichletPairDensity (kernelTruncatedWeight χ φ hχ hχK hφ) (kernelGroundStateTest φ hφ hpos f) (kernelEuclideanProjection (hyperbolicEuclideanCoordinates w))).re ≤ kernelQuotientEnergyDensity f (kernelEuclideanProjection (hyperbolicEuclideanCoordinates w)) by
          have hp := (hyperbolicHeight_pos w)
          let u : EuclideanSpatial → ℝ := fun q => φ (kernelEuclideanProjection q)
          let F : EuclideanSpatial → ℂ := kernelTestField f
          have hu : DifferentiableAt ℝ u (hyperbolicEuclideanCoordinates w) := ((((hφ.comp kernelProjection_contMDiff) (euclideanToHyperbolic (hyperbolicEuclideanCoordinates w))).comp (hyperbolicEuclideanCoordinates w)
              (euclideanToHyperbolic_contMDiffAt (hyperbolicEuclideanCoordinates w) hp)).contDiffAt).differentiableAt (by simp)
          have hF : DifferentiableAt ℝ F (hyperbolicEuclideanCoordinates w) := (kernelTestField_contDiffAt f (hyperbolicEuclideanCoordinates w) hp).differentiableAt (by simp)
          have hu0 : u (hyperbolicEuclideanCoordinates w) ≠ 0 := by grind
          have hG : DifferentiableAt ℝ (fun q => ‖F q‖^2/u q) (hyperbolicEuclideanCoordinates w) := by
            simpa only [div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply] using! (hF.norm_sq (𝕜 := ℂ)).mul (hu.inv hu0)
          have hh (j : Fin 3) :
              fderiv ℝ (kernelTestField (kernelTruncatedWeight χ φ hχ hχK hφ)) (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j) =
                (fderiv ℝ u (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j) : ℂ) := by
            rw [(kernelTruncatedWeight_field_eq χ φ hχ hχK hφ (hyperbolicEuclideanCoordinates w) hp (by rw [he]; exact hχone _ hq)).fderiv_eq]
            exact ground_state_ofReal_fderiv u (hyperbolicEuclideanCoordinates w) _ hu
          have hg (j : Fin 3) :
              fderiv ℝ (kernelTestField (kernelGroundStateTest φ hφ hpos f)) (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j) =
                (fderiv ℝ (fun q => ‖F q‖^2/u q) (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j) : ℂ) := by
            exact ground_state_ofReal_fderiv _ (hyperbolicEuclideanCoordinates w) _ hG
          rw [kernelDirichletPairDensity_euclidean _ _ (hyperbolicEuclideanCoordinates w) hp, show kernelQuotientEnergyDensity f (kernelEuclideanProjection (hyperbolicEuclideanCoordinates w)) = (hyperbolicEuclideanCoordinates w) 2 ^2 * ∑ j : Fin 3, ‖fderiv ℝ (kernelTestField f) (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j)‖^2 by
              have hh := congrArg Complex.re (kernelDirichletPairDensity_euclidean f f (hyperbolicEuclideanCoordinates w) hp)
              rw [kernelDirichletPairDensity_self] at hh
              rw [← Complex.ofReal_pow,Complex.mul_re] at hh
              simpa only [Complex.ofReal_re,Complex.ofReal_im,
                zero_mul,sub_zero,Complex.re_sum,ground_state_self_product] using hh]
          simp only [hh,hg,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
            ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
            zero_mul,sub_zero,Complex.re_sum]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          apply Finset.sum_le_sum
          intro j hj
          exact ground_state_fderiv_inequality F u (hyperbolicEuclideanCoordinates w) _ hF hu hu0
      rwa [he] at hh
  · rw [kernelDirichletPairDensity_zero_of_notMem _ _ q
      (fun h => hq (kernelGroundStateTest_tsupport φ hφ hpos f h)),Complex.zero_re]
    exact kernelQuotientEnergyDensity_nonneg f q

theorem kernel_ground_state_inequality (φ V : KernelQuotient → ℝ)
    (hφ : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ φ)
    (hpos : ∀ q, 0 < φ q) (hV : Continuous V)
    (hPDE : ∀ p, 0 < p 2 →
      positiveEuclideanLaplacian (fun q => (φ (kernelEuclideanProjection q))) p =
        (V (kernelEuclideanProjection p)*φ (kernelEuclideanProjection p) : ℝ))
    (f) :
    ∫ q, V q*‖f.1 q‖^2 ∂integralQuotientVolume globalKubotaKernel ≤ kernelDirichletEnergy f := by
  obtain ⟨χ,hχ,hχK,hχone,hχrange⟩ := show ∃χ : KernelQuotient→ℝ,ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℝ) ∞ χ ∧ HasCompactSupport χ ∧ (∀q∈ tsupport f.1,χ=ᶠ[𝓝 q] fun _ => 1) ∧ ∀q,χ q∈Set.Icc 0 1 by
      have hK := f.2.2
      obtain ⟨J,hJ,hKJ⟩ := exists_compact_superset hK
      obtain ⟨χ,hχone,hχzero,hχrange⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
        𝓘(ℝ,SpatialCoordinates) hK.isClosed hKJ (n := (⊤))
      refine ⟨χ,χ.contMDiff,?_,?_,hχrange⟩
      · apply HasCompactSupport.of_support_subset_isCompact hJ
        intro q hq
        by_contra hn
        exact hq (hχzero q hn)
      · intro q hq
        exact hχone.filter_mono (nhds_le_nhdsSet hq)
  let h := kernelTruncatedWeight χ φ hχ hχK hφ
  let g := kernelGroundStateTest φ hφ hpos f
  let A : KernelQuotient → ℂ := fun q => ((χ q*V q*φ q : ℝ) : ℂ)
  have hA : MemLp A 2 (integralQuotientVolume globalKubotaKernel) :=
    by
        have hχ := hχ.continuous
        have hφ := hφ.continuous
        apply (show Continuous (fun q => ((χ q*V q*φ q : ℝ) : ℂ)) by fun_prop).memLp_of_hasCompactSupport
        apply HasCompactSupport.of_support_subset_isCompact hχK
        intro q hq
        by_contra hh
        exact hq (by simp [image_eq_zero_of_notMem_tsupport hh])
  have hprod (q : KernelQuotient) : star (A q)*g.1 q = ((V q*‖f.1 q‖^2 : ℝ) : ℂ) := by
    change star ((χ q*V q*φ q : ℝ) : ℂ) * (‖f.1 q‖^2/φ q : ℝ) = _
    by_cases hfzero : f.1 q = 0
    · simp [hfzero]
    · have hq : q ∈ tsupport f.1 := subset_tsupport f.1 hfzero
      have hφq : φ q ≠ 0 := by grind
      simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,(hχone q hq).eq_of_nhds,one_mul]
      congr 1
      field_simp
  have hbound : ∫ q, (kernelDirichletPairDensity h g q).re
      ∂integralQuotientVolume globalKubotaKernel ≤ kernelDirichletEnergy f := integral_mono (kernelDirichletPairDensity_integrable h g).re
      (kernelQuotientEnergyDensity_integrable f)
      (kernelGroundState_pair_le χ φ hχ hχK hφ hpos f hχone)
  rwa [show ∫ q, (kernelDirichletPairDensity h g q).re ∂integralQuotientVolume globalKubotaKernel = (kernelDirichletForm h g).re by simpa only [kernelDirichletForm,RCLike.re_to_complex] using integral_re (kernelDirichletPairDensity_integrable h g),show kernelDirichletForm h g = ∫ q, V q*‖f.1 q‖^2 ∂integralQuotientVolume globalKubotaKernel by
      rw [kernelDirichletForm_supported_equation h g A hA (by
          intro p hp hpg
          have hlocal := hχone (kernelEuclideanProjection p) (kernelGroundStateTest_tsupport φ hφ hpos f hpg)
          change positiveEuclideanLaplacian (kernelTestField h) p = _
          rw [positiveEuclideanLaplacian_congr _ _ p
            (kernelTruncatedWeight_field_eq χ φ hχ hχK hφ p hp hlocal),hPDE p hp]
          dsimp only [A]
          rw [hlocal.eq_of_nhds,one_mul])]
      simp_rw [hprod]
      exact integral_complex_ofReal,Complex.ofReal_re] at hbound
