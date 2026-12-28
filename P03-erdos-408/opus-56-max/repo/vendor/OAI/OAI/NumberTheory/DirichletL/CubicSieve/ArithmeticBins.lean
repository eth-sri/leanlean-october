module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.PoissonComparison

@[expose] public noncomputable section

namespace OAI

open Filter MeasureTheory Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding NumberField Set

open scoped SchwartzMap Classical

namespace CanonicalQuadraticSieve

section

open ConcretePrimeRowBridge IdealMobiusDivisorSum EisensteinSchwartzPoisson

section
variable (N : ℝ) (a : idealRange N → ℂ) (D : Ideal O) (c : EisensteinEPrimaryPhase.Coord)

def activeGcdColumns :
    gcdRaySupport (fun I => I.val) a D c → Ideal O :=
  fun j => idealQuotient D j.val.val

def activeGcdCoefficient :
    gcdRaySupport (fun I => I.val) a D c → ℂ := fun j => a j.val

end

theorem originalHigh_gcd_eq_maskedPoissonDifference {n } [Fintype n] [DecidableEq n]
    (D) (hD : D≠0) (cols : n → Ideal O) (hcols : ∀j, Admissible (cols j))
    (hdiv : ∀j, D∣cols j) (hproper : ∀j, cols j≠D)
    (hray : ∀j k, columnRay (cols j)=columnRay (cols k))
    (a) (W : 𝓢(ℝ,ℂ)) (M K) (hM : 0<M) :
    (∑j, ∑k, if gcd (cols j) (cols k)=D then
      star (a j)*a k* ∑' lengthScale : Ideal O, originalPairHigh (cols j) (cols k) W M K lengthScale else 0) =
    maskedPoissonDifference (commonMaskIdeal D) W (fun j => idealQuotient D (cols j)) a M K := by
  rw [originalHigh_gcd_principal_assembly D hD cols hcols hdiv hproper hray a W M K hM,
    maskedPoissonDifference,
    maskedDualFamily_retained _ (commonMaskIdeal_squarefree D).ne_zero _ a W M K hM
      (fun j => admissible_idealQuotient (hcols j) (hdiv j))
      (fun j k => columnRay_idealQuotient_eq D (cols j) (cols k) (hcols j) (hcols k)
        (hdiv j) (hdiv k) (hray j k))]

theorem annularRayGcdBlock_eq_active_difference (M N X K) (hM : 0<M)
    (a) (ha : CoefficientOnShell N X a)
    (D) (hD : D≠0) (hsmall : Ideal.absNorm D ≤X/2)
    (c) :
    annularRayGcdBlock M N K D c a =
      maskedPoissonDifference (commonMaskIdeal D) QuadraticInitialBound.annularSieveCutoff
        (activeGcdColumns N a D c) (activeGcdCoefficient N a D c) M K := by
  classical
  rw [annularRayGcdBlock_eq_pair_high M N K hM D c a]
  simp only [rayPairCoefficient,ite_mul,zero_mul]
  rw [gcd_ray_pair_sum_restrict]
  let S := gcdRaySupport (fun I => I.val) a D c
  have hdiv (j : S) : D∣j.val.val :=
    ((mem_gcdRaySupport _ a D c j.val).mp j.property).1
  have hray (j k : S) : columnRay j.val.val=columnRay k.val.val := (((mem_gcdRaySupport _ a D c j.val).mp j.property).2.1).trans (((mem_gcdRaySupport _ a D c k.val).mp k.property).2.1).symm
  exact originalHigh_gcd_eq_maskedPoissonDifference D hD
    _ (fun j => (mem_idealRange.mp j.val.property).1) hdiv
    (gcdRaySupport_proper N X a ha D c hsmall) hray _
    QuadraticInitialBound.annularSieveCutoff M K hM

theorem HasSieveExponent.annular_small_gcd_complete {α } (hexp : HasSieveExponent α)
    (hα : 1/2≤α) (deltaLoss) (hδ : 0<deltaLoss) (l A) :
    ∃ sD sS sT CD CS CT CP,
      0<CD ∧ 0<CS ∧ 0<CT ∧ 0<CP ∧
      ∀ ε hε M N X K T, 1≤M → 1≤K → 4≤T →
      ∀ a, CoefficientOnShell N X a →
      ∀ D, D≠0 → Ideal.absNorm D ≤X/2 →
      ∀ c,
        ‖ 6 *annularRayGcdBlock M N K D c a‖ ≤
          poissonComparisonMajorant sD sS sT CD CS CT CP l A hexp deltaLoss hδ ε hε
            (commonMaskIdeal D) K (X/ Ideal.absNorm D) M T
            (activeGcdCoefficient N a D c) QuadraticInitialBound.annularSieveCutoff := by
  obtain ⟨sD,sS,sT,CD,CS,CT,CP,hCD,hCS,hCT,hCP,hbound⟩ :=
    hexp.masked_poisson_complete hα deltaLoss hδ l A
  refine ⟨sD,sS,sT,CD,CS,CT,CP,hCD,hCS,hCT,hCP,?_⟩
  intro ε hε M N X K T hM hK hT a ha D hD hsmall c
  classical
  have hp := gcdRaySupport_quotient_properties N X a ha D hD c
  rw [annularRayGcdBlock_eq_active_difference M N X K (by linarith) a ha D hD hsmall c]
  apply hbound ε hε (commonMaskIdeal D) (commonMaskIdeal_squarefree D)
    (fun P hP => fixedBadPrimes_dvd_commonMaskIdeal D P hP)
    K (X/(Ideal.absNorm D:ℝ)) M T hK ((le_div_iff₀ (by exact_mod_cast Nat.pos_iff_ne_zero.mpr (fun hz => hD (Ideal.absNorm_eq_zero_iff.mp hz)))).mpr (by linarith)) hM hT
    (activeGcdColumns N a D c) hp.1
    (fun j => ⟨(hp.2.1 j).1,(hp.2.1 j).2.1,(hp.2.1 j).2.2.1⟩)
    hp.2.2 (fun j => (hp.2.1 j).2.2.2) _
    QuadraticInitialBound.annularSieveCutoff QuadraticInitialBound.annularSieveCutoff_zero

end

section
variable (C M X η : ℝ)

def selectedPoissonT  := C*(M*X)^η

def selectedPoissonK  := selectedPoissonT C M X η*X^2/M

theorem selectedPoisson_bounds
    (hC : 4≤C) (hM : 1≤M) (hX : 1≤X) (hMX : M≤X^2) (hη : 0≤η) :
    4≤selectedPoissonT C M X η ∧ 1≤selectedPoissonK C M X η ∧
      selectedPoissonK C M X η≤C*(M*X)^(η+2) := by
  have hM0 : 0<M := by linarith
  have hpow : 1≤(M*X)^η := Real.one_le_rpow (by nlinarith) hη
  have hT : 4≤selectedPoissonT C M X η := by
    unfold selectedPoissonT
    nlinarith
  have hfrac : 1≤X^2/M := (le_div_iff₀ hM0).mpr (by simpa using hMX)
  have hK : 1≤selectedPoissonK C M X η := by
    unfold selectedPoissonK
    rw [mul_div_assoc]
    nlinarith
  refine ⟨hT,hK,?_⟩
  unfold selectedPoissonK selectedPoissonT
  rw [mul_div_assoc,Real.rpow_add (by positivity),Real.rpow_two]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_self (sq_nonneg X) hM).trans (pow_le_pow_left₀ (show 0<X by linarith).le (show X≤M*X by nlinarith) 2)) (by positivity)
    _ = _ := by ring

end

theorem selectedPoisson_radial_identity (C B M X q η)
    (hM : 0<M) (hX : 0<X) (hq : 0<q) (hB : 0<B) :
    M/(B*q *(X/q)*(X/q)) *selectedPoissonK C M X η =
      selectedPoissonT C M X η*q/B := by
  unfold selectedPoissonK
  field_simp

theorem cutoff_middle_identity (M X T α : ℝ) (hM : 0<M) (hX : 0<X) (hT : 0<T) :
    T*Real.sqrt M*(T*X^2/M)^(α-1/2) =
      T^(α+1/2)*X^(2*α-1)*M^(1-α) := by
  rw [Real.div_rpow (by positivity) hM.le,
    Real.mul_rpow hT.le (sq_nonneg X),←Real.rpow_two,←Real.rpow_mul hX.le, show 2*(α-1/2)=2*α-1 by ring,show M^(1-α)=M^(1/2:ℝ)/M^(α-1/2) by
      calc
        _ = _ := by ring
        _ = _ := Real.rpow_sub hM _ _,show T^(α+1/2)=T*T^(α-1/2) by
      calc
        _ = T^(1+(α-1/2)) := by ring
        _ = _ := by rw [Real.rpow_add hT,Real.rpow_one],Real.sqrt_eq_rpow]
  ring

theorem selectedPoisson_middle_bound (C M X η α : ℝ)
    (hC : 4≤C) (hM : 1≤M) (hX : 1≤X) (hη : 0≤η) (hα : α≤2) :
    selectedPoissonT C M X η*Real.sqrt M*(2*selectedPoissonK C M X η)^(α-1/2) ≤
      4*C^3*(M*X)^(3*η)*(X^(2*α-1)*M^(1-α)) := by
  have hM0 : 0<M := by linarith
  have hX0 : 0<X := by linarith
  have hP : 0<M*X := by positivity
  have hpow : 1≤(M*X)^η := Real.one_le_rpow (by nlinarith) hη
  have hT : 1≤selectedPoissonT C M X η := by unfold selectedPoissonT; nlinarith
  have hT0 : 0<selectedPoissonT C M X η := by linarith
  have hK0 : 0<selectedPoissonK C M X η := by unfold selectedPoissonK; positivity
  have htwo : (2:ℝ)^(α-1/2)≤4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hp3 : ((M*X)^η)^3 = (M*X)^(3*η) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hP.le]
    congr 1
    ring
  rw [Real.mul_rpow (by norm_num) hK0.le]
  calc
    _ ≤ 4*(selectedPoissonT C M X η*Real.sqrt M* selectedPoissonK C M X η ^(α-1/2)) := by
      have hh := mul_le_mul_of_nonneg_right htwo
        (show 0≤selectedPoissonT C M X η*Real.sqrt M* selectedPoissonK C M X η ^(α-1/2) by positivity)
      nlinarith
    _ = 4*(selectedPoissonT C M X η ^(α+1/2)*X^(2*α-1)*M^(1-α)) := by
      rw [selectedPoissonK,cutoff_middle_identity M X _ α hM0 hX0 hT0]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (show selectedPoissonT C M X η ^(α+1/2)≤C^3*(M*X)^(3*η) by
          calc
            _ ≤ selectedPoissonT C M X η ^3 := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
            _ = C^3*(M*X)^(3*η) := by norm_num only [selectedPoissonT,Real.rpow_ofNat,mul_pow,hp3])
        (show 0≤X^(2*α-1)*M^(1-α) by positivity)
      grind

end CanonicalQuadraticSieve

open EuclideanGeometry

open scoped ENNReal

namespace CubicEisenstein

abbrev EuclideanSpatial := EuclideanSpace ℝ (Fin 3)

def euclideanUpperHalf : Set EuclideanSpatial := {p | 0<p 2}

def hyperbolicDensity (p : EuclideanSpatial)  := ENNReal.ofReal (p 2 ^3)⁻¹

def hyperbolicEuclideanVolume : Measure EuclideanSpatial :=
  (volume.restrict euclideanUpperHalf).withDensity hyperbolicDensity

lemma euclideanUpperHalf_measurable : MeasurableSet euclideanUpperHalf := measurableSet_lt measurable_const (by fun_prop)

lemma hyperbolicDensity_measurable : Measurable hyperbolicDensity := by
  unfold hyperbolicDensity
  fun_prop

lemma hyperbolic_volume_map_of_jacobian
    (f)
    (df : EuclideanSpatial → EuclideanSpatial →L[ℝ] EuclideanSpatial)
    (hf : Measurable f) (hderiv : ∀p∈euclideanUpperHalf,HasFDerivAt f (df p) p)
    (hinj : Set.InjOn f euclideanUpperHalf) (himage : f '' euclideanUpperHalf=euclideanUpperHalf)
    (hjac : ∀p∈euclideanUpperHalf,
      ENNReal.ofReal |(df p).det| *hyperbolicDensity (f p)=hyperbolicDensity p) :
    Measure.map f hyperbolicEuclideanVolume=hyperbolicEuclideanVolume := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs]
  unfold hyperbolicEuclideanVolume
  rw [withDensity_apply _ (hs.preimage hf),withDensity_apply _ hs, ←lintegral_indicator (hs.preimage hf),←lintegral_indicator hs]
  have hc := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    euclideanUpperHalf_measurable (fun p hp => (hderiv p hp).hasFDerivWithinAt) hinj
    (s.indicator hyperbolicDensity)
  rw [himage] at hc
  rw [hc]
  apply setLIntegral_congr_fun euclideanUpperHalf_measurable
  intro p hp
  by_cases hsfp : f p∈s
  · simp only [Set.indicator_of_mem hsfp,Set.mem_preimage,hsfp,Set.indicator_of_mem]
    grind
  · simp only [Set.indicator_of_notMem hsfp,mul_zero]
    exact Set.indicator_of_notMem (show p∉f ⁻¹' s from hsfp) hyperbolicDensity

def euclideanInversion : EuclideanSpatial → EuclideanSpatial := inversion 0 1

section
variable (p : EuclideanSpatial)

def euclideanInversionDeriv : EuclideanSpatial →L[ℝ] EuclideanSpatial :=
  (1/‖p‖)^2 • ((ℝ ∙ p)ᗮ).reflection

lemma euclideanInversion_apply (j) :
    euclideanInversion p j=(1/‖p‖)^2*p j := by
  simp [euclideanInversion,inversion,dist_zero_right]

end

lemma euclideanInversion_measurable : Measurable euclideanInversion := by
  simp +unfoldPartialApp only [euclideanInversion,inversion,dist_zero_right,vsub_eq_sub,sub_zero,vadd_eq_add,add_zero]
  fun_prop

section
variable (p : EuclideanSpatial) (hp : p∈euclideanUpperHalf)
include hp

lemma euclideanUpperHalf_ne_zero : p≠0 := by
  intro he
  simp [euclideanUpperHalf,he] at hp

lemma euclideanInversion_mem :
    euclideanInversion p∈euclideanUpperHalf := by
  change 0<euclideanInversion p 2
  rw [euclideanInversion_apply]
  exact mul_pos (sq_pos_of_pos (one_div_pos.mpr (norm_pos_iff.mpr (euclideanUpperHalf_ne_zero p hp)))) hp

end

lemma euclideanInversion_image : euclideanInversion '' euclideanUpperHalf=euclideanUpperHalf := by
  apply Set.Subset.antisymm
  · rintro p ⟨q,hq,rfl⟩
    exact euclideanInversion_mem q hq
  · intro p hp
    exact ⟨euclideanInversion p,euclideanInversion_mem p hp,
      inversion_inversion 0 (by norm_num) p⟩

section
variable (p : EuclideanSpatial)

lemma euclideanInversion_hasFDerivAt (hp : p≠0) :
    HasFDerivAt euclideanInversion (euclideanInversionDeriv p) p := by
  simpa [euclideanInversion,euclideanInversionDeriv,dist_zero_right] using
    hasFDerivAt_inversion (R := 1) hp

lemma euclideanInversion_abs_det :
    |(euclideanInversionDeriv p).det|=((1/‖p‖)^2)^3 := by
  unfold euclideanInversionDeriv
  change |LinearMap.det ((1/‖p‖)^2 • ((ℝ ∙ p)ᗮ).reflection.toLinearMap)|=_
  rw [LinearMap.det_smul]
  simp

lemma euclideanInversion_jacobian_density (hp : p∈euclideanUpperHalf) :
    ENNReal.ofReal |(euclideanInversionDeriv p).det| *
      hyperbolicDensity (euclideanInversion p)=hyperbolicDensity p := by
  rw [euclideanInversion_abs_det,hyperbolicDensity,hyperbolicDensity,euclideanInversion_apply, ←ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hn : ‖p‖≠0 := norm_ne_zero_iff.mpr (euclideanUpperHalf_ne_zero p hp)
  field_simp

end

theorem euclideanInversion_preserves_hyperbolicVolume :
    Measure.map euclideanInversion hyperbolicEuclideanVolume=hyperbolicEuclideanVolume := hyperbolic_volume_map_of_jacobian euclideanInversion euclideanInversionDeriv
    euclideanInversion_measurable (fun p hp => euclideanInversion_hasFDerivAt p (euclideanUpperHalf_ne_zero p hp)) ((inversion_injective 0 (by norm_num)).injOn) euclideanInversion_image euclideanInversion_jacobian_density
