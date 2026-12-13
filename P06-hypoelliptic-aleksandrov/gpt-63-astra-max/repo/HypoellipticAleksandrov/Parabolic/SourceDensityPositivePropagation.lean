module

public import HypoellipticAleksandrov.Parabolic.DensityPositiveGeometry
public import HypoellipticAleksandrov.Parabolic.SourceForwardPropagation

/-!
# Density-to-point relations for parabolic boxes

This file defines the transparent density-to-point relation used in the
parabolic Krylov--Safonov argument and proves its elementary monotonicity API.
The local sign, ellipticity, and supersolution hypotheses are imposed on the
open box itself, while continuity and `C²` regularity hold on a neighborhood of
its closed counterpart.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace HypoellipticAleksandrov.Parabolic

section
variable {d : ℕ}

/-- Parabolic affine scaling sends the closed reference box into its translated counterpart. -/
theorem mapsTo_parabolicAffine_parabolicClosedBox {vartheta r t₀}
    {v₀ : PDE.Vec d} (hr : 0 < r) :
    MapsTo (parabolicAffine t₀ v₀ r) (parabolicClosedBox vartheta 1 0 0)
      (parabolicClosedBox vartheta r t₀ v₀) := by
  intro z hz
  rcases hz with ⟨⟨hz₀, hz₁⟩, hzv⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp [parabolicAffine]
    nlinarith [sq_pos_of_pos hr]
  · dsimp [parabolicAffine]
    nlinarith [sq_pos_of_pos hr]
  · intro i
    dsimp [parabolicAffine]
    have hi' := by
      simpa using hzv i
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left hi' hr.le

/-- Positive-radius parabolic affine scaling is surjective. -/
theorem parabolicAffine_surjective {t₀ r} {v₀ : PDE.Vec d}
    (hr : 0 < r) : Function.Surjective (parabolicAffine t₀ v₀ r) := by
  intro z
  refine ⟨((z.1 - t₀) / r ^ 2, r⁻¹ • (z.2 - v₀)), ?_⟩
  ext
  · dsimp [parabolicAffine]
    field_simp [hr.ne']
    ring
  · dsimp [parabolicAffine]
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    ring

/-- The affine image of any set has the determinant factor of its parabolic linear part. -/
theorem volume_parabolicAffine_image t₀ v₀ r
    s :
    (volume : Measure (TimeVelocity d)) (parabolicAffine t₀ v₀ r '' s) =
      ENNReal.ofReal |LinearMap.det (parabolicLinear (d := d) r :
        TimeVelocity d →ₗ[ℝ] TimeVelocity d)| * volume s := by
  let q := (t₀, v₀)
  have ha : parabolicAffine t₀ v₀ r = fun z ↦ q + parabolicLinear r z := by
    funext z
    rfl
  calc
    volume (parabolicAffine t₀ v₀ r '' s) =
        volume ((q + ·) '' (parabolicLinear r '' s)) := by
      rw [ha, Set.image_image]
    _ = volume ((-q + ·) ⁻¹' (parabolicLinear r '' s)) := by simp
    _ = volume (parabolicLinear r '' s) := by simp
    _ = ENNReal.ofReal |LinearMap.det (parabolicLinear (d := d) r :
        TimeVelocity d →ₗ[ℝ] TimeVelocity d)| * volume s := Measure.addHaar_image_continuousLinearMap volume (parabolicLinear r) s

/-- The normalized and translated open boxes are exact affine images. -/
theorem parabolicAffine_image_parabolicBox {vartheta r t₀}
    {v₀ : PDE.Vec d} (hr : 0 < r) :
    parabolicAffine t₀ v₀ r '' parabolicBox vartheta 1 0 0 =
      parabolicBox vartheta r t₀ v₀ := by
  calc
    parabolicAffine t₀ v₀ r '' parabolicBox vartheta 1 0 0 =
        parabolicAffine t₀ v₀ r ''
          (parabolicAffine t₀ v₀ r ⁻¹' parabolicBox vartheta r t₀ v₀) := by
      congr 1
      ext z
      exact (mem_parabolicAffine_preimage_parabolicBox_iff hr).symm
    _ = parabolicBox vartheta r t₀ v₀ :=
      Set.image_preimage_eq _ (parabolicAffine_surjective hr)

end

end HypoellipticAleksandrov.Parabolic

/-!
# Source-aware density-to-point relations for parabolic boxes

This file records the supplied-source analogue of the transparent
`DensityToPoint` relation.  Its scaled form keeps the source on the literal
open parabolic box and has the exact `R^(d / (d + 1))` error factor.
-/

open MeasureTheory Set
open scoped ENNReal

namespace HypoellipticAleksandrov.Parabolic

/-- A relative unit-box superlevel-set bound forces a lower terminal bound,
up to the supplied nonnegative source norm. -/
def SourceDensityToPoint (d : ℕ) (lam Lam beta g C : ℝ) : Prop :=
  ∀ (U : Set (TimeVelocity d)) (B : CoefficientField d)
    (F u : TimeVelocity d → ℝ),
    IsOpen U →
    parabolicClosedBox 1 1 0 0 ⊆ U →
    IsContinuousCoefficientOn B U →
    ContDiffOn ℝ 2 u U →
    ContinuousOn F U →
    IsNonnegativeOn u (parabolicBox 1 1 0 0) →
    IsNonnegativeOn F (parabolicBox 1 1 0 0) →
    HasLowerEllipticityOn lam B (parabolicBox 1 1 0 0) →
    HasUpperEllipticityOn Lam B (parabolicBox 1 1 0 0) →
    IsParabolicSupersolutionOn B (fun z ↦ -F z) u
      (parabolicBox 1 1 0 0) →
    beta * ((volume : Measure (TimeVelocity d))
      (parabolicBox 1 1 0 0)).toReal ≤
      ((volume : Measure (TimeVelocity d))
        (parabolicBox 1 1 0 0 ∩ {z | 1 ≤ u z})).toReal →
    ∀ v ∈ velocityClosedCube (0 : PDE.Vec d) (1 / 2),
      g ≤ u (1, v) + C * parabolicLpNormOn d F
        (parabolicBox 1 1 0 0)

section
variable {d : ℕ}

/-- Eliminates a source-aware density-to-point relation at fixed local data. -/
theorem SourceDensityToPoint.apply {lam Lam beta g C}
    (h : SourceDensityToPoint d lam Lam beta g C) U
    B F u (hU : IsOpen U)
    (hclosed : parabolicClosedBox 1 1 0 0 ⊆ U)
    (hB : IsContinuousCoefficientOn B U) (hu : ContDiffOn ℝ 2 u U)
    (hF : ContinuousOn F U)
    (hnonneg : IsNonnegativeOn u (parabolicBox 1 1 0 0))
    (hFnonneg : IsNonnegativeOn F (parabolicBox 1 1 0 0))
    (hlower : HasLowerEllipticityOn lam B (parabolicBox 1 1 0 0))
    (hupper : HasUpperEllipticityOn Lam B (parabolicBox 1 1 0 0))
    (hsuper : IsParabolicSupersolutionOn B (fun z ↦ -F z) u
      (parabolicBox 1 1 0 0))
    (hdensity : beta * ((volume : Measure (TimeVelocity d))
      (parabolicBox 1 1 0 0)).toReal ≤
      (volume
        (parabolicBox 1 1 0 0 ∩ {z | 1 ≤ u z})).toReal)
    v (hv : v ∈ velocityClosedCube 0 (1 / 2)) :
    g ≤ u (1, v) + C * parabolicLpNormOn d F (parabolicBox 1 1 0 0) :=
  h U B F u hU hclosed hB hu hF hnonneg hFnonneg hlower hupper hsuper hdensity v hv

/-- Increasing the required density preserves a source-aware relation. -/
theorem SourceDensityToPoint.mono_density {lam Lam beta beta' g C}
    (hbeta : beta ≤ beta') (h : SourceDensityToPoint d lam Lam beta g C) :
    SourceDensityToPoint d lam Lam beta' g C := by
  intro U B F u hU hclosed hB hu hF hnonneg hFnonneg hlower hupper hsuper hdensity v hv
  refine h.apply U B F u hU hclosed hB hu hF hnonneg hFnonneg hlower hupper hsuper ?_ v hv
  calc
    beta * ((volume : Measure (TimeVelocity d)) (parabolicBox 1 1 0 0)).toReal ≤
        beta' * ((volume : Measure (TimeVelocity d)) (parabolicBox 1 1 0 0)).toReal := by
      gcongr
    _ ≤ (volume
      (parabolicBox 1 1 0 0 ∩ {z | 1 ≤ u z})).toReal := hdensity

/-- Increasing the source-error coefficient preserves a source-aware relation. -/
theorem SourceDensityToPoint.mono_error {lam Lam beta g C C'}
    (hC : C ≤ C') (h : SourceDensityToPoint d lam Lam beta g C) :
    SourceDensityToPoint d lam Lam beta g C' := by
  intro U B F u hU hclosed hB hu hF hnonneg hFnonneg hlower hupper hsuper hdensity v hv
  have hnorm : 0 ≤ parabolicLpNormOn d F (parabolicBox 1 1 0 0) := ENNReal.toReal_nonneg
  calc
    g ≤ u (1, v) + C * parabolicLpNormOn d F (parabolicBox 1 1 0 0) :=
      h.apply U B F u hU hclosed hB hu hF hnonneg hFnonneg hlower hupper hsuper hdensity v hv
    _ ≤ u (1, v) + C' * parabolicLpNormOn d F (parabolicBox 1 1 0 0) := by
      gcongr

/-- Parabolic affine scaling preserves the source-aware relation with the
exact source-norm scaling factor. -/
theorem SourceDensityToPoint.scaled {lam Lam beta g C}
    (h : SourceDensityToPoint d lam Lam beta g C)
    {R eps t₀} {v₀}
    (hR : 0 < R) (heps : 0 < eps)
    U B
    F u (hU : IsOpen U)
    (hclosed : parabolicClosedBox 1 R t₀ v₀ ⊆ U)
    (hB : IsContinuousCoefficientOn B U)
    (hu : ContDiffOn ℝ 2 u U) (hF : ContinuousOn F U)
    (hnonneg : IsNonnegativeOn u (parabolicBox 1 R t₀ v₀))
    (hFnonneg : IsNonnegativeOn F (parabolicBox 1 R t₀ v₀))
    (hlower : HasLowerEllipticityOn lam B (parabolicBox 1 R t₀ v₀))
    (hupper : HasUpperEllipticityOn Lam B (parabolicBox 1 R t₀ v₀))
    (hsuper : IsParabolicSupersolutionOn B (fun z ↦ -F z) u
      (parabolicBox 1 R t₀ v₀))
    (hdensity : beta * (volume
      (parabolicBox 1 R t₀ v₀)).toReal ≤
      (volume
        (parabolicBox 1 R t₀ v₀ ∩ {z | eps ≤ u z})).toReal) :
    ∀ v ∈ velocityClosedCube v₀ (R / 2),
      eps * g ≤ u (t₀ + R ^ 2, v) +
        C * R ^ (d / ((d : ℝ) + 1)) *
          parabolicLpNormOn d F (parabolicBox 1 R t₀ v₀) := by
  let a := parabolicAffine t₀ v₀ R
  let V := a ⁻¹' U
  let uHat := eps⁻¹ • pullbackScalar u t₀ v₀ R
  let FHat := fun z ↦ eps⁻¹ * (R ^ 2 * F (a z))
  have hmapU : MapsTo a V U := fun _ hz => hz
  have hmapBox : MapsTo a (parabolicBox 1 1 0 0) (parabolicBox 1 R t₀ v₀) :=
    mapsTo_parabolicAffine_parabolicBox hR
  have hinvnonneg := inv_nonneg.mpr heps.le
  let c := ENNReal.ofReal |LinearMap.det (parabolicLinear (d := d) R :
    TimeVelocity d →ₗ[ℝ] TimeVelocity d)|
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos (by
    rw [ENNReal.ofReal_ne_zero_iff]
    exact abs_pos.mpr (parabolicLinear_det_ne_zero hR)) ENNReal.ofReal_ne_top
  have hbox : volume (parabolicBox 1 R t₀ v₀) =
      c * (volume : Measure (TimeVelocity d)) (parabolicBox 1 1 0 0) := by
    rw [← parabolicAffine_image_parabolicBox hR]
    exact volume_parabolicAffine_image t₀ v₀ R _
  have hlevel : volume
      (parabolicBox 1 R t₀ v₀ ∩ {z | eps ≤ u z}) =
      c * volume (parabolicBox 1 1 0 0 ∩
        {z | 1 ≤ uHat z}) := by
    have parabolicAffine_image_normalizedSuperlevel :
      parabolicAffine t₀ v₀ R ''
        (parabolicBox 1 1 0 0 ∩ {z | 1 ≤ eps⁻¹ • pullbackScalar u t₀ v₀ R z}) =
      parabolicBox 1 R t₀ v₀ ∩ {z | eps ≤ u z} := by
      calc
        parabolicAffine t₀ v₀ R ''
            (parabolicBox 1 1 0 0 ∩ {z | 1 ≤ eps⁻¹ • pullbackScalar u t₀ v₀ R z}) =
          parabolicAffine t₀ v₀ R ''
            (parabolicAffine t₀ v₀ R ⁻¹'
              (parabolicBox 1 R t₀ v₀ ∩ {z | eps ≤ u z})) := by
          congr 1
          ext z
          constructor
          · rintro ⟨hzbox, hzlevel⟩
            refine ⟨(mem_parabolicAffine_preimage_parabolicBox_iff hR).mpr hzbox, ?_⟩
            have hlevel : 1 ≤ u (parabolicAffine t₀ v₀ R z) / eps := by
              simpa [div_eq_mul_inv, mul_comm, pullbackScalar_apply] using hzlevel
            simpa using (le_div_iff₀ heps).mp hlevel
          · rintro ⟨hzbox, hzlevel⟩
            refine ⟨(mem_parabolicAffine_preimage_parabolicBox_iff hR).mp hzbox, ?_⟩
            have hlevel : 1 ≤ u (parabolicAffine t₀ v₀ R z) / eps :=
              (le_div_iff₀ heps).mpr (by simpa using hzlevel)
            simpa [div_eq_mul_inv, mul_comm, pullbackScalar_apply] using hlevel
        _ = parabolicBox 1 R t₀ v₀ ∩ {z | eps ≤ u z} :=
          Set.image_preimage_eq _ (parabolicAffine_surjective hR)
    rw [show uHat = eps⁻¹ • pullbackScalar u t₀ v₀ R by rfl,
      ← parabolicAffine_image_normalizedSuperlevel]
    exact volume_parabolicAffine_image t₀ v₀ R _
  have hnormaldensity : beta * ((volume : Measure (TimeVelocity d))
      (parabolicBox 1 1 0 0)).toReal ≤
      (volume (parabolicBox 1 1 0 0 ∩
        {z | 1 ≤ uHat z})).toReal := by
    rw [hbox, hlevel, ENNReal.toReal_mul, ENNReal.toReal_mul] at hdensity
    suffices hscaled : c.toReal * (beta * ((volume : Measure (TimeVelocity d))
        (parabolicBox 1 1 0 0)).toReal) ≤ c.toReal *
        (volume (parabolicBox 1 1 0 0 ∩
          {z | 1 ≤ uHat z})).toReal by
      nlinarith
    calc
      c.toReal * (beta * ((volume : Measure (TimeVelocity d))
          (parabolicBox 1 1 0 0)).toReal) =
          beta * (c.toReal * ((volume : Measure (TimeVelocity d))
            (parabolicBox 1 1 0 0)).toReal) := by ring
      _ ≤ c.toReal * (volume (parabolicBox 1 1 0 0 ∩
          {z | 1 ≤ uHat z})).toReal := hdensity
  have hnorm : parabolicLpNormOn d FHat (parabolicBox 1 1 0 0) =
      eps⁻¹ * (R ^ (d / ((d : ℝ) + 1)) *
        parabolicLpNormOn d F (parabolicBox 1 R t₀ v₀)) := by
    calc
      parabolicLpNormOn d FHat (parabolicBox 1 1 0 0) =
          eps⁻¹ * parabolicLpNormOn d (fun z ↦ R ^ 2 * F (a z))
            (parabolicBox 1 1 0 0) := by
        dsimp only [FHat]
        unfold parabolicLpNormOn parabolicELpNormOn
        change (eLpNorm (eps⁻¹ • fun z ↦ R ^ 2 * F (a z)) (parabolicExponent d)
          (volume.restrict (parabolicBox 1 1 0 0))).toReal = _
        rw [eLpNorm_const_smul, ENNReal.toReal_mul]
        simp only [Real.enorm_of_nonneg hinvnonneg,
          ENNReal.toReal_ofReal hinvnonneg]
      _ = eps⁻¹ * (R ^ (d / ((d : ℝ) + 1)) *
          parabolicLpNormOn d F (parabolicBox 1 R t₀ v₀)) := by
        rw [parabolicLpNormOn_pullback t₀ v₀ hR F,
          parabolicAffine_image_parabolicBox hR]
  intro v hv
  let w := R⁻¹ • (v - v₀)
  have hpoint := h.apply V (pullbackCoefficient B t₀ v₀ R) FHat uHat
    (hU.preimage (contDiff_parabolicAffine t₀ v₀ R).continuous) (by
    intro z hz
    exact hclosed (mapsTo_parabolicAffine_parabolicClosedBox hR hz))
    (IsContinuousCoefficientOn.pullback hB hmapU) ((ContDiffOn.pullbackScalar hu hmapU).const_smul eps⁻¹) (by
      dsimp only [FHat, a]
      exact continuousOn_const.mul (continuousOn_const.mul
        (hF.comp (contDiff_parabolicAffine t₀ v₀ R).continuous.continuousOn hmapU))) (by
      intro z hz
      exact mul_nonneg hinvnonneg ((hnonneg.pullbackScalar hmapBox) z hz)) (by
      intro z hz
      dsimp only [FHat, a]
      exact mul_nonneg hinvnonneg (mul_nonneg (sq_nonneg R) ((hFnonneg.pullbackScalar hmapBox) z hz))) (hlower.pullback hmapBox) (hupper.pullback hmapBox)
    (by
      have const_smul_source :
        IsParabolicSupersolutionOn (pullbackCoefficient B t₀ v₀ R) (fun z ↦ (eps⁻¹) * (fun z => R ^ 2 * -F (parabolicAffine t₀ v₀ R z)) z) ((eps⁻¹) • pullbackScalar u t₀ v₀ R) (parabolicBox 1 1 0 0) := by
        intro z hz
        rw [parabolicOperator_const_smul]
        refine mul_le_mul_of_nonneg_left ((IsParabolicSupersolutionOn.pullback (isOpen_parabolicBox 1 R t₀ v₀) (ContDiffOn.mono hu ?_) hsuper hmapBox) z hz) hinvnonneg
        rintro ⟨t, v⟩ ⟨⟨ht0, htR⟩, hv⟩
        exact hclosed ⟨⟨ht0.le, htR.le⟩, fun i ↦ (hv i).le⟩
      simpa only [Pi.smul_apply, smul_eq_mul, mul_neg] using
        const_smul_source) hnormaldensity w (by
      intro i
      dsimp [w]
      simp only [sub_zero]
      rw [abs_mul, abs_inv, abs_of_pos hR]
      exact (inv_mul_le_iff₀ hR).mpr (by simpa only [mul_comm, div_eq_mul_inv, one_mul] using hv i))
  rw [hnorm] at hpoint
  have haeval : a (1, w) = (t₀ + R ^ 2, v) := by
    dsimp [a, w, parabolicAffine]
    ext
    · ring
    · simp
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
      ring
  have hdivision : g ≤ u (t₀ + R ^ 2, v) / eps +
      C * (R ^ (d / ((d : ℝ) + 1)) *
        parabolicLpNormOn d F (parabolicBox 1 R t₀ v₀) / eps) := by
    rw [← haeval]
    simpa only [a, uHat, FHat, Pi.smul_apply, pullbackScalar_apply, smul_eq_mul,
      mul_assoc, inv_mul_eq_div] using hpoint
  calc
    eps * g ≤ eps * (u (t₀ + R ^ 2, v) / eps +
        C * (R ^ (d / ((d : ℝ) + 1)) *
          parabolicLpNormOn d F (parabolicBox 1 R t₀ v₀) / eps)) :=
      mul_le_mul_of_nonneg_left hdivision heps.le
    _ = u (t₀ + R ^ 2, v) + C * R ^ (d / ((d : ℝ) + 1)) *
          parabolicLpNormOn d F (parabolicBox 1 R t₀ v₀) := by
      field_simp [heps.ne']

end

end HypoellipticAleksandrov.Parabolic

/-!
# Source-aware uniform cap propagation for positive density

This module propagates a supplied source-aware near-one density estimate to
the terminal Q3 region.  The source error is compared internally with the
single unit-box norm appearing in the public conclusion.
-/

namespace HypoellipticAleksandrov.Parabolic

open MeasureTheory Set

section
variable {d : ℕ}

/-- A genuine source box contained in the unit box has radius at most one. -/
private theorem inkSpots_radius_le_one {q}
    (hR : 0 < q.radius)
    (hq : inkSpotsSourceBox q ⊆ inkSpotsUnitBox d) :
    q.radius ≤ 1 := by
  have hclosed := inkSpots_closedSourceBox_subset_closedUnitBox d q hR hq
  have htop : (q.baseTime + q.radius ^ 2, q.center) ∈
      parabolicClosedBox 1 q.radius q.baseTime q.center := by simp [hR.le]
  have htopUnit := hclosed htop
  rw [mem_parabolicClosedBox_iff] at htopUnit
  have hbottom : (q.baseTime, q.center) ∈
      parabolicClosedBox 1 q.radius q.baseTime q.center := by simp [hR.le]
  have hbottomUnit := hclosed hbottom
  rw [mem_parabolicClosedBox_iff] at hbottomUnit
  nlinarith [sq_nonneg (q.radius - 1)]

/-- A closed translated propagation rectangle inside the closed unit box has
its open rectangle inside the open unit box. -/
private theorem mapsTo_openRectangle_of_closedRectangle {tau t0} {v0 lower upper}
    (htau : 0 < tau)
    (hclosed : parabolicAffine (d := d) t0 v0 1 ''
      parabolicClosedRectangle tau lower upper ⊆ parabolicClosedBox 1 1 0 0) :
    MapsTo (parabolicAffine t0 v0 1) (parabolicRectangle tau lower upper)
      (parabolicBox 1 1 0 0) := by
  intro z hz
  rcases z with ⟨t, v⟩
  rw [mem_parabolicRectangle_iff] at hz
  rw [mem_parabolicBox_iff]
  have hbot :=
    hclosed ⟨(0, v), by
      rw [mem_parabolicClosedRectangle_iff]
      exact ⟨le_rfl, htau.le, fun i => ⟨(hz.2.2 i).1.le, (hz.2.2 i).2.le⟩⟩, rfl⟩
  have htop :=
    hclosed ⟨(tau, v), by
      rw [mem_parabolicClosedRectangle_iff]
      exact ⟨htau.le, le_rfl, fun i => ⟨(hz.2.2 i).1.le, (hz.2.2 i).2.le⟩⟩, rfl⟩
  rw [mem_parabolicClosedBox_iff] at hbot htop
  refine ⟨?_, ?_, ?_⟩
  · dsimp [parabolicAffine] at hbot ⊢
    linarith [hbot.1]
  · dsimp [parabolicAffine] at htop ⊢
    linarith [htop.2.1]
  · intro i
    have hlower :=
      hclosed ⟨(t, lower), by
        rw [mem_parabolicClosedRectangle_iff]
        exact ⟨hz.1.le, hz.2.1.le, fun j =>
          ⟨le_rfl, (hz.2.2 j).1.le.trans (hz.2.2 j).2.le⟩⟩, rfl⟩
    have hupper :=
      hclosed ⟨(t, upper), by
        rw [mem_parabolicClosedRectangle_iff]
        exact ⟨hz.1.le, hz.2.1.le, fun j =>
          ⟨(hz.2.2 j).1.le.trans (hz.2.2 j).2.le, le_rfl⟩⟩, rfl⟩
    rw [mem_parabolicClosedBox_iff] at hlower hupper
    have hlow := by
      simpa [parabolicAffine] using (abs_le.mp (hlower.2.2 i)).1
    have hupp := by
      simpa [parabolicAffine] using (abs_le.mp (hupper.2.2 i)).2
    have hvlower := (hz.2.2 i).1
    have hvupper := (hz.2.2 i).2
    dsimp [parabolicAffine]
    rw [abs_lt]
    constructor <;> linarith

/-- Continuous data on a compact collar makes restricted real `Lᵖ` norms
monotone for nested carriers. -/
theorem parabolicLpNormOn_mono_of_continuousOn {F} {U S T K}
    (hF : ContinuousOn F U) (hKU : K ⊆ U) (hKcompact : IsCompact K)
    (hTK : T ⊆ K) (hST : S ⊆ T) :
    parabolicLpNormOn d F S ≤ parabolicLpNormOn d F T := by
  have hFK := hF.mono hKU
  have hKmeas := hKcompact.measurableSet
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact hKcompact.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hKcompact.exists_bound_of_continuousOn hFK
  have hKmem : MemLp F (parabolicExponent d) (volume.restrict K) := by
    refine MemLp.of_bound (hFK.aestronglyMeasurable hKmeas) M ?_
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    exact hM z hz
  have hTmem :=
    hKmem.mono_measure (Measure.restrict_mono_set volume hTK)
  exact (ENNReal.toReal_le_toReal (hTmem.mono_measure (Measure.restrict_mono_set volume hST)).eLpNorm_ne_top hTmem.eLpNorm_ne_top).mpr
    (eLpNorm_mono_measure F (Measure.restrict_mono_set volume hST))

end

/-- A source-aware near-one density seed gives a uniform cap on every clipped
terminal Q3 point, with the source error measured on the unit box. -/
theorem exists_inkSpotsQ3_source_density_cap
    d (hd : 0 < d) lam (hlam : 0 < lam) Lam
    (hlamLam : lam ≤ Lam) a eta zeta C₀
    (ha0 : 0 < a) (ha1 : a < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1) (hC₀ : 0 ≤ C₀)
    (hseed : SourceDensityToPoint d lam Lam (a ^ 2) (1 / 2) C₀) :
    ∃ h C, 0 < h ∧ 0 ≤ C ∧
      ∀ U B
        F u,
        IsOpen U →
        parabolicClosedBox 1 1 0 0 ⊆ U →
        IsContinuousCoefficientOn B U →
        ContDiffOn Real 2 u U →
        ContinuousOn F U →
        IsNonnegativeOn u (parabolicBox 1 1 0 0) →
        IsNonnegativeOn F (parabolicBox 1 1 0 0) →
        HasLowerEllipticityOn lam B (parabolicBox 1 1 0 0) →
        HasUpperEllipticityOn Lam B (parabolicBox 1 1 0 0) →
        IsParabolicSupersolutionOn B (fun z ↦ -F z) u
          (parabolicBox 1 1 0 0) →
        ∀ q,
          inkSpotsStrictDense
            (inkSpotsUnitBox d ∩ {z | 1 ≤ u z}) a q →
          ∀ z ∈ inkSpotsQ3 eta zeta q ∩ inkSpotsUnitBox d,
            h ≤ u z + C * parabolicLpNormOn d F
              (parabolicBox 1 1 0 0) := by
  let kappa : ℝ := min (eta / 4) (1 - zeta)
  have hkappa0 : 0 < kappa := by
    dsimp [kappa]
    exact lt_min (by positivity) (by linarith)
  obtain ⟨delta, hdelta, m, hm, Cfp, hCfp, hprop⟩ :=
    exists_forward_propagation_source_constants d hd lam Lam kappa hlam hlamLam
      hkappa0 ((min_le_left _ _).trans (by nlinarith [heta1]))
  refine ⟨min (1 / 4) (delta * (1 / 2 : ℝ) ^ m * (1 / 4)),
    max C₀ Cfp, ?_, le_max_of_le_left hC₀, ?_⟩
  · positivity
  intro U B F u hU hunit hB hu hF hnonneg hFnonneg hlower hupper hsuper q hq z hz
  have hR := hq.1
  have hRone := inkSpots_radius_le_one hR hq.2.1
  have hRle : q.radius ≤ 2 := hRone.trans (by norm_num)
  have hsourceNorm : parabolicLpNormOn d F
      (parabolicBox 1 q.radius q.baseTime q.center) ≤
      parabolicLpNormOn d F (parabolicBox 1 1 0 0) := by
    apply parabolicLpNormOn_mono_of_continuousOn hF hunit
      (isCompact_parabolicClosedBox 1 1 0 0)
    · exact parabolicBox_subset_closed
    · exact hq.2.1
  let p : ℝ := d / ((d : ℝ) + 1)
  have hp0 : 0 ≤ p := by
    dsimp [p]
    positivity
  have hRpow :=
    Real.rpow_le_one hR.le hRone hp0
  have hsourceNormNonneg : 0 ≤ parabolicLpNormOn d F
      (parabolicBox 1 q.radius q.baseTime q.center) := ENNReal.toReal_nonneg
  have hunitNormNonneg : 0 ≤ parabolicLpNormOn d F
      (parabolicBox 1 1 0 0) := ENNReal.toReal_nonneg
  have hcap := hseed.scaled hR (by norm_num : (0 : ℝ) < 1) U B F u hU
    ((inkSpots_closedSourceBox_subset_closedUnitBox d q hR hq.2.1).trans hunit) hB hu hF
    (hnonneg.mono hq.2.1)
    (hFnonneg.mono hq.2.1)
    (hlower.mono hq.2.1)
    (hupper.mono hq.2.1)
    (hsuper.mono hq.2.1)
    (by
      have hrewrite : inkSpotsSourceBox q ∩
          (inkSpotsUnitBox d ∩ {z | 1 ≤ u z}) =
          inkSpotsSourceBox q ∩ {z | 1 ≤ u z} := by
        ext z
        simp only [mem_inter_iff]
        constructor
        · rintro ⟨hz, -, hlevel⟩
          exact ⟨hz, hlevel⟩
        · rintro ⟨hz, hlevel⟩
          exact ⟨hz, hq.2.1 hz, hlevel⟩
      have hstrict := hq.2.2
      rw [hrewrite] at hstrict
      have hsq : a ^ 2 ≤ a := by
        nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr ha1.le)]
      have hvol : 0 ≤ (volume (inkSpotsSourceBox q)).toReal := ENNReal.toReal_nonneg
      exact le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsq hvol) hstrict))
  by_cases hlarge : (1 / 4) ≤ C₀ * q.radius ^ p *
      parabolicLpNormOn d F (parabolicBox 1 q.radius q.baseTime q.center)
  · have hunitError :=
      hlarge.trans (by
        calc
          C₀ * q.radius ^ p * parabolicLpNormOn d F
              (parabolicBox 1 q.radius q.baseTime q.center) ≤
              C₀ * 1 * parabolicLpNormOn d F
                (parabolicBox 1 q.radius q.baseTime q.center) := by gcongr
          _ = C₀ * parabolicLpNormOn d F
              (parabolicBox 1 q.radius q.baseTime q.center) := by ring
          _ ≤ max C₀ Cfp * parabolicLpNormOn d F
              (parabolicBox 1 q.radius q.baseTime q.center) := mul_le_mul_of_nonneg_right (le_max_of_le_left le_rfl)
              hsourceNormNonneg
          _ ≤ max C₀ Cfp * parabolicLpNormOn d F
              (parabolicBox 1 1 0 0) := by gcongr)
    have huzero := hnonneg z hz.2
    exact (min_le_left _ _).trans (by linarith)
  · have hsmall := lt_of_not_ge hlarge
    have hseedPointwise : ∀ v ∈ velocityClosedCube q.center (q.radius / 2),
        (1 / 4) < u (q.baseTime + q.radius ^ 2, v) := by
      intro v hv
      have hcapPoint := hcap v hv
      dsimp [p] at hsmall
      linarith
    obtain ⟨lower, upper, htLower, htUpper, hwidth, hbase, htarget, hrect⟩ :=
      exists_inkSpotsQ3_forward_corridor d eta zeta kappa q z heta0 heta1 hzeta0
        hzeta1 (by rfl) hR hq.2.1 hz
    let t0 : ℝ := q.baseTime + q.radius ^ 2
    let tau : ℝ := z.1 - t0
    let V := parabolicAffine t0 q.center 1 ⁻¹' U
    have hclosedV : parabolicClosedRectangle tau lower upper ⊆ V := by
      intro y hy
      change parabolicAffine t0 q.center 1 y ∈ U
      apply hunit
      apply hrect
      exact ⟨y, by simpa [tau, t0] using hy, rfl⟩
    have hmapU : MapsTo (parabolicAffine t0 q.center 1) V U := fun _ hy => hy
    have hV := hU.preimage (contDiff_parabolicAffine t0 q.center 1).continuous
    have htau0 : 0 < tau := by
      dsimp [tau, t0]
      nlinarith [htLower]
    have hmapOpen : MapsTo (parabolicAffine t0 q.center 1)
        (parabolicRectangle tau lower upper) (parabolicBox 1 1 0 0) := by
      apply mapsTo_openRectangle_of_closedRectangle htau0
      intro y hy
      simpa only [tau, t0] using hrect hy
    have hforward := hprop q.radius (pullbackCoefficient B t0 q.center 1)
      (0 : PDE.Vec d) lower upper tau V (pullbackScalar F t0 q.center 1)
      (pullbackScalar u t0 q.center 1) (1 / 2) (1 / 4) tau (z.2 - q.center)
      hR hRle htLower
      htUpper hwidth hbase hV hclosedV
      (hB.pullback hmapU) (ContDiffOn.pullbackScalar hu hmapU)
      (hF.comp (contDiff_parabolicAffine t0 q.center 1).continuous.continuousOn hmapU)
      (hnonneg.pullbackScalar hmapOpen) (hlower.pullback hmapOpen)
      (hupper.pullback hmapOpen) (hFnonneg.pullbackScalar hmapOpen) (by
        simpa only [pullbackScalar, Function.comp_def, one_pow, one_mul, mul_neg] using
          IsParabolicSupersolutionOn.pullback
            (isOpen_parabolicBox 1 1 0 0) (hu.mono (fun x hx => hunit
              (parabolicBox_subset_closed hx))) hsuper hmapOpen)
      (by norm_num) (by norm_num) (by norm_num) (by
        intro v _ hv
        have hpoint := (hseedPointwise (q.center + 1 • v) (by
          intro i
          simpa [one_smul, div_eq_mul_inv, mul_comm] using (hv i).le)).le
        simpa [pullbackScalar, Function.comp_def, parabolicAffine, t0] using hpoint)
      htLower (by rfl) htarget
    have hforwardNorm : parabolicLpNormOn d (pullbackScalar F t0 q.center 1)
        (parabolicRectangle tau lower upper) ≤
        parabolicLpNormOn d F (parabolicBox 1 1 0 0) := by
      rw [show pullbackScalar F t0 q.center 1 =
          fun y ↦ 1 ^ 2 * F (parabolicAffine t0 q.center 1 y) by
            funext y; simp [pullbackScalar]]
      rw [parabolicLpNormOn_pullback t0 q.center (by norm_num : (0 : ℝ) < 1)]
      simp only [Real.one_rpow, one_mul]
      apply parabolicLpNormOn_mono_of_continuousOn hF hunit
        (isCompact_parabolicClosedBox 1 1 0 0)
      · exact parabolicBox_subset_closed
      · rintro y ⟨x, hx, rfl⟩
        exact hmapOpen hx
    have hforwardNormNonneg : 0 ≤ parabolicLpNormOn d
        (pullbackScalar F t0 q.center 1) (parabolicRectangle tau lower upper) :=
      ENNReal.toReal_nonneg
    have hforwardErrorBound := by
      calc
        Cfp * q.radius ^ p * parabolicLpNormOn d (pullbackScalar F t0 q.center 1)
            (parabolicRectangle tau lower upper) ≤
            Cfp * 1 * parabolicLpNormOn d (pullbackScalar F t0 q.center 1)
              (parabolicRectangle tau lower upper) := by gcongr
        _ = Cfp * parabolicLpNormOn d (pullbackScalar F t0 q.center 1)
            (parabolicRectangle tau lower upper) := by ring
        _ ≤ Cfp * parabolicLpNormOn d F (parabolicBox 1 1 0 0) := by gcongr
        _ ≤ max C₀ Cfp * parabolicLpNormOn d F
            (parabolicBox 1 1 0 0) := by
          exact mul_le_mul_of_nonneg_right (le_max_of_le_right le_rfl)
            hunitNormNonneg
    have hmain : delta * (1 / 2 : ℝ) ^ m * (1 / 4) <
        u z + Cfp * q.radius ^ p *
          parabolicLpNormOn d (pullbackScalar F t0 q.center 1)
            (parabolicRectangle tau lower upper) := by
      dsimp [p]
      simpa [pullbackScalar, Function.comp_def, parabolicAffine, tau, t0] using hforward
    exact (min_le_right _ _).trans
      (hmain.le.trans (by simpa [add_comm] using
        (add_le_add_left hforwardErrorBound (u z))))

open MeasureTheory Set

/-- A selected forward crossing propagates a source-aware near-one density cap
to the terminal half-cube, with its sole source error measured on the unit
box. -/
theorem exists_selected_inkSpots_source_density_cap
    d (hd : 0 < d) lam (hlam : 0 < lam) Lam
    (hlamLam : lam ≤ Lam) a eta c C₀
    (ha0 : 0 < a) (ha1 : a < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1) (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hseed : SourceDensityToPoint d lam Lam (a ^ 2) (1 / 2) C₀) :
    ∃ h C, 0 < h ∧ 0 ≤ C ∧
      ∀ U B
        F u,
        IsOpen U →
        parabolicClosedBox 1 1 0 0 ⊆ U →
        IsContinuousCoefficientOn B U →
        ContDiffOn Real 2 u U →
        ContinuousOn F U →
        IsNonnegativeOn u (parabolicBox 1 1 0 0) →
        IsNonnegativeOn F (parabolicBox 1 1 0 0) →
        HasLowerEllipticityOn lam B (parabolicBox 1 1 0 0) →
        HasUpperEllipticityOn Lam B (parabolicBox 1 1 0 0) →
        IsParabolicSupersolutionOn B (fun z ↦ -F z) u
          (parabolicBox 1 1 0 0) →
        ∀ q w,
          inkSpotsStrictDense
            (inkSpotsUnitBox d ∩ {z | 1 ≤ u z}) a q →
          (1 + c, w) ∈ inkSpotsQ2 eta q →
          ∀ v ∈ velocityClosedCube 0 (1 / 2),
            h ≤ u (1, v) + C * parabolicLpNormOn d F
              (parabolicBox 1 1 0 0) := by
  let alpha : ℝ := (1 + a) ^ (-(1 / ((d : ℝ) + 2)))
  let R0 : ℝ := Real.sqrt (eta * c / 4)
  let kappa : ℝ := (1 - alpha ^ 2) * R0 ^ 2
  have halpha0 : 0 < alpha := Real.rpow_pos_of_pos (by linarith) _
  have halpha1 : alpha < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · linarith
    · exact neg_lt_zero.mpr (one_div_pos.mpr (by positivity))
  have hR0sq : R0 ^ 2 = eta * c / 4 := by rw [Real.sq_sqrt (by positivity)]
  have hR0pos : 0 < R0 := Real.sqrt_pos.2 (by positivity)
  let Admissible : Prop := ∃ (U : Set (TimeVelocity d)) (B : CoefficientField d)
    (F u : TimeVelocity d → Real),
    IsOpen U ∧ parabolicClosedBox 1 1 0 0 ⊆ U ∧
    IsContinuousCoefficientOn B U ∧ ContDiffOn Real 2 u U ∧ ContinuousOn F U ∧
    IsNonnegativeOn u (parabolicBox 1 1 0 0) ∧
    IsNonnegativeOn F (parabolicBox 1 1 0 0) ∧
    HasLowerEllipticityOn lam B (parabolicBox 1 1 0 0) ∧
    HasUpperEllipticityOn Lam B (parabolicBox 1 1 0 0) ∧
    IsParabolicSupersolutionOn B (-F ·) u
      (parabolicBox 1 1 0 0) ∧
    ∃ (q : InkSpotsBox d) (w : PDE.Vec d),
      inkSpotsStrictDense (inkSpotsUnitBox d ∩ {z | 1 ≤ u z}) a q ∧
      (1 + c, w) ∈ inkSpotsQ2 eta q
  by_cases hnone : ¬ Admissible
  · refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
    intro U B F u hU hunit hB hu hF hnonneg hFnonneg hlower hupper hsuper q w hq
      hcross v hv
    exact False.elim (hnone ⟨U, B, F, u, hU, hunit, hB, hu, hF, hnonneg,
      hFnonneg, hlower, hupper, hsuper, q, w, hq, hcross⟩)
  obtain ⟨U0, B0, F0, u0, hU0, hunit0, hB0, hu0, hF0, hnonneg0, hFnonneg0,
    hlower0, hupper0, hsuper0, q0, w0, hq0, hcross0⟩ := not_not.mp hnone
  have hterminal0 := by
    have htop : (q0.baseTime + q0.radius ^ 2, q0.center) ∈
        parabolicClosedBox 1 q0.radius q0.baseTime q0.center := by simp [hq0.1.le]
    have htopUnit := (inkSpots_closedSourceBox_subset_closedUnitBox d q0 hq0.1 hq0.2.1) htop
    rw [mem_parabolicClosedBox_iff] at htopUnit
    norm_num at htopUnit
    exact htopUnit.2.1
  have hcrossUpper0 : 1 + c < q0.baseTime + q0.radius ^ 2 +
      4 * q0.radius ^ 2 / eta := by
    exact (mem_inkSpotsQ2_iff.mp hcross0).2.1
  have hR0ltSq : R0 ^ 2 < q0.radius ^ 2 := by
    rw [hR0sq]
    have hspan : c < 4 * q0.radius ^ 2 / eta := by linarith
    rw [lt_div_iff₀ heta0] at hspan
    nlinarith
  have hR0sqLtOne : R0 ^ 2 < 1 := by
    have hq0Rle := inkSpots_radius_le_one hq0.1 hq0.2.1
    have hq0sq : q0.radius ^ 2 ≤ 1 := by
      simpa using (sq_le_sq₀ hq0.1.le (by norm_num : (0 : ℝ) ≤ 1)).2 hq0Rle
    exact hR0ltSq.trans_le hq0sq
  have hkappa0 : 0 < kappa := by
    dsimp [kappa]
    exact mul_pos (by nlinarith [sq_pos_of_pos halpha0]) (sq_pos_of_pos hR0pos)
  have hkappa1 : kappa ≤ 1 := by
    dsimp [kappa]
    have hfactor : 0 < 1 - alpha ^ 2 := by nlinarith [sq_pos_of_pos halpha0]
    have hfactorOne : 1 - alpha ^ 2 < 1 := by nlinarith [sq_nonneg alpha]
    nlinarith
  obtain ⟨deltaS, hdeltaS, mS, hmS, CfpS, hCfpS, hprop⟩ :=
    exists_forward_propagation_source_constants d hd lam Lam kappa
      hlam hlamLam hkappa0 hkappa1
  refine ⟨min (1 / 4) (deltaS * (alpha / 2) ^ mS * (1 / 4)),
    max C₀ CfpS, ?_, le_max_of_le_left hC₀, ?_⟩
  · positivity
  intro U B F u hU hunit hB hu hF hnonneg hFnonneg hlower hupper hsuper q w hq
    hcross v hv
  have hR := hq.1
  have hRone := inkSpots_radius_le_one hR hq.2.1
  have hRle : q.radius ≤ 2 := hRone.trans (by norm_num)
  have hshrink :=
    inkSpotsStrictDense_shrunkSourceBox d _ a alpha q ha0 ha1 rfl hq
  have hshrinkR := hshrink.1
  have hshrinkRone :=
    inkSpots_radius_le_one hshrinkR hshrink.2.1
  have hshrinkNorm := by
    apply parabolicLpNormOn_mono_of_continuousOn hF hunit
      (isCompact_parabolicClosedBox 1 1 0 0)
    · exact parabolicBox_subset_closed
    · simpa [inkSpotsSourceBox, inkSpotsUnitBox] using hshrink.2.1
  let p : ℝ := d / ((d : ℝ) + 1)
  have hp0 : 0 ≤ p := by positivity
  have hshrinkRpow :=
    Real.rpow_le_one hshrinkR.le hshrinkRone hp0
  have hshrinkNormNonneg : 0 ≤ parabolicLpNormOn d F
      (parabolicBox 1 (inkSpotsShrunkSourceBox alpha q).radius
        (inkSpotsShrunkSourceBox alpha q).baseTime
        (inkSpotsShrunkSourceBox alpha q).center) := ENNReal.toReal_nonneg
  have hunitNormNonneg : 0 ≤ parabolicLpNormOn d F
      (parabolicBox 1 1 0 0) := ENNReal.toReal_nonneg
  have hseedErrorBound := by
    calc
      C₀ * (inkSpotsShrunkSourceBox alpha q).radius ^ p * parabolicLpNormOn d F
          (parabolicBox 1 (inkSpotsShrunkSourceBox alpha q).radius
            (inkSpotsShrunkSourceBox alpha q).baseTime
            (inkSpotsShrunkSourceBox alpha q).center) ≤
          C₀ * 1 * parabolicLpNormOn d F
            (parabolicBox 1 (inkSpotsShrunkSourceBox alpha q).radius
              (inkSpotsShrunkSourceBox alpha q).baseTime
              (inkSpotsShrunkSourceBox alpha q).center) := by gcongr
      _ = C₀ * parabolicLpNormOn d F
          (parabolicBox 1 (inkSpotsShrunkSourceBox alpha q).radius
            (inkSpotsShrunkSourceBox alpha q).baseTime
            (inkSpotsShrunkSourceBox alpha q).center) := by ring
      _ ≤ max C₀ CfpS * parabolicLpNormOn d F
          (parabolicBox 1 (inkSpotsShrunkSourceBox alpha q).radius
            (inkSpotsShrunkSourceBox alpha q).baseTime
            (inkSpotsShrunkSourceBox alpha q).center) := by
        exact mul_le_mul_of_nonneg_right (le_max_of_le_left le_rfl)
          hshrinkNormNonneg
      _ ≤ max C₀ CfpS * parabolicLpNormOn d F
          (parabolicBox 1 1 0 0) := by gcongr
  have hcap := hseed.scaled hshrinkR (by norm_num : (0 : ℝ) < 1) U B F u hU
    ((inkSpots_closedSourceBox_subset_closedUnitBox d (inkSpotsShrunkSourceBox alpha q)
      hshrinkR hshrink.2.1).trans hunit) hB hu hF
    (by simpa [inkSpotsSourceBox] using hnonneg.mono hshrink.2.1)
    (by simpa [inkSpotsSourceBox] using hFnonneg.mono hshrink.2.1)
    (by simpa [inkSpotsSourceBox] using hlower.mono hshrink.2.1)
    (by simpa [inkSpotsSourceBox] using hupper.mono hshrink.2.1)
    (by simpa [inkSpotsSourceBox] using hsuper.mono hshrink.2.1)
    (by
      have hrewrite : inkSpotsSourceBox (inkSpotsShrunkSourceBox alpha q) ∩
          (inkSpotsUnitBox d ∩ {z | 1 ≤ u z}) =
          inkSpotsSourceBox (inkSpotsShrunkSourceBox alpha q) ∩ {z | 1 ≤ u z} := by
        ext z
        simp only [mem_inter_iff]
        constructor
        · rintro ⟨hz, -, hlevel⟩
          exact ⟨hz, hlevel⟩
        · rintro ⟨hz, hlevel⟩
          exact ⟨hz, hshrink.2.1 hz, hlevel⟩
      have hstrict := hshrink.2.2
      rw [hrewrite] at hstrict
      exact hstrict.le)
  by_cases hlarge : (1 / 4) ≤ C₀ *
      (inkSpotsShrunkSourceBox alpha q).radius ^ p * parabolicLpNormOn d F
        (parabolicBox 1 (inkSpotsShrunkSourceBox alpha q).radius
          (inkSpotsShrunkSourceBox alpha q).baseTime
          (inkSpotsShrunkSourceBox alpha q).center)
  · have hunitError :=
      hlarge.trans hseedErrorBound
    have htargetClosed : (1, v) ∈ closure (parabolicBox 1 1 0 0) := by
      rw [closure_parabolicBox_of_pos (by norm_num) (by norm_num)]
      rw [mem_parabolicClosedBox_iff]
      exact ⟨by norm_num, by norm_num, fun i => (hv i).trans (by norm_num)⟩
    have hmaps : MapsTo u (parabolicBox 1 1 0 0) (Ici 0) := by
      intro y hy
      exact hnonneg y hy
    have huvImage :=
      ((contDiffAt_of_contDiffOn_of_isOpen hU hu (by
        apply hunit
        rw [← closure_parabolicBox_of_pos (by norm_num) (by norm_num)]
        exact htargetClosed)).continuousAt).continuousWithinAt.mem_closure htargetClosed hmaps
    have huv := by
      simpa using huvImage
    exact (min_le_left _ _).trans (by linarith)
  · have hsmall :=
      lt_of_not_ge hlarge
    have hseedPointwise : ∀ x ∈ velocityClosedCube q.center
        ((inkSpotsShrunkSourceBox alpha q).radius / 2),
        (1 / 4) < u
          ((inkSpotsShrunkSourceBox alpha q).baseTime +
            (inkSpotsShrunkSourceBox alpha q).radius ^ 2, x) := by
      intro x hx
      have hcapPoint := hcap x hx
      linarith
    obtain ⟨htLower, htUpper, hwidth, hbase, htarget, hrect⟩ :=
      selected_inkSpots_forward_corridor d a eta c alpha R0 kappa q v w ha0 ha1
        heta0 heta1 hc rfl hR0sq hR0pos rfl hR hq.2.1 hv hcross
    let t0 : ℝ := q.baseTime + alpha ^ 2 * q.radius ^ 2
    let tau : ℝ := 1 - t0
    let V := parabolicAffine t0 0 1 ⁻¹' U
    have hmapU : MapsTo (parabolicAffine t0 0 1) V U := fun _ hy => hy
    have hV := hU.preimage (contDiff_parabolicAffine t0 0 1).continuous
    have htau0 : 0 < tau := by
      dsimp [tau, t0]
      nlinarith [htLower]
    have hmapOpen : MapsTo (parabolicAffine t0 (0 : PDE.Vec d) 1)
        (parabolicRectangle tau (fun _ => (-1)) (fun _ => (1 : ℝ)))
        (parabolicBox 1 1 0 0) := by
      apply mapsTo_openRectangle_of_closedRectangle htau0
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hrect (by simpa using hx)
    have halphaHalf : 0 < alpha / 2 := by positivity
    have halphaHalfOne : alpha / 2 ≤ 1 := by linarith
    have hforward := hprop q.radius (pullbackCoefficient B t0 0 1) q.center
      (fun _ => (-1)) (fun _ => 1) tau V (pullbackScalar F t0 0 1)
      (pullbackScalar u t0 0 1) (alpha / 2) (1 / 4) tau v hR hRle
      (by simpa using htLower) (by simpa [tau, t0] using htUpper)
      hwidth hbase hV (by
        intro y hy
        apply hunit
        apply hrect
        exact hy) (hB.pullback hmapU) (ContDiffOn.pullbackScalar hu hmapU)
      (hF.comp (contDiff_parabolicAffine t0 0 1).continuous.continuousOn hmapU)
      (hnonneg.pullbackScalar hmapOpen) (hlower.pullback hmapOpen)
      (hupper.pullback hmapOpen) (hFnonneg.pullbackScalar hmapOpen) (by
        simpa using
          IsParabolicSupersolutionOn.pullback
            (isOpen_parabolicBox 1 1 0 0) (hu.mono (fun x hx => hunit
              (parabolicBox_subset_closed hx))) hsuper hmapOpen)
      halphaHalf halphaHalfOne (by norm_num) (by
        intro x _ hx
        have hpoint := (hseedPointwise x (by
          intro i
          have hrad : alpha / 2 * q.radius =
              (inkSpotsShrunkSourceBox alpha q).radius / 2 := by
            simp [inkSpotsShrunkSourceBox]
            ring
          rw [← hrad]
          exact (hx i).le)).le
        simpa [inkSpotsShrunkSourceBox, mul_pow, pullbackScalar,
          Function.comp_def, parabolicAffine, t0] using hpoint)
      (by simpa using htLower) (by rfl) htarget
    have hforwardNorm : parabolicLpNormOn d (pullbackScalar F t0 0 1)
        (parabolicRectangle tau (fun _ => (-1)) (fun _ => 1)) ≤
        parabolicLpNormOn d F (parabolicBox 1 1 0 0) := by
      rw [show pullbackScalar F t0 0 1 =
          fun y ↦ 1 ^ 2 * F (parabolicAffine t0 0 1 y) by
            funext y; simp]
      rw [parabolicLpNormOn_pullback t0 0 (by norm_num : (0 : ℝ) < 1)]
      simp
      apply parabolicLpNormOn_mono_of_continuousOn hF hunit
        (isCompact_parabolicClosedBox 1 1 0 0)
      · exact parabolicBox_subset_closed
      · rintro y ⟨x, hx, rfl⟩
        exact hmapOpen hx
    have hRpow := Real.rpow_le_one hR.le hRone hp0
    have hforwardNormNonneg : 0 ≤ parabolicLpNormOn d (pullbackScalar F t0 0 1)
        (parabolicRectangle tau (fun _ => (-1)) (fun _ => 1)) :=
      ENNReal.toReal_nonneg
    have hforwardErrorBound := by
      calc
        CfpS * q.radius ^ p * parabolicLpNormOn d (pullbackScalar F t0 0 1)
            (parabolicRectangle tau (fun _ => (-1)) (fun _ => 1)) ≤
            CfpS * 1 * parabolicLpNormOn d (pullbackScalar F t0 0 1)
              (parabolicRectangle tau (fun _ => (-1)) (fun _ => 1)) := by
          gcongr
        _ = CfpS * parabolicLpNormOn d (pullbackScalar F t0 0 1)
            (parabolicRectangle tau (fun _ => (-1)) (fun _ => 1)) := by
          ring
        _ ≤ CfpS * parabolicLpNormOn d F (parabolicBox 1 1 0 0) := by gcongr
        _ ≤ max C₀ CfpS * parabolicLpNormOn d F
            (parabolicBox 1 1 0 0) := by
          exact mul_le_mul_of_nonneg_right (le_max_of_le_right le_rfl)
            hunitNormNonneg
    have hmain : deltaS * (alpha / 2) ^ mS * (1 / 4) <
        u (1, v) + CfpS * q.radius ^ p *
          parabolicLpNormOn d (pullbackScalar F t0 0 1)
            (parabolicRectangle tau (fun _ => (-1)) (fun _ => 1)) := by simpa [pullbackScalar, Function.comp_def, parabolicAffine, tau, t0] using hforward
    exact (min_le_right _ _).trans
      (hmain.le.trans (by gcongr))

end HypoellipticAleksandrov.Parabolic
