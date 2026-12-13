module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import PDEFoundation.Sobolev.WeakDerivative

/-!
# Affine transport of weak first derivatives

Translation is exact: precomposing values and gradients by `x ↦ x - z`
transports a weak derivative from `U` to `z + U`.
-/

@[expose] public noncomputable section

open scoped Pointwise

namespace PDE

namespace HasWeakPartialDerivOn

section
variable {d : ℕ} {U : Set (Vec d)} {i : Fin d} {u gi : Vec d → ℝ}
  (h : HasWeakPartialDerivOn U i u gi)
include h

/-- Translate a weak partial derivative from `U` to `z + U`. -/
theorem translate
    (z : Vec d) :
    HasWeakPartialDerivOn (translateSet z U) i
      (fun x => u (x - z)) (fun x => gi (x - z)) := by
  intro φ hφSmooth hφCompact hφSubset
  let V := translateSet z U
  let ψ := fun x => φ (x + z)
  have hWeak := h ψ (by fun_prop) (hφCompact.comp_homeomorph (Homeomorph.addRight z)) (by
    intro x hx
    have hxV := hφSubset (by
      rw [show ψ = φ ∘ Homeomorph.addRight z by rfl,
        tsupport_comp_eq_preimage] at hx
      exact hx)
    simpa [V, mem_translateSet_iff_sub_mem, sub_eq_add_neg,
      add_assoc] using hxV)
  have hMain :
      ∫ x in U, u x * (fderiv ℝ φ (x + z)) (basisVec i)
          ∂MeasureTheory.volume =
        -∫ x in U, gi x * φ (x + z) ∂MeasureTheory.volume := by
    have hfun :
        (fun x => u x * (fderiv ℝ φ (x + z)) (basisVec i)) =
          fun x => u x * (fderiv ℝ ψ x) (basisVec i) := by
      funext x
      simp [ψ, fderiv_comp_add_right (𝕜 := ℝ) (f := φ) (x := x) z]
    calc
      ∫ x in U, u x * (fderiv ℝ φ (x + z)) (basisVec i)
          ∂MeasureTheory.volume =
          ∫ x in U, u x * (fderiv ℝ ψ x) (basisVec i)
            ∂MeasureTheory.volume := by
              rw [hfun]
      _ = -∫ x in U, gi x * ψ x ∂MeasureTheory.volume := hWeak
      _ = -∫ x in U, gi x * φ (x + z)
          ∂MeasureTheory.volume := rfl
  have hChangeLeft :
      ∫ x in V, u (x - z) * (fderiv ℝ φ x) (basisVec i)
          ∂MeasureTheory.volume =
        ∫ x in U, u x * (fderiv ℝ φ (x + z)) (basisVec i)
          ∂MeasureTheory.volume := by
    symm
    simpa using
      setIntegral_comp_addRight_translateSet z U
        (fun x => u (x - z) * (fderiv ℝ φ x) (basisVec i))
  have hChangeRight := by
    simpa using
      setIntegral_comp_addRight_translateSet z U
        (fun x => gi (x - z) * φ x)
  calc
    ∫ x in V, u (x - z) * (fderiv ℝ φ x) (basisVec i)
        ∂MeasureTheory.volume =
        ∫ x in U, u x * (fderiv ℝ φ (x + z)) (basisVec i)
          ∂MeasureTheory.volume := hChangeLeft
    _ = -∫ x in U, gi x * φ (x + z)
        ∂MeasureTheory.volume := hMain
    _ = -∫ x in V, gi (x - z) * φ x
        ∂MeasureTheory.volume := by rw [hChangeRight]

/-- Push a weak partial derivative to `a • U` by the amplitude-normalized
dilation

`v(x) = a * u(a⁻¹ • x)`, `Dᵢv(x) = gi(a⁻¹ • x)`.

The positivity hypothesis fixes the geometric orientation and every
change-of-variables factor. -/
theorem dilate_of_pos
    {a} (ha : 0 < a) :
    HasWeakPartialDerivOn (a • U) i
      (fun x => a * u (a⁻¹ • x))
      (fun x => gi (a⁻¹ • x)) := by
  intro φ hφSmooth hφCompact hφSubset
  let V := a • U
  let T : Vec d → Vec d := fun x => a⁻¹ • x
  have haNe := ha.ne'
  let ψ := fun y => φ (a • y)
  have hWeak := h ψ (by fun_prop) (hφCompact.comp_homeomorph (Homeomorph.smulOfNeZero a haNe)) (by
    intro y hy
    have hyV := hφSubset (by
      rw [show ψ = φ ∘ Homeomorph.smulOfNeZero a haNe by rfl,
        tsupport_comp_eq_preimage] at hy
      exact hy)
    simpa [V, haNe] using hyV)
  have hDerivψ :
      ∀ y : Vec d,
        (fderiv ℝ ψ y) (basisVec i) =
          a * (fderiv ℝ φ (a • y)) (basisVec i) := by
    intro y
    exact congrArg (· (basisVec i)) (fderiv_comp_smul (f := φ) (x := y) a)
  have hWeakScaled := by
    have hfun :
        (fun y => u y * (fderiv ℝ ψ y) (basisVec i)) =
          fun y =>
            a * (u y * (fderiv ℝ φ (a • y)) (basisVec i)) := by
      funext y
      rw [hDerivψ]
      ring
    rw [hfun, MeasureTheory.integral_const_mul] at hWeak
    exact hWeak
  have hChangeLeft :
      ∫ y in U,
          a * (u y * (fderiv ℝ φ (a • y)) (basisVec i))
            ∂MeasureTheory.volume =
        (a ^ d)⁻¹ * ∫ x in V,
          a * u (T x) * (fderiv ℝ φ x) (basisVec i)
            ∂MeasureTheory.volume := by
    simpa only [V, T, smul_smul, inv_mul_cancel₀ haNe, one_smul,
      smul_eq_mul, Module.finrank_fin_fun, mul_assoc] using
      MeasureTheory.Measure.setIntegral_comp_smul_of_pos
        (μ := MeasureTheory.volume)
        (f := fun x =>
          a * u (T x) * (fderiv ℝ φ x) (basisVec i))
        (s := U) ha
  have hChangeRight :
      ∫ y in U, gi y * φ (a • y) ∂MeasureTheory.volume =
        (a ^ d)⁻¹ * ∫ x in V, gi (T x) * φ x
          ∂MeasureTheory.volume := by
    simpa only [V, T, smul_smul, inv_mul_cancel₀ haNe, one_smul,
      smul_eq_mul, Module.finrank_fin_fun] using
      MeasureTheory.Measure.setIntegral_comp_smul_of_pos
        (μ := MeasureTheory.volume)
        (f := fun x => gi (T x) * φ x)
        (s := U) ha
  have hScaleLeft :
      ∫ y in U,
          a * (u y * (fderiv ℝ φ (a • y)) (basisVec i))
            ∂MeasureTheory.volume =
        a * ∫ y in U,
          u y * (fderiv ℝ φ (a • y)) (basisVec i)
            ∂MeasureTheory.volume := by
    rw [MeasureTheory.integral_const_mul]
  calc
    ∫ x in V, a * u (T x) * (fderiv ℝ φ x) (basisVec i)
        ∂MeasureTheory.volume =
        a ^ d * ∫ y in U,
          a * (u y * (fderiv ℝ φ (a • y)) (basisVec i))
            ∂MeasureTheory.volume := by
          have hpow := (pow_pos ha d).ne'
          rw [hChangeLeft]
          field_simp [hpow]
    _ = a ^ d *
        (a * ∫ y in U,
          u y * (fderiv ℝ φ (a • y)) (basisVec i)
            ∂MeasureTheory.volume) := by
          rw [hScaleLeft]
    _ = a ^ d *
        (-∫ y in U, gi y * φ (a • y)
          ∂MeasureTheory.volume) := by
          rw [hWeakScaled]
    _ = -(a ^ d * ∫ y in U, gi y * φ (a • y)
          ∂MeasureTheory.volume) := by
          ring
    _ = -∫ x in V, gi (T x) * φ x
        ∂MeasureTheory.volume := by
          have hpow := (pow_pos ha d).ne'
          rw [hChangeRight]
          field_simp [hpow]

end

end HasWeakPartialDerivOn

end PDE

/-!
# Linear algebra for weak first derivatives

The Bochner integral is not additive on arbitrary non-integrable functions.
Accordingly, the raw addition and subtraction lemmas below explicitly require
local integrability, with respect to the restricted measure, of both value
representatives and both weak-derivative representatives.

Negation and real scalar multiplication need no such hypotheses: the total
Bochner integral commutes with these operations without an integrability
assumption. These raw lemmas are the analytic input for the
representative-level `W^{1,p}` module structure when `1 ≤ p`.
-/

namespace PDE

namespace HasWeakPartialDerivOn

section
variable {d : ℕ} {U : Set (Vec d)} {i : Fin d}

/-- Weak partial differentiation commutes with addition.

The four local-integrability assumptions are needed to apply additivity of the
Bochner integral to the two test-function pairings.
-/
theorem add
    {u v gi hi}
    (hu : HasWeakPartialDerivOn U i u gi)
    (hv : HasWeakPartialDerivOn U i v hi)
    (huLoc : MeasureTheory.LocallyIntegrable u (volumeOn U))
    (hvLoc : MeasureTheory.LocallyIntegrable v (volumeOn U))
    (hgiLoc : MeasureTheory.LocallyIntegrable gi (volumeOn U))
    (hhiLoc : MeasureTheory.LocallyIntegrable hi (volumeOn U)) :
    HasWeakPartialDerivOn U i (u + v) (gi + hi) := by
  intro φ hφSmooth hφCompact hφSupport
  let dφ : Vec d → ℝ :=
    fun x => (fderiv ℝ φ x) (basisVec i)
  have hdφContinuous : Continuous dφ := (hφSmooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφCompact := hφCompact.fderiv_apply (𝕜 := ℝ) (basisVec i)
  have huIntegrable :
      MeasureTheory.Integrable (fun x => u x * dφ x) (volumeOn U) :=
        huLoc.integrable_smul_right_of_hasCompactSupport
          hdφContinuous hdφCompact
  have hvIntegrable :
      MeasureTheory.Integrable (fun x => v x * dφ x) (volumeOn U) :=
        hvLoc.integrable_smul_right_of_hasCompactSupport
          hdφContinuous hdφCompact
  have hgiIntegrable :
      MeasureTheory.Integrable (fun x => gi x * φ x) (volumeOn U) :=
        hgiLoc.integrable_smul_right_of_hasCompactSupport
          hφSmooth.continuous hφCompact
  have hhiIntegrable :
      MeasureTheory.Integrable (fun x => hi x * φ x) (volumeOn U) :=
        hhiLoc.integrable_smul_right_of_hasCompactSupport
          hφSmooth.continuous hφCompact
  have huWeak := hu φ hφSmooth hφCompact hφSupport
  have hvWeak := hv φ hφSmooth hφCompact hφSupport
  change
    (∫ x, u x * dφ x ∂(volumeOn U)) =
      -(∫ x, gi x * φ x ∂(volumeOn U)) at huWeak
  change
    (∫ x, v x * dφ x ∂(volumeOn U)) =
      -(∫ x, hi x * φ x ∂(volumeOn U)) at hvWeak
  calc
    (∫ x, (u + v) x * dφ x ∂(volumeOn U)) =
        ∫ x, u x * dφ x + v x * dφ x ∂(volumeOn U) := by
          apply MeasureTheory.integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            simp only [Pi.add_apply, add_mul]
    _ = (∫ x, u x * dφ x ∂(volumeOn U)) +
          ∫ x, v x * dφ x ∂(volumeOn U) := by
            rw [MeasureTheory.integral_add huIntegrable hvIntegrable]
    _ = (-(∫ x, gi x * φ x ∂(volumeOn U))) +
          (-(∫ x, hi x * φ x ∂(volumeOn U))) := by
            rw [huWeak, hvWeak]
    _ = -((∫ x, gi x * φ x ∂(volumeOn U)) +
          ∫ x, hi x * φ x ∂(volumeOn U)) :=
      (neg_add _ _).symm
    _ = -(∫ x, gi x * φ x + hi x * φ x ∂(volumeOn U)) := by
          rw [MeasureTheory.integral_add hgiIntegrable hhiIntegrable]
    _ = -(∫ x, (gi + hi) x * φ x ∂(volumeOn U)) := by
          congr 1
          apply MeasureTheory.integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            simp only [Pi.add_apply, add_mul]

section
variable {u gi : Vec d → ℝ} (h : HasWeakPartialDerivOn U i u gi)
include h

/-- Weak partial differentiation commutes with real scalar multiplication. -/
theorem smul (c : ℝ) :
    HasWeakPartialDerivOn U i (c • u) (c • gi) := by
  intro φ hφSmooth hφCompact hφSupport
  let dφ :=
    fun x => (fderiv ℝ φ x) (basisVec i)
  have hWeak := h φ hφSmooth hφCompact hφSupport
  change
    (∫ x, u x * dφ x ∂volumeOn U) =
      _ at hWeak
  calc
    (∫ x, (c • u) x * dφ x ∂volumeOn U) =
        ∫ x, c * (u x * dφ x) ∂volumeOn U := by
          apply MeasureTheory.integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    _ = c * ∫ x, u x * dφ x ∂volumeOn U := by
          rw [MeasureTheory.integral_const_mul]
    _ = c * (-(∫ x, gi x * φ x ∂volumeOn U)) := by
          rw [hWeak]
    _ = -(c * ∫ x, gi x * φ x ∂volumeOn U) := by
          simp
    _ = -(∫ x, c * (gi x * φ x) ∂volumeOn U) := by
          rw [MeasureTheory.integral_const_mul]
    _ = -(∫ x, (c • gi) x * φ x ∂volumeOn U) := by
          congr 1
          apply MeasureTheory.integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Weak partial differentiation commutes with negation. -/
theorem neg :
    HasWeakPartialDerivOn U i (-u) (-gi) := by
  change HasWeakPartialDerivOn U i
    (-u ·) (-gi ·)
  have hs := h.smul (-1)
  change HasWeakPartialDerivOn U i
    ((-1) * u ·) ((-1) * gi ·) at hs
  simpa using hs

end

/-- Weak partial differentiation commutes with subtraction.

As for addition, local integrability of both values and both weak partial
representatives is essential.
-/
theorem sub
    {u v gi hi}
    (hu : HasWeakPartialDerivOn U i u gi)
    (hv : HasWeakPartialDerivOn U i v hi)
    (huLoc : MeasureTheory.LocallyIntegrable u (volumeOn U))
    (hvLoc : MeasureTheory.LocallyIntegrable v (volumeOn U))
    (hgiLoc : MeasureTheory.LocallyIntegrable gi (volumeOn U))
    (hhiLoc : MeasureTheory.LocallyIntegrable hi (volumeOn U)) :
    HasWeakPartialDerivOn U i (u - v) (gi - hi) := hu.add hv.neg huLoc hvLoc.neg hgiLoc hhiLoc.neg

end

end HasWeakPartialDerivOn

namespace HasWeakGradientOn

/-- Weak gradients commute with subtraction under the local-integrability
hypotheses needed coordinatewise by the raw Bochner identities. -/
theorem sub {d : ℕ} {U : Set (Vec d)}
    {u v : Vec d → ℝ} {Du Dv}
    (hu : HasWeakGradientOn U u Du)
    (hv : HasWeakGradientOn U v Dv)
    (huLoc : MeasureTheory.LocallyIntegrable u (volumeOn U))
    (hvLoc : MeasureTheory.LocallyIntegrable v (volumeOn U))
    (hDuLoc : ∀ i, MeasureTheory.LocallyIntegrable
      (fun x => Du x i) (volumeOn U))
    (hDvLoc : ∀ i, MeasureTheory.LocallyIntegrable
      (fun x => Dv x i) (volumeOn U)) :
    HasWeakGradientOn U (u - v) (Du - Dv) := by
  intro i
  simpa only [Pi.sub_apply] using!
    (hu i).sub (hv i) huLoc hvLoc (hDuLoc i) (hDvLoc i)

end HasWeakGradientOn

end PDE

/-!
# Products of weakly differentiable functions with smooth multipliers

This file proves the raw distributional product rule for multiplication by a
smooth scalar function. The multiplier need not have compact support or be
globally bounded: the compact support of each test function localizes every
Bochner integral.

The value and weak-derivative representatives are assumed locally integrable.
These hypotheses are analytically substantive because additivity of the
Bochner integral is not available for arbitrary non-integrable functions.

## Main results

- `HasWeakPartialDerivOn.mul_contDiff`: coordinate product rule.
- `HasWeakGradientOn.mul_contDiff`: vector-valued weak-gradient product rule.
-/

namespace PDE

namespace HasWeakPartialDerivOn

/-- Multiplication by a smooth scalar function obeys the weak product rule.

Only local integrability of the value and weak-partial representatives is
needed. The smooth multiplier may be noncompactly supported and unbounded.
-/
theorem mul_contDiff {d} {U} {i : Fin d}
    {u gi φ}
    (h : HasWeakPartialDerivOn U i u gi)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (huLoc : MeasureTheory.LocallyIntegrable u (volumeOn U))
    (hgiLoc : MeasureTheory.LocallyIntegrable gi (volumeOn U)) :
    HasWeakPartialDerivOn U i
      (fun x => φ x * u x)
      (fun x =>
        φ x * gi x + u x * (fderiv ℝ φ x) (basisVec i)) := by
  intro ψ hψSmooth hψCompact hψSubset
  let μU := volumeOn U
  let ei := basisVec i
  let dφ := fun x => (fderiv ℝ φ x) ei
  let dψ := fun x => (fderiv ℝ ψ x) ei
  let ψφ := fun x => φ x * ψ x
  have hφCont := hφ.continuous
  have hψCont := hψSmooth.continuous
  have hψφSmooth :=
    hφ.mul hψSmooth
  have hψφCompact : HasCompactSupport ψφ := by
    simpa only [ψφ] using! hψCompact.mul_left (f := φ)
  have hdψφCont :
      Continuous (fun x => (fderiv ℝ ψφ x) ei) := by
    simpa only [ei] using
      (hψφSmooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψφCompact := hψφCompact.fderiv_apply (𝕜 := ℝ) ei
  have hψφSubset :=
    (tsupport_mul_subset_right (f := φ) (g := ψ)).trans hψSubset
  have huWeak := by
    simpa only [μU] using
      h ψφ hψφSmooth hψφCompact hψφSubset
  have hψdφCont : Continuous (fun x => ψ x * dφ x) :=
    hψCont.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hψdφCompact := by
    simpa only using! hψCompact.mul_right (f' := dφ)
  have huψdφIntegrable := by
    simpa using
      huLoc.integrable_smul_right_of_hasCompactSupport
        hψdφCont hψdφCompact
  have huDψφIntegrable := by
    simpa only [smul_eq_mul] using
      huLoc.integrable_smul_right_of_hasCompactSupport
        hdψφCont hdψφCompact
  have hgiφψIntegrable :
      MeasureTheory.Integrable
        (fun x => gi x * (φ x * ψ x)) μU := by
    simpa only [smul_eq_mul, mul_assoc] using!
      hgiLoc.integrable_smul_right_of_hasCompactSupport
        (hφCont.mul hψCont) hψφCompact
  have hudφψIntegrable :
      MeasureTheory.Integrable
        (fun x => u x * dφ x * ψ x) μU := by
    simpa only [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
      huLoc.integrable_smul_right_of_hasCompactSupport
        hψdφCont hψdφCompact
  have hproductDeriv :
      ∀ x, (fderiv ℝ ψφ x) ei =
        φ x * dψ x + ψ x * dφ x := by
    intro x
    have hφDiff : DifferentiableAt ℝ φ x :=
      hφ.contDiffAt.differentiableAt (by simp)
    have hψDiff : DifferentiableAt ℝ ψ x :=
      hψSmooth.contDiffAt.differentiableAt (by simp)
    rw [show ψφ = φ * ψ by rfl, fderiv_mul hφDiff hψDiff]
    rfl
  have hleft :
      (∫ x, φ x * u x * dψ x ∂μU) =
        ∫ x, u x * (φ x * dψ x) ∂μU := by
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  have hsplit := by
    calc
      (∫ x, u x * (φ x * dψ x) ∂μU) =
          ∫ x, u x * (fderiv ℝ ψφ x) ei -
            u x * (ψ x * dφ x) ∂μU := by
              apply MeasureTheory.integral_congr_ae
              exact Filter.Eventually.of_forall fun x => by
                change
                  _ =
                    u x * (fderiv ℝ ψφ x) ei -
                      u x * (ψ x * dφ x)
                rw [hproductDeriv]
                ring
      _ = (∫ x, u x * (fderiv ℝ ψφ x) ei ∂μU) -
            ∫ x, u x * (ψ x * dφ x) ∂μU := by
              rw [MeasureTheory.integral_sub
                huDψφIntegrable huψdφIntegrable]
  have hright :
      -(∫ x, gi x * ψφ x ∂μU) -
          ∫ x, u x * (ψ x * dφ x) ∂μU =
        -∫ x, (φ x * gi x + u x * dφ x) * ψ x ∂μU := by
    have hgiTerm :
        (∫ x, gi x * ψφ x ∂μU) =
          ∫ x, gi x * (φ x * ψ x) ∂μU := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [ψφ]
    have huTerm :
        (∫ x, u x * (ψ x * dφ x) ∂μU) =
          ∫ x, u x * dφ x * ψ x ∂μU := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by ring
    have hsum :
        (∫ x, (φ x * gi x + u x * dφ x) * ψ x ∂μU) =
          (∫ x, gi x * (φ x * ψ x) ∂μU) +
            ∫ x, u x * dφ x * ψ x ∂μU := by
      calc
        (∫ x, (φ x * gi x + u x * dφ x) * ψ x ∂μU) =
            ∫ x, gi x * (φ x * ψ x) +
              u x * dφ x * ψ x ∂μU := by
                apply MeasureTheory.integral_congr_ae
                exact Filter.Eventually.of_forall fun x => by ring
        _ = (∫ x, gi x * (φ x * ψ x) ∂μU) +
              ∫ x, u x * dφ x * ψ x ∂μU := by
                rw [MeasureTheory.integral_add
                  hgiφψIntegrable hudφψIntegrable]
    rw [hgiTerm, huTerm, hsum]
    ring
  calc
    (∫ x, φ x * u x * dψ x ∂μU) =
        ∫ x, u x * (φ x * dψ x) ∂μU := hleft
    _ = (∫ x, u x * (fderiv ℝ ψφ x) ei ∂μU) -
          ∫ x, u x * (ψ x * dφ x) ∂μU := hsplit
    _ = -(∫ x, gi x * ψφ x ∂μU) -
          ∫ x, u x * (ψ x * dφ x) ∂μU := by
            rw [huWeak]
    _ = -∫ x, (φ x * gi x + u x * dφ x) * ψ x ∂μU :=
      hright

end HasWeakPartialDerivOn

end PDE
