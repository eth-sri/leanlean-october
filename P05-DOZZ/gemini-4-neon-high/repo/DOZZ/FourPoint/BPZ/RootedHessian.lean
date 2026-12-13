/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WirtingerMoment
public import DOZZ.FourPoint.Fusion.SpatialFunctions
public import DOZZ.Statements.FourPoint.GammaHalfRootKernelZ
public import DOZZ.Statements.FourPoint.GammaHalfRootKernelBar

/-! # The `(1, 1)` entry of the expected second moment field of the degenerate mass -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

private lemma bpzRH_integrable_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : Integrable (fun x => conj (f x)) μ :=
  hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => (RCLike.norm_conj (f x)).le)

private lemma bpzRH_momField2_six {a : ℝ} {w k : ℂ → ℝ} {m : Measure ℂ} {z : ℂ}
    (H : BPZWMData a w k m z) (s : ℝ) :
    ((bpzMomField2 a s 0 w w m z 1 1 : ℝ) : ℂ) =
      ((-s * a * (a - 1) : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 1) : ℝ) : ℂ) *
          ∫ x, ((k x : ℝ) : ℂ) / (x - z) ^ 2 ∂m) +
      ((-2 * s * a ^ 2 : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 1) : ℝ) : ℂ) *
          ∫ x, ((k x : ℝ) : ℂ) / ((‖x - z‖ ^ 2 : ℝ) : ℂ) ∂m) +
      star (((-s * a * (a - 1) : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 1) : ℝ) : ℂ) *
          ∫ x, ((k x : ℝ) : ℂ) / (x - z) ^ 2 ∂m)) +
      ((s * (s + 1) * a ^ 2 : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 2) : ℝ) : ℂ) *
          (∫ x, ((k x : ℝ) : ℂ) / (x - z) ∂m) ^ 2) +
      ((2 * s * (s + 1) * a ^ 2 : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 2) : ℝ) : ℂ) *
          (∫ x, ((k x : ℝ) : ℂ) / (x - z) ∂m) * conj (∫ x, ((k x : ℝ) : ℂ) / (x - z) ∂m)) +
      star (((s * (s + 1) * a ^ 2 : ℝ) : ℂ) * ((((∫ x, k x ∂m) ^ (-s - 2) : ℝ) : ℂ) *
          (∫ x, ((k x : ℝ) : ℂ) / (x - z) ∂m) ^ 2)) := by
  have hd1 : Integrable (fun x => ((k x : ℝ) : ℂ) / (x - z)) m := by
    have h := bpz_integrable_div_root H.hw H.hw0 H.hz (bpzWM_integrable_w1 H)
    simp only [bpzWM_normSq_eq H] at h
    exact h.neg.congr (Eventually.of_forall fun x => by
      simp only [Pi.neg_apply]; rw [← neg_sub x z, div_neg, neg_neg])
  have hd1c : Integrable (fun x => ((k x : ℝ) : ℂ) / conj (x - z)) m :=
    (bpzRH_integrable_conj hd1).congr (Eventually.of_forall fun x => by simp [map_div₀, Complex.conj_ofReal])
  have hd2 : Integrable (fun x => ((k x : ℝ) : ℂ) / (x - z) ^ 2) m := by
    have h := bpz_integrable_div_root_sq H.hw H.hw0 H.hz (bpzWM_integrable_w2 H)
    simp only [bpzWM_normSq_eq H] at h
    exact h.congr (Eventually.of_forall fun x => by dsimp only; rw [← neg_sub x z, neg_sq])
  have hd2c : Integrable (fun x => ((k x : ℝ) : ℂ) / conj (x - z) ^ 2) m :=
    (bpzRH_integrable_conj hd2).congr (Eventually.of_forall fun x => by simp [map_div₀, Complex.conj_ofReal])
  have hmix : Integrable (fun x => ((k x : ℝ) : ℂ) / ((‖x - z‖ ^ 2 : ℝ) : ℂ)) m :=
    hd2.mono
      ((Complex.measurable_ofReal.comp (bpzWM_measurable_k H)).div
        (Complex.measurable_ofReal.comp ((measurable_id.sub_const z).norm.pow_const 2))).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simp [norm_div, norm_pow, Real.norm_of_nonneg (sq_nonneg _)])
  have hI1 := bpz_integrable_softDeriv_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w1 H)
  have hI2 := bpz_integrable_softDeriv2_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w2 H)
  have hD : ((bpzSoftMassDeriv a 0 w m z 1 : ℝ) : ℂ) = -(a : ℂ) *
      ((∫ x, ((k x : ℝ) : ℂ) / (x - z) ∂m) + conj (∫ x, ((k x : ℝ) : ℂ) / (x - z) ∂m)) := by
    rw [show bpzSoftMassDeriv a 0 w m z 1 = ∫ x, w x * bpzSoftDeriv a 0 x z 1 ∂m by
      unfold bpzSoftMassDeriv; rw [ContinuousLinearMap.integral_apply hI1 1]; simp,
      ← integral_complex_ofReal, ← integral_conj,
      show ∫ x, conj (((k x : ℝ) : ℂ) / (x - z)) ∂m = ∫ x, ((k x : ℝ) : ℂ) / conj (x - z) ∂m from
        integral_congr_ae (Eventually.of_forall fun x => by simp [map_div₀, Complex.conj_ofReal]),
      ← integral_add hd1 hd1c, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
    have hv : x - z ≠ 0 := sub_ne_zero.mpr hx
    have hN : 0 < Complex.normSq (x - z) := Complex.normSq_pos.mpr hv
    rw [bpzSoftDeriv_apply, ← bpzWM_normSq_eq H x]
    simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [Real.rpow_sub_one hN.ne']
    generalize x - z = v at *
    have hc : conj v ≠ 0 := (map_ne_zero _).mpr hv
    push_cast; rw [Complex.re_eq_add_conj v, (Complex.mul_conj v).symm]; field_simp; ring
  have hD2 : ((bpzSoftMassDeriv2 a 0 w m z 1 1 : ℝ) : ℂ) =
      ((a * (a - 1) : ℝ) : ℂ) * ((∫ x, ((k x : ℝ) : ℂ) / (x - z) ^ 2 ∂m) +
        conj (∫ x, ((k x : ℝ) : ℂ) / (x - z) ^ 2 ∂m)) +
      ((2 * a ^ 2 : ℝ) : ℂ) * ∫ x, ((k x : ℝ) : ℂ) / ((‖x - z‖ ^ 2 : ℝ) : ℂ) ∂m := by
    have h12 : Integrable (fun x => ((a * (a - 1) : ℝ) : ℂ) *
        (((k x : ℝ) : ℂ) / (x - z) ^ 2 + ((k x : ℝ) : ℂ) / conj (x - z) ^ 2)) m :=
      (hd2.add hd2c).const_mul _
    rw [show bpzSoftMassDeriv2 a 0 w m z 1 1 = ∫ x, w x * bpzSoftDeriv2 a 0 x z 1 1 ∂m by
      unfold bpzSoftMassDeriv2
      rw [ContinuousLinearMap.integral_apply hI2 1,
        ContinuousLinearMap.integral_apply (hI2.apply_continuousLinearMap 1) 1]; simp,
      ← integral_complex_ofReal, ← integral_conj,
      show ∫ x, conj (((k x : ℝ) : ℂ) / (x - z) ^ 2) ∂m = ∫ x, ((k x : ℝ) : ℂ) / conj (x - z) ^ 2 ∂m from
        integral_congr_ae (Eventually.of_forall fun x => by simp [map_div₀, Complex.conj_ofReal]),
      ← integral_add hd2 hd2c, ← integral_const_mul, ← integral_const_mul,
      ← integral_add h12 (hmix.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
    have hv : x - z ≠ 0 := sub_ne_zero.mpr hx
    have hN : 0 < Complex.normSq (x - z) := Complex.normSq_pos.mpr hv
    rw [bpzSoftDeriv2_apply, ← bpzWM_normSq_eq H x]
    simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [Real.rpow_sub_one hN.ne', Real.rpow_sub hN, Real.rpow_two, ← Complex.normSq_eq_norm_sq]
    generalize x - z = v at *
    have hc : conj v ≠ 0 := (map_ne_zero _).mpr hv
    push_cast; rw [Complex.re_eq_add_conj v, (Complex.mul_conj v).symm]; field_simp; ring
  have hmf : bpzMomField2 a s 0 w w m z 1 1 =
      s * (s + 1) * (∫ x, k x ∂m) ^ (-s - 2) *
          (bpzSoftMassDeriv a 0 w m z 1 * bpzSoftMassDeriv a 0 w m z 1) +
        -s * (∫ x, k x ∂m) ^ (-s - 1) * bpzSoftMassDeriv2 a 0 w m z 1 1 := by
    simp only [bpzMomField2, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, bpzWM_softMassReal_eq H]
  rw [hmf]
  generalize (∫ x, ((k x : ℝ) : ℂ) / (x - z) ∂m) = Z at hD ⊢
  generalize (∫ x, ((k x : ℝ) : ℂ) / (x - z) ^ 2 ∂m) = A at hD2 ⊢
  generalize (∫ x, ((k x : ℝ) : ℂ) / ((‖x - z‖ ^ 2 : ℝ) : ℂ) ∂m) = B at hD2 ⊢
  generalize ((∫ x, k x ∂m) ^ (-s - 1) : ℝ) = I1
  generalize ((∫ x, k x ∂m) ^ (-s - 2) : ℝ) = I2
  generalize bpzSoftMassDeriv a 0 w m z 1 = D at *
  generalize bpzSoftMassDeriv2 a 0 w m z 1 1 = D2 at *
  simp only [Complex.star_def, map_mul, map_pow, Complex.conj_ofReal]
  push_cast at hD hD2 ⊢
  rw [hD, hD2]; ring

/-- **The `(1, 1)` entry of the expected second moment field.** For the degenerate charge
`χ = γ/2` (so `a = γ²/4`) the `(1, 1)` entry of the expectation of the second moment field
`s(s+1) I^{-s-2} DI ⊗ DI - s I^{-s-1} D²I` of the softened mass at `ε = 0` is the six-term
combination of the fusion spatial expectations `fusionPureSpatial`, `fusionMixedSpatial`
(over the whole plane), the second-order moments of the root kernels `Z = gammaHalfRootKernelZ`,
`Z̄ = gammaHalfRootKernelBar`, and their conjugates. -/
theorem bpz_momField2_one_one_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hMm : Measurable M) (α₁ α₂ α₃ : ℝ)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {p : ℝ} (hp : 0 ≤ p) {u : ℂ}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    (((∫ ω, bpzMomField2 (γ * (γ / 2) / 2) p 0 (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃)
        (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) u ∂P) 1 1 : ℝ) : ℂ) =
      ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
          fusionPureSpatial P M γ α₁ α₂ α₃ p Set.univ u +
        ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * fusionMixedSpatial P M γ α₁ α₂ α₃ p Set.univ u +
        star (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
          fusionPureSpatial P M γ α₁ α₂ α₃ p Set.univ u) +
        ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
          (∫ ω, ((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal : ℂ) * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2 ∂P) +
        ((2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
          (∫ ω, ((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal : ℂ) * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u *
              gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω u ∂P) +
        star (((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
          (∫ ω, ((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
            (-p - 2)).toReal : ℂ) * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2 ∂P)) := by
  have hχ : 0 < γ / 2 := by positivity
  have ha1 : γ * (γ / 2) / 2 ≤ 1 := by
    linarith [mul_le_mul hγ2.le hγ2.le hγ.le (by norm_num : (0 : ℝ) ≤ 2)]
  have hγ4 : γ ^ 2 / 4 = γ * (γ / 2) / 2 := by ring
  have hnoat := gmc_noAtoms_ae P X hX γ hγ hγ2 M hM hMm
  have hgood := bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hu0 hu1
  have hint := (bpz_wirt2L_momField2_zero P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hp hu0 hu1).1
  rw [ContinuousLinearMap.integral_apply hint 1,
    ContinuousLinearMap.integral_apply (hint.apply_continuousLinearMap 1) 1,
    ← integral_complex_ofReal]
  let k := bpzSoftWeight γ (γ / 2) α₁ α₂ α₃ 0 u
  have hkm : Measurable k := measurable_bpzSoftWeight 0 u
  have hIm : Measurable fun ω => ∫ x, k x ∂M ω := (measurable_integral_measure hkm).comp hMm
  -- Integrability of the four canonical terms in k
  have h1c : Integrable (fun ω => (((∫ x, k x ∂M ω) ^ (-p - 1) : ℝ) : ℂ) *
      ∫ x, ((k x : ℝ) : ℂ) / (x - u) ^ 2 ∂M ω) P :=
    (bpzWM_integrable_T1 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hp hu0 hu1).congr
      (Eventually.of_forall fun ω => by
        simp only [k, show ∀ x : ℂ, (u - x) ^ 2 = (x - u) ^ 2 from fun _ => by ring])
  have h4c : Integrable (fun ω => (((∫ x, k x ∂M ω) ^ (-p - 2) : ℝ) : ℂ) *
      (∫ x, ((k x : ℝ) : ℂ) / (x - u) ∂M ω) ^ 2) P :=
    (bpzWM_integrable_T2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hp hu0 hu1).congr
      (Eventually.of_forall fun ω => by
        have hneg : ∫ x, ((k x : ℝ) : ℂ) / (u - x) ∂M ω = -∫ x, ((k x : ℝ) : ℂ) / (x - u) ∂M ω := by
          rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x => by
            dsimp only; rw [← neg_sub x u, div_neg])
        simp only [k] at hneg ⊢; rw [hneg, neg_sq])
  have h5c : Integrable (fun ω => (((∫ x, k x ∂M ω) ^ (-p - 2) : ℝ) : ℂ) *
      (∫ x, ((k x : ℝ) : ℂ) / (x - u) ∂M ω) * conj (∫ x, ((k x : ℝ) : ℂ) / (x - u) ∂M ω)) P := by
    have hZ : Measurable (fun ω => ∫ x, ((k x : ℝ) : ℂ) / (x - u) ∂M ω) :=
      (bpz_stronglyMeasurable_integral_measure
        ((Complex.measurable_ofReal.comp hkm).div (measurable_id.sub_const u)).stronglyMeasurable).measurable.comp hMm
    exact h4c.norm.mono'
      ((((Complex.measurable_ofReal.comp (hIm.pow_const _)).mul hZ).mul
        (Complex.continuous_conj.measurable.comp hZ)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => by simp only [norm_mul, RCLike.norm_conj, norm_pow]; rw [mul_assoc, sq])
  have h2c : Integrable (fun ω => (((∫ x, k x ∂M ω) ^ (-p - 1) : ℝ) : ℂ) *
      ∫ x, ((k x : ℝ) : ℂ) / ((‖x - u‖ ^ 2 : ℝ) : ℂ) ∂M ω) P := by
    have hJ : Measurable (fun ω => ∫ x, ((k x : ℝ) : ℂ) / ((‖x - u‖ ^ 2 : ℝ) : ℂ) ∂M ω) :=
      (bpz_stronglyMeasurable_integral_measure
        ((Complex.measurable_ofReal.comp hkm).div (Complex.measurable_ofReal.comp
          ((measurable_id.sub_const u).norm.pow_const 2))).stronglyMeasurable).measurable.comp hMm
    refine (bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM hMm
      hχ hα₁ hα₂ hα₃ (q := p + 1) (by linarith) hu0 hu1).mono'
      ((Complex.measurable_ofReal.comp (hIm.pow_const _)).mul hJ).aestronglyMeasurable ?_
    filter_upwards [hgood] with ω ⟨H, hI⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hI.le _),
      show -(p + 1) = -p - 1 by ring]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le (bpzWM_integrable_w2 H) ?_).trans
      (bpzWM_n2_le H)) (Real.rpow_nonneg hI.le _)
    filter_upwards [bpz_ae_ne_of_measure_singleton H.hz] with x hx
    have h := bpz_norm_div_root_pow (γ * (γ / 2) / 2) 2 (H.hw0 x) hx
    rw [bpzWM_normSq_eq H x] at h
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← norm_pow (x - u) 2,
      ← norm_div, show (x - u) ^ 2 = (u - x) ^ 2 by ring]
    simpa [k] using h.le
  -- Match k with gammaHalfKernel and coulombMass on no-atom realizations
  have hker : ∀ ω, (∀ x, M ω {x} = 0) → ∀ d : ℂ → ℂ,
      ∫ x, (gammaHalfKernel γ α₁ α₂ α₃ u x : ℂ) / d x ∂M ω =
        ∫ x, ((k x : ℝ) : ℂ) / d x ∂M ω := fun ω hω d => by
    refine integral_congr_ae ?_
    filter_upwards [bpz_ae_ne_of_measure_singleton (hω 0),
      bpz_ae_ne_of_measure_singleton (hω 1)] with x hx0 hx1
    have h0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h1 : 0 < ‖x - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
    have hwk : k x = gammaHalfKernel γ α₁ α₂ α₃ u x := by
      dsimp [k]; rw [bpzSoftWeight_zero]; unfold bpzBaseWeight gammaHalfKernel
      rw [Real.rpow_neg h0.le, Real.rpow_neg h1.le, show γ * (γ / 2) = γ ^ 2 / 2 by ring]
      field_simp [(Real.rpow_pos_of_pos h0 _).ne', (Real.rpow_pos_of_pos h1 _).ne']
    rw [hwk]
  have hmass : ∀ ω, (∀ x, M ω {x} = 0) → ∀ r : ℝ,
      ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃) ^ r).toReal =
        (∫ x, k x ∂M ω) ^ r := fun ω hω r => by
    have h := coulombMass_eq_lintegral_bpzSoftWeight (γ := γ) (χ := γ / 2) (α₁ := α₁)
      (α₂ := α₂) (α₃ := α₃) (M ω) u (hω u) (hω 0) (hω 1)
    rw [← neg_div] at h
    rw [← ENNReal.toReal_rpow, h, ← bpzSoftI_eq_integral, bpzSoftI_eq_toReal]; rfl
  have hbar : ∀ ω, gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω u =
      conj (gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u) := fun ω => by
    unfold gammaHalfRootKernelBar gammaHalfRootKernelZ
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [map_div₀, Complex.conj_ofReal])
  let g1 : Ω → ℂ := fun ω => ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
    (∫ x in Set.univ, (gammaHalfKernel γ α₁ α₂ α₃ u x : ℂ) / (x - u) ^ 2 ∂M ω)
  let g2 : Ω → ℂ := fun ω => ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
    (∫ x in Set.univ, (gammaHalfKernel γ α₁ α₂ α₃ u x : ℂ) / (‖x - u‖ ^ 2 : ℝ) ∂M ω)
  let g4 : Ω → ℂ := fun ω => ((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
    (-p - 2)).toReal : ℂ) * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u ^ 2
  let g5 : Ω → ℂ := fun ω => ((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![u, 0, 1] α₃)
    (-p - 2)).toReal : ℂ) * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω u *
      gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω u
  have e1 : ∀ ω, (∀ x, M ω {x} = 0) → g1 ω = (((∫ x, k x ∂M ω) ^ (-p - 1) : ℝ) : ℂ) *
      ∫ x, ((k x : ℝ) : ℂ) / (x - u) ^ 2 ∂M ω := fun ω hω => by
    dsimp [g1]; rw [hmass ω hω, Measure.restrict_univ, hker ω hω]
  have e2 : ∀ ω, (∀ x, M ω {x} = 0) → g2 ω = (((∫ x, k x ∂M ω) ^ (-p - 1) : ℝ) : ℂ) *
      ∫ x, ((k x : ℝ) : ℂ) / ((‖x - u‖ ^ 2 : ℝ) : ℂ) ∂M ω := fun ω hω => by
    dsimp [g2]; rw [hmass ω hω, Measure.restrict_univ, hker ω hω]
  have e4 : ∀ ω, (∀ x, M ω {x} = 0) → g4 ω = (((∫ x, k x ∂M ω) ^ (-p - 2) : ℝ) : ℂ) *
      (∫ x, ((k x : ℝ) : ℂ) / (x - u) ∂M ω) ^ 2 := fun ω hω => by
    dsimp [g4, gammaHalfRootKernelZ]; rw [hmass ω hω, hker ω hω]
  have e5 : ∀ ω, (∀ x, M ω {x} = 0) → g5 ω = (((∫ x, k x ∂M ω) ^ (-p - 2) : ℝ) : ℂ) *
      (∫ x, ((k x : ℝ) : ℂ) / (x - u) ∂M ω) * conj (∫ x, ((k x : ℝ) : ℂ) / (x - u) ∂M ω) :=
    fun ω hω => by
      dsimp [g5]; rw [hbar ω]; dsimp [gammaHalfRootKernelZ]
      rw [hmass ω hω, hker ω hω]
  have i1 := (h1c.congr (hnoat.mono fun ω hω => (e1 ω hω).symm)).const_mul
    ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ)
  have i2 := (h2c.congr (hnoat.mono fun ω hω => (e2 ω hω).symm)).const_mul
    ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ)
  have i4 := (h4c.congr (hnoat.mono fun ω hω => (e4 ω hω).symm)).const_mul
    ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ)
  have i5 := (h5c.congr (hnoat.mono fun ω hω => (e5 ω hω).symm)).const_mul
    ((2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ)
  have j1 := bpzRH_integrable_conj i1
  have j4 := bpzRH_integrable_conj i4
  have hae : (fun ω => ((bpzMomField2 (γ * (γ / 2) / 2) p 0 (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃)
        (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) u 1 1 : ℝ) : ℂ)) =ᵐ[P] fun ω =>
      ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * g1 ω +
      ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * g2 ω +
      star (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * g1 ω) +
      ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * g4 ω +
      ((2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * g5 ω +
      star (((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * g4 ω) := by
    filter_upwards [hnoat, hgood] with ω hω ⟨H, _⟩
    rw [bpzRH_momField2_six H p, e1 ω hω, e2 ω hω, e4 ω hω, e5 ω hω, hγ4]
  unfold fusionPureSpatial fusionMixedSpatial
  rw [integral_congr_ae hae,
    integral_add ((((i1.add i2).add j1).add i4).add i5) j4,
    integral_add (((i1.add i2).add j1).add i4) i5,
    integral_add ((i1.add i2).add j1) i4,
    integral_add (i1.add i2) j1, integral_add i1 i2,
    integral_conj, integral_conj,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

end DOZZ.Proofs
