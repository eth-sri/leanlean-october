module

public import RequestProject.HerglotzForm

/-!
# Synthesis of holomorphic-type Herglotz densities

For `v ∈ ℓ²(ℕ₀)` we synthesize an `L²` density `a_v` (`synthDens`) whose Herglotz coefficients at a
given point `z₁` are `F_n(z₁) = v_n` (`n ≥ 1`), `F₀(z₁) = √2 v₀`, `F_{-j}(z₁) = 0` (`j ≥ 1`).
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real Topology

noncomputable section
namespace PolyaNeumann

local instance factTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

lemma herglotzCoeff_congr_ae {a b : ℝ → ℂ} (h : a =ᵐ[volume.restrict (Ioc 0 (2 * π))] b)
    (k : ℝ) (m : ℤ) (z : ℂ) : herglotzCoeff k a m z = herglotzCoeff k b m z := by
  unfold herglotzCoeff
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le (by positivity)]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at h
  filter_upwards [h] with φ hφ hmem
  rw [hφ hmem]

/-- Pull back an a.e. statement on the circle to the parameter interval. -/
lemma ae_restrict_Ioc_of_ae_haar {p : AddCircle (2 * π) → Prop}
    (h : ∀ᵐ x ∂(@AddCircle.haarAddCircle (2 * π) _), p x) :
    ∀ᵐ φ : ℝ ∂(volume.restrict (Ioc 0 (2 * π))), p φ := by
  have hv : ∀ᵐ x ∂(volume : Measure (AddCircle (2 * π))), p x := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure h _
  have := (AddCircle.measurePreserving_mk (2 * π) 0).quasiMeasurePreserving.ae hv
  simpa using this

section Synth

/-- The Fourier coefficients of the synthesized density: `c₀ = √2 v₀`, `c_n = v_n` (`n ≥ 1`),
`c_n = 0` (`n < 0`). -/
def synthCoeff (v : Ell2) (m : ℤ) : ℂ :=
  if m = 0 then (Real.sqrt 2 : ℂ) * (v : ℕ → ℂ) 0 else if 0 < m then (v : ℕ → ℂ) m.toNat else 0

lemma synthCoeff_add (v w : Ell2) (m : ℤ) :
    synthCoeff (v + w) m = synthCoeff v m + synthCoeff w m := by
  unfold synthCoeff; split_ifs <;> simp [mul_add]

lemma synthCoeff_smul (c : ℂ) (v : Ell2) (m : ℤ) :
    synthCoeff (c • v) m = c * synthCoeff v m := by
  unfold synthCoeff; split_ifs <;> simp; ring

lemma hasSum_sq_synthCoeff (v : Ell2) :
    HasSum (fun m => ‖synthCoeff v m‖ ^ 2) (‖v‖ ^ 2 + ‖(v : ℕ → ℂ) 0‖ ^ 2) := by
  have hv : HasSum (fun n : ℕ => ‖(v : ℕ → ℂ) n‖ ^ 2) (‖v‖ ^ 2) := by
    have := lp.hasSum_norm (p := 2) (by norm_num) v
    simpa [two_toReal] using this
  have hpos : HasSum (fun n : ℕ => ‖synthCoeff v n‖ ^ 2) (‖v‖ ^ 2 + ‖(v : ℕ → ℂ) 0‖ ^ 2) := by
    have h2 := hv.add (hasSum_ite_eq 0 (‖(v : ℕ → ℂ) 0‖ ^ 2))
    refine h2.congr_fun fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hr : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
      simp [synthCoeff, mul_pow]
      ring
    · have h1 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      have h2 : (0 : ℤ) < n := by exact_mod_cast hn
      rw [synthCoeff, if_neg h1, if_pos h2, Int.toNat_natCast, if_neg hn.ne', add_zero]
  have hneg : HasSum (fun n : ℕ => ‖synthCoeff v (-((n : ℤ) + 1))‖ ^ 2) 0 := by
    have : ∀ n : ℕ, ‖synthCoeff v (-((n : ℤ) + 1))‖ ^ 2 = 0 := fun n => by
      have h1 : -((n : ℤ) + 1) ≠ 0 := by omega
      have h2 : ¬ (0 : ℤ) < -((n : ℤ) + 1) := by omega
      rw [synthCoeff, if_neg h1, if_neg h2, norm_zero]; norm_num
    simp only [this]; exact hasSum_zero
  have := HasSum.of_nat_of_neg_add_one (f := fun m => ‖synthCoeff v m‖ ^ 2) hpos hneg
  rwa [add_zero] at this

lemma memℓp_synthCoeff (v : Ell2) : Memℓp (synthCoeff v) 2 := by
  rw [memℓp_gen_iff (by simp)]
  simpa [two_toReal] using (hasSum_sq_synthCoeff v).summable

/-- The synthesized `L²` function on the circle. -/
def synthL2 (v : Ell2) : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) _) :=
  fourierBasis.repr.symm ⟨synthCoeff v, memℓp_synthCoeff v⟩

lemma synthL2_add (v w : Ell2) : synthL2 (v + w) = synthL2 v + synthL2 w := by
  unfold synthL2
  rw [← map_add]
  congr 1
  exact lp.ext (funext fun m => synthCoeff_add v w m)

lemma synthL2_smul (c : ℂ) (v : Ell2) : synthL2 (c • v) = c • synthL2 v := by
  unfold synthL2
  rw [← map_smul]
  congr 1
  exact lp.ext (funext fun m => synthCoeff_smul c v m)

lemma fourierCoeff_synthL2 (v : Ell2) (m : ℤ) : fourierCoeff (synthL2 v) m = synthCoeff v m := by
  rw [← fourierBasis_repr, synthL2, LinearIsometryEquiv.apply_symm_apply]

/-- The synthesized density, shifted to the base point `z₁`. -/
def synthDens (k : ℝ) (z₁ : ℂ) (v : Ell2) (φ : ℝ) : ℂ :=
  (synthL2 v : AddCircle (2 * π) → ℂ) φ * planeWave k (-z₁) φ

lemma isDirDensity_synthDens (k : ℝ) (z₁ : ℂ) (v : Ell2) : IsDirDensity (synthDens k z₁ v) := by
  have hfm : MemLp (synthL2 v : AddCircle (2 * π) → ℂ) 2 :=
    memLp_haarAddCircle_iff.mp (Lp.memLp _)
  have ha₀ : IsDirDensity fun φ : ℝ => (synthL2 v : AddCircle (2 * π) → ℂ) φ := by
    have := hfm.comp_measurePreserving (AddCircle.measurePreserving_mk (2 * π) 0)
    rw [zero_add] at this
    exact this
  exact ha₀.of_le ((MemLp.aestronglyMeasurable ha₀).mul (continuous_planeWave k (-z₁)).aestronglyMeasurable)
    (Eventually.of_forall fun φ => by rw [synthDens, norm_mul, norm_planeWave, mul_one])

lemma herglotzCoeff_synthDens (k : ℝ) (z₁ : ℂ) (v : Ell2) (m : ℤ) :
    herglotzCoeff k (synthDens k z₁ v) m z₁ = synthCoeff v m := by
  unfold synthDens
  rw [herglotzCoeff_shift, herglotzCoeff_zero_eq_fourierCoeff, fourierCoeff_synthL2]

lemma herglotzCoeff_synthDens_neg (k : ℝ) (z₁ : ℂ) (v : Ell2) (j : ℕ) (hj : 1 ≤ j) :
    herglotzCoeff k (synthDens k z₁ v) (-(j : ℤ)) z₁ = 0 := by
  rw [herglotzCoeff_synthDens, synthCoeff, if_neg (by omega), if_neg (by omega)]

lemma herglotzVec_synthDens (k : ℝ) (z₁ : ℂ) (v : Ell2) :
    herglotzVec (isDirDensity_synthDens k z₁ v) k z₁ = v := by
  refine lp.ext (funext fun n => ?_)
  rw [herglotzVec_apply]
  unfold herglotzSeq
  split_ifs with hn
  · subst hn
    rw [herglotzCoeff_synthDens, synthCoeff, if_pos rfl]
    have hr : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
    field_simp
  · rw [herglotzCoeff_synthDens, synthCoeff, if_neg (by exact_mod_cast hn),
      if_pos (by omega), Int.toNat_natCast]

lemma synthDens_add_ae (k : ℝ) (z₁ : ℂ) (v w : Ell2) :
    synthDens k z₁ (v + w) =ᵐ[volume.restrict (Ioc 0 (2 * π))]
      synthDens k z₁ v + synthDens k z₁ w := by
  have h := Lp.coeFn_add (synthL2 v) (synthL2 w)
  rw [← synthL2_add] at h
  filter_upwards [ae_restrict_Ioc_of_ae_haar h] with φ hφ
  simp only [synthDens, Pi.add_apply, hφ, add_mul]

lemma synthDens_smul_ae (k : ℝ) (z₁ : ℂ) (c : ℂ) (v : Ell2) :
    synthDens k z₁ (c • v) =ᵐ[volume.restrict (Ioc 0 (2 * π))] c • synthDens k z₁ v := by
  have h := Lp.coeFn_smul c (synthL2 v)
  rw [← synthL2_smul] at h
  filter_upwards [ae_restrict_Ioc_of_ae_haar h] with φ hφ
  simp only [synthDens, Pi.smul_apply, hφ, smul_eq_mul, mul_assoc]

end Synth

lemma herglotzCoeff_add {a b : ℝ → ℂ} (ha : IsDirDensity a) (hb : IsDirDensity b) (k : ℝ) (m : ℤ)
    (z : ℂ) : herglotzCoeff k (a + b) m z = herglotzCoeff k a m z + herglotzCoeff k b m z := by
  unfold herglotzCoeff
  rw [← mul_add, ← intervalIntegral.integral_add (intervalIntegrable_herglotz ha.intervalIntegrable k
    m z) (intervalIntegrable_herglotz hb.intervalIntegrable k m z)]
  simp only [Pi.add_apply, add_mul, mul_add]

lemma herglotzCoeff_smul (a : ℝ → ℂ) (c : ℂ) (k : ℝ) (m : ℤ) (z : ℂ) :
    herglotzCoeff k (c • a) m z = c * herglotzCoeff k a m z := by
  unfold herglotzCoeff
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul c]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end PolyaNeumann
