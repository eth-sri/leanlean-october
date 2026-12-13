/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.Analytic.CoulombIncrementExponential
public import DOZZ.Correlations.Continuity.CutoffContinuity
public import DOZZ.FourPoint.BPZ.RootedHessian
public import DOZZ.FourPoint.Diagonal.Assembly
public import DOZZ.FourPoint.TaylorFundamentalEstimate

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Real analyticity of the structure constant in the first charge

On the extended Seiberg domain, the unit-volume structure constant is the restriction of a
holomorphic function of the three charges
(`DOZZ.unitVolumeStructureConstant_holomorphic_near_extended_domain`). Restricting it to the
complex line through the first charge gives a holomorphic function of one variable, so the
structure constant is real-analytic in the first charge; the normalization `μ^{-s} Γ(s)` is
real-analytic for `s > 0`. -/

/-- The structure constant is `μ^{-s} Γ(s)` times the unit-volume structure constant. -/
theorem bpz_structureConstant_eq_unitVolume {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) (γ μ α₁ α₂ α₃ : ℝ) :
    structureConstant P M γ μ α₁ α₂ α₃ =
      μ ^ (-sExp γ α₁ α₂ α₃) * Real.Gamma (sExp γ α₁ α₂ α₃) *
        unitVolumeStructureConstant P M γ α₁ α₂ α₃ := by
  unfold structureConstant unitVolumeStructureConstant
  ring

/-- The extended Seiberg condition is open in the first charge. -/
theorem bpz_extendedSeiberg3_eventually {γ α₁ α₂ α₃ : ℝ} (h : ExtendedSeiberg3 γ α₁ α₂ α₃) :
    ∀ᶠ t in 𝓝 α₁, ExtendedSeiberg3 γ t α₂ α₃ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs : ContinuousAt (fun t => -sExp γ t α₂ α₃) α₁ := by
    unfold sExp
    fun_prop
  have hm : ContinuousAt (fun t => min (4 / γ ^ 2) (min (2 / γ * (Q γ - t))
      (min (2 / γ * (Q γ - α₂)) (2 / γ * (Q γ - α₃))))) α₁ := by
    fun_prop
  filter_upwards [continuousAt_id.eventually_lt continuousAt_const h1,
    hs.eventually_lt hm h4] with t ht1 ht4
  exact ⟨ht1, h2, h3, ht4⟩

/-- The complex line through the first charge. -/
theorem bpz_complexify_line (t α₂ α₃ : ℝ) :
    complexifyNCharges ![t, α₂, α₃] = ![(t : ℂ), α₂, α₃] := by
  funext i
  fin_cases i <;> rfl

/-- The structure constant is real-analytic in the first charge on the extended Seiberg domain
with a positive Seiberg exponent. -/
theorem bpz_analyticAt_structureConstant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (M : Ω → Measure ℂ) (γ μ : ℝ) (hγ : 0 < γ)
    (hγ2 : γ < 2) (hμ : 0 < μ) (hM : IsGMCOf P X γ M) {α₁ α₂ α₃ : ℝ}
    (h : ExtendedSeiberg3 γ α₁ α₂ α₃) (hs : 0 < sExp γ α₁ α₂ α₃) :
    AnalyticAt ℝ (fun t => structureConstant P M γ μ t α₂ α₃) α₁ := by
  /- The unit-volume structure constant is real-analytic in the first charge on the extended
Seiberg domain. -/
  have bpz_analyticAt_unitVolumeStructureConstant :
      AnalyticAt ℝ (fun t => unitVolumeStructureConstant P M γ t α₂ α₃) α₁ := by
    obtain ⟨V, hVo, hVmem, f, hf, hfeq⟩ :=
      unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
    set e : ℂ → (Fin 3 → ℂ) := fun τ => ![τ, α₂, α₃] with he_def
    have he : ∀ t : ℝ, e t = complexifyNCharges ![t, α₂, α₃] := fun t =>
      (bpz_complexify_line t α₂ α₃).symm
    have hediff : Differentiable ℂ e := by
      rw [he_def]
      refine differentiable_pi.mpr fun i => ?_
      fin_cases i
      · exact differentiable_id
      · exact differentiable_const _
      · exact differentiable_const _
    have hFa := (hf.comp hediff.differentiableOn fun τ hτ => hτ).analyticAt ((hVo.preimage hediff.continuous).mem_nhds (by
      rw [Set.mem_preimage, he]
      exact hVmem _ h))
    have hg :=
      (Complex.reCLM.analyticAt _).comp ((hFa.restrictScalars).comp (Complex.ofRealCLM.analyticAt α₁))
    refine hg.congr ?_
    filter_upwards [bpz_extendedSeiberg3_eventually h] with t ht
    simp [Function.comp_apply, he, hfeq ![t, α₂, α₃] ht, Complex.ofReal_re]
  conv => arg 2; ext t; rw [bpz_structureConstant_eq_unitVolume, Real.rpow_def_of_pos hμ]
  have haff : AnalyticAt ℝ (sExp γ · α₂ α₃) α₁ := by
    unfold sExp
    fun_prop
  exact ((analyticAt_rexp.comp (analyticAt_const.mul haff.neg)).mul (AnalyticAt.comp
    (bpz_analyticAt_real_Gamma (by
      intro m hm
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)) haff)).mul
    (bpz_analyticAt_unitVolumeStructureConstant)

/-! # Continuity of the structure constant in `γ`

The structure constant is `2 μ^{-s} γ⁻¹ Γ(s) E[ρ^{-s}]` with `s = (α₁ + α₂ + α₃ - 2Q)/γ`.
Fix `γ₀ ∈ (0, 2)` with `s > 0` and every charge below `Q` at `γ₀`. All of these are open
conditions, so they hold on a compact neighbourhood `K₀` of `γ₀`. On `K₀`, the moment `E[ρ^{-s}]`
is the four-point Coulomb moment at the parameters `(γ, (0, α₁(γ), α₂, α₃))`:

* a vanishing charge contributes the factor `x ^ 0 = 1` to the Coulomb weight;
* `ρ` is the two-root Coulomb mass almost surely, since the GMC has no atoms at the roots;
* the four-point Seiberg exponent with a vanishing charge is `s`.

The moment is therefore continuous on `K₀` by the joint continuity of the four-point moment in
`(γ, α)`. The prefactor `2 μ^{-s} γ⁻¹ Γ(s)` is continuous at `γ₀` since `s > 0` there. -/

/-- A vanishing charge at the first of three finite roots does not change the Coulomb mass: its
weight is `x ^ 0 = 1`. -/
theorem bpzSG_coulombMass_zero_first (γ : ℝ) (m : Measure ℂ) (z : ℂ) (a b c : ℝ) :
    coulombMass γ m ![0, a, b] ![z, 0, 1] c = coulombMass γ m ![a, b] ![0, 1] c := by
  simp [coulombMass, Fin.prod_univ_three, Fin.prod_univ_two]

/-- The four-point Seiberg exponent with a vanishing first charge is the three-point one. -/
theorem bpzSG_nPointSExp_zero_first (γ a b c : ℝ) :
    nPointSExp γ ![0, a, b, c] = sExp γ a b c := by
  simp [nPointSExp, sExp, Fin.sum_univ_four]

/-- The Seiberg exponent is continuous in `γ` for a continuously varying first charge. -/
theorem bpzSG_continuousAt_sExp {f : ℝ → ℝ} (hf : Continuous f) (α₂ α₃ : ℝ) {γ₀ : ℝ}
    (hγ₀ : γ₀ ≠ 0) : ContinuousAt (fun γ => sExp γ (f γ) α₂ α₃) γ₀ := by
  have hQ : ContinuousAt Q γ₀ := (continuousAt_const.div continuousAt_id hγ₀).add (continuousAt_id.div_const 2)
  unfold sExp
  fun_prop

/-- The four-point charges `(0, a, b, c)` lie in the extended Seiberg domain when all charges are
below `Q` and the Seiberg exponent is positive. -/
theorem bpzSG_extendedSeiberg {γ a b c : ℝ} (hγ : 0 < γ) (ha : a < Q γ) (hb : b < Q γ)
    (hc : c < Q γ) (hs : 0 < sExp γ a b c) : ExtendedSeibergN γ ![0, a, b, c] := by
  have hlt : ∀ i, (![0, a, b, c]) i < Q γ := by
    intro i
    fin_cases i
    · unfold Q
      positivity
    · exact ha
    · exact hb
    · exact hc
  have hns : -nPointSExp γ ![0, a, b, c] < 0 := by
    rw [bpzSG_nPointSExp_zero_first]
    linarith
  refine ⟨hlt, hns.trans (by positivity), fun i => hns.trans ?_⟩
  bound

/-- The prefactor `2 μ^{-s} γ⁻¹ Γ(s)` is continuous at `γ₀` where `s > 0`. -/
theorem bpzSG_continuousAt_prefactor {μ : ℝ} (hμ : 0 < μ) {f : ℝ → ℝ} (hf : Continuous f)
    (α₂ α₃ : ℝ) {γ₀ : ℝ} (hγ₀ : γ₀ ≠ 0) (hs : 0 < sExp γ₀ (f γ₀) α₂ α₃) :
    ContinuousAt (fun γ => 2 * μ ^ (-sExp γ (f γ) α₂ α₃) / γ *
      Real.Gamma (sExp γ (f γ) α₂ α₃)) γ₀ := by
  have hsc := bpzSG_continuousAt_sExp hf α₂ α₃ hγ₀
  have hpow :=
    ContinuousAt.rpow continuousAt_const hsc.neg (Or.inl hμ.ne')
  have hG : ContinuousAt Real.Gamma (sExp γ₀ (f γ₀) α₂ α₃) :=
    (Real.differentiableOn_Gamma_Ioi.differentiableAt (Ioi_mem_nhds hs)).continuousAt
  fun_prop

/-- Along a family of GMC measures, the structure constant with a continuously varying first
charge is continuous in `γ`. -/
theorem bpz_continuousAt_structureConstant_gamma {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (Mfam : ℝ → Ω → Measure ℂ)
    (hMfam : ∀ γ' ∈ Ioo (0 : ℝ) 2, IsGMCOf P X γ' (Mfam γ')) (μ : ℝ) (hμ : 0 < μ)
    {f : ℝ → ℝ} (hf : Continuous f) (α₂ α₃ : ℝ) {γ₀ : ℝ} (hγ₀ : γ₀ ∈ Ioo 0 2)
    (h1 : f γ₀ < Q γ₀) (h2 : α₂ < Q γ₀) (h3 : α₃ < Q γ₀) (hs : 0 < sExp γ₀ (f γ₀) α₂ α₃) :
    ContinuousAt (fun γ' => structureConstant P (Mfam γ') γ' μ (f γ') α₂ α₃) γ₀ := by
  /- The admissibility conditions at `γ₀` hold on a neighbourhood of `γ₀`. -/
  have bpzSG_domain_nhds :
      ∀ᶠ γ in 𝓝 γ₀, γ ∈ Ioo 0 2 ∧ f γ < Q γ ∧ α₂ < Q γ ∧ α₃ < Q γ ∧
        0 < sExp γ (f γ) α₂ α₃ := by
    have hQ : ContinuousAt Q γ₀ := (continuousAt_const.div continuousAt_id hγ₀.1.ne').add (continuousAt_id.div_const 2)
    filter_upwards [Ioo_mem_nhds hγ₀.1 hγ₀.2, hf.continuousAt.eventually_lt hQ h1,
      continuousAt_const.eventually_lt hQ h2, continuousAt_const.eventually_lt hQ h3,
      continuousAt_const.eventually_lt (bpzSG_continuousAt_sExp hf α₂ α₃ hγ₀.1.ne') hs] with
      γ hγ hf' h2' h3' hs'
    grind
  obtain ⟨K₀, hK₀nhds, hK₀sub, hK₀cpt⟩ :=
    local_compact_nhds (bpzSG_domain_nhds)
  let J : ℝ → ℝ × (Fin 4 → ℝ) := fun γ => (γ, ![0, f γ, α₂, α₃])
  have hJ : Continuous J := by
    fun_prop
  have hcont := fourPointMoment_jointly_continuous_parameters P X Mfam 2
    ⟨two_ne_zero, by norm_num⟩ (J '' K₀) (hK₀cpt.image hJ) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨hγ', hf', h2', h3', hs'⟩ := hK₀sub hγ
      exact ⟨hγ'.1, hγ'.2, bpzSG_extendedSeiberg hγ'.1 hf' h2' h3' hs'⟩) hX (by
      rintro _ ⟨γ, hγ, rfl⟩
      exact hMfam γ (hK₀sub hγ).1)
  exact (bpzSG_continuousAt_prefactor hμ hf α₂ α₃ hγ₀.1.ne' hs).mul (by
    refine ((hcont.comp hJ.continuousOn (mapsTo_image J K₀)).continuousAt hK₀nhds).congr ?_
    filter_upwards [hK₀nhds] with γ hγ
    obtain ⟨hγ', -⟩ := hK₀sub hγ
    simp only [Function.comp_apply, J,
      show (∫⁻ ω, rho γ ((Mfam γ) ω) (f γ) α₂ α₃ ^ (-sExp γ (f γ) α₂ α₃) ∂P) =
          ∫⁻ ω, ENNReal.rpow (coulombMass γ ((Mfam γ) ω) ![0, (f γ), α₂] ![2, 0, 1] α₃)
            (-nPointSExp γ ![0, (f γ), α₂, α₃]) ∂P by
          refine lintegral_congr_ae ?_
          filter_upwards [gmc_rho_eq_coulombMass_ae P X hX γ hγ'.1 hγ'.2 (Mfam γ) (hMfam γ hγ') (f γ) α₂ α₃] with ω hω
          simp [hω, bpzSG_coulombMass_zero_first, bpzSG_nPointSExp_zero_first]]
    rfl)

/-! # The shift relation for `γ² < 2` by analytic continuation in `α₁`

For fixed `γ² < 2`, `μ`, `α₂`, `α₃`, both sides of the shift relation
`ρ(α₁) C(α₁ - γ/2) = -μ Re(planar constant)(α₁) C(α₁ + γ/2)` are real-analytic in `α₁` on the
interval `J = {γ/2 < α₁ < 2/γ, 2Q + γ/2 < α₁ + α₂ + α₃}`: the structure constants by
`bpz_analyticAt_structureConstant`, the explicit coefficients because all their Gamma arguments
are positive (respectively non-integer) there. They agree on the KRV subinterval
`α₁ > γ/2 + 1/γ`, which is nonempty, so they agree on `J` by the identity theorem. -/

/-- The Gauss parameters at `χ = γ/2` as affine functions of `α₁`. -/
theorem bpz_gaussParameters_half (γ t α₂ α₃ : ℝ) :
    gaussParameterA γ (γ / 2) t α₂ α₃ = -(γ / 4) * (Q γ + γ - t - α₂ - α₃) - 1 / 2 ∧
    gaussParameterB γ (γ / 2) t α₂ α₃ = -(γ / 4) * (Q γ - t - α₂ + α₃) + 1 / 2 ∧
    gaussParameterC γ (γ / 2) t = 1 - γ / 2 * (Q γ - t) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold gaussParameterA; ring
  · unfold gaussParameterB; ring
  · unfold gaussParameterC; ring

/-- On the unreflected domain all ten Gamma arguments of the coefficient ratio are positive. -/
theorem bpz_gauss_args_pos {γ t α₂ α₃ : ℝ} (hγ : 0 < γ) (hlo : γ / 2 < t)
    (hhi : t < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 2 * Q γ + γ / 2 < t + α₂ + α₃) :
    let a := gaussParameterA γ (γ / 2) t α₂ α₃
    let b := gaussParameterB γ (γ / 2) t α₂ α₃
    let c := gaussParameterC γ (γ / 2) t
    0 < c ∧ 0 < 1 - a ∧ 0 < 1 - b ∧ 0 < a - c + 1 ∧ 0 < b - c + 1 ∧ 0 < 2 - c ∧
      0 < c - a ∧ 0 < c - b ∧ 0 < a ∧ 0 < b := by
  intro a b c
  obtain ⟨ha, hb, hc⟩ := bpz_gaussParameters_half γ t α₂ α₃
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγi : γ * (2 / γ) = 2 := by field_simp
  -- auxiliary products
  have hγQ : γ * Q γ = 2 + γ ^ 2 / 2 := by rw [hQ]; field_simp
  have ht2 : γ * t < 2 := by
    have := mul_lt_mul_of_pos_left hhi hγ
    linarith only [this, hγi]
  have ht1 : γ ^ 2 / 2 < γ * t := by
    have := mul_lt_mul_of_pos_left hlo hγ
    linarith only [this]
  have hα₂γ : γ < α₂ := by
    have : t < 2 / γ := hhi
    have h3 : α₃ < 2 / γ + γ / 2 := hα₃
    rw [hQ] at hs
    linarith only [this, h3, hs]
  have hα₃γ : γ < α₃ := by
    have h2 : α₂ < 2 / γ + γ / 2 := hα₂
    rw [hQ] at hs
    linarith only [hhi, h2, hs]
  have hsum : γ * (t + α₂ + α₃) > 2 * (γ * Q γ) + γ ^ 2 / 2 := by
    have := mul_lt_mul_of_pos_left hs hγ
    linarith only [this]
  have hγsq : γ ^ 2 < 4 := by linarith
  simp only [a, b, c, ha, hb, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hγQ, ht2, ht1, hsum, (mul_lt_mul_of_pos_left hα₂ hγ), (mul_lt_mul_of_pos_left hα₃ hγ), (mul_lt_mul_of_pos_left hα₂γ hγ), (mul_lt_mul_of_pos_left hα₃γ hγ), hγsq, sq_nonneg γ, hγ]

/-- The left side of the shift relation is real-analytic in `α₁` on the unreflected domain. -/
theorem bpz_analyticAt_shift_lhs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (M : Ω → Measure ℂ) (γ μ α₂ α₃ : ℝ) (hγ : 0 < γ)
    (hγ2 : γ < 2) (hμ : 0 < μ) (hM : IsGMCOf P X γ M) {t : ℝ} (hlo : γ / 2 < t)
    (hhi : t < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 2 * Q γ + γ / 2 < t + α₂ + α₃) :
    AnalyticAt ℝ (fun t => gaussCoefficientRatio (gaussParameterA γ (γ / 2) t α₂ α₃)
      (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) *
        structureConstant P M γ μ (t - γ / 2) α₂ α₃) t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    bpz_gauss_args_pos hγ hlo hhi hα₂ hα₃ hs
  have hA : AnalyticAt ℝ (gaussParameterA γ (γ / 2) · α₂ α₃) t := by
    unfold gaussParameterA
    fun_prop
  have hB : AnalyticAt ℝ (gaussParameterB γ (γ / 2) · α₂ α₃) t := by
    unfold gaussParameterB
    fun_prop
  have hρ := bpz_analyticAt_gaussCoefficientRatio hA hB (by
    unfold gaussParameterC
    fun_prop) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hES : ExtendedSeiberg3 γ (t - γ / 2) α₂ α₃ ∧ 0 < sExp γ (t - γ / 2) α₂ α₃ := by
    have hsE : 0 < sExp γ (t - γ / 2) α₂ α₃ := by
      exact div_pos (by linarith) hγ
    have hmin : 0 < min (4 / γ ^ 2) (min (2 / γ * (Q γ - (t - γ / 2)))
        (min (2 / γ * (Q γ - α₂)) (2 / γ * (Q γ - α₃)))) := by
      exact lt_min (by positivity) (lt_min (by
        apply mul_pos (by positivity)
        rw [hQ]
        have : t < 2 / γ := hhi
        linarith only [this, hγ]) (lt_min (mul_pos (by positivity) (by linarith)) (mul_pos (by positivity) (by linarith))))
    refine ⟨⟨?_, hα₂, hα₃, by linarith⟩, hsE⟩
    rw [hQ]
    have : t < 2 / γ := hhi
    linarith only [this, hγ]
  have hCm := bpz_analyticAt_structureConstant P X hX M γ μ hγ hγ2 hμ hM hES.1 hES.2
  fun_prop

/-- The right side of the shift relation is real-analytic in `α₁` on the unreflected domain. -/
theorem bpz_analyticAt_shift_rhs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (M : Ω → Measure ℂ) (γ μ α₂ α₃ : ℝ) (hγ : 0 < γ)
    (hγ2 : γ < 2) (hμ : 0 < μ) (hM : IsGMCOf P X γ M) {t : ℝ} (hlo : γ / 2 < t)
    (hhi : t < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 2 * Q γ + γ / 2 < t + α₂ + α₃) :
    AnalyticAt ℝ (fun t => -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * t)).re *
        structureConstant P M γ μ (t + γ / 2) α₂ α₃) t := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγt1 : γ * t / 2 < 1 := by
    have := mul_lt_mul_of_pos_left hhi hγ
    have e : γ * (2 / γ) = 2 := by field_simp
    linarith only [this, e]
  have hγt0 : γ ^ 2 / 4 < γ * t / 2 := by
    have := mul_lt_mul_of_pos_left hlo hγ
    linarith only [this]
  have hγsq : γ ^ 2 < 4 := by linarith
  have hpos : 0 < γ ^ 2 / 4 := by positivity
  -- the three arguments of `lFun` are not integers
  have hnot : ∀ {x : ℝ} {n : ℤ}, n < x → x < n + 1 → x ≠ n := fun h1 _ h => by
    rw [h] at h1; exact lt_irrefl _ h1
  have harg1 : ∀ n : ℤ, γ * t / 2 ≠ n := by
    intro n hn
    have h0 : (0 : ℝ) < n := by rw [← hn]; linarith only [hγt0, hpos]
    have h1 : (n : ℝ) < 1 := by exact hn.symm ▸ hγt1
    have : 0 < n := by exact_mod_cast h0
    have : n < 1 := by exact_mod_cast h1
    omega
  have harg2 : ∀ n : ℤ, -(γ ^ 2 / 2) / 2 ≠ n := by
    intro n hn
    have h0 : (-1 : ℝ) < n := by rw [← hn]; linarith only [hγsq]
    have h1 : (n : ℝ) < 0 := by rw [← hn]; linarith only [hpos]
    have : (-1) < n := by exact_mod_cast h0
    have : n < 0 := by exact_mod_cast h1
    omega
  have harg3 : ∀ n : ℤ, 2 - γ * t / 2 + γ ^ 2 / 2 / 2 ≠ n := by
    intro n hn
    have h0 : (1 : ℝ) < n := by rw [← hn]; linarith only [hγt1, hpos]
    have h1 : (n : ℝ) < 2 := by rw [← hn]; linarith only [hγt0]
    have : 1 < n := by exact_mod_cast h0
    have : n < 2 := by exact_mod_cast h1
    omega
  have hPGC := bpz_analyticAt_re_planarGaussConstant
    (β := fun t => γ * t) (x₀ := t) analyticAt_const (by fun_prop)
    (by assumption) (by exact harg2)
    (by assumption)
  have hES : ExtendedSeiberg3 γ (t + γ / 2) α₂ α₃ ∧ 0 < sExp γ (t + γ / 2) α₂ α₃ := by
    have hsE : 0 < sExp γ (t + γ / 2) α₂ α₃ := by
      exact div_pos (by linarith) hγ
    have hmin : 0 < min (4 / γ ^ 2) (min (2 / γ * (Q γ - (t + γ / 2)))
        (min (2 / γ * (Q γ - α₂)) (2 / γ * (Q γ - α₃)))) := by
      have e1 : 0 < 2 / γ * (Q γ - (t + γ / 2)) := by
        apply mul_pos (by positivity)
        rw [hQ]
        have : t < 2 / γ := hhi
        linarith only [this]
      have e2 : 0 < 2 / γ * (Q γ - α₂) := mul_pos (by positivity) (by linarith)
      have e3 : 0 < 2 / γ * (Q γ - α₃) := mul_pos (by positivity) (by linarith)
      exact lt_min (by positivity) (lt_min e1 (lt_min e2 e3))
    refine ⟨⟨?_, hα₂, hα₃, by linarith⟩, hsE⟩
    rw [hQ]
    have : t < 2 / γ := hhi
    linarith only [this]
  have hCp := bpz_analyticAt_structureConstant P X hX M γ μ hγ hγ2 hμ hM hES.1 hES.2
  have hshift : AnalyticAt ℝ (fun t => t + γ / 2) t := by fun_prop
  fun_prop

/-- **The shift relation for `γ² < 2`.** -/
theorem bpz_shift_small_gamma {Ω : Type*} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ)
    (γ μ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγsq : γ ^ 2 < 2) (hμ : 0 < μ)
    (hαlo : γ / 2 < α₁) (hαhi : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hdiag : ∀ t : ℝ, γ / 2 < t → t < 2 / γ → 2 * Q γ + γ / 2 < t + α₂ + α₃ →
      ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(γ / 2)) t α₂ α₃ z =
        structureConstant P M γ μ (t - γ / 2) α₂ α₃ *
          (‖gaussFMinus H (gaussParameterA γ (γ / 2) t α₂ α₃)
              (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) z‖ ^ 2 +
            gaussCoefficientRatio (gaussParameterA γ (γ / 2) t α₂ α₃)
                (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) *
              ‖gaussFPlus H (gaussParameterA γ (γ / 2) t α₂ α₃)
                (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) z‖ ^ 2)) :
    gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
        (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ =
        -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
          structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ := by
  have hγ2 : γ < 2 := lt_of_pow_lt_pow_left₀ 2 zero_le_two (by linarith)
  set J : Set ℝ := {t | γ / 2 < t ∧ t < 2 / γ ∧ 2 * Q γ + γ / 2 < t + α₂ + α₃} with hJ
  have hJo :=
    (isOpen_lt (f := fun _ : ℝ => γ / 2) (g := fun t : ℝ => t) continuous_const
      continuous_id).inter ((isOpen_lt (f := id) (g := fun _ : ℝ => 2 / γ)
        continuous_id continuous_const).inter (isOpen_lt (f := fun _ : ℝ => 2 * Q γ + γ / 2)
          (g := fun t : ℝ => t + α₂ + α₃) continuous_const (by fun_prop)))
  have hJc : IsPreconnected J := by
    have hord : J.OrdConnected := ⟨fun x hx y hy z hz =>
      ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2.1, by grind⟩⟩
    exact hord.isPreconnected
  have hL : AnalyticOnNhd ℝ (fun t => gaussCoefficientRatio (gaussParameterA γ (γ / 2) t α₂ α₃)
      (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) *
        structureConstant P M γ μ (t - γ / 2) α₂ α₃) J := fun t ht =>
    bpz_analyticAt_shift_lhs P X hX M γ μ α₂ α₃ hγ hγ2 hμ hM ht.1 ht.2.1 hα₂ hα₃ ht.2.2
  have hR : AnalyticOnNhd ℝ (fun t => -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * t)).re *
      structureConstant P M γ μ (t + γ / 2) α₂ α₃) J := fun t ht =>
    bpz_analyticAt_shift_rhs P X hX M γ μ α₂ α₃ hγ hγ2 hμ hM ht.1 ht.2.1 hα₂ hα₃ ht.2.2
  -- a point of the KRV subinterval inside `J`
  set lo : ℝ := max (γ / 2 + 1 / γ) (2 * Q γ + γ / 2 - α₂ - α₃) with hlo
  have hlo2 : lo < 2 / γ := by
    refine max_lt ?_ (by linarith)
    have : γ * γ < 2 := by linarith
    have e2 : 2 / γ = 4 / (2 * γ) := by
      ring
    conv_lhs => equals (γ * γ + 2) / (2 * γ) => field_simp
    rw [e2]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  set t₀ : ℝ := (lo + 2 / γ) / 2 with ht₀
  have hKRV : ∀ t, lo < t → t < 2 / γ → t ∈ J ∧ γ / 2 + 1 / γ < t := by
    intro t h1 h2
    have hA : γ / 2 + 1 / γ ≤ lo := le_max_left _ _
    have hB : 2 * Q γ + γ / 2 - α₂ - α₃ ≤ lo := le_max_right _ _
    have h1γ : 0 < 1 / γ := by positivity
    exact ⟨⟨by linarith, h2, by linarith⟩,
      by linarith⟩
  have ht₀mem : lo < t₀ ∧ t₀ < 2 / γ := ⟨by linarith, by linarith⟩
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR hJc (hKRV t₀ ht₀mem.1 ht₀mem.2).1 ?_ ⟨hαlo, hαhi, hs⟩
  filter_upwards [Ioo_mem_nhds ht₀mem.1 ht₀mem.2] with t ht
  obtain ⟨htJ, htK⟩ := hKRV t ht.1 ht.2
  exact bpz_shift_restricted hH P X M γ μ t α₂ α₃ hγ hγsq hμ htK htJ.2.1 hα₂ hα₃ htJ.2.2 hX hM
    (hdiag t htJ.1 htJ.2.1 htJ.2.2)

end DOZZ.Proofs

section

/-! # The shift relation for `2 < γ² < 4`

By the diagonal formula, on `(0, 1)` the reduced function is the explicit profile
`T(u) = C₋ (φ(u) + ρ u^κ ψ(u))` with `φ, ψ` smooth near `0`, `φ(0) = ψ(0) = 1` and `1 < κ < 2`.
Its second derivative is, by the regularity of the negative moment, the expectation of the second
moment field, which is the integrand of the one- and two-rooted Taylor terms. The Taylor formula
with a singular endpoint therefore identifies the sum of these terms at `t ∈ (0, 1/4]` with
`T(t)/K - C₋/K - C₋ φ'(0) t/K = (C₋/K)(φ(t) - 1 - φ'(0) t) + (C₋/K) ρ t^κ ψ(t)`. Comparing with
the asymptotics of the rooted terms (`-p A t^κ + o(t^κ)`) gives `ρ C₋ = -K p A`, which is the
shift relation by the identification of the rooted coefficient. -/

open MeasureTheory Filter Topology _root_.Set

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-- Structure constants only depend on the almost sure class of the measure. -/
theorem bpz_structureConstant_congr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : Ω → Measure ℂ} (hMN : ∀ᵐ ω ∂P, M ω = N ω) (γ μ α₁ α₂ α₃ : ℝ) :
    structureConstant P M γ μ α₁ α₂ α₃ = structureConstant P N γ μ α₁ α₂ α₃ := by
  unfold structureConstant
  have h : (∫⁻ ω, rho γ (M ω) α₁ α₂ α₃ ^ (-sExp γ α₁ α₂ α₃) ∂P) =
      ∫⁻ ω, rho γ (N ω) α₁ α₂ α₃ ^ (-sExp γ α₁ α₂ α₃) ∂P :=
    lintegral_congr_ae (hMN.mono fun ω h => by simp [h])
  rw [h]

/-- A complex little-o at zero along the positive reals. -/
theorem bpz_littleO_along_reals {κ : ℝ} {f : ℂ → ℂ} (hf : IsComplexLittleOAtZero κ f) :
    Tendsto (fun t : ℝ => f (t : ℂ) / ((t ^ κ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hof : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (nhdsWithin 0 {z : ℂ | z ≠ 0}) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Complex.ofReal_ne_zero.mpr ht.ne'
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (hf.comp hof).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le κ)]

/-- **The shift relation for `2 < γ² < 4`**, for a measurable GMC measure. -/
theorem bpz_shift_large_gamma_meas {Ω : Type*} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ)
    (γ μ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hγsq : 2 < γ ^ 2) (hμ : 0 < μ)
    (hαlo : γ / 2 < α₁) (hαhi : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hMm : Measurable M)
    (hdiag : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
        (‖gaussFMinus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃) (gaussParameterB γ (γ / 2) α₁ α₂ α₃)
            (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 +
          gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
            ‖gaussFPlus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2)) :
    gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
        (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ =
        -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
          structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  -- exponents
  set p : ℝ := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ with hp_def
  have hp : 0 < p := div_pos (by linarith) hγ
  set κ : ℝ := γ * (Q γ - α₁) with hκ
  have hκe : κ = 2 + γ ^ 2 / 2 - γ * α₁ := by rw [hκ, hQ]; field_simp
  have hκ1 : 1 < κ := by
    have h1 := mul_lt_mul_of_pos_left hαhi hγ
    have h2 : γ * (2 / γ) = 2 := by field_simp
    rw [hκe]
    linarith only [h1, h2, hγsq]
  have hκ2 : κ < 2 := by
    have h1 := mul_lt_mul_of_pos_left hαlo hγ
    rw [hκe]
    linarith only [h1]
  -- the explicit profile
  set a' := gaussParameterA γ (γ / 2) α₁ α₂ α₃ with ha'
  set b' := gaussParameterB γ (γ / 2) α₁ α₂ α₃ with hb'
  set c' := gaussParameterC γ (γ / 2) α₁ with hc'
  set ρ := gaussCoefficientRatio a' b' c' with hρ
  set Cm := structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ with hCm
  obtain ⟨hc0, hc1⟩ := bpz_gaussParameterC_half_mem hγ hαlo hαhi
  have h2c := bpz_gaussParameterC_half γ α₁
  set φ : ℝ → ℝ := fun u => Complex.normSq (H a' b' c' u) with hφ
  set ψ : ℝ → ℝ := fun u => Complex.normSq (H (a' - c' + 1) (b' - c' + 1)
    (2 - c') u) with hψ
  have hcφ : ∀ n : ℕ, (c' : ℂ) ≠ -n := bpz_ne_neg_nat_of_pos hc0
  have hcψ : ∀ n : ℕ, (2 - (c' : ℂ)) ≠ -n := by
    have h := bpz_ne_neg_nat_of_pos (c := 2 - c') (by linarith)
    intro n; push_cast at h; exact h n
  have hφd : ContDiffOn ℝ 2 φ (Ioo (-1) 1) := bpzHG_contDiffOn_normSq hH hcφ
  have hψd : ContDiffOn ℝ 2 ψ (Ioo (-1) 1) := bpzHG_contDiffOn_normSq hH hcψ
  have hφ0 : φ 0 = 1 := by
    simp [hφ, Complex.ofReal_zero, bpzHG_eq_one_at_zero hH hcφ, map_one]
  have hψ0 : ψ 0 = 1 := by
    simp [hψ, Complex.ofReal_zero, bpzHG_eq_one_at_zero hH hcψ, map_one]
  -- the normalization
  set K : ℝ := 2 * μ ^ (-p) / γ * Real.Gamma p with hK
  have hKpos : 0 < K := by
    have := Real.Gamma_pos_of_pos hp
    positivity
  set A₀ : ℝ := Cm / K with hA₀
  -- the negative moment and its derivatives
  have hχ : 0 < γ / 2 := by positivity
  have hγ4 : γ ^ 2 < 4 := by
    have h := mul_self_lt_mul_self hγ.le hγ2
    rw [← sq] at h
    linarith only [h]
  have ha1 : γ * (γ / 2) / 2 ≤ 1 := by linarith
  have hα₁Q : α₁ < Q γ := by
    rw [hQ]
    have : 0 < γ / 2 := hχ
    linarith only [hαhi, this]
  obtain ⟨hd1, hd2⟩ := bpz_hasFDerivAt_moments P X hX hγ hγ2 M hM hMm hχ ha1 hα₁Q hα₂ hα₃ hp
  set F0 : ℂ → ℝ := fun z => ∫ ω, bpzSoftMassReal (γ * (γ / 2) / 2) 0
    (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) z ^ (-p) ∂P with hF0
  set F1 : ℂ → ℂ →L[ℝ] ℝ := fun z => ∫ ω, bpzMomField1 (γ * (γ / 2) / 2) p 0
    (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) z ∂P with hF1
  set F2 : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun z => ∫ ω, bpzMomField2 (γ * (γ / 2) / 2) p 0
    (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (bpzBaseWeight γ (γ / 2) α₁ α₂ α₃) (M ω) z ∂P with hF2
  have hreg : ∀ u : ℝ, 0 < u → u < 1 → (u : ℂ) ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
    intro u hu0 hu1
    refine ⟨Complex.ofReal_ne_zero.mpr hu0.ne', fun h => ?_⟩
    have : u = 1 := by exact_mod_cast h
    linarith only [this, hu1]
  -- (f1) the moment is the explicit profile on `(0, 1)`
  have hf1 : ∀ u : ℝ, 0 < u → u < 1 → F0 u = A₀ * (φ u + ρ * (u ^ κ * ψ u)) := by
    intro u hu0 hu1
    have h1 := bpz_fourPointT_eq_moment P X hX hγ hγ2 M hM hMm hχ hα₁Q hα₂ hα₃ μ
      (hreg u hu0 hu1).1 (hreg u hu0 hu1).2
    rw [show fourPointSExp γ (-(γ / 2)) α₁ α₂ α₃ = p by
      unfold fourPointSExp
      ring] at h1
    have h2 := hdiag _ (by
      show (u : ℂ).im ≠ 0 ∨ (0 < (u : ℂ).re ∧ (u : ℂ).re < 1)
      right
      exact ⟨hu0, hu1⟩)
    rw [h1, bpzHG_norm_sq_eq_normSq, bpzHG_norm_sq_eq_normSq, bpzHG_normSq_gaussFMinus,
      bpzHG_normSq_gaussFPlus H a' b' c' hu0, h2c] at h2
    rw [hA₀, div_mul_eq_mul_div, eq_div_iff hKpos.ne', ← h2]
    ring
  -- (f2) derivatives of the moment along the reals
  have hf2 : ∀ u : ℝ, 0 < u → u < 1 →
      HasDerivAt (fun v : ℝ => F0 v) (F1 u 1) u ∧
        HasDerivAt (fun v : ℝ => F1 v 1) (F2 u 1 1) u := by
    intro u hu0 hu1
    have hof := (hasDerivAt_id u).ofReal_comp
    constructor
    · exact (hd1 u (hreg u hu0 hu1)).comp_hasDerivAt u hof
    · have h := ((hd2 u (hreg u hu0 hu1)).clm_apply (hasFDerivAt_const (1 : ℂ) _)).comp_hasDerivAt u hof
      simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h
      exact h
  -- (f3) the derivatives are the explicit ones
  have hf3 : ∀ u : ℝ, 0 < u → u < 1 →
      F2 u 1 1 = A₀ * (deriv (deriv φ) u + ρ * (κ * (κ - 1) * u ^ (κ - 2) * ψ u +
        2 * (κ * u ^ (κ - 1) * deriv ψ u) + u ^ κ * deriv (deriv ψ) u)) := by
    intro u hu0 hu1
    have hev : (fun v : ℝ => F0 v) =ᶠ[𝓝 u] fun v => A₀ * (φ v + ρ * (v ^ κ * ψ v)) := by
      filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv using hf1 v hv.1 hv.2
    have hD1 : ∀ v : ℝ, 0 < v → v < 1 → F1 v 1 =
        A₀ * (deriv φ v + ρ * (κ * v ^ (κ - 1) * ψ v + v ^ κ * deriv ψ v)) := by
      intro v hv0 hv1
      have hev' : (fun v : ℝ => F0 v) =ᶠ[𝓝 v] fun v => A₀ * (φ v + ρ * (v ^ κ * ψ v)) := by
        filter_upwards [Ioo_mem_nhds hv0 hv1] with w hw using hf1 w hw.1 hw.2
      exact ((hf2 v hv0 hv1).1.congr_of_eventuallyEq hev'.symm).unique
        (bpzEP_hasDerivAt_profile hφd hψd A₀ ρ κ hv0 hv1)
    have hev1 : (fun v : ℝ => F1 v 1) =ᶠ[𝓝 u]
        fun v => A₀ * (deriv φ v + ρ * (κ * v ^ (κ - 1) * ψ v + v ^ κ * deriv ψ v)) := by
      filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv using hD1 v hv.1 hv.2
    have _ := hev
    exact ((hf2 u hu0 hu1).2.congr_of_eventuallyEq hev1.symm).unique
      (bpzEP_hasDerivAt_profile' hφd hψd A₀ ρ κ hu0 hu1)
  -- the asymptotics of the rooted terms
  obtain ⟨r₁, hr₁, hr₁o⟩ := DOZZ.Proofs.gammaHalf_oneRooted_Taylor_asymptotic P X M γ α₁ α₂ α₃
    hγ hγ4 hαlo hγsq hαhi hα₂ hα₃ hs hX hM
  have hr₂o := DOZZ.Proofs.gammaHalf_twoRooted_Taylor_is_littleO P X M γ α₁ α₂ α₃ hγ hγ2 hγsq
    hαlo hαhi hα₂ hα₃ hs hX hM
  set A : ℝ := gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p with hA
  -- (f4)–(f6): the identity along `(0, 1/4]`, in real parts
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
      A₀ * ρ * ψ t = -(p * A) +
        ((r₁ t).re + (gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃ p t).re) / t ^ κ -
          A₀ * ((φ t - φ 0 - deriv φ 0 * t) / t ^ κ) := by
    intro t ht0 ht
    have ht1 : t < 1 := by linarith
    -- Taylor for the explicit profile
    have hT := bpz_taylor_singular (g := fun v => A₀ * (φ v + ρ * (v ^ κ * ψ v)))
      (g' := fun v => A₀ * (deriv φ v + ρ * (κ * v ^ (κ - 1) * ψ v + v ^ κ * deriv ψ v)))
      (g'' := fun v => A₀ * (deriv (deriv φ) v + ρ * (κ * (κ - 1) * v ^ (κ - 2) * ψ v +
        2 * (κ * v ^ (κ - 1) * deriv ψ v) + v ^ κ * deriv (deriv ψ) v)))
      ht0 (fun u hu => bpzEP_hasDerivAt_profile hφd hψd A₀ ρ κ hu.1 (by linarith only [hu.2, ht1]))
      (fun u hu => bpzEP_hasDerivAt_profile' hφd hψd A₀ ρ κ hu.1 (by linarith only [hu.2, ht1]))
      (bpzEP_tendsto_profile hφd hψd A₀ ρ (by linarith))
      (bpzEP_tendsto_profile' hφd hψd A₀ ρ hκ1)
      (bpzEP_integrableOn_profile'' hφd hψd A₀ ρ hκ1 ht0 ht1)
    -- the rooted terms are the Taylor remainder
    have hR := bpz_rootedTerms_eq_integral P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hαlo hγsq hαhi hα₂ hα₃
      hp.le ht0 ht (g2 := fun v => A₀ * (deriv (deriv φ) v + ρ * (κ * (κ - 1) * v ^ (κ - 2) *
        ψ v + 2 * (κ * v ^ (κ - 1) * deriv ψ v) + v ^ κ * deriv (deriv ψ) v)))
      (fun u hu0 hu => by
        exact (hf3 u hu0 (by linarith)).symm ▸ bpz_momField2_one_one_eq P X hX γ hγ hγ2 M hM hMm α₁ α₂ α₃ hα₁Q hα₂ hα₃ hp.le
          (hreg u hu0 (by linarith)).1 (hreg u hu0 (by linarith)).2)
    -- real parts
    have hRre := congrArg Complex.re hR
    simp only [Complex.add_re, Complex.ofReal_re] at hRre
    rw [hr₁ (t : ℂ)] at hRre
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, mul_zero, sub_zero, zero_mul,
      add_zero, neg_zero, Complex.norm_real, Real.norm_of_nonneg ht0.le, ← hκ, ← hp_def]
      at hRre
    have hT' := hT
    rw [hφ0] at hT'
    have e1 : -(p * A) * t ^ κ + (r₁ t).re + (gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃ p t).re =
        A₀ * (φ t + ρ * (t ^ κ * ψ t)) - (A₀ * 1 + A₀ * deriv φ 0 * t) := by
      linarith only [hT', hRre]
    rw [hφ0]
    conv_rhs => lhs; rhs; lhs; equals A₀ * (φ t - 1 - deriv φ 0 * t) + (A₀ * ρ * ψ t + p * A) * t ^ κ =>
      linear_combination e1
    rw [add_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht0 κ).ne', mul_div_assoc]
    ring
  -- limits
  have hlimL : Tendsto (A₀ * ρ * ψ ·) (𝓝[>] 0) (𝓝 (A₀ * ρ)) := by
    have hψc : Tendsto ψ (𝓝[>] 0) (𝓝 1) := by
      exact hψ0.symm ▸ ((bpzEP_continuousOn hψd).1.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using hψc.const_mul (A₀ * ρ)
  have hre : ∀ {f : ℂ → ℂ}, IsComplexLittleOAtZero κ f →
      Tendsto (fun t : ℝ => (f t).re / t ^ κ) (𝓝[>] 0) (𝓝 0) := by
    intro f hf
    simpa [Function.comp_def, Complex.div_ofReal_re] using (Complex.continuous_re.tendsto 0).comp (bpz_littleO_along_reals hf)
  have hlim := tendsto_nhds_unique (hlimL.congr' (by
    filter_upwards [Ioc_mem_nhdsGT (show 0 < 1 / 4 by norm_num)] with t ht
    exact key t ht.1 ht.2)) ((tendsto_const_nhds.add (by simpa [add_div] using (hre hr₁o).add (hre hr₂o))).sub ((bpzEP_tendsto_taylor hφd hκ2).const_mul A₀))
  rw [add_zero, mul_zero, sub_zero] at hlim
  -- (f7) the rooted coefficient
  rw [show ρ * Cm = K * (A₀ * ρ) by
    rw [hA₀]
    field_simp, hlim]
  have e2 : K * -(p * A) = (2 * μ ^ (-p) / γ * Real.Gamma p) * (-p * A) := by
    ring
  simpa using fusion_normalized_rootedCoefficient P X hX γ hγ hγ2 M hM μ α₁ α₂ α₃ hμ hs

/-- **The shift relation for `2 < γ² < 4`.** -/
theorem bpz_shift_large_gamma {Ω : Type*} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ)
    (γ μ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hγsq : 2 < γ ^ 2) (hμ : 0 < μ)
    (hαlo : γ / 2 < α₁) (hαhi : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hdiag : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
        (‖gaussFMinus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃) (gaussParameterB γ (γ / 2) α₁ α₂ α₃)
            (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 +
          gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
            ‖gaussFPlus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2)) :
    gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
        (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ =
        -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
          structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ := by
  obtain ⟨N, hNm, hNfin, hMN⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  rw [bpz_structureConstant_congr P hMN, bpz_structureConstant_congr P hMN]
  refine bpz_shift_large_gamma_meas hH P X N γ μ α₁ α₂ α₃ hγ hγ2 hγsq hμ hαlo hαhi hα₂ hα₃ hs hX
    (bpz_isGMCOf_congr hM hNfin hMN) hNm fun z hz => ?_
  rw [← bpz_fourPointT_congr P hMN, ← bpz_structureConstant_congr P hMN]
  exact hdiag z hz

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # The unreflected `γ/2` formula on the whole range `0 < γ < 2`

The shift relation holds for `γ² < 2` (analytic continuation from the interval treated in
[KRV-local]) and for `2 < γ² < 4` (Taylor expansion with the rooted asymptotics). At `γ² = 2` both
sides of the shift relation are continuous in `γ` along a family of GMC measures
(`bpz_continuousAt_structureConstant_gamma`), so the relation passes to the limit. Together with
the diagonal formula at `χ = γ/2` this gives the unreflected formula.

The diagonal formula is the statement `DOZZ.degenerateFourPoint_diagonal_classification` (at
`χ = γ/2`); it enters here as a hypothesis, for all GMC measures, all `γ ∈ (0, 2)` and all first
charges of the unreflected domain. -/

/-- The constraints of the unreflected domain persist near `γ₀`. -/
theorem bpz_unreflected_domain_eventually {γ₀ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ₀) (hγ2 : γ₀ < 2)
    (hαlo : γ₀ / 2 < α₁) (hαhi : α₁ < 2 / γ₀) (hα₂ : α₂ < Q γ₀) (hα₃ : α₃ < Q γ₀)
    (hs : 2 * Q γ₀ + γ₀ / 2 < α₁ + α₂ + α₃) :
    ∀ᶠ γ in 𝓝 γ₀, 0 < γ ∧ γ < 2 ∧ γ / 2 < α₁ ∧ α₁ < 2 / γ ∧ α₂ < Q γ ∧ α₃ < Q γ ∧
      2 * Q γ + γ / 2 < α₁ + α₂ + α₃ := by
  have hQc : ContinuousAt Q γ₀ := by
    show ContinuousAt (fun γ => 2 / γ + γ / 2) γ₀
    exact (continuousAt_const.div continuousAt_id hγ.ne').add (continuousAt_id.div_const 2)
  filter_upwards [continuousAt_const.eventually_lt continuousAt_id hγ,
    continuousAt_id.eventually_lt continuousAt_const hγ2,
    (continuousAt_id.div_const 2).eventually_lt continuousAt_const hαlo,
    continuousAt_const.eventually_lt (continuousAt_const.div continuousAt_id hγ.ne') hαhi,
    continuousAt_const.eventually_lt hQc hα₂, continuousAt_const.eventually_lt hQc hα₃,
    ((hQc.const_mul 2).add (continuousAt_id.div_const 2)).eventually_lt continuousAt_const hs]
    with γ h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The three arguments of `lFun` in the planar constant are not integers. -/
theorem bpz_planar_args_nonint {γ t : ℝ} (hγ : 0 < γ) (hlo : γ / 2 < t) (hhi : t < 2 / γ) :
    (∀ n : ℤ, γ * t / 2 ≠ n) ∧ (∀ n : ℤ, -(γ ^ 2 / 2) / 2 ≠ n) ∧
      ∀ n : ℤ, 2 - γ * t / 2 + γ ^ 2 / 2 / 2 ≠ n := by
  have hγt1 : γ * t / 2 < 1 := by
    have := mul_lt_mul_of_pos_left hhi hγ
    have e : γ * (2 / γ) = 2 := by field_simp
    linarith
  have hγt0 : γ ^ 2 / 4 < γ * t / 2 := by
    have := mul_lt_mul_of_pos_left hlo hγ
    nlinarith
  have hpos : 0 < γ ^ 2 / 4 := by positivity
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · have h0 : (0 : ℝ) < n := by linarith
    have h1 := hn.symm ▸ hγt1
    have : 0 < n := by exact_mod_cast h0
    have : n < 1 := by exact_mod_cast h1
    omega
  · have h0 : (-1 : ℝ) < n := by linarith
    have h1 : (n : ℝ) < 0 := by linarith
    have : (-1) < n := by exact_mod_cast h0
    have : n < 0 := by exact_mod_cast h1
    omega
  · have h0 : (1 : ℝ) < n := by linarith
    have h1 : (n : ℝ) < 2 := by linarith
    have : 1 < n := by exact_mod_cast h0
    have : n < 2 := by exact_mod_cast h1
    omega

/-- The explicit coefficients of the shift relation are continuous in `γ`. -/
theorem bpz_continuousAt_shift_coefficients {γ₀ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ₀) (hγ2 : γ₀ < 2)
    (hαlo : γ₀ / 2 < α₁) (hαhi : α₁ < 2 / γ₀) (hα₂ : α₂ < Q γ₀) (hα₃ : α₃ < Q γ₀)
    (hs : 2 * Q γ₀ + γ₀ / 2 < α₁ + α₂ + α₃) :
    ContinuousAt (fun γ => gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
      (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁)) γ₀ ∧
    ContinuousAt (fun γ => (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re) γ₀ := by
  have _ := hγ2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    bpz_gauss_args_pos hγ hαlo hαhi hα₂ hα₃ hs
  have hQa : AnalyticAt ℝ Q γ₀ := by
    show AnalyticAt ℝ (fun γ => 2 / γ + γ / 2) γ₀
    exact (analyticAt_const.div analyticAt_id hγ.ne').add (analyticAt_id.div analyticAt_const
      two_ne_zero)
  have hA : AnalyticAt ℝ (fun γ => gaussParameterA γ (γ / 2) α₁ α₂ α₃) γ₀ := by
    unfold gaussParameterA
    have h := hQa
    fun_prop
  refine ⟨(bpz_analyticAt_gaussCoefficientRatio hA (by
    unfold gaussParameterB
    have h := hQa
    fun_prop) (by
    unfold gaussParameterC
    have h := hQa
    fun_prop) h1 h2 h3 h4 h5 h6 h7 h8 h9
    h10).continuousAt, ?_⟩
  obtain ⟨g1, g2, g3⟩ := bpz_planar_args_nonint hγ hαlo hαhi
  exact (bpz_analyticAt_re_planarGaussConstant (k := fun γ => γ ^ 2 / 2)
    (β := fun γ => γ * α₁) (x₀ := γ₀) (by fun_prop) (by fun_prop)
    (by assumption) (g2) (by assumption)).continuousAt

/-- **The unreflected `γ/2` formula, conditional on the diagonal formula.** -/
theorem bpz_gammaHalf_full_unreflected_formula_of_diag {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hαlo : γ / 2 < α₁) (hαhi : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hdiag : ∀ (M' : Ω → Measure ℂ) (γ' t : ℝ), 0 < γ' → γ' < 2 → IsGMCOf P X γ' M' →
      γ' / 2 < t → t < 2 / γ' → α₂ < Q γ' → α₃ < Q γ' → 2 * Q γ' + γ' / 2 < t + α₂ + α₃ →
      ∀ z ∈ gaussCutPlane, fourPointT P M' γ' μ (-(γ' / 2)) t α₂ α₃ z =
        structureConstant P M' γ' μ (t - γ' / 2) α₂ α₃ *
          (‖gaussFMinus H (gaussParameterA γ' (γ' / 2) t α₂ α₃)
              (gaussParameterB γ' (γ' / 2) t α₂ α₃) (gaussParameterC γ' (γ' / 2) t) z‖ ^ 2 +
            gaussCoefficientRatio (gaussParameterA γ' (γ' / 2) t α₂ α₃)
                (gaussParameterB γ' (γ' / 2) t α₂ α₃) (gaussParameterC γ' (γ' / 2) t) *
              ‖gaussFPlus H (gaussParameterA γ' (γ' / 2) t α₂ α₃)
                (gaussParameterB γ' (γ' / 2) t α₂ α₃) (gaussParameterC γ' (γ' / 2) t) z‖ ^ 2)) :
    let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
    let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
    let c := gaussParameterC γ (γ / 2) α₁
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
            ‖gaussFMinus H a b c z‖ ^ 2 +
          (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re) *
            structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ *
              ‖gaussFPlus H a b c z‖ ^ 2 := by
  /- The shift relation at a fixed `γ`, as a proposition (used only inside proofs). -/
  have bpz_shift_all :
      gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
        (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ =
        -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
          structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ := by
    have hnc : ∀ (M' : Ω → Measure ℂ) (γ' : ℝ), 0 < γ' → γ' < 2 → IsGMCOf P X γ' M' →
        γ' ^ 2 ≠ 2 → γ' / 2 < α₁ → α₁ < 2 / γ' → α₂ < Q γ' → α₃ < Q γ' →
        2 * Q γ' + γ' / 2 < α₁ + α₂ + α₃ →
        gaussCoefficientRatio (gaussParameterA γ' (γ' / 2) α₁ α₂ α₃)
            (gaussParameterB γ' (γ' / 2) α₁ α₂ α₃) (gaussParameterC γ' (γ' / 2) α₁) *
              structureConstant P M' γ' μ (α₁ - γ' / 2) α₂ α₃ =
            -μ * (planarGaussConstant (γ' ^ 2 / 2) (γ' * α₁)).re *
              structureConstant P M' γ' μ (α₁ + γ' / 2) α₂ α₃ := by
      intro M' γ' h0 h2 hM' hne hlo hhi h₂ h₃ hs'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact bpz_shift_small_gamma hH P X M' γ' μ α₁ α₂ α₃ h0 hlt hμ hlo hhi h₂ h₃ hs' hX hM'
          fun t ht1 ht2 => hdiag M' γ' t h0 h2 hM' ht1 ht2 h₂ h₃
      · exact bpz_shift_large_gamma hH P X M' γ' μ α₁ α₂ α₃ h0 h2 hgt hμ hlo hhi h₂ h₃ hs' hX hM'
          (hdiag M' γ' α₁ h0 h2 hM' hlo hhi h₂ h₃ hs')
    by_cases hcrit : γ ^ 2 ≠ 2
    · exact hnc M γ hγ hγ₂ hM hcrit hαlo hαhi hα₂ hα₃ hs
    push Not at hcrit
    -- a family of GMC measures
    have hex : ∀ γ' ∈ Ioo (0 : ℝ) 2, ∃ M' : Ω → Measure ℂ, IsGMCOf P X γ' M' := by
      intro γ' hγ'
      obtain ⟨_, M', -, hM'⟩ := equatorGFF_circle_average_GMC_exists P X hX γ' hγ'.1 hγ'.2
      exact ⟨M', hM'⟩
    let Mfam : ℝ → Ω → Measure ℂ := fun γ' =>
      if h : γ' ∈ Ioo 0 2 then Classical.choose (hex γ' h) else M
    have hMfam : ∀ γ' ∈ Ioo (0 : ℝ) 2, IsGMCOf P X γ' (Mfam γ') := by
      intro γ' hγ'
      simp only [Mfam, hγ', ↓reduceDIte]
      exact Classical.choose_spec _
    have hγmem : γ ∈ Ioo 0 2 := ⟨hγ, hγ₂⟩
    have hMγ :=
      equatorGFF_GMC_unique_ae P X hX γ (Mfam γ) M (hMfam γ hγmem) hM
    -- the two sides along the family
    set L : ℝ → ℝ := fun γ' => gaussCoefficientRatio (gaussParameterA γ' (γ' / 2) α₁ α₂ α₃)
        (gaussParameterB γ' (γ' / 2) α₁ α₂ α₃) (gaussParameterC γ' (γ' / 2) α₁) *
      structureConstant P (Mfam γ') γ' μ (α₁ - γ' / 2) α₂ α₃ with hL
    set R : ℝ → ℝ := fun γ' => -μ * (planarGaussConstant (γ' ^ 2 / 2) (γ' * α₁)).re *
      structureConstant P (Mfam γ') γ' μ (α₁ + γ' / 2) α₂ α₃ with hR
    have hQ : Q γ = 2 / γ + γ / 2 := rfl
    obtain ⟨hρc, hPc⟩ := bpz_continuousAt_shift_coefficients hγ hγ₂ hαlo hαhi hα₂ hα₃ hs
    have hsp : 0 < sExp γ (α₁ + γ / 2) α₂ α₃ := by
      exact div_pos (by linarith) hγ
    have hCm := bpz_continuousAt_structureConstant_gamma P X hX Mfam hMfam μ hμ
      (f := fun γ' => α₁ - γ' / 2) (by fun_prop) α₂ α₃ hγmem
      (by linarith) hα₂ hα₃ (div_pos (by linarith) hγ)
    have hCp := bpz_continuousAt_structureConstant_gamma P X hX Mfam hMfam μ hμ
      (f := fun γ' => α₁ + γ' / 2) (by fun_prop) α₂ α₃ hγmem
      (by linarith) hα₂ hα₃ hsp
    have hLc : ContinuousAt L γ := hρc.mul hCm
    have hRc : ContinuousAt R γ := (continuousAt_const.mul hPc).mul hCp
    -- equality off the critical point
    have hev : L =ᶠ[𝓝[≠] γ] R := by
      filter_upwards [nhdsWithin_le_nhds (bpz_unreflected_domain_eventually hγ hγ₂ hαlo hαhi hα₂ hα₃ hs), self_mem_nhdsWithin] with γ' h hne
      obtain ⟨h0, h2, hlo, hhi, h₂, h₃, hs'⟩ := h
      exact hnc _ γ' h0 h2 (hMfam γ' ⟨h0, h2⟩) (by
        intro heq
        apply hne
        have : γ' ^ 2 = γ ^ 2 := by rw [heq, hcrit]
        exact (pow_left_inj₀ h0.le hγ.le two_ne_zero).mp this) hlo hhi h₂ h₃ hs'
    have hLR := tendsto_nhds_unique
      ((hLc.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hRc.tendsto.mono_left nhdsWithin_le_nhds)
    simp only [hL, hR] at hLR
    rw [bpz_structureConstant_congr P hMγ, bpz_structureConstant_congr P hMγ] at hLR
    exact hLR
  intro a b c
  exact bpz_unreflected_of_shift P M γ μ α₁ α₂ α₃
    (hdiag M γ α₁ hγ hγ₂ hM hαlo hαhi hα₂ hα₃ hs)
    (bpz_shift_all)

/-! # The unreflected `γ/2` formula

Proof of `DOZZ.gammaHalf_full_unreflected_formula`: the conditional theorem
`bpz_gammaHalf_full_unreflected_formula_of_diag` applied to the diagonal classification at
`χ = γ/2`. -/

/-- **The unreflected `γ/2` formula** ([KRV, Theorem 9.1]). -/
theorem _root_.DOZZ.gammaHalf_full_unreflected_formula {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hαlo : γ / 2 < α₁) (hαhi : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
    let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
    let c := gaussParameterC γ (γ / 2) α₁
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
            ‖gaussFMinus H a b c z‖ ^ 2 +
          (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re) *
            structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ *
              ‖gaussFPlus H a b c z‖ ^ 2 := bpz_gammaHalf_full_unreflected_formula_of_diag hH P X M γ μ α₁ α₂ α₃ hγ hγ₂ hμ hαlo
    hαhi hα₂ hα₃ hs hX hM fun M' γ' t h0 h2 hM' hlo hhi h₂ h₃ hs' =>
      degenerateFourPoint_diagonal_classification hH P X M' γ' μ (γ' / 2) t α₂ α₃ h0 h2 hμ
        (Or.inl rfl)
        (by
          have hQ : Q γ' = 2 / γ' + γ' / 2 := rfl
          have : 0 < γ' / 2 := by positivity
          linarith)
        h₂ h₃ hs' hX hM'

end DOZZ.Proofs
