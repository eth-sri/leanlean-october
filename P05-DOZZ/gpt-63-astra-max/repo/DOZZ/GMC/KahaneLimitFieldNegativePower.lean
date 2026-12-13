/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.CircleAverage
public import DOZZ.GMC.FieldChaosNegativePower
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped CompactlySupported

/-! Uniqueness transfer once mixed cutoff test integrals are Cauchy in measure. -/

/-- Subtraction preserves convergence in measure for real-valued families. -/
theorem tendstoInMeasure_sub
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) {l : Filter ι}
    (F G : ι → Ω → ℝ) (Flim Glim : Ω → ℝ)
    (hF : TendstoInMeasure P F l Flim)
    (hG : TendstoInMeasure P G l Glim) :
    TendstoInMeasure P (fun i ω => F i ω - G i ω) l
      (fun ω => Flim ω - Glim ω) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ((tendstoInMeasure_iff_norm).mp hF δ hδ).add ((tendstoInMeasure_iff_norm).mp hG δ hδ)) ?_ ?_
  · intro i
    exact bot_le
  · intro i
    let A := {ω | δ ≤ ‖F i ω - Flim ω‖}
    let B := {ω | δ ≤ ‖G i ω - Glim ω‖}
    let E := {ω | ε ≤ ‖(F i ω - G i ω) - (Flim ω - Glim ω)‖}
    refine le_trans (measure_mono ?_) (measure_union_le A B)
    intro ω hω
    change ε ≤ _ at hω
    by_contra hnot
    exact (not_le_of_gt (lt_of_le_of_lt (by
      calc
        _ = ‖(F i ω - Flim ω) - (G i ω - Glim ω)‖ := by ring
        _ ≤ _ := norm_sub_le _ _) (by grind))) hω

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Mellin representation of negative moments for measurable nonnegative masses, including
possible zero values. -/

/-- Mellin's Laplace representation remains valid for a measurable nonnegative random variable
that may vanish. Positive shifts and monotone convergence handle the infinite value at zero. -/
theorem nonneg_rpow_neg_lintegral_eq_weighted_laplace
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Ω → ℝ)
    (hm : ∀ ω, 0 ≤ m ω) (hmA : AEMeasurable m P) (q : ℝ) (hq : 0 < q) :
    ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (m ω)) (-q) ∂P =
      ENNReal.ofReal (1 / Real.Gamma q) *
        ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (q - 1)) *
          (∫⁻ ω, ENNReal.ofReal (Real.exp (-(m ω * t))) ∂P) ∂volume := by
  classical
  let ε : ℕ → ℝ := fun n => (1 / 2) ^ n
  have hεpos (n : ℕ) : 0 < ε n := by
    positivity
  have hεmono : Antitone ε := by
    intro i j hij
    exact pow_le_pow_of_le_one (by norm_num)
      (by norm_num) hij
  have hεtend : Tendsto ε atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let mε : ℕ → Ω → ℝ := fun n ω => m ω + ε n
  have hmεpos (n : ℕ) (ω : Ω) : 0 < mε n ω :=
    lt_of_lt_of_le (hεpos n) (by grind)
  have hmεA (n : ℕ) : AEMeasurable (mε n) P := by
    fun_prop
  let ψ : ℝ → ℝ≥0∞ := fun x => ENNReal.rpow (ENNReal.ofReal x) (-q)
  have hψcont : Continuous ψ := by
    exact ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
  let L : ℕ → Ω → ℝ≥0∞ := fun n ω => ψ (mε n ω)
  let Llim : Ω → ℝ≥0∞ := fun ω => ψ (m ω)
  have hLmono : ∀ ω, Monotone (L · ω) := by
    intro ω i j hij
    have hbase : mε j ω ≤ mε i ω := by
      dsimp [mε]
      simpa [add_comm] using add_le_add_left (hεmono hij) (m ω)
    have hpow :=
      Real.rpow_le_rpow_of_nonpos (hmεpos j ω) hbase (neg_nonpos.mpr hq.le)
    change ψ (mε i ω) ≤ ψ (mε j ω)
    dsimp [ψ]
    rw [ENNReal.ofReal_rpow_of_pos (hmεpos i ω),
      ENNReal.ofReal_rpow_of_pos (hmεpos j ω)]
    exact ENNReal.ofReal_le_ofReal hpow
  have hLInt := lintegral_tendsto_of_tendsto_of_monotone (by
    intro n
    exact hψcont.measurable.comp_aemeasurable (hmεA n))
    (ae_of_all P hLmono) (ae_of_all P (by
      intro ω
      have hmεtend : Tendsto (mε · ω) atTop (𝓝 (m ω)) := by
        simpa using (tendsto_const_nhds.add hεtend)
      exact hψcont.continuousAt.tendsto.comp hmεtend))

  let ν := volume.restrict (Ioi (0 : ℝ))
  let c := ENNReal.ofReal (1 / Real.Gamma q)
  let w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (q - 1))
  let F : ℕ → Ω × ℝ → ℝ≥0∞ := fun n z =>
    ENNReal.ofReal (z.2 ^ (q - 1) * Real.exp (-(mε n z.1 * z.2)))
  let Flim : Ω × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (z.2 ^ (q - 1) * Real.exp (-(m z.1 * z.2)))
  have hFmeas : ∀ n, AEMeasurable (F n) (P.prod ν) := by
    intro n
    have hmprod : AEMeasurable (fun z : Ω × ℝ => mε n z.1) (P.prod ν) :=
      (hmεA n).comp_fst
    have htprod : AEMeasurable (fun z : Ω × ℝ => z.2) (P.prod ν) :=
      measurable_snd.aemeasurable
    have harg :=
      (hmprod.mul htprod).neg
    have hexp := Real.measurable_exp.comp_aemeasurable harg
    have hpow : Measurable (fun z : Ω × ℝ => z.2 ^ (q - 1)) := by fun_prop
    have hreal :=
      hpow.aemeasurable.mul hexp
    exact hreal.ennreal_ofReal
  have hprod_t : ∀ᵐ z ∂(P.prod ν), 0 < z.2 := by
    let s : Set (Ω × ℝ) := {z | z.2 ∈ Ioi (0 : ℝ)}
    have hs : MeasurableSet s := by
      exact measurableSet_preimage measurable_snd measurableSet_Ioi
    have hright : ∀ᵐ x ∂P, ∀ᵐ y ∂ν, (x, y) ∈ s := by
      filter_upwards [] with x
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact hy
    simpa [s, Set.mem_Ioi] using (Measure.ae_prod_mem_iff_ae_ae_mem hs).2 hright
  have hFmono : ∀ᵐ z ∂(P.prod ν), Monotone (fun n => F n z) := by
    filter_upwards [hprod_t] with z ht
    intro i j hij
    have hmass : mε j z.1 ≤ mε i z.1 := by
      dsimp [mε]
      simpa [add_comm] using add_le_add_left (hεmono hij) (m z.1)
    have hprod :=
      mul_le_mul_of_nonneg_right hmass ht.le
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hprod)) (Real.rpow_nonneg (le_of_lt ht) _))
  have hFlim : ∀ z, Tendsto (F · z) atTop (𝓝 (Flim z)) := by
    intro z
    let g : ℝ → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (z.2 ^ (q - 1) * Real.exp (-(x * z.2)))
    have hg : Continuous g := by
      exact ENNReal.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg))
    have hmεtend : Tendsto (mε · z.1) atTop (𝓝 (m z.1)) := by
      simpa using (tendsto_const_nhds.add hεtend)
    have h := hg.continuousAt.tendsto.comp hmεtend
    convert h using 1
    funext n
    simp [F, g, mε]
  have hFInt := lintegral_tendsto_of_tendsto_of_monotone hFmeas
    hFmono (ae_of_all _ hFlim)

  let R : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ t in Ioi 0, w t *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-(mε n ω * t))) ∂P) ∂volume
  let Rlim :=
    ∫⁻ t in Ioi (0 : ℝ), w t *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-(m ω * t))) ∂P) ∂volume
  have hprodR (n : ℕ) : ∫⁻ z, F n z ∂(P.prod ν) = R n := by
    have hf : AEMeasurable (Function.uncurry (fun ω t => F n (ω, t))) (P.prod ν) := by
      have hEq : Function.uncurry (fun ω t => F n (ω, t)) = F n := by
        funext z
        cases z
        rfl
      exact hFmeas n
    have hfactor : ∀ᵐ t ∂ν,
        (∫⁻ ω, F n (ω, t) ∂P) = w t *
          (∫⁻ ω, ENNReal.ofReal (Real.exp (-(mε n ω * t))) ∂P) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hct : w t ≠ ∞ := ENNReal.ofReal_ne_top
      conv_lhs => rhs; equals fun ω => w t *
        ENNReal.ofReal (Real.exp (-(mε n ω * t))) =>
        funext ω
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
      exact lintegral_const_mul' _ _ hct
    refine Eq.trans ?_ (lintegral_congr_ae hfactor)
    exact Eq.trans (lintegral_prod _ hf) (MeasureTheory.lintegral_lintegral_swap
      (f := fun ω t => F n (ω, t)) hf)
  have hprodRlim : ∫⁻ z, Flim z ∂(P.prod ν) = Rlim := by
    have hf : AEMeasurable (Function.uncurry (fun ω t => Flim (ω, t))) (P.prod ν) := by
      have hEq : Function.uncurry (fun ω t => Flim (ω, t)) = Flim := by
        funext z
        cases z
        rfl
      have hmprod : AEMeasurable (fun z : Ω × ℝ => m z.1) (P.prod ν) := hmA.comp_fst
      have harg :=
        (hmprod.mul measurable_snd.aemeasurable).neg
      have hexp := Real.measurable_exp.comp_aemeasurable harg
      have hpow : Measurable (fun z : Ω × ℝ => z.2 ^ (q - 1)) := by fun_prop
      exact (hpow.aemeasurable.mul hexp).ennreal_ofReal
    have hfactor : ∀ᵐ t ∂ν,
        (∫⁻ ω, Flim (ω, t) ∂P) = w t *
          (∫⁻ ω, ENNReal.ofReal (Real.exp (-(m ω * t))) ∂P) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      conv_lhs => rhs; equals fun ω => w t *
        ENNReal.ofReal (Real.exp (-(m ω * t))) =>
        funext ω
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    refine Eq.trans ?_ (lintegral_congr_ae hfactor)
    exact Eq.trans (lintegral_prod _ hf) (MeasureTheory.lintegral_lintegral_swap
      hf)
  have hformula (n : ℕ) :
      ∫⁻ ω, L n ω ∂P = c * R n := by
    have h := finite_rpow_neg_lintegral_eq_weighted_laplace P (mε n)
      (fun ω => hmεpos n ω) (hmεA n) q hq
    simpa [L, ψ, mε, c, R, w] using h
  have hcfinite : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hleftScaled : Tendsto (fun n => ∫⁻ ω, L n ω ∂P) atTop
      (𝓝 (c * ∫⁻ z, Flim z ∂(P.prod ν))) := by
    apply (ENNReal.Tendsto.const_mul hFInt (Or.inr hcfinite)).congr'
    filter_upwards [] with n
    rw [hformula, hprodR n]
  have hleftEq :=
    tendsto_nhds_unique hLInt hleftScaled
  rw [hprodRlim] at hleftEq
  assumption

/-! Bounded Laplace tests pass field-chaos Kahane comparisons through convergence in measure. -/

/-- A field-chaos Laplace comparison passes to limits in measure. The two probability spaces use
a common subsequence, and bounded convergence transfers the cutoff inequalities to the limits. -/
theorem kahane_limit_field_laplace
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [MeasurableSpace S]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (Φ : ℝ → ΩX → S → ℝ) (Ψ : ℝ → ΩY → S → ℝ)
    (hΦ : ∀ r, DOZZ.IsCenteredGaussianField PX (Φ r))
    (hΨ : ∀ r, DOZZ.IsCenteredGaussianField PY (Ψ r))
    (ν : Measure S) [IsFiniteMeasure ν] (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ t : ℝ) (ht : 0 ≤ t)
    (hcov : ∀ r, ∀ᵐ xy ∂ν.prod ν,
      ∫ ω, Φ r ω xy.1 * Φ r ω xy.2 ∂PX ≤ ∫ ω, Ψ r ω xy.1 * Ψ r ω xy.2 ∂PY)
    (hdiag : ∀ r, ∀ᵐ x ∂ν,
      ∫ ω, Φ r ω x ^ 2 ∂PX ≤ ∫ ω, Ψ r ω x ^ 2 ∂PY)
    (ZX : ΩX → ℝ) (ZY : ΩY → ℝ)
    (hXconv : TendstoInMeasure PX
      (fun r ω => (DOZZ.fieldChaosMass PX (Φ r) ν h γ ω).toReal) atTop ZX)
    (hYconv : TendstoInMeasure PY
      (fun r ω => (DOZZ.fieldChaosMass PY (Ψ r) ν h γ ω).toReal) atTop ZY) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * ZX ω)) ∂PX ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * ZY ω)) ∂PY := by
  classical
  let fX : ℝ → ΩX → ℝ := fun r ω => (DOZZ.fieldChaosMass PX (Φ r) ν h γ ω).toReal
  let fY : ℝ → ΩY → ℝ := fun r ω => (DOZZ.fieldChaosMass PY (Ψ r) ν h γ ω).toReal
  obtain ⟨ns, hns, hXae⟩ := (hXconv.comp tendsto_natCast_atTop_atTop).exists_seq_tendsto_ae
  have hYnat :=
    hYconv.comp tendsto_natCast_atTop_atTop
  obtain ⟨ms, hms, hYae⟩ := (hYnat.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  let : IsProbabilityMeasure PX := (hΦ 0).2 0 Fin.elim0 |>.1
  let : IsProbabilityMeasure PY := (hΨ 0).2 0 Fin.elim0 |>.1
  let νf : FiniteMeasure S := ⟨ν, inferInstance⟩
  have hLap (r : ℝ) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * fX r ω)) ∂PX ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * fY r ω)) ∂PY := by
    by_cases hνzero : ν = 0
    · have hmassX (ω : ΩX) : DOZZ.fieldChaosMass PX (Φ r) ν h γ ω = 0 := by
        simp [DOZZ.fieldChaosMass, hνzero]
      have hmassY (ω : ΩY) : DOZZ.fieldChaosMass PY (Ψ r) ν h γ ω = 0 := by
        simp [DOZZ.fieldChaosMass, hνzero]
      simp [fX, fY, hmassX, hmassY]
    · let : Nonempty S := by
        obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.mpr hνzero)
        exact ⟨x⟩
      simpa [fX, fY, νf] using
        kahane_field_laplace_of_nonzero_finite_measure_eq PX PY (Φ r) (Ψ r)
          (hΦ r) (hΨ r) νf (by
            intro hz
            apply hνzero
            have hcoerce := congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) hz
            assumption)
          h hh hhb γ t ht (by
            filter_upwards [hcov r] with xy hxy
            simpa [DOZZ.gaussianCovariance] using hxy) (by
            filter_upwards [hdiag r] with x hx
            simpa [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using hx)
  let FX : ℕ → ΩX → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (Real.exp (-t * fX (ns (ms n)) ω))
  let FY : ℕ → ΩY → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (Real.exp (-t * fY (ns (ms n)) ω))
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-t * x))
  have hgcont : Continuous g := ENNReal.continuous_ofReal.comp <|
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hFXlim : ∀ᵐ ω ∂PX, Tendsto (FX · ω) atTop (𝓝 (g (ZX ω))) := by
    filter_upwards [(by
      filter_upwards [hXae] with ω hω
      exact hω.comp hms.tendsto_atTop)] with ω hω
    exact hgcont.continuousAt.tendsto.comp hω
  have hFYlim : ∀ᵐ ω ∂PY, Tendsto (FY · ω) atTop (𝓝 (g (ZY ω))) := by
    filter_upwards [(by
      filter_upwards [hYae] with ω hω
      exact hω)] with ω hω
    exact hgcont.continuousAt.tendsto.comp hω
  have hXint := tendsto_lintegral_of_dominated_convergence
    (fun _ => 1) (by
      intro n
      exact ENNReal.measurable_ofReal.comp <| Real.measurable_exp.comp <|
        (measurable_const.mul <|
          (centeredGaussianField_fieldChaosMass_measurable PX _
            (hΦ _) ν h hh γ).ennreal_toReal)) (by
      intro n
      filter_upwards [] with ω
      rw [ENNReal.ofReal_le_one]
      apply Real.exp_le_one_iff.mpr
      have hm : 0 ≤ fX (ns (ms n)) ω := ENNReal.toReal_nonneg
      nlinarith [mul_nonneg ht hm]) (by simp) hFXlim
  have hYint := tendsto_lintegral_of_dominated_convergence
    (fun _ => 1) (by
      intro n
      exact ENNReal.measurable_ofReal.comp <| Real.measurable_exp.comp <|
        (measurable_const.mul <|
          (centeredGaussianField_fieldChaosMass_measurable PY _
            (hΨ _) ν h hh γ).ennreal_toReal)) (by
      intro n
      filter_upwards [] with ω
      rw [ENNReal.ofReal_le_one]
      apply Real.exp_le_one_iff.mpr
      have hm : 0 ≤ fY (ns (ms n)) ω := ENNReal.toReal_nonneg
      nlinarith [mul_nonneg ht hm]) (by simp) hFYlim
  have hlimorder := le_of_tendsto_of_tendsto hXint hYint
    (Filter.Eventually.of_forall (by
      intro n
      simpa [FX, FY, fX, fY] using hLap (ns (ms n))))
  assumption

/-- Negative-power field comparison passes to limits in measure. The finite-cutoff comparison is
first transferred to bounded Laplace tests, then Mellin integration recovers the possibly infinite
negative moments of the limiting masses. -/
theorem _root_.DOZZ.kahane_limit_field_negative_power
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [MeasurableSpace S]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (Φ : ℝ → ΩX → S → ℝ) (Ψ : ℝ → ΩY → S → ℝ)
    (hΦ : ∀ r, DOZZ.IsCenteredGaussianField PX (Φ r))
    (hΨ : ∀ r, DOZZ.IsCenteredGaussianField PY (Ψ r))
    (ν : Measure S) [IsFiniteMeasure ν] (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ q : ℝ) (hq : 0 < q)
    (hcov : ∀ r, ∀ᵐ xy ∂ν.prod ν,
      ∫ ω, Φ r ω xy.1 * Φ r ω xy.2 ∂PX ≤ ∫ ω, Ψ r ω xy.1 * Ψ r ω xy.2 ∂PY)
    (hdiag : ∀ r, ∀ᵐ x ∂ν,
      ∫ ω, Φ r ω x ^ 2 ∂PX ≤ ∫ ω, Ψ r ω x ^ 2 ∂PY)
    (ZX : ΩX → ℝ) (ZY : ΩY → ℝ)
    (hXconv : TendstoInMeasure PX
      (fun r ω => (DOZZ.fieldChaosMass PX (Φ r) ν h γ ω).toReal) atTop ZX)
    (hYconv : TendstoInMeasure PY
      (fun r ω => (DOZZ.fieldChaosMass PY (Ψ r) ν h γ ω).toReal) atTop ZY) :
    ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (ZX ω)) (-q) ∂PX ≤
      ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (ZY ω)) (-q) ∂PY := by
  classical
  have hPXprob : IsProbabilityMeasure PX :=
    (hΦ 0).2 0 Fin.elim0 |>.1
  let : IsProbabilityMeasure PX := hPXprob
  let : IsProbabilityMeasure PY := (hΨ 0).2 0 Fin.elim0 |>.1
  let fX : ℝ → ΩX → ℝ := fun r ω =>
    (DOZZ.fieldChaosMass PX (Φ r) ν h γ ω).toReal
  let fY : ℝ → ΩY → ℝ := fun r ω =>
    (DOZZ.fieldChaosMass PY (Ψ r) ν h γ ω).toReal
  have hfXmeas (r : ℝ) : AEMeasurable (fX r) PX :=
    (centeredGaussianField_fieldChaosMass_measurable PX (Φ r) (hΦ r) ν h hh γ)
      |>.ennreal_toReal.aemeasurable
  have hfYmeas (r : ℝ) : AEMeasurable (fY r) PY :=
    (centeredGaussianField_fieldChaosMass_measurable PY (Ψ r) (hΨ r) ν h hh γ)
      |>.ennreal_toReal.aemeasurable
  have hZXae := hXconv.aemeasurable hfXmeas
  have hZYae := hYconv.aemeasurable hfYmeas
  obtain ⟨ns, hns, hXae⟩ := (hXconv.comp tendsto_natCast_atTop_atTop).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hYae⟩ := ((hYconv.comp tendsto_natCast_atTop_atTop).comp hns.tendsto_atTop).exists_seq_tendsto_ae
  have hXseq : ∀ᵐ ω ∂PX, Tendsto (fun n => fX (ns (ms n)) ω) atTop (𝓝 (ZX ω)) := by
    filter_upwards [hXae] with ω hω
    exact hω.comp hms.tendsto_atTop
  have hYseq : ∀ᵐ ω ∂PY, Tendsto (fun n => fY (ns (ms n)) ω) atTop (𝓝 (ZY ω)) := by
    filter_upwards [hYae] with ω hω
    exact hω
  have hZXnonneg : ∀ᵐ ω ∂PX, 0 ≤ ZX ω := by
    filter_upwards [hXseq] with ω hω
    exact isClosed_Ici.mem_of_tendsto hω
      (Filter.Eventually.of_forall fun n => ENNReal.toReal_nonneg)
  have hZYnonneg : ∀ᵐ ω ∂PY, 0 ≤ ZY ω := by
    filter_upwards [hYseq] with ω hω
    exact isClosed_Ici.mem_of_tendsto hω
      (Filter.Eventually.of_forall fun n => ENNReal.toReal_nonneg)
  let mX : ΩX → ℝ := fun ω => max (ZX ω) 0
  let mY : ΩY → ℝ := fun ω => max (ZY ω) 0
  have hmXae : AEMeasurable mX PX := by
    fun_prop
  have hmYae : AEMeasurable mY PY := by
    fun_prop
  have hmXeq : mX =ᵐ[PX] ZX := by
    filter_upwards [hZXnonneg] with ω hω
    simp [mX, max_eq_left hω]
  have hmYeq : mY =ᵐ[PY] ZY := by
    filter_upwards [hZYnonneg] with ω hω
    simp [mY, max_eq_left hω]
  have hMellinX := nonneg_rpow_neg_lintegral_eq_weighted_laplace
    PX mX (fun ω => le_max_right _ _) hmXae q hq
  have hMellinY := nonneg_rpow_neg_lintegral_eq_weighted_laplace
    PY mY (fun ω => le_max_right _ _) hmYae q hq
  have hMomentX :
      ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (ZX ω)) (-q) ∂PX =
        ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (mX ω)) (-q) ∂PX := by
    apply lintegral_congr_ae
    filter_upwards [hmXeq] with ω hω
    rw [hω]
  have hMomentY :
      ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (ZY ω)) (-q) ∂PY =
        ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (mY ω)) (-q) ∂PY := by
    apply lintegral_congr_ae
    filter_upwards [hmYeq] with ω hω
    rw [hω]
  exact hMomentX.trans hMellinX ▸ le_of_le_of_eq (mul_le_mul_of_nonneg_left (by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_le_mul_of_nonneg_left (by
      refine le_of_eq_of_le (b := ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * ZX ω)) ∂PX) ?_ ?_
      · apply lintegral_congr_ae
        filter_upwards [hmXeq] with ω hω
        congr 2
        rw [hω]
        ring
      refine le_of_le_of_eq (kahane_limit_field_laplace PX PY Φ Ψ hΦ hΨ ν h hh hhb γ t
        (le_of_lt ht) hcov hdiag ZX ZY hXconv hYconv) ?_
      apply lintegral_congr_ae
      filter_upwards [hmYeq] with ω hω
      congr 2
      rw [hω]
      ring)
      (by positivity)) (by positivity)) (hMomentY.trans hMellinY).symm

end DOZZ.Proofs
