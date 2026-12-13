/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FieldChaosNegativePower
public import DOZZ.GMC.FiniteChaosMultiNegativePower
public import DOZZ.GMC.FiniteMultiMellin
public import DOZZ.Statements.GMC.FieldChaosMass

/-! Multiblock negative powers for continuum field chaos. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

private lemma fieldChaosMass_weighted_sum
    {Ω S κ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype κ]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : Measure S) (h : κ → S → ℝ≥0) (hh : ∀ k, Measurable (h k)) (t : κ → ℝ) (γ : ℝ) (ω : Ω) :
    DOZZ.fieldChaosMass P Φ ν (fun x => ∑ k, Real.toNNReal (t k) * h k x) γ ω =
      ∑ k, ENNReal.ofReal (t k) * DOZZ.fieldChaosMass P Φ ν (h k) γ ω := by
  classical
  let wick : S → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P))
  have hvar : Measurable (fun x => ∫ ω', Φ ω' x ^ 2 ∂P) := by
    simpa [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using centeredGaussianField_variance_measurable P Φ hΦ
  have hsec : Measurable (fun x => Φ ω x) := hΦ.1.comp (measurable_const.prodMk measurable_id)
  have hwick : Measurable wick := by dsimp [wick]; fun_prop
  have hwm : ∀ k, Measurable (fun x => ENNReal.ofNNReal (h k x) * wick x) := fun k =>
    (measurable_coe_nnreal_ennreal.comp (hh k)).mul hwick
  calc DOZZ.fieldChaosMass P Φ ν (fun x => ∑ k, Real.toNNReal (t k) * h k x) γ ω
      = ∫⁻ x, ∑ k, ENNReal.ofReal (t k) * (ENNReal.ofNNReal (h k x) * wick x) ∂ν :=
        lintegral_congr fun x => by
          dsimp only [wick]; rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]; ring
    _ = ∑ k, ∫⁻ x, ENNReal.ofReal (t k) * (ENNReal.ofNNReal (h k x) * wick x) ∂ν :=
        lintegral_finsetSum' Finset.univ fun k _ => (measurable_const.mul (hwm k)).aemeasurable
    _ = ∑ k, ENNReal.ofReal (t k) * DOZZ.fieldChaosMass P Φ ν (h k) γ ω :=
        Finset.sum_congr rfl fun k _ => lintegral_const_mul'' _ (hwm k).aemeasurable

private lemma field_multi_mellin_rep
    {Ω S K : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype K] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0) (h : K → S → ℝ≥0) (hh : ∀ k, Measurable (h k))
    (hhb : ∀ k, ∃ c : ℝ≥0, ∀ x, h k x ≤ c) (γ : ℝ) (q : K → ℝ) (hq : ∀ k, 0 < q k)
    (hpos : ∀ k, 0 < ∫ x, (h k x : ℝ) ∂(ν.normalize : Measure S)) :
    let T : Measure (K → ℝ) := Measure.pi (fun _ => volume.restrict (Ioi (0 : ℝ)))
    ∫⁻ ω, ∏ k : K, ENNReal.rpow (DOZZ.fieldChaosMass P Φ (ν : Measure S) (h k) γ ω) (-q k) ∂P =
      (∏ k : K, ENNReal.ofReal (1 / Real.Gamma (q k))) *
        ∫⁻ t, ENNReal.ofReal (∏ k : K, t k ^ (q k - 1)) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (-∑ k : K, t k * (DOZZ.fieldChaosMass P Φ (ν : Measure S) (h k) γ ω).toReal)) ∂P ∂T := by
  classical
  have : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  let T : Measure (K → ℝ) := Measure.pi (fun _ => volume.restrict (Ioi (0 : ℝ)))
  let M : Ω → K → ℝ≥0∞ := fun ω k => DOZZ.fieldChaosMass P Φ (ν : Measure S) (h k) γ ω
  let m : Ω → K → ℝ := fun ω k => if (M ω k).toReal = 0 then 1 else (M ω k).toReal
  have hmpos : ∀ ω k, 0 < m ω k := fun ω k => by
    dsimp [m]; split_ifs with hz; exact one_pos; exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
  have hEq : ∀ k, ∀ᵐ ω ∂P, M ω k = ENNReal.ofReal (m ω k) := fun k =>
    fieldChaosMass_eq_ofReal_modified_toReal_ae P Φ hΦ ν hν (h k) (hh k) (hhb k) γ (hpos k)
  have hmm : ∀ k, Measurable (fun ω => m ω k) := fun k =>
    have hMm := centeredGaussianField_fieldChaosMass_measurable P Φ hΦ (ν : Measure S) (h k) (hh k) γ
    Measurable.ite (measurableSet_eq_fun hMm.ennreal_toReal measurable_const) measurable_const hMm.ennreal_toReal
  let f : Ω → (K → ℝ) → ℝ≥0∞ := fun ω t => ∏ k : K, ENNReal.ofReal (t k ^ (q k - 1) * Real.exp (-(m ω k * t k)))
  have hfm : AEMeasurable (Function.uncurry f) (P.prod T) :=
    Finset.aemeasurable_fun_prod Finset.univ fun k _ => by
      have hm : AEMeasurable (fun z : Ω × (K → ℝ) => m z.1 k) (P.prod T) := (hmm k).aemeasurable.comp_fst
      have ht : Measurable (fun z : Ω × (K → ℝ) => z.2 k) := (measurable_pi_apply k).comp measurable_snd
      exact (((by fun_prop : Measurable fun z : Ω × (K → ℝ) => z.2 k ^ (q k - 1)).aemeasurable).mul
        (Real.measurable_exp.comp_aemeasurable (hm.mul ht.aemeasurable).neg)).ennreal_ofReal
  have hpoint : ∀ᵐ ω ∂P, (∏ k : K, ENNReal.rpow (M ω k) (-q k)) =
      (∏ k : K, ENNReal.ofReal (1 / Real.Gamma (q k))) * ∫⁻ t, f ω t ∂T := by
    filter_upwards [ae_all_iff.2 hEq] with ω hω
    have hpi : ∫⁻ t, f ω t ∂T = ∏ k : K, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (q k - 1) * Real.exp (-(m ω k * s))) :=
      lintegral_pi_prod (fun _ : K => volume.restrict (Ioi (0 : ℝ)))
        (fun k s => ENNReal.ofReal (s ^ (q k - 1) * Real.exp (-(m ω k * s))))
        (fun _ => inferInstance) (fun _ => by fun_prop)
    rw [hpi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    change (M ω k) ^ (-q k) = _
    rw [hω k, ENNReal.ofReal_rpow_of_pos (hmpos ω k)]
    exact ofReal_rpow_neg_eq_mellin_lintegral (hmpos ω k) (hq k)
  rw [lintegral_congr_ae hpoint, lintegral_const_mul'' _ hfm.lintegral_prod_right, lintegral_lintegral_swap hfm]
  congr 1
  have hpos_t : ∀ᵐ t ∂T, ∀ k : K, 0 < t k := ae_all_iff.2 fun k => by
    rw [ae_iff]
    have hnull : volume.restrict (Ioi (0 : ℝ)) (Iic (0 : ℝ)) = 0 := by
      rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Ioi_inter_Iic]; simp
    simpa [Function.eval, Set.preimage] using Measure.pi_eval_preimage_null (fun _ : K => volume.restrict (Ioi (0 : ℝ))) hnull
  refine lintegral_congr_ae (hpos_t.mono fun t ht => ?_)
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ((ae_all_iff.2 hEq).mono fun ω hω => ?_)
  have hf_eq : f ω t = ENNReal.ofReal (∏ k : K, t k ^ (q k - 1)) * ENNReal.ofReal (Real.exp (-∑ k : K, t k * m ω k)) := by
    have hexp : (∏ k : K, Real.exp (-(m ω k * t k))) = Real.exp (-∑ k : K, t k * m ω k) := by
      rw [← Real.exp_sum, ← Finset.sum_neg_distrib]; congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    calc f ω t = ∏ k : K, (ENNReal.ofReal (t k ^ (q k - 1)) * ENNReal.ofReal (Real.exp (-(m ω k * t k)))) :=
          Finset.prod_congr rfl fun k _ => ENNReal.ofReal_mul (Real.rpow_nonneg (ht k).le _)
      _ = (∏ k : K, ENNReal.ofReal (t k ^ (q k - 1))) * ∏ k : K, ENNReal.ofReal (Real.exp (-(m ω k * t k))) := Finset.prod_mul_distrib
      _ = _ := by rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => Real.rpow_nonneg (ht k).le _,
            ← ENNReal.ofReal_prod_of_nonneg fun k _ => Real.exp_nonneg _, hexp]
  have hsum : ∑ k : K, t k * (M ω k).toReal = ∑ k : K, t k * m ω k :=
    Finset.sum_congr rfl fun k _ => by rw [hω k, ENNReal.toReal_ofReal (hmpos ω k).le]
  dsimp only; rw [hf_eq, hsum]

private lemma field_multi_prod_top_of_zero_block
    {Ω S K : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype K] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0) (h : K → S → ℝ≥0) (hh : ∀ k, Measurable (h k))
    (hhb : ∀ k, ∃ c : ℝ≥0, ∀ x, h k x ≤ c) (γ : ℝ) (q : K → ℝ) (hq : ∀ k, 0 < q k)
    (kbad : K) (hkbad : ∫ x, (h kbad x : ℝ) ∂(ν.normalize : Measure S) = 0) :
    ∫⁻ ω, ∏ k : K, ENNReal.rpow (DOZZ.fieldChaosMass P Φ (ν : Measure S) (h k) γ ω) (-q k) ∂P = ∞ := by
  have hP : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  have htop : ∀ ω, ENNReal.rpow (DOZZ.fieldChaosMass P Φ (ν : Measure S) (h kbad) γ ω) (-q kbad) = ∞ := fun ω => by
    change (DOZZ.fieldChaosMass P Φ (ν : Measure S) (h kbad) γ ω) ^ (-q kbad) = ∞
    rw [centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral P Φ ν (h kbad) (hh kbad) (hhb kbad) γ hkbad ω,
      ENNReal.zero_rpow_of_neg (neg_lt_zero.2 (hq kbad))]
  have hne0 : ∀ k : K, ∀ᵐ ω ∂P, ENNReal.rpow (DOZZ.fieldChaosMass P Φ (ν : Measure S) (h k) γ ω) (-q k) ≠ 0 := fun k => by
    have hnn : 0 ≤ ∫ x, (h k x : ℝ) ∂(ν.normalize : Measure S) := integral_nonneg_of_ae (ae_of_all _ fun _ => NNReal.coe_nonneg _)
    by_cases h0 : ∫ x, (h k x : ℝ) ∂(ν.normalize : Measure S) = 0
    · exact ae_of_all _ fun ω => by
        change (DOZZ.fieldChaosMass P Φ (ν : Measure S) (h k) γ ω) ^ (-q k) ≠ 0
        rw [centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral P Φ ν (h k) (hh k) (hhb k) γ h0 ω,
          ENNReal.zero_rpow_of_neg (neg_lt_zero.2 (hq k))]; exact ENNReal.top_ne_zero
    · have hp : 0 < ∫ x, (h k x : ℝ) ∂(ν.normalize : Measure S) := lt_of_le_of_ne hnn (Ne.symm h0)
      filter_upwards [centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral P Φ hΦ ν hν (h k) (hh k) (hhb k) γ hp,
        fieldChaosMass_eq_ofReal_modified_toReal_ae P Φ hΦ ν hν (h k) (hh k) (hhb k) γ hp] with ω hpω hfω
      exact (ENNReal.rpow_pos hpω (by rw [hfω]; exact ENNReal.ofReal_ne_top)).ne'
  have hae : (fun ω => ∏ k : K, ENNReal.rpow (DOZZ.fieldChaosMass P Φ (ν : Measure S) (h k) γ ω) (-q k)) =ᵐ[P] fun _ => ∞ :=
    (ae_all_iff.2 hne0).mono fun ω hω => WithTop.prod_eq_top (Finset.mem_univ kbad) (htop ω) fun k _ => hω k
  rw [lintegral_congr_ae hae]; simp [hP.measure_univ]

private lemma fieldChaosMass_weighted_sum_toReal
    {Ω S κ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S] [Fintype κ]
    (P : Measure Ω) (F : Ω → S → ℝ) (hF : DOZZ.IsCenteredGaussianField P F)
    (νf : FiniteMeasure S) (hνf : νf ≠ 0) (h : κ → S → ℝ≥0)
    (hh : ∀ k, Measurable (h k)) (hhb : ∀ k, ∃ c, ∀ x, h k x ≤ c) (t : κ → ℝ) (ht : ∀ k, 0 < t k)
    (γ : ℝ) (hw : ∀ k, 0 < ∫ x, (h k x : ℝ) ∂(νf.normalize : Measure S)) :
    ∀ᵐ ω ∂P, (DOZZ.fieldChaosMass P F (νf : Measure S) (fun x => ∑ k, Real.toNNReal (t k) * h k x) γ ω).toReal =
      ∑ k, t k * (DOZZ.fieldChaosMass P F (νf : Measure S) (h k) γ ω).toReal := by
  have hfin : ∀ k, ∀ᵐ ω ∂P, DOZZ.fieldChaosMass P F (νf : Measure S) (h k) γ ω ≠ ∞ := fun k =>
    (fieldChaosMass_eq_ofReal_modified_toReal_ae P F hF νf hνf (h k) (hh k) (hhb k) γ (hw k)).mono
      fun ω hω => by dsimp only at hω; rw [hω]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_all_iff.2 hfin] with ω hω
  rw [fieldChaosMass_weighted_sum P F hF (νf : Measure S) h hh t γ ω,
    ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hω k)]
  exact Finset.sum_congr rfl fun k _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ht k).le]

theorem kahane_field_multi_negative_power
    {ΩX ΩY S κ : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [MeasurableSpace S] [Fintype κ]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ) (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : Measure S) [IsFiniteMeasure ν] (h : κ → S → ℝ≥0)
    (hh : ∀ k, Measurable (h k)) (hhb : ∀ k, ∃ c : ℝ≥0, ∀ x, h k x ≤ c)
    (γ : ℝ) (q : κ → ℝ) (hq : ∀ k, 0 ≤ q k)
    (hcov : ∀ᵐ xy ∂ν.prod ν, ∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂PX ≤ ∫ ω, Ψ ω xy.1 * Ψ ω xy.2 ∂PY)
    (hdiag : ∀ᵐ x ∂ν, ∫ ω, Φ ω x ^ 2 ∂PX ≤ ∫ ω, Ψ ω x ^ 2 ∂PY) :
    ∫⁻ ω, ∏ k, ENNReal.rpow (DOZZ.fieldChaosMass PX Φ ν (h k) γ ω) (-q k) ∂PX ≤
      ∫⁻ ω, ∏ k, ENNReal.rpow (DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω) (-q k) ∂PY := by
  classical
  have hPX : IsProbabilityMeasure PX := (hΦ.2 0 Fin.elim0).1
  have hPY : IsProbabilityMeasure PY := (hΨ.2 0 Fin.elim0).1
  let K := {k : κ // 0 < q k}
  by_cases hK : Nonempty K
  swap
  · have hq0 : ∀ k, q k = 0 := fun k => by by_contra hne; exact hK ⟨k, lt_of_le_of_ne (hq k) (Ne.symm hne)⟩
    simp [hq0, hPX.measure_univ, hPY.measure_univ]
  have hred : ∀ (f : κ → ℝ≥0∞), (∏ k : κ, ENNReal.rpow (f k) (-q k)) = ∏ k : K, ENNReal.rpow (f k.val) (-q k.val) := fun f => by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun k => 0 < q k)]
    have h1 : ∀ k : {k : κ // ¬ 0 < q k}, (f k.val) ^ (-q k.val) = 1 :=
      fun k => by rw [le_antisymm (le_of_not_gt k.2) (hq k.val)]; simp
    simp [h1]; rfl
  have hredX : (∫⁻ ω, ∏ k, ENNReal.rpow (DOZZ.fieldChaosMass PX Φ ν (h k) γ ω) (-q k) ∂PX) =
      ∫⁻ ω, ∏ k : K, ENNReal.rpow (DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω) (-q k.val) ∂PX :=
    lintegral_congr fun ω => hred fun k => DOZZ.fieldChaosMass PX Φ ν (h k) γ ω
  have hredY : (∫⁻ ω, ∏ k, ENNReal.rpow (DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω) (-q k) ∂PY) =
      ∫⁻ ω, ∏ k : K, ENNReal.rpow (DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω) (-q k.val) ∂PY :=
    lintegral_congr fun ω => hred fun k => DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω
  rw [hredX, hredY]
  by_cases hν0 : ν = 0
  · obtain ⟨k₀⟩ := hK
    have hprod_zero : (∏ k : K, ENNReal.rpow (0 : ℝ≥0∞) (-q k.val)) = ∞ :=
      WithTop.prod_eq_top (Finset.mem_univ k₀)
        (by change (0 : ℝ≥0∞) ^ (-q k₀.val) = ∞; exact ENNReal.zero_rpow_of_neg (neg_lt_zero.2 k₀.2))
        fun k _ => by
          change (0 : ℝ≥0∞) ^ (-q k.val) ≠ 0
          rw [ENNReal.zero_rpow_of_neg (neg_lt_zero.2 k.2)]; exact ENNReal.top_ne_zero
    simp [DOZZ.fieldChaosMass, hν0, hprod_zero, hPX.measure_univ, hPY.measure_univ]
  let νf : FiniteMeasure S := ⟨ν, inferInstance⟩
  have hνf : νf ≠ 0 := fun hz => hν0 (congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) hz)
  have : Nonempty S := let ⟨x, _⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.2 hν0); ⟨x⟩
  by_cases hw : ∀ k : K, 0 < ∫ x, (h k.val x : ℝ) ∂(νf.normalize : Measure S)
  · have hMX := field_multi_mellin_rep PX Φ hΦ νf hνf (fun k : K => h k.val) (fun k => hh k.val) (fun k => hhb k.val) γ (fun k => q k.val) (fun k => k.2) hw
    have hMY := field_multi_mellin_rep PY Ψ hΨ νf hνf (fun k : K => h k.val) (fun k => hh k.val) (fun k => hhb k.val) γ (fun k => q k.val) (fun k => k.2) hw
    refine hMX.trans_le (le_trans ?_ hMY.ge)
    have hpos_t : ∀ᵐ t ∂Measure.pi (fun _ : K => volume.restrict (Ioi (0 : ℝ))), ∀ k : K, 0 < t k := ae_all_iff.2 fun k => by
      rw [ae_iff]
      have hnull : volume.restrict (Ioi (0 : ℝ)) (Iic (0 : ℝ)) = 0 := by
        rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Ioi_inter_Iic]; simp
      simpa [Function.eval, Set.preimage] using Measure.pi_eval_preimage_null (fun _ : K => volume.restrict (Ioi (0 : ℝ))) hnull
    refine mul_le_mul_right (lintegral_mono_ae (hpos_t.mono fun t ht => mul_le_mul_right ?_ _)) _
    let hsum : S → ℝ≥0 := fun x => ∑ k : K, Real.toNNReal (t k) * h k.val x
    have hhsum : Measurable hsum := Finset.measurable_fun_sum Finset.univ fun k _ => measurable_const.mul (hh k.val)
    have hhsum_b : ∃ c : ℝ≥0, ∀ x, hsum x ≤ c := by
      choose c hc using fun k : K => hhb k.val
      exact ⟨∑ k : K, Real.toNNReal (t k) * c k, fun x => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hc k x) (NNReal.coe_nonneg _)⟩
    rw [lintegral_congr_ae ((fieldChaosMass_weighted_sum_toReal PX Φ hΦ νf hνf (fun k => h k.val) (fun k => hh k.val) (fun k => hhb k.val) t ht γ hw).mono fun ω hω => by rw [← hω]),
      lintegral_congr_ae ((fieldChaosMass_weighted_sum_toReal PY Ψ hΨ νf hνf (fun k => h k.val) (fun k => hh k.val) (fun k => hhb k.val) t ht γ hw).mono fun ω hω => by rw [← hω])]
    simpa using kahane_field_laplace_of_nonzero_finite_measure_eq PX PY Φ Ψ hΦ hΨ νf hνf hsum hhsum hhsum_b γ 1 zero_le_one
      (hcov.mono fun _ h => by simpa [DOZZ.gaussianCovariance] using h)
      (hdiag.mono fun _ h => by simpa [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using h)
  · obtain ⟨kbad, hkbad⟩ := not_forall.1 hw
    have hz : ∫ x, (h kbad.val x : ℝ) ∂(νf.normalize : Measure S) = 0 :=
      le_antisymm (not_lt.1 hkbad) (integral_nonneg_of_ae (ae_of_all _ fun _ => NNReal.coe_nonneg _))
    exact (field_multi_prod_top_of_zero_block PX Φ hΦ νf hνf (fun k : K => h k.val) (fun k => hh k.val) (fun k => hhb k.val) γ (fun k => q k.val) (fun k => k.2) kbad hz).trans_le
      (field_multi_prod_top_of_zero_block PY Ψ hΨ νf hνf (fun k : K => h k.val) (fun k => hh k.val) (fun k => hhb k.val) γ (fun k => q k.val) (fun k => k.2) kbad hz).ge

end DOZZ.Proofs
