module

public import RequestProject.PhysicalDrivenMoments
public import RequestProject.Unitarity

/-!
# Genuine driven moments for integrable forcing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Filter Metric
open AbsolutelyContinuousOnInterval
open scoped Topology ComplexConjugate

local instance physicalDrivenIntegrableTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

theorem absolutelyContinuousOnInterval_intervalIntegral_banach
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : ℝ → V} {a b c : ℝ} (hf : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, f t) a b := by
  let s := fun E : ℕ × (ℕ → ℝ × ℝ) => ⋃ i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2
  have hlim' := ENNReal.toReal_zero ▸ (ENNReal.continuousAt_toReal (by simp)).tendsto.comp
    (tendsto_setLIntegral_zero (ne_of_lt (intervalIntegrable_iff.mp hf).hasFiniteIntegral)
      (tendsto_volume_restrict_totalLengthFilter_disjWithin_nhds_zero a b))
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ hlim'
  simp only [Function.comp_apply]; rw [eventually_inf_principal]
  filter_upwards with E hE
  have ⟨hE1, hE2⟩ := hE
  rw [← integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable_restrict_uIoc.restrict,
    integral_biUnion_finset _ (by simp +contextual [uIoc]) hE2]
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left
        (hf.mono_set' (by grind [uIoc, uIcc])) (hf.mono_set' (by grind [uIoc, uIcc])),
      Measure.restrict_restrict_of_subset (uIoc_subset_of_mem_disjWithin hE (Finset.mem_range.mp hi))]
    simpa only [uIoc_comm] using intervalIntegral.norm_integral_le_integral_norm_uIoc (f := f) (a := (E.2 i).2) (b := (E.2 i).1)
  · intro i hi
    have hsub := uIoc_subset_of_mem_disjWithin hE (Finset.mem_range.mp hi)
    unfold IntegrableOn; rw [Measure.restrict_restrict_of_subset hsub]
    exact (IntegrableOn.mono_set hf.def'.norm hsub).integrable

theorem ae_hasDerivAt_intervalIntegral_banach
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : ℝ → V} {L : ℝ} (hL : 0 ≤ L) (hf : IntervalIntegrable f volume 0 L) :
    ∀ᵐ x, x ∈ Ioo 0 L → HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x := by
  let G := (Icc 0 L).indicator f
  have hGi : Integrable G :=
    (by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp hf : IntegrableOn f (Icc 0 L)).integrable_indicator measurableSet_Icc
  filter_upwards [ae_hasDerivAt_integral_of_locallyIntegrable hGi.locallyIntegrable] with x hx hmem
  have hd := hx 0
  rw [show G x = f x by simp [G, indicator_of_mem (Ioo_subset_Icc_self hmem)]] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with y hy
  exact intervalIntegral.integral_congr fun t ht => by
    rw [uIcc_of_le hy.1.le] at ht; simp [G, indicator_of_mem (show t ∈ Icc 0 L from ⟨ht.1, ht.2.trans hy.2.le⟩)]

theorem eq_add_intervalIntegral_of_ac_ae_hasDerivAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f g : ℝ → V} {L : ℝ} (hL : 0 ≤ L)
    (hf : AbsolutelyContinuousOnInterval f 0 L) (hg : IntegrableOn g (Icc 0 L))
    (hd : ∀ᵐ x, x ∈ Ioo 0 L → HasDerivAt f (g x) x) :
    ∀ θ ∈ Icc 0 L, f θ = f 0 + ∫ s in (0 : ℝ)..θ, g s := by
  let G := (Icc 0 L).indicator g
  have hGi : Integrable G := hg.integrable_indicator measurableSet_Icc
  let P : ℝ → V := fun x => ∫ s in (0 : ℝ)..x, G s
  have hP : AbsolutelyContinuousOnInterval P 0 L :=
    absolutelyContinuousOnInterval_intervalIntegral_banach hGi.intervalIntegrable (by rw [uIcc_of_le hL]; exact ⟨le_rfl, hL⟩)
  have hz : ∀ᵐ x, x ∈ uIcc 0 L → HasDerivAt (f - P) 0 x := by
    filter_upwards [hd, ae_hasDerivAt_integral_of_locallyIntegrable hGi.locallyIntegrable,
      (by simp [ae_iff, measure_singleton] : ∀ᵐ x : ℝ, x ≠ 0),
      (by simp [ae_iff, measure_singleton] : ∀ᵐ x : ℝ, x ≠ L)] with x hx hxP hx0 hxL hxc
    rw [uIcc_of_le hL] at hxc
    simpa only [P, G, indicator_of_mem hxc, sub_self] using
      (hx ⟨lt_of_le_of_ne hxc.1 (Ne.symm hx0), lt_of_le_of_ne hxc.2 hxL⟩).sub (hxP 0)
  obtain ⟨c, hc⟩ := (hf.sub hP).const_of_ae_hasDerivAt_zero hz
  intro θ hθ
  have hc0 := hc 0 (by rw [uIcc_of_le hL]; exact ⟨le_rfl, hL⟩)
  have hcθ := hc θ (by rw [uIcc_of_le hL]; exact hθ)
  simp only [Pi.sub_apply, P, intervalIntegral.integral_same, sub_zero] at hc0
  have hPeq : P θ = ∫ s in (0 : ℝ)..θ, g s := intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le hθ.1] at hs; simp [G, indicator_of_mem (show s ∈ Icc 0 L from ⟨hs.1, hs.2.trans hθ.2⟩)]
  change f θ - P θ = c at hcθ; rw [← hc0, hPeq] at hcθ
  exact eq_add_of_sub_eq hcθ

theorem absolutelyContinuousOnInterval_clm_comp
    {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (A : V →L[ℂ] Z) {f : ℝ → V} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => A (f x)) a b :=
  squeeze_zero (g := fun E => ‖A‖ * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2))
    (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg)
    (fun E => by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => by rw [dist_eq_norm, ← map_sub, dist_eq_norm]; exact A.le_opNorm _)
    (by simpa only [mul_zero] using Tendsto.const_mul ‖A‖ hf)

theorem absolutelyContinuousOnInterval_clm_apply
    {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : ℝ → V →L[ℂ] Z} {f : ℝ → V} {a b : ℝ}
    (hA : AbsolutelyContinuousOnInterval A a b) (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => A x (f x)) a b := by
  obtain ⟨C, hC⟩ := hA.exists_bound; obtain ⟨D, hD⟩ := hf.exists_bound
  refine squeeze_zero' (g := fun E => C * (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) +
      D * ∑ i ∈ Finset.range E.1, dist (A (E.2 i).1) (A (E.2 i).2))
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_
    (by simpa only [mul_zero, add_zero] using (Tendsto.const_mul C hf).add (Tendsto.const_mul D hA))
  rw [eventually_inf_principal]; filter_upwards with E hE
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  let x := (E.2 i).1; let y := (E.2 i).2
  have he : A x (f x) - A y (f y) = A x (f x - f y) + (A x - A y) (f y) := by simp only [ContinuousLinearMap.sub_apply, map_sub]; abel
  calc dist (A x (f x)) (A y (f y)) = ‖A x (f x - f y) + (A x - A y) (f y)‖ := by rw [dist_eq_norm, he]
    _ ≤ ‖A x‖ * ‖f x - f y‖ + ‖A x - A y‖ * ‖f y‖ := (norm_add_le _ _).trans (add_le_add ((A x).le_opNorm _) ((A x - A y).le_opNorm _))
    _ ≤ C * dist (f x) (f y) + D * dist (A x) (A y) := by
      rw [dist_eq_norm, dist_eq_norm]
      exact add_le_add (mul_le_mul_of_nonneg_right (hC x (hE.1 i hi).1) (norm_nonneg _))
        (by rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hD y (hE.1 i hi).2) (norm_nonneg _))

private lemma drivenIntegrand_integrableOn {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : ContinuousOn W (Icc 0 (2 * Real.pi)))
    (g : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    IntegrableOn (fun s => g s • ContinuousLinearMap.adjoint (W s) (basisVec 0)) (Icc 0 (2 * Real.pi)) := by
  have hgi : IntegrableOn g (Icc 0 (2 * Real.pi)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hg
  have hr := continuousOn_adjoint_apply hW (basisVec 0)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  exact hgi.smul_bdd M (hr.aestronglyMeasurable measurableSet_Icc) (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hM s hs)

theorem physicalDrivenVector_continuousOn_of_intervalIntegrable
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : ContinuousOn W (Icc 0 (2 * Real.pi)))
    (g : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    ContinuousOn (physicalDrivenVector W g) (Icc 0 (2 * Real.pi)) := by
  have hP := intervalIntegral.continuousOn_primitive_interval
    (by rw [uIcc_of_le Real.two_pi_pos.le]; exact drivenIntegrand_integrableOn hW g hg)
  rw [uIcc_of_le Real.two_pi_pos.le] at hP
  exact (hW.clm_apply hP).const_smul (-(Complex.I / (Real.sqrt 2 : ℂ)))

private lemma drivenVector_ac {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W)
    (g : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    AbsolutelyContinuousOnInterval (physicalDrivenVector W g) 0 (2 * Real.pi) := by
  obtain ⟨_, hL⟩ := volterra_lipschitzOn (transportCoeff_aestronglyMeasurable γ E) (transportCoeff_norm_le γ E hK) hW.1 hW.2
  have hWA : AbsolutelyContinuousOnInterval W 0 (2 * Real.pi) :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by simpa only [uIcc_of_le Real.two_pi_pos.le] using hL)
  have hP := absolutelyContinuousOnInterval_intervalIntegral_banach
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ((drivenIntegrand_integrableOn hW.1 g hg).mono_set Ioc_subset_Icc_self))
    (by rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨le_rfl, Real.two_pi_pos.le⟩)
  exact (absolutelyContinuousOnInterval_clm_apply hWA hP).const_smul (-(Complex.I / (Real.sqrt 2 : ℂ)))

theorem physicalDrivenVector_ae_hasDerivAt_of_intervalIntegrable
    {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) (hγ : ContDiff ℝ 1 γ) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W)
    (g : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    ∀ᵐ θ, θ ∈ Ioo 0 (2 * Real.pi) →
      HasDerivAt (physicalDrivenVector W g)
        (transportCoeff γ E θ (physicalDrivenVector W g θ) +
          (-(Complex.I / (Real.sqrt 2 : ℂ)) * g θ) • basisVec 0) θ := by
  have hdA := ae_hasDerivAt_intervalIntegral_banach Real.two_pi_pos.le
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ((drivenIntegrand_integrableOn hW.1 g hg).mono_set Ioc_subset_Icc_self))
  filter_upwards [hdA] with θ hA hθ
  have hc := Ioo_subset_Icc_self hθ
  have hd := (hasDerivAt_clm_apply_real ((hasDerivWithinAt_transport hγ.continuous_deriv_one.continuousOn hW hc).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)) (hA hθ)).const_smul (-(Complex.I / (Real.sqrt 2 : ℂ)))
  have hWA : W θ (g θ • ContinuousLinearMap.adjoint (W θ) (basisVec 0)) = g θ • basisVec 0 := by
    rw [map_smul, ← ContinuousLinearMap.mul_apply, transport_mul_adjoint hK hW hc, ContinuousLinearMap.one_apply]
  convert hd using 1
  · funext x; rfl
  · dsimp only [physicalDrivenVector]; rw [ContinuousLinearMap.mul_apply, hWA, map_smul, smul_add, smul_smul]

theorem physicalDrivenVector_integral_eq_of_intervalIntegrable
    {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) (hγ : ContDiff ℝ 1 γ) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W)
    (g : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 (2 * Real.pi))
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    physicalDrivenVector W g θ = ∫ s in (0 : ℝ)..θ,
      transportCoeff γ E s (physicalDrivenVector W g s) +
        (-(Complex.I / (Real.sqrt 2 : ℂ)) * g s) • basisVec 0 := by
  have hC : Continuous (transportCoeff γ E) := by
    have := hγ.continuous_deriv_one; have := Complex.continuous_conj.comp this; unfold transportCoeff; fun_prop
  have hgi : IntegrableOn g (Icc 0 (2 * Real.pi)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hg
  have heq := eq_add_intervalIntegral_of_ac_ae_hasDerivAt Real.two_pi_pos.le (drivenVector_ac hK hW g hg)
    ((hC.continuousOn.clm_apply (physicalDrivenVector_continuousOn_of_intervalIntegrable hW.1 g hg)).integrableOn_Icc.add
      ((hgi.const_mul (-(Complex.I / (Real.sqrt 2 : ℂ)))).smul_const (basisVec 0)))
    (physicalDrivenVector_ae_hasDerivAt_of_intervalIntegrable hK hγ hW g hg)
  simpa only [physicalDrivenVector_zero, zero_add, Pi.add_apply] using heq θ hθ

theorem physicalDrivenScaledRow_absolutelyContinuous_of_intervalIntegrable
    {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W)
    (g : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) (n : ℕ) :
    AbsolutelyContinuousOnInterval (physicalDrivenScaledRow E (physicalDrivenVector W g) n) 0 (2 * Real.pi) := by
  have hac := absolutelyContinuousOnInterval_clm_comp (innerSL ℂ (basisVec n)) (drivenVector_ac hK hW g hg)
  have hrow : AbsolutelyContinuousOnInterval (physicalDrivenRow (physicalDrivenVector W g) n) 0 (2 * Real.pi) := by
    by_cases hn : n = 0
    · subst n
      have h := hac.const_smul (Real.sqrt 2 : ℂ); simp only [innerSL_apply_apply, inner_basisVec, smul_eq_mul] at h
      rwa [show physicalDrivenRow (physicalDrivenVector W g) 0 = fun s => (Real.sqrt 2 : ℂ) * (physicalDrivenVector W g s : ℕ → ℂ) 0 from funext fun _ => by simp [physicalDrivenRow]]
    · rw [show physicalDrivenRow (physicalDrivenVector W g) n = fun s => (physicalDrivenVector W g s : ℕ → ℂ) n from funext fun _ => by simp [physicalDrivenRow, hn]]
      simpa only [innerSL_apply_apply, inner_basisVec] using hac
  convert hrow.const_smul (physicalDrivenQ E ^ n) using 1; funext _; rfl

theorem physicalDrivenGaugePartial_hasDerivAt_of_intervalIntegrable
    {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) (hγ : ContDiff ℝ 1 γ) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W)
    (g : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 (2 * Real.pi))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) (j N : ℕ) :
    HasDerivAt (physicalDrivenGaugePartial γ E (physicalDrivenVector W g) (j + 1) N)
      (physicalDrivenQ E ^ 2 * conj (deriv γ θ) *
          physicalDrivenGaugePartial γ E (physicalDrivenVector W g) j N θ +
        deriv γ θ * physicalDrivenPower γ N θ *
          physicalDrivenScaledRow E (physicalDrivenVector W g) (N + j + 2) θ) θ := by
  have hsucc (n : ℕ) : HasDerivAt (physicalDrivenScaledRow E (physicalDrivenVector W g) (n + 1))
      (deriv γ θ * physicalDrivenScaledRow E (physicalDrivenVector W g) (n + 2) θ +
        physicalDrivenQ E ^ 2 * conj (deriv γ θ) * physicalDrivenScaledRow E (physicalDrivenVector W g) n θ) θ := by
    let y := physicalDrivenVector W g
    let d : ℝ → ℂ := fun t => deriv γ t * physicalDrivenScaledRow E y (n + 2) t + physicalDrivenQ E ^ 2 * conj (deriv γ t) * physicalDrivenScaledRow E y n t
    have hy := physicalDrivenVector_continuousOn_of_intervalIntegrable hW.1 g hg
    have hc (k : ℕ) : ContinuousOn (physicalDrivenScaledRow E y k) (Icc 0 (2 * Real.pi)) := continuousOn_const.mul (physicalDrivenRow_continuousOn y hy k)
    have hd : ContinuousOn d (Icc 0 (2 * Real.pi)) := (hγ.continuous_deriv_one.continuousOn.mul (hc (n + 2))).add
      ((continuousOn_const.mul (Complex.continuous_conj.comp hγ.continuous_deriv_one).continuousOn).mul (hc n))
    have heq := eq_add_intervalIntegral_of_ac_ae_hasDerivAt Real.two_pi_pos.le
      (physicalDrivenScaledRow_absolutelyContinuous_of_intervalIntegrable hK hW g hg (n + 1)) hd.integrableOn_Icc
      (by filter_upwards [physicalDrivenVector_ae_hasDerivAt_of_intervalIntegrable hK hγ hW g hg] with t ht hmem; exact physicalDrivenScaledRow_hasDerivAt_succ γ E g _ (ht hmem) n)
    have htc := Ioo_subset_Icc_self hθ; haveI : Fact (θ ∈ Icc 0 (2 * Real.pi)) := ⟨htc⟩
    have hprim := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc (0 : ℝ) (2 * Real.pi)) (t := Icc (0 : ℝ) (2 * Real.pi))
      ((hd.mono (by rw [uIcc_of_le htc.1]; exact Icc_subset_Icc le_rfl htc.2)).intervalIntegrable)
      (hd.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc θ) (hd θ htc)
    exact ((hprim.hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)).const_add (physicalDrivenScaledRow E y (n + 1) 0)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht; exact heq t (Ioo_subset_Icc_self ht))
  induction N with
  | zero =>
    have he (k : ℕ) : physicalDrivenGaugePartial γ E (physicalDrivenVector W g) k 0 = physicalDrivenScaledRow E (physicalDrivenVector W g) k :=
      funext fun _ => by simp [physicalDrivenGaugePartial, physicalDrivenGaugeTerm, physicalDrivenPower]
    rw [he (j + 1), he j]; simpa [physicalDrivenPower, add_comm] using hsucc j
  | succ N ih =>
    have he (k : ℕ) : physicalDrivenGaugePartial γ E (physicalDrivenVector W g) k (N + 1) =
        fun s => physicalDrivenGaugePartial γ E (physicalDrivenVector W g) k N s + physicalDrivenGaugeTerm γ E (physicalDrivenVector W g) k (N + 1) s :=
      funext fun _ => Finset.sum_range_succ _ _
    rw [he]
    convert ih.add ((physicalDrivenPower_hasDerivAt_succ hγ N θ).mul (hsucc (N + j + 1))) using 1
    · funext _; simp only [physicalDrivenGaugeTerm, Pi.add_apply, Pi.mul_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · rw [he]; simp only [physicalDrivenGaugeTerm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; ring

theorem intervalIntegrable_boundary_of_memLp
    (g : ℝ → ℂ) (hg : MemLp g 2 (volume.restrict (Ioc 0 (2 * Real.pi)))) :
    IntervalIntegrable g volume 0 (2 * Real.pi) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr (MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2) hg)

theorem intervalIntegrable_boundaryL2 (g : BoundaryL2) :
    IntervalIntegrable (g : ℝ → ℂ) volume 0 (2 * Real.pi) :=
  intervalIntegrable_boundary_of_memLp _ (Lp.memLp g)

theorem localConformal_physicalDrivenGauge_nonpositive_of_memLp
    {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hΩ : IsLipschitzDomain Ω)
    {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R))
    (hhol : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hinj : InjOn F (closedBall (0 : ℂ) 1))
    (hnz : ∀ z ∈ closedBall (0 : ℂ) 1, fderiv ℝ F z 1 ≠ 0)
    (himage : F '' ball (0 : ℂ) 1 = Ω)
    {K : NNReal} (hK : LipschitzWith K (physicalCircleTrace F))
    {E : ℝ} (hE : 0 < E) {W : ℝ → Ell2 →L[ℂ] Ell2}
    (hW : IsTransport (physicalCircleTrace F) E W)
    (g : ℝ → ℂ) (hg' : MemLp g 2 (volume.restrict (Ioc 0 (2 * Real.pi))))
    (hO : observationAdj W g = 0) (j : ℕ) :
    IsNonpositiveFourierSupport (fourierCoeffOn Real.two_pi_pos
      (physicalDrivenPeriodicGauge (physicalCircleTrace F) E W g j)) := by
  have hg := intervalIntegrable_boundary_of_memLp g hg'
  set γ := physicalCircleTrace F
  have hγ : ContDiff ℝ 1 γ := contDiff_physicalCircleTrace_of_neighborhood hR F (hFs.of_le (WithTop.coe_le_coe.mpr le_top))
  have hy := physicalDrivenVector_continuousOn_of_intervalIntegrable hW.1 g hg
  have hrec (k m : ℕ) : physicalDrivenQ E ^ 2 * physicalDrivenMoment γ E (physicalDrivenVector W g) k m +
      (m : ℂ) * physicalDrivenMoment γ E (physicalDrivenVector W g) (k + 1) (m - 1) = 0 := by
    have hpart (N : ℕ) : physicalDrivenQ E ^ 2 * physicalDrivenMomentPartial γ E (physicalDrivenVector W g) k N m +
        (m : ℂ) * physicalDrivenMomentPartial γ E (physicalDrivenVector W g) (k + 1) N (m - 1) =
        -physicalDrivenTailMoment γ E (physicalDrivenVector W g) k N m := by
      let y := physicalDrivenVector W g; let z : ℝ → ℂ := fun θ => conj (physicalDrivenCentered γ θ)
      let p := physicalDrivenGaugePartial γ E y (k + 1) N
      let a : ℝ → ℂ := fun θ => conj (deriv γ θ) * physicalDrivenGaugePartial γ E y k N θ * z θ ^ m
      let b : ℝ → ℂ := fun θ => conj (deriv γ θ) * p θ * z θ ^ (m - 1)
      let t : ℝ → ℂ := fun θ => deriv γ θ * physicalDrivenPower γ N θ * physicalDrivenScaledRow E y (N + k + 2) θ * z θ ^ m
      let r : ℝ → ℂ := fun θ => physicalDrivenQ E ^ 2 * a θ + (m : ℂ) * b θ + t θ
      have hz : Continuous z := Complex.continuous_conj.comp (hγ.continuous.sub continuous_const)
      have hp := physicalDrivenGaugePartial_continuousOn γ hγ.continuous E y hy (k + 1) N
      have ha : ContinuousOn a (Icc 0 (2 * Real.pi)) := ((Complex.continuous_conj.comp hγ.continuous_deriv_one).continuousOn.mul
        (physicalDrivenGaugePartial_continuousOn γ hγ.continuous E y hy k N)).mul (hz.pow m).continuousOn
      have hb' : ContinuousOn b (Icc 0 (2 * Real.pi)) := ((Complex.continuous_conj.comp hγ.continuous_deriv_one).continuousOn.mul hp).mul (hz.pow (m - 1)).continuousOn
      have ht : ContinuousOn t (Icc 0 (2 * Real.pi)) := ((hγ.continuous_deriv_one.mul (by unfold physicalDrivenPower physicalDrivenCentered; fun_prop)).continuousOn.mul
        (continuousOn_const.mul (physicalDrivenRow_continuousOn y hy (N + k + 2)))).mul (hz.pow m).continuousOn
      have hsub : uIcc (0 : ℝ) (2 * Real.pi) ⊆ Icc 0 (2 * Real.pi) := by rw [uIcc_of_le Real.two_pi_pos.le]
      have hr_cont : ContinuousOn r (Icc 0 (2 * Real.pi)) :=
        ((continuousOn_const.mul ha).add (continuousOn_const.mul hb')).add ht
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := r) Real.two_pi_pos.le (hp.mul (hz.pow m).continuousOn)
        (fun θ hθ => by
          have hdz : HasDerivAt z (conj (deriv γ θ)) θ := by simpa only [z, physicalDrivenCentered, Complex.star_def] using ((hγ.differentiable_one θ).hasDerivAt.sub_const (γ 0)).star
          convert (physicalDrivenGaugePartial_hasDerivAt_of_intervalIntegrable hK hγ hW g hg hθ k N).mul (hdz.pow m) using 1
          simp only [r, a, b, t, p, Pi.pow_apply]; ring)
        (hr_cont.mono hsub).intervalIntegrable
      simp only [Pi.mul_apply, Pi.pow_apply] at hi
      rw [physicalDrivenGaugePartial_eq_zero_of_vector_eq_zero γ E y _ _ (physicalDrivenVector_zero W g),
        physicalDrivenGaugePartial_eq_zero_of_vector_eq_zero γ E y _ _ (physicalDrivenVector_endpoint W g hO),
        zero_mul, zero_mul, sub_self] at hi
      dsimp only [r] at hi
      rw [intervalIntegral.integral_add (((ha.mono hsub).intervalIntegrable.const_mul _).add ((hb'.mono hsub).intervalIntegrable.const_mul _)) (ht.mono hsub).intervalIntegrable,
        intervalIntegral.integral_add ((ha.mono hsub).intervalIntegrable.const_mul _) ((hb'.mono hsub).intervalIntegrable.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
      exact eq_neg_of_add_eq_zero_left hi
    exact tendsto_nhds_unique ((tendsto_const_nhds.mul (physicalDrivenMomentPartial_tendsto γ hγ E _ hy k m)).add
        (tendsto_const_nhds.mul (physicalDrivenMomentPartial_tendsto γ hγ E _ hy (k + 1) (m - 1))))
      (by simpa only [hpart, neg_zero] using (physicalDrivenTailMoment_tendsto_zero γ hγ E _ hy k m).neg)
  have hmom (m : ℕ) : ∀ k : ℕ, physicalDrivenMoment γ E (physicalDrivenVector W g) k m = 0 := by
    induction m with
    | zero => intro k; have h := hrec k 0; simp only [Nat.cast_zero, zero_mul, add_zero] at h; exact (mul_eq_zero.mp h).resolve_left (physicalDrivenQ_sq_ne_zero hE)
    | succ m ih => intro k; have h := hrec k (m + 1); rw [Nat.add_sub_cancel, ih (k + 1), mul_zero, add_zero] at h; exact (mul_eq_zero.mp h).resolve_left (physicalDrivenQ_sq_ne_zero hE)
  obtain ⟨h0, hL⟩ := physicalDrivenGauge_actual_endpoints γ E W g hO j
  refine localConformal_physicalMoments_nonpositive hb hΩ hR F hFs hhol hinj hnz himage _
    ((AddCircle.liftIco_zero_continuous (h0.trans hL.symm) (physicalDrivenGauge_continuousOn γ hγ.continuous E _ hy j)).comp (AddCircle.continuous_mk' _))
    (physicalDrivenPeriodicGauge_periodic _ E W g j) fun m => ?_
  rw [show ∫ θ in (0 : ℝ)..(2 * Real.pi), conj (deriv γ θ) * physicalDrivenPeriodicGauge γ E W g j θ * (conj (γ θ) - conj (γ 0)) ^ m =
      physicalDrivenMoment γ E (physicalDrivenVector W g) j m from intervalIntegral.integral_congr fun θ hθ => by
    rw [uIcc_of_le Real.two_pi_pos.le] at hθ; rw [physicalDrivenPeriodicGauge_eqOn _ E W g hO j hθ]; simp only [physicalDrivenCentered, map_sub]]
  exact hmom m j

end PolyaNeumann

end