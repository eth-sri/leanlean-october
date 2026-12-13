module

public import NearlyMinimax.HighObservationLaw
public import NearlyMinimax.HistoryDensityDerivative

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Exact observable cancellation for genuine mass-tilted high-prior experiments. -/

variable {Ω : Type*} [MeasurableSpace Ω]

end

section
/-! Actual time-dependent observable product rule under the constructed history prior. -/

variable {J : Type*} [Fintype J] [LinearOrder J]

end

section
/-! Actual raw ternary likelihood derivatives for the high-prior observable product rule. -/

variable {Ω : Type*} [MeasurableSpace Ω]

variable {d : ℕ} {n : ℕ} (a v η t V : ℝ) {P : ℝ} (hP : 0 ≤ P) (p F : Covariate d → ℝ)
  (hp : ∀ x, |p x| ≤ P) (ha : a ≠ 0) (hq : ∀ x y, 0 ≤ ternaryMass a (F x) V y)
  (z : (Fin n → Covariate d) × (Fin n → Fin 3))

def highRawSampleVarianceDerivative : ℝ :=
  (∏ i, p (z.1 i)) * ∑ i, (∏ j ∈ Finset.univ.erase i,
    ternaryMass a (F (z.1 j)) V (z.2 j)) * ternaryVarianceDerivative a (z.2 i)

theorem highRawSampleLikelihood_hasDerivAt_variance :
    HasDerivAt (fun W => highRawSampleLikelihood n a W p F z)
      (highRawSampleVarianceDerivative a V p F z) V := by
  simpa only [highRawSampleLikelihood, highRawSampleVarianceDerivative,
    Finset.prod_mul_distrib, smul_eq_mul] using (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
        (fun i _ => ternary_hasDerivAt_variance a (F (z.1 i)) V)).const_mul
          (∏ i, p (z.1 i))

theorem highRawSampleLikelihood_hasDerivAt_path :
    HasDerivAt (fun u => highRawSampleLikelihood n a (v - η ^ 2 * u) p F z)
      (-η ^ 2 * highRawSampleVarianceDerivative a (v - η ^ 2 * t) p F z) t := by
  have h := (highRawSampleLikelihood_hasDerivAt_variance a (v - η ^ 2 * t) p F z).comp t
    ((hasDerivAt_const t v).sub ((hasDerivAt_id t).const_mul (η ^ 2)))
  simpa only [Function.comp_def, Pi.sub_apply, id_eq, zero_sub, mul_one, mul_comm] using h

variable {a V p F z}

include hP hp ha hq in
theorem highRawSampleLikelihood_abs_le :
    |highRawSampleLikelihood n a V p F z| ≤ P ^ n := by
  unfold highRawSampleLikelihood
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i : Fin n, P := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      rw [abs_mul, abs_of_nonneg (hq (z.1 i) (z.2 i))]
      apply LE.le.trans_eq (mul_le_mul (hp _) (ternary_mass_le_one ha (hq _)) (hq _ _) hP)
      exact mul_one _
    _ = _ := by simp

theorem highRawSampleVarianceDerivative_abs_le
    (ha : 0 < a) (hP : 0 ≤ P) {p F : Covariate d → ℝ}
    (hp : ∀ x, |p x| ≤ P) (hq : ∀ x y, 0 ≤ ternaryMass a (F x) V y)
    {z : (Fin n → Covariate d) × (Fin n → Fin 3)} :
    |highRawSampleVarianceDerivative a V p F z| ≤ P ^ n * ((n : ℝ) / a ^ 2) := by
  have hpp : |∏ i : Fin n, p (z.1 i)| ≤ P ^ n := by
    rw [Finset.abs_prod]
    simpa using Finset.prod_le_prod₀ (fun i (_ : i ∈ Finset.univ) => abs_nonneg (p (z.1 i)))
      (fun i (_ : i ∈ Finset.univ) => hp (z.1 i))
  have hqprod (i : Fin n) :
      |∏ j ∈ Finset.univ.erase i, ternaryMass a (F (z.1 j)) V (z.2 j)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => by
      rw [abs_of_nonneg (hq (z.1 j) (z.2 j))]
      exact ternary_mass_le_one ha.ne' (hq _))
  have hs : |∑ i : Fin n, (∏ j ∈ Finset.univ.erase i,
      ternaryMass a (F (z.1 j)) V (z.2 j)) * ternaryVarianceDerivative a (z.2 i)| ≤
        (n : ℝ) / a ^ 2 := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _i : Fin n, 1 / a ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact (mul_le_mul (hqprod i) (ternary_variance_derivative_abs_bound ha)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp [div_eq_mul_inv]
  rw [highRawSampleVarianceDerivative, abs_mul]
  gcongr

theorem highRawSampleVarianceDerivative_joint_measurable
    {p F : Ω → Covariate d → ℝ} (hp : Measurable (Function.uncurry p))
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
      highRawSampleVarianceDerivative a V (p z.1) (F z.1) z.2) := by
  have hx (i : Fin n) : Measurable
      (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) => (z.1, z.2.1 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have hy (i : Fin n) : Measurable
      (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) => z.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  exact (Finset.measurable_prod _ (fun i _ => hp.comp (hx i))).mul
    (Finset.measurable_sum _ (fun i _ =>
      (Finset.measurable_prod _ (fun j _ =>
        (ternaryMass_joint_measurable a V hF).comp ((hx j).prodMk (hy j)))).mul
      ((measurable_of_countable (ternaryVarianceDerivative a)).comp (hy i))))
end

section
/-! Actual raw data observables and the mass-tilted original observation mean. -/

variable {Ω : Type*} [MeasurableSpace Ω]

section
variable {d : ℕ} {n : ℕ} (a V : ℝ) (p F : Covariate d → ℝ)
  (H : (Fin n → Observation d) → ℝ)

def highRawObservable : ℝ :=
  ∫ z, H (encodeDesignResponse a z) * highRawSampleLikelihood n a V p F z
    ∂highSampleReference d n

def highRawObservableVarianceDerivative : ℝ :=
  ∫ z, H (encodeDesignResponse a z) * highRawSampleVarianceDerivative a V p F z
    ∂highSampleReference d n

end

variable {d : ℕ} {ν : Measure Ω} [IsProbabilityMeasure ν] {n : ℕ} (a V : ℝ) {P B : ℝ}
  (ha : 0 < a) (hP : 0 ≤ P) (hB : 0 ≤ B) {p F : Ω → Covariate d → ℝ}
  (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
  {H : (Fin n → Observation d) → ℝ} (hH : Measurable H)
include hp hF hH

theorem highRawObservable_measurable : Measurable (fun ω => highRawObservable a V (p ω) (F ω) H) := by
  exact
    (((hH.comp (encodeDesignResponse_measurable)).comp measurable_snd).mul
      (highRawSampleLikelihood_joint_measurable n a V hp
        hF)).stronglyMeasurable.integral_prod_right'.measurable

theorem highRawObservableVarianceDerivative_measurable :
    Measurable (fun ω => highRawObservableVarianceDerivative a V (p ω) (F ω) H) := by
  exact
    (((hH.comp (encodeDesignResponse_measurable)).comp measurable_snd).mul
      (highRawSampleVarianceDerivative_joint_measurable hp
        hF)).stronglyMeasurable.integral_prod_right'.measurable

omit hp hF hH
include hP hB

variable {V}

theorem highRawObservable_abs_le
    {p F : Covariate d → ℝ} (hp : ∀ x, |p x| ≤ P) (ha : a ≠ 0)
    (hq : ∀ x y, 0 ≤ ternaryMass a (F x) V y)
    {H : (Fin n → Observation d) → ℝ} (hHb : ∀ z, |H z| ≤ B) :
    |highRawObservable a V p F H| ≤ B * P ^ n * (highSampleReference d n).real Set.univ := by
  rw [highRawObservable, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hHb _) (highRawSampleLikelihood_abs_le hP hp ha hq)
      (abs_nonneg _) hB

include ha

omit ha hP hB
include hp hF

/-- The actual original real-data mean under the genuine mass tilt equals
G_n^-1 times the raw-likelihood observable mean. -/
theorem massPowerTilt_highReal_observable_mean
    {aRaw bRaw : ℝ} (haRaw : 0 < aRaw)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw) (ha : a ≠ 0)
    (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y)
    {H : (Fin n → Observation d) → ℝ} (hH : Measurable H)
    {B : ℝ} (hB : 0 ≤ B) (hHb : ∀ z, |H z| ≤ B) :
    (∫ ω, ∫ z, H z ∂highRealSampleKernel n a V hp hF ω
      ∂massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n) =
      (massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
        ∫ ω, highRawObservable a V (p ω) (F ω) H ∂ν := by
  let m := fun ω => highRawDensityMass (p ω)
  have hm := highRawDensityMass_joint_measurable hp
  have hbound (ω : Ω) :=
    highRawDensityMass_mem_Icc hp.of_uncurry_left haRaw
      (Eventually.of_forall (hraw ω))
  let _ := massPowerTilt_isProbability ν hm n haRaw hbound
  let _ := highSampleIndexKernel_markov n a V hp hF haRaw hraw ha hq
  have hM : Measurable (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
      H (encodeDesignResponse a z.2)) := (hH.comp (encodeDesignResponse_measurable)).comp measurable_snd
  have hpabs (ω : Ω) (x : Covariate d) : |p ω x| ≤ |bRaw| := by
    grind
  have hIntRaw : Integrable (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
      highRawSampleLikelihood n a V (p z.1) (F z.1) z.2 * H (encodeDesignResponse a z.2))
      (ν.prod (highSampleReference d n)) := by
    apply Integrable.of_bound ((highRawSampleLikelihood_joint_measurable n a V hp hF).mul hM).aestronglyMeasurable
      (|bRaw| ^ n * B)
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_mul (highRawSampleLikelihood_abs_le (abs_nonneg _)
        (hpabs z.1) ha (hq z.1)) (hHb _) (abs_nonneg _) (pow_nonneg (abs_nonneg _) n)
  have he :
      (∫ z, (fun z => H (encodeDesignResponse a z.2)) z ∂(massPowerTilt ν (fun ω => highRawDensityMass
        (p ω)) n).compProd
        (highSampleIndexKernel n a V hp hF)) =
        (massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
          ∫ z, highRawSampleLikelihood n a V (p z.1) (F z.1) z.2 * (fun z => H (encodeDesignResponse a z.2)) z
            ∂ν.prod (highSampleReference d n) := by
    let m := fun ω => highRawDensityMass (p ω)
    have hbound (ω : Ω) :=
      highRawDensityMass_mem_Icc hp.of_uncurry_left haRaw
        (Filter.Eventually.of_forall (hraw ω))
    have hG := massPowerNormalizer_pos ν (m := m) (highRawDensityMass_joint_measurable hp) n haRaw hbound
    have hu0 (z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3))) :
        0 ≤ highRawSampleLikelihood n a V (p z.1) (F z.1) z.2 :=
      Finset.prod_nonneg (fun i _ => mul_nonneg (haRaw.le.trans (hraw z.1 (z.2.1 i)).1)
        (hq z.1 (z.2.1 i) (z.2.2 i)))
    have hD : Measurable (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
        ENNReal.ofReal (highRawSampleLikelihood n a V (p z.1) (F z.1) z.2 /
          massPowerNormalizer ν m n)) :=
      ENNReal.measurable_ofReal.comp ((highRawSampleLikelihood_joint_measurable n a V hp hF).div_const _)
    rw [massPowerTilt_highSample_compProd haRaw hraw,
      integral_withDensity_eq_integral_toReal_smul hD
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg (hu0 _) hG.le), smul_eq_mul]
    refine Eq.trans ?_ (integral_const_mul _ _)
    grind
  rw [Measure.integral_compProd (by
    apply Integrable.of_bound hM.aestronglyMeasurable B
    simp [*]), MeasureTheory.integral_prod _ hIntRaw] at he
  convert he using 1
  · apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      dsimp only
      rw [highRealSampleKernel_apply,
        integral_map_of_stronglyMeasurable (encodeDesignResponse_measurable) hH.stronglyMeasurable]
  · congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      dsimp only [highRawObservable]
      grind
end

section
/-! Genuine variance-path derivatives of bounded raw data observables. -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Differentiating the real bounded data observable follows from the actual
finite ternary product derivative and a derived constant majorant. -/
theorem highRawObservable_hasDerivAt_path {d : ℕ} {n : ℕ} {a v η t T P B : ℝ}
    (ha : 0 < a) (ht : 0 < t) (htT : t < T) (hP : 0 ≤ P) (hB : 0 ≤ B)
    {p F : Ω → Covariate d → ℝ} (hp : Measurable (Function.uncurry p))
    (hF : Measurable (Function.uncurry F)) (hpb : ∀ ω x, |p ω x| ≤ P)
    (hq : ∀ u ∈ Ioo 0 T, ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v - η ^ 2 * u) y)
    {H : (Fin n → Observation d) → ℝ} (hH : Measurable H)
    (hHb : ∀ z, |H z| ≤ B) (ω : Ω) :
    HasDerivAt (fun u => highRawObservable a (v - η ^ 2 * u) (p ω) (F ω) H)
      (-η ^ 2 * highRawObservableVarianceDerivative a (v - η ^ 2 * t) (p ω) (F ω) H) t := by
  let L := fun u z =>
    H (encodeDesignResponse a z) * highRawSampleLikelihood n a (v - η ^ 2 * u) (p ω) (F ω) z
  let L' := fun u z =>
    H (encodeDesignResponse a z) * (-η ^ 2 *
      highRawSampleVarianceDerivative a (v - η ^ 2 * u) (p ω) (F ω) z)
  have hLM (u : ℝ) : Measurable (L u) := by
    have hj : Measurable (Function.uncurry (fun ω z =>
        highRawSampleLikelihood n a (v - η ^ 2 * u) (p ω) (F ω) z)) :=
      highRawSampleLikelihood_joint_measurable n a (v - η ^ 2 * u) hp hF
    exact (hH.comp (encodeDesignResponse_measurable)).mul hj.of_uncurry_left
  have hL'M (u : ℝ) : Measurable (L' u) := by
    have hj : Measurable (Function.uncurry (fun ω z =>
        highRawSampleVarianceDerivative a (v - η ^ 2 * u) (p ω) (F ω) z)) :=
      @highRawSampleVarianceDerivative_joint_measurable _ _ _ n a (v - η ^ 2 * u) p F hp hF
    exact (hH.comp (encodeDesignResponse_measurable)).mul (hj.of_uncurry_left.const_mul (-η ^ 2))
  have hi : Integrable (L t) (highSampleReference d n) := by
    apply Integrable.of_bound (hLM t).aestronglyMeasurable (B * P ^ n)
    exact Eventually.of_forall fun z => by
      change ‖H (encodeDesignResponse a z) * highRawSampleLikelihood n a (v - η ^ 2 * t) (p ω) (F ω) z‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hHb _) (highRawSampleLikelihood_abs_le
        hP (hpb ω) ha.ne' (hq t ⟨ht, htT⟩ ω)) (abs_nonneg _) hB
  have hb (u : ℝ) (hu : u ∈ Ioo 0 T) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :
      ‖L' u z‖ ≤ B * (η ^ 2 * (P ^ n * ((n : ℝ) / a ^ 2))) := by
    change ‖H (encodeDesignResponse a z) * (-η ^ 2 *
      highRawSampleVarianceDerivative a (v - η ^ 2 * u) (p ω) (F ω) z)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg η)]
    exact mul_le_mul (hHb _) (mul_le_mul_of_nonneg_left
      (highRawSampleVarianceDerivative_abs_le ha hP (hpb ω) (hq u hu ω)) (sq_nonneg η)) (by positivity) hB
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := highSampleReference d n) (F := L) (F' := L')
    (bound := fun _ => B * (η ^ 2 * (P ^ n * ((n : ℝ) / a ^ 2))))
    (s := Ioo 0 T) (Ioo_mem_nhds ht htT)
    (Eventually.of_forall fun u => (hLM u).aestronglyMeasurable) hi
    (hL'M t).aestronglyMeasurable
    (Eventually.of_forall fun z u hu => hb u hu z)
    (integrable_const _)
    (Eventually.of_forall fun z u _ =>
      (highRawSampleLikelihood_hasDerivAt_path a v η u (p ω) (F ω) z).const_mul
        (H (encodeDesignResponse a z)))).2
  change HasDerivAt (fun u => ∫ z, L u z ∂highSampleReference d n) _ t
  apply hd.congr_deriv
  change (∫ z, L' t z ∂highSampleReference d n) =
    -η ^ 2 * ∫ z, H (encodeDesignResponse a z) *
      highRawSampleVarianceDerivative a (v - η ^ 2 * t) (p ω) (F ω) z ∂highSampleReference d n
  rw [← integral_const_mul]
  grind
end

section
/-! Endpoint regularity of genuine time-dependent marked-prior observables. -/

variable {J : Type*} [Fintype J] [LinearOrder J]

end

section
/-! Closed-interval absolute continuity for the actual high-prior data observable. -/

variable {Ω : Type*} [MeasurableSpace Ω]

variable {J : Type*} [Fintype J] [LinearOrder J]

theorem historyMarkedPrior_rawObservable_exists_lipschitz {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    {T Ba : ℝ} (hBa : 0 ≤ Ba) {E : Type*} [MeasurableSpace E]
    (π : Measure E) [IsProbabilityMeasure π] {activation : E → ℝ} (hactivation : Measurable activation)
    (habound : ∀ e, |activation e| ≤ Ba)
    (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    {d : ℕ} {n : ℕ} {a v η P B : ℝ} (ha : 0 < a) (hP : 0 ≤ P) (hB : 0 ≤ B)
    {p F : HistoryMarked dependent E → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
    (hpb : ∀ ω x, |p ω x| ≤ P)
    (hq : ∀ u ∈ Icc 0 T, ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v - η ^ 2 * u) y)
    {H : (Fin n → Observation d) → ℝ} (hH : Measurable H) (hHb : ∀ z, |H z| ≤ B) :
    ∃ K : NNReal, LipschitzOnWith K
      (fun u => ∫ ω, highRawObservable a (v - η ^ 2 * u) (p ω) (F ω) H
        ∂historyMarkedPrior dependent Δ u π activation) (Icc 0 T) := by
  let G := fun u ω => highRawObservable a (v - η ^ 2 * u) (p ω) (F ω) H
  have hGM (u : ℝ) := highRawObservable_measurable a (v - η ^ 2 * u) hp hF hH
  let M := B * P ^ n * (highSampleReference d n).real Set.univ
  have hM : 0 ≤ M := by positivity
  have hGb (u : ℝ) (hu : u ∈ Icc 0 T) (ω : HistoryMarked dependent E) :=
    highRawObservable_abs_le a hP hB (hpb ω) ha.ne' (hq u hu ω) hHb
  let K : NNReal := ⟨B * (η ^ 2 * (P ^ n * ((n : ℝ) / a ^ 2))) * (highSampleReference d n).real Set.univ, by positivity⟩
  have hGlip (ω : HistoryMarked dependent E) :
      LipschitzOnWith
        ⟨B * (η ^ 2 * (P ^ n * ((n : ℝ) / a ^ 2))) * (highSampleReference d n).real Set.univ, by positivity⟩
        (fun u => highRawObservable a (v - η ^ 2 * u) (p ω) (F ω) H) (Icc 0 T) := by
    let c := B * (η ^ 2 * (P ^ n * ((n : ℝ) / a ^ 2)))
    let L := fun u z =>
      H (encodeDesignResponse a z) * highRawSampleLikelihood n a (v - η ^ 2 * u) (p ω) (F ω) z
    have hLM (u : ℝ) : Measurable (L u) := by
      have hj : Measurable (Function.uncurry (fun ω z =>
          highRawSampleLikelihood n a (v - η ^ 2 * u) (p ω) (F ω) z)) :=
        highRawSampleLikelihood_joint_measurable n a (v - η ^ 2 * u) hp hF
      exact (hH.comp (encodeDesignResponse_measurable)).mul hj.of_uncurry_left
    have hi (u : ℝ) (hu : u ∈ Icc 0 T) : Integrable (L u) (highSampleReference d n) := by
      apply Integrable.of_bound (hLM u).aestronglyMeasurable (B * P ^ n)
      exact Eventually.of_forall fun z => by
        change ‖H (encodeDesignResponse a z) * highRawSampleLikelihood n a (v - η ^ 2 * u) (p ω) (F ω) z‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hHb _) (highRawSampleLikelihood_abs_le hP (hpb ω) ha.ne' (hq u hu ω)) (abs_nonneg _) hB
    have hl (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :
        LipschitzOnWith ⟨c, by positivity⟩ (fun u => L u z) (Icc 0 T) := by
      apply (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun u _ => ((highRawSampleLikelihood_hasDerivAt_path a v η u (p ω) (F ω) z).const_mul
          (H (encodeDesignResponse a z))).hasDerivWithinAt)
      intro u hu
      apply NNReal.coe_le_coe.1
      change ‖H (encodeDesignResponse a z) * (-η ^ 2 *
        highRawSampleVarianceDerivative a (v - η ^ 2 * u) (p ω) (F ω) z)‖ ≤ c
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg η)]
      exact mul_le_mul (hHb _) (mul_le_mul_of_nonneg_left
        (highRawSampleVarianceDerivative_abs_le ha hP (hpb ω) (hq u hu ω)) (sq_nonneg η)) (by positivity) hB
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    change dist (∫ z, L u z ∂highSampleReference d n) (∫ z, L v z ∂highSampleReference d n) ≤
      c * (highSampleReference d n).real Set.univ * dist u v
    rw [dist_eq_norm, ← integral_sub (hi u hu) (hi v hv)]
    calc
      _ ≤ _ := norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun z => by
          have he : dist (L u z) (L v z) ≤ c * dist u v := (hl z).dist_le_mul u hu v hv
          bound)
      _ = _ := by ring
  exact ⟨_, by
    change
      LipschitzOnWith
        ⟨(K : ℝ) * (3 / 2 : ℝ) ^ Fintype.card J +
          M * ((historyReferenceRho Δ)⁻¹ * (Fintype.card J : ℝ) * Ba * (3 / 2 : ℝ) ^ Fintype.card J),
          by have hρ := historyReferenceRho_pos Δ; positivity⟩
        (fun u => ∫ h, G u h ∂historyMarkedPrior dependent Δ u π activation) (Icc 0 T)
    let μ := historyMarkedReference dependent Δ π
    let _ := historyMarkedReference_probability hrefl hsymm hΔ hlabels π
    let ρ := historyReferenceRho Δ
    let C := (3 / 2 : ℝ) ^ Fintype.card J
    let D := ρ⁻¹ * (Fintype.card J : ℝ) * Ba * C
    have hρ := historyReferenceRho_pos Δ
    have hs (u : ℝ) (hu : u ∈ Icc 0 T) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hBa) hρ.le).trans hsmall
    have hφ (u : ℝ) (hu : u ∈ Icc 0 T) (h : HistoryMarked dependent E) :
        ‖historyMarkedDensity dependent ρ u activation h‖ ≤ C := by
      have hb := historyMarkedDensity_bounds hrefl hsymm hlabels hρ hu.1 hBa habound
        (hs u hu) h
      rw [Real.norm_eq_abs, abs_of_nonneg ((by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1)]
      order
    let H := fun u h => G u h * historyMarkedDensity dependent ρ u activation h
    have hi (u : ℝ) (hu : u ∈ Icc 0 T) : Integrable (H u) μ := by
      apply Integrable.of_bound ((hGM u).mul (historyMarkedDensity_measurable dependent u
        hactivation)).aestronglyMeasurable (M * C)
      exact Eventually.of_forall fun h => by
        rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hGb u hu h) (hφ u hu h) (norm_nonneg _) hM
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [historyMarkedPrior_integral_eq_expectation hrefl hsymm Δ hlabels hu.1 hBa π activation
      hactivation habound (hs u hu),
      historyMarkedPrior_integral_eq_expectation hrefl hsymm Δ hlabels hv.1 hBa π activation
        hactivation habound (hs v hv)]
    change dist (∫ h, H u h ∂μ) (∫ h, H v h ∂μ) ≤ ((K : ℝ) * C + M * D) * dist u v
    rw [dist_eq_norm, ← integral_sub (hi u hu) (hi v hv)]
    have hb : ∀ᵐ h ∂μ, ‖H u h - H v h‖ ≤ ((K : ℝ) * C + M * D) * dist u v := by
      apply Eventually.of_forall
      intro h
      have hGdiff := (hGlip h).dist_le_mul u hu v hv
      rw [dist_eq_norm] at hGdiff
      have hφdiff := (historyMarkedDensity_lipschitzOn hrefl hsymm hlabels hρ hBa
        habound hsmall h).dist_le_mul u hu v hv
      rw [dist_eq_norm] at hφdiff
      have he : H u h - H v h = (G u h - G v h) * historyMarkedDensity dependent ρ u activation h +
        G v h * (historyMarkedDensity dependent ρ u activation h - historyMarkedDensity dependent ρ v activation
          h) := by grind
      rw [he]
      apply le_trans (norm_add_le _ _)
      calc
        _ ≤ ((K : ℝ) * dist u v) * C + M * (D * dist u v) := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul hGdiff (hφ u hu h) (norm_nonneg _) (by positivity))
            (mul_le_mul (by bound) hφdiff (norm_nonneg _) hM)
        _ = _ := by ring
    simpa using norm_integral_le_of_norm_le_const hb⟩
end

section
/-! Actual high-prior observable derivative: signed append generator plus variance heat. -/

variable {J : Type*} [Fintype J] [LinearOrder J]

theorem historyMarkedPrior_rawObservable_hasDerivAt {dependent : J → J → Prop}
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    {T Ba t : ℝ} (ht : 0 < t) (htT : t < T) (hBa : 0 ≤ Ba)
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (π : Measure E) [IsProbabilityMeasure π] {activation : E → ℝ} (hactivation : Measurable activation)
    (habound : ∀ e, |activation e| ≤ Ba)
    (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    {d : ℕ} {n : ℕ} {a v η P B : ℝ} (ha : 0 < a) (hP : 0 ≤ P) (hB : 0 ≤ B)
    {p F : HistoryMarked dependent E → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
    (hpb : ∀ ω x, |p ω x| ≤ P)
    (hq : ∀ u ∈ Ioo 0 T, ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v - η ^ 2 * u) y)
    {H : (Fin n → Observation d) → ℝ} (hH : Measurable H) (hHb : ∀ z, |H z| ≤ B) :
    HasDerivAt (fun u => ∫ ω, highRawObservable a (v - η ^ 2 * u) (p ω) (F ω) H
      ∂historyMarkedPrior dependent Δ u π activation)
      ((-η ^ 2 * ∫ ω, highRawObservableVarianceDerivative a (v - η ^ 2 * t) (p ω) (F ω) H
        ∂historyMarkedPrior dependent Δ t π activation) +
        historyMarkedPriorGenerator hsymm Δ t π activation
          (fun ω => highRawObservable a (v - η ^ 2 * t) (p ω) (F ω) H)) t := by
  let G := fun u ω =>
    highRawObservable a (v - η ^ 2 * u) (p ω) (F ω) H
  let G' := fun u ω =>
    -η ^ 2 * highRawObservableVarianceDerivative a (v - η ^ 2 * u) (p ω) (F ω) H
  let M := B * P ^ n * (highSampleReference d n).real Set.univ
  let M' := η ^ 2 * (B * (P ^ n * ((n : ℝ) / a ^ 2)) * (highSampleReference d n).real Set.univ)
  have hM : 0 ≤ M := by positivity
  have hM' : 0 ≤ M' := by positivity
  have hGM (u : ℝ) := highRawObservable_measurable a (v - η ^ 2 * u) hp hF hH
  have hG'M (u : ℝ) :=
    (highRawObservableVarianceDerivative_measurable a (v - η ^ 2 * u) hp hF hH).const_mul (-η ^ 2)
  have hGb (u : ℝ) (hu : u ∈ Ioo 0 T) (ω : HistoryMarked dependent E) :=
    highRawObservable_abs_le a hP hB (hpb ω)
      ha.ne' (hq u hu ω) hHb
  have hG'b (u : ℝ) (hu : u ∈ Ioo 0 T) (ω : HistoryMarked dependent E) : |G' u ω| ≤ M' := by
    change |-η ^ 2 * highRawObservableVarianceDerivative a (v - η ^ 2 * u) (p ω) (F ω) H| ≤ _
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg η)]
    exact mul_le_mul_of_nonneg_left (by
        rw [highRawObservableVarianceDerivative, ← Real.norm_eq_abs]
        apply norm_integral_le_of_norm_le_const
        exact Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hHb _) (highRawSampleVarianceDerivative_abs_le ha hP
            (hpb ω) (hq u hu ω))
            (abs_nonneg _) hB) (sq_nonneg η)
  have hGD (ω : HistoryMarked dependent E) (u : ℝ) (hu : u ∈ Ioo 0 T) :=
    highRawObservable_hasDerivAt_path ha hu.1 hu.2 hP hB hp hF hpb hq hH hHb ω
  have h :
      HasDerivAt (fun u => ∫ h, G u h ∂historyMarkedPrior dependent Δ u π activation)
        ((∫ h, G' t h ∂historyMarkedPrior dependent Δ t π activation) +
          historyMarkedPriorGenerator hsymm Δ t π activation (G t)) t := by
    let μ := historyMarkedReference dependent Δ π
    let _ := historyMarkedReference_probability hrefl hsymm hΔ hlabels π
    let ρ := historyReferenceRho Δ
    let C := (3 / 2 : ℝ) ^ Fintype.card J
    let D := ρ⁻¹ * (Fintype.card J : ℝ) * Ba * C
    have hs (u : ℝ) (hu : u ∈ Ioo 0 T) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2.le hBa)
        (historyReferenceRho_pos Δ).le).trans hsmall
    have hφ (u : ℝ) (hu : u ∈ Ioo 0 T) (h : HistoryMarked dependent E) :
        |historyMarkedDensity dependent ρ u activation h| ≤ C := by
      have hb := historyMarkedDensity_bounds hrefl hsymm hlabels
        (historyReferenceRho_pos Δ) hu.1.le hBa habound (hs u hu) h
      have hn :=
        (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
      grind
    have hφd (u : ℝ) (hu : u ∈ Ioo 0 T) (h : HistoryMarked dependent E) :=
      historyMarkedDensityDerivative_bound hrefl hsymm hlabels ρ u Ba
        (historyReferenceRho_pos Δ) hu.1.le hBa activation habound (hs u hu) h
    let H := fun u h =>
      G u h * historyMarkedDensity dependent ρ u activation h
    let H' := fun u h =>
      G' u h * historyMarkedDensity dependent ρ u activation h +
        G u h * historyMarkedDensityDerivative dependent ρ u activation h
    have hHM (u : ℝ) :=
      (hGM u).mul (historyMarkedDensity_measurable dependent (ρ := ρ) u hactivation)
    have hHb (u : ℝ) (hu : u ∈ Ioo 0 T) (h : HistoryMarked dependent E) : ‖H u h‖ ≤ M * C := by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hGb u hu h) (hφ u hu h) (abs_nonneg _) hM
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := H) (F' := H') (bound := fun _ => M' * C + M * D)
      (s := Ioo 0 T) (Ioo_mem_nhds ht htT)
      (Eventually.of_forall fun u => (hHM u).aestronglyMeasurable)

        (Integrable.of_bound (hHM t).aestronglyMeasurable
          (M * C) (Eventually.of_forall (hHb t ⟨ht, htT⟩))) (((hG'M t).mul (historyMarkedDensity_measurable dependent t hactivation)).add
        ((hGM t).mul (historyMarkedDensityDerivative_measurable ρ t activation hactivation))).aestronglyMeasurable
      (Eventually.of_forall fun h u hu => by
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul (hG'b u hu h) (hφ u hu h) (abs_nonneg _) hM')
          (by rw [abs_mul]; bound)))
      (integrable_const (M' * C + M * D))
      (Eventually.of_forall fun h u hu => (hGD h u hu).mul
        (historyMarkedDensity_hasDerivAt ρ u activation h))).2
    have hi1 : Integrable (fun h => G' t h * historyMarkedDensity dependent ρ t activation h) μ := by
      apply Integrable.of_bound ((hG'M t).mul
        (historyMarkedDensity_measurable dependent t hactivation)).aestronglyMeasurable (M' * C)
      exact Eventually.of_forall fun h => by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        exact mul_le_mul (hG'b t ⟨ht, htT⟩ h) (hφ t ⟨ht, htT⟩ h) (abs_nonneg _) hM'
    have hi2 : Integrable (fun h => G t h * historyMarkedDensityDerivative dependent ρ t activation h) μ := by
      apply Integrable.of_bound ((hGM t).mul
        (historyMarkedDensityDerivative_measurable ρ t activation hactivation)).aestronglyMeasurable
          (M * D)
      exact Eventually.of_forall fun h => by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        exact mul_le_mul (hGb t ⟨ht, htT⟩ h) (hφd t ⟨ht, htT⟩ h) (abs_nonneg _) hM
    have hfirst := historyMarkedPrior_integral_eq_expectation hrefl hsymm Δ hlabels ht.le hBa π activation hactivation habound (hs t ⟨ht, htT⟩) (G' t)
    unfold historyMarkedExpectation at hfirst
    have hsecond := historyMarkedDensityDerivative_integral_eq_generator hrefl hsymm hΔ hlabels
      t Ba ht.le hBa π hactivation habound (hs t ⟨ht, htT⟩) (hGM t) hM
        (hGb t ⟨ht, htT⟩)
    rw [← historyMarkedPriorGenerator_eq_reference hrefl hsymm Δ hlabels
      t ht.le hBa π hactivation habound (hs t ⟨ht, htT⟩)] at hsecond
    change HasDerivAt (fun u => ∫ h, H u h ∂μ) _ t at hd
    rw [integral_add hi1 hi2, ← hfirst, hsecond] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht htT] with u hu
    exact historyMarkedPrior_integral_eq_expectation hrefl hsymm Δ hlabels hu.1.le hBa π activation hactivation habound (hs u hu) (G u)
  simpa only [G, G', integral_const_mul] using h
end

section
/-! Actual mass-tilted original data means: normalization cancellation,
variance heat and the genuine marked append generator. -/

def highTiltedObservableMean {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ν : Measure Ω) {n : ℕ} (a V : ℝ) {p F : Ω → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
    (H : (Fin n → Observation d) → ℝ) : ℝ :=
  ∫ ω, ∫ z, H z ∂highRealSampleKernel n a V hp hF ω
    ∂massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n

variable {J : Type*} [Fintype J] [LinearOrder J]

variable {dependent : J → J → Prop} (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {Δ : ℕ} (hΔ : 1 ≤ Δ)
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) {T Ba : ℝ} (hBa : 0 ≤ Ba)
  {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] {π : Measure E}
  [IsProbabilityMeasure π] {activation : E → ℝ} (hactivation : Measurable activation)
  (hcenter : ∫ e, activation e ∂π = 0) (habound : ∀ e, |activation e| ≤ Ba)
  (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) {d : ℕ} {n : ℕ}
  {a v η aRaw bRaw : ℝ} (ha : 0 < a) (haRaw : 0 < aRaw)
  {p F : HistoryMarked dependent E → Covariate d → ℝ}
  {hp : Measurable (Function.uncurry p)} {hF : Measurable (Function.uncurry F)}
  (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
  (hq : ∀ u ∈ Icc 0 T, ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v - η ^ 2 * u) y)
  (hmass : ∀ u ∈ Icc 0 T,
      (historyMarkedPrior dependent Δ u π activation).map (fun ω => highRawDensityMass (p ω)) =
      (historyMarkedPrior dependent Δ 0 π activation).map (fun ω => highRawDensityMass (p ω)))
  {H : (Fin n → Observation d) → ℝ} (hH : Measurable H) {B : ℝ} (hB : 0 ≤ B)
  (hHb : ∀ z, |H z| ≤ B) {t : ℝ}
include hrefl hsymm hΔ hlabels hBa hactivation hcenter habound hsmall ha haRaw hraw hq hmass hH hB hHb

theorem historyMarkedPrior_tiltedObservable_eq_raw
    (ht : t ∈ Icc 0 T) :
    highTiltedObservableMean (historyMarkedPrior dependent Δ t π activation) a (v - η ^ 2 * t) hp hF H =
      (massPowerNormalizer (historyMarkedPrior dependent Δ 0 π activation)
        (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
        ∫ ω, highRawObservable a (v - η ^ 2 * t) (p ω) (F ω) H
          ∂historyMarkedPrior dependent Δ t π activation := by
  let _ := historyMarkedPrior_probability hrefl hsymm hΔ hlabels ht.1 hBa (by
        apply Integrable.of_bound hactivation.aestronglyMeasurable Ba
        simp [*]) hcenter habound
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hBa)
        (historyReferenceRho_pos Δ).le).trans hsmall)
  rw [highTiltedObservableMean, massPowerTilt_highReal_observable_mean a hp hF haRaw hraw ha.ne' (hq t ht) hH hB hHb,
    massPowerNormalizer_eq_of_massLaw (highRawDensityMass_joint_measurable hp) (hmass t ht)]

end

section
/-! The genuine append likelihood action and its Fubini observable bridge. -/

variable {J : Type*} [Fintype J] [LinearOrder J]

section
variable {E : Type*} [MeasurableSpace E] {d : ℕ} {dependent : J → J → Prop}
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (π : Measure E)

/-- Activation-weighted raw likelihood after the actual canonical marked append. -/
def highAppendLikelihoodAction
    (activation : E → ℝ) {n : ℕ} (a V : ℝ)
    (p F : HistoryMarked dependent E → Covariate d → ℝ) (j : J)
    (ω : HistoryMarked dependent E) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) : ℝ :=
  ∫ e, activation e * highRawSampleLikelihood n a V
    (p (historyMarkedAppend hsymm j (ω,e)))
    (F (historyMarkedAppend hsymm j (ω,e))) z ∂π

theorem highAppendLikelihoodAction_measurable
    [StandardBorelSpace E] {d : ℕ}
    {dependent : J → J → Prop} {hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i}
    {π : Measure E} [SFinite π] {activation : E → ℝ} (ha : Measurable activation) {n : ℕ} {a V : ℝ}
    {p F : HistoryMarked dependent E → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) {j : J} :
    Measurable (fun z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
      highAppendLikelihoodAction hsymm π activation a V p F j z.1 z.2) := by
  have hj :=
    (ha.comp measurable_snd).mul
      ((highRawSampleLikelihood_joint_measurable n a V hp hF).comp
        (((historyMarkedAppend_measurable hsymm j).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst)))
  exact hj.stronglyMeasurable.integral_prod_right'.measurable

theorem highAppendLikelihoodAction_abs_le
    [IsProbabilityMeasure π] {d : ℕ}
    {dependent : J → J → Prop} {hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i}
    {activation : E → ℝ} {Ba : ℝ} (hBa : 0 ≤ Ba) (habound : ∀ e, |activation e| ≤ Ba)
    {n : ℕ} {a V P : ℝ} (hP : 0 ≤ P) (ha : a ≠ 0)
    {p F : HistoryMarked dependent E → Covariate d → ℝ}
    (hp : ∀ ω x, |p ω x| ≤ P) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y)
    {j : J} {ω : HistoryMarked dependent E} {z : (Fin n → Covariate d) × (Fin n → Fin 3)} :
    |highAppendLikelihoodAction hsymm π activation a V p F j ω z| ≤ Ba * P^n := by
  rw [highAppendLikelihoodAction, ← Real.norm_eq_abs]
  have hb : ∀ e, ‖activation e * highRawSampleLikelihood n a V
      (p (historyMarkedAppend hsymm j (ω,e)))
      (F (historyMarkedAppend hsymm j (ω,e))) z‖ ≤ Ba * P^n := by
    intro e
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (habound e) (highRawSampleLikelihood_abs_le hP
      (hp _) ha (hq _)) (abs_nonneg _) hBa
  simpa using norm_integral_le_of_norm_le_const (μ := π) (Eventually.of_forall hb)

end

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] (π : Measure E)
  [IsProbabilityMeasure π] {d : ℕ} {dependent : J → J → Prop}
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
  (ν : Measure (HistoryMarked dependent E)) [IsProbabilityMeasure ν] {activation : E → ℝ}
  (ham : Measurable activation) {Ba : ℝ} (hBa : 0 ≤ Ba)
  (habound : ∀ e, |activation e| ≤ Ba) {n : ℕ} {a V P B : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B)
  (ha : a ≠ 0) {p F : HistoryMarked dependent E → Covariate d → ℝ}
  (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
  (hpb : ∀ ω x, |p ω x| ≤ P) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y)
  {H : (Fin n → Observation d) → ℝ} (hH : Measurable H) (hHb : ∀ z, |H z| ≤ B) (j : J)
include ham hBa habound hP hB ha hp hF hpb hq hH hHb

/-- The actual prior/product-mark append integral is the raw likelihood
append action tested against the data observable. -/
theorem highAppendLikelihoodAction_prior_observable :
    (∫ z : HistoryMarked dependent E × E, highRawObservable a V
        (p (historyMarkedAppend hsymm j z))
        (F (historyMarkedAppend hsymm j z)) H * activation z.2 ∂ν.prod π) =
      ∫ z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)),
        H (encodeDesignResponse a z.2) *
          highAppendLikelihoodAction hsymm π activation a V p F j z.1 z.2
            ∂ν.prod (highSampleReference d n) := by
  have hi : Integrable (fun z : HistoryMarked dependent E × E => highRawObservable a V
      (p (historyMarkedAppend hsymm j z))
      (F (historyMarkedAppend hsymm j z)) H * activation z.2) (ν.prod π) := by
    apply Integrable.of_bound (((highRawObservable_measurable a V hp hF hH).comp
        (historyMarkedAppend_measurable hsymm j)).mul (ham.comp measurable_snd)).aestronglyMeasurable
      ((B * P^n * (highSampleReference d n).real univ) * Ba)
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply, Function.comp_apply, abs_mul]
      exact mul_le_mul (highRawObservable_abs_le a hP hB (hpb _) ha (hq _) hHb)
        (habound _) (abs_nonneg _) (by positivity)
  have hi' : Integrable (fun z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
      H (encodeDesignResponse a z.2) *
        highAppendLikelihoodAction hsymm π activation a V p F j z.1 z.2)
      (ν.prod (highSampleReference d n)) := by
    apply Integrable.of_bound
      (((hH.comp (encodeDesignResponse_measurable)).comp measurable_snd).mul
        (highAppendLikelihoodAction_measurable ham hp hF)).aestronglyMeasurable
      (B * (Ba * P^n))
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply, Function.comp_apply, abs_mul]
      exact mul_le_mul (hHb _) (highAppendLikelihoodAction_abs_le π hBa
        habound hP ha hpb hq) (abs_nonneg _) hB
  rw [MeasureTheory.integral_prod _ hi, MeasureTheory.integral_prod _ hi']
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    have he :
        (∫ e, activation e * highRawObservable a V
            (p (historyMarkedAppend hsymm j (ω,e)))
            (F (historyMarkedAppend hsymm j (ω,e))) H ∂π) =
          ∫ z, H (encodeDesignResponse a z) *
            highAppendLikelihoodAction hsymm π activation a V p F j ω z
              ∂highSampleReference d n := by
      have hM : Measurable (fun z : E × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
          activation z.1 * (H (encodeDesignResponse a z.2) * highRawSampleLikelihood n a V
            (p (historyMarkedAppend hsymm j (ω,z.1)))
            (F (historyMarkedAppend hsymm j (ω,z.1))) z.2)) :=
        (ham.comp measurable_fst).mul
          (((hH.comp (encodeDesignResponse_measurable)).comp measurable_snd).mul
            ((highRawSampleLikelihood_joint_measurable n a V hp hF).comp
              (((historyMarkedAppend_measurable hsymm j).comp
                (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)))
      calc
        _ = ∫ e, ∫ z, activation e * (H (encodeDesignResponse a z) * highRawSampleLikelihood n a V
            (p (historyMarkedAppend hsymm j (ω,e)))
            (F (historyMarkedAppend hsymm j (ω,e))) z) ∂highSampleReference d n ∂π := by
          simp_rw [highRawObservable, integral_const_mul]
        _ = _ :=
          integral_integral_swap (by
            apply Integrable.of_bound hM.aestronglyMeasurable (Ba * (B * P^n))
            exact Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              exact mul_le_mul (habound _) (mul_le_mul (hHb _) (highRawSampleLikelihood_abs_le hP (hpb _) ha (hq _)) (abs_nonneg _) hB) (by positivity) hBa)
        _ = _ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun z => by
            dsimp only
            rw [highAppendLikelihoodAction, ← integral_const_mul]
            grind
    grind
end

section
/-! The genuine likelihood score of the constructed marked-history experiment.
The derivative numerator uses actual append likelihood actions and one variance
heat correction. This module does not assume a score derivative identity. -/

variable {J : Type*} [Fintype J] [LinearOrder J]

variable {Ω E : Type*} [MeasurableSpace E] {d : ℕ} {dependent : J → J → Prop}
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) (π : Measure E) (activation : E → ℝ)
  (n : ℕ) (a V η : ℝ) (p F : HistoryMarked dependent E → Covariate d → ℝ)
  (ω : HistoryMarked dependent E) (z : (Fin n → Covariate d) × (Fin n → Fin 3))

def highHistoryLikelihoodDerivative : ℝ :=
  (∑ j, highAppendLikelihoodAction hsymm π activation a V p F j ω z) -
    η^2 * highRawSampleVarianceDerivative a V (p ω) (F ω) z

/-- A true score: the actual derivative numerator divided by the raw likelihood. -/
def highHistoryLikelihoodScore : ℝ :=
  highHistoryLikelihoodDerivative hsymm π activation n a V η p F ω z /
    highRawSampleLikelihood n a V (p ω) (F ω) z

theorem highHistoryLikelihoodDerivative_measurable
    [StandardBorelSpace E] {d : ℕ}
    {dependent : J → J → Prop} {hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i}
    {π : Measure E} [SFinite π] {activation : E → ℝ} (ham : Measurable activation)
    (n : ℕ) (a V η : ℝ) (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
      highHistoryLikelihoodDerivative hsymm π activation n a V η p F z.1 z.2) := (Finset.measurable_sum _ (fun j _ =>
    highAppendLikelihoodAction_measurable ham hp hF)).sub
      ((highRawSampleVarianceDerivative_joint_measurable hp hF).const_mul (η^2))

theorem highRawSampleLikelihood_pos
    (p F : Ω → Covariate d → ℝ) (hp : ∀ ω x, 0 < p ω x)
    (hq : ∀ ω x y, 0 < ternaryMass a (F ω x) V y)
    (ω : Ω) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :
    0 < highRawSampleLikelihood n a V (p ω) (F ω) z :=
  Finset.prod_pos (fun i _ => mul_pos (hp ω _) (hq ω _ _))

theorem highHistoryLikelihoodDerivative_abs_le
    [IsProbabilityMeasure π] {d : ℕ}
    {dependent : J → J → Prop} (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (activation : E → ℝ) (Ba : ℝ) (hBa : 0 ≤ Ba) (habound : ∀ e, |activation e| ≤ Ba)
    {n : ℕ} (a V η P : ℝ) (hP : 0 ≤ P) (ha : 0 < a)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hpb : ∀ ω x, |p ω x| ≤ P) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y)
    (ω : HistoryMarked dependent E) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :
    |highHistoryLikelihoodDerivative hsymm π activation n a V η p F ω z| ≤
      (Fintype.card J : ℝ) * (Ba * P^n) + η^2 * (P^n * ((n : ℝ)/a^2)) := by
  unfold highHistoryLikelihoodDerivative
  trans |∑ j, highAppendLikelihoodAction hsymm π activation a V p F j ω z| +
      |η^2 * highRawSampleVarianceDerivative a V (p ω) (F ω) z|
  · grind
  apply add_le_add
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j : J, Ba * P^n := Finset.sum_le_sum (fun j _ =>
        highAppendLikelihoodAction_abs_le π hBa habound hP
          ha.ne' hpb hq)
      _ = _ := by simp
  · rw [abs_mul, abs_of_nonneg (sq_nonneg η)]
    exact mul_le_mul_of_nonneg_left (highRawSampleVarianceDerivative_abs_le ha hP (hpb ω) (hq ω)) (sq_nonneg η)
end

end NearlyMinimax
