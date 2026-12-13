/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.Brownian.Barrier.FirstHitFiniteDensity
/-! # Actual finite laws of the upper-conditioned Brownian future -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace DOZZ.Proofs

private def brownianForeverSurvival (a x : ℝ) : Set BrownianPath :=
  {p | ∀ t : ℝ≥0, 0 ≤ x + p t + a * (t : ℝ)}

private lemma brownianForeverSurvival_eq_iInter (a x : ℝ) :
    brownianForeverSurvival a x = ⋂ n : ℕ, brownianLowerSurvival a x (n : ℝ≥0) := by
  ext p; simp only [brownianForeverSurvival, brownianLowerSurvival, mem_ofPred_eq, mem_iInter]
  exact ⟨fun h _ t _ => h t, fun h t => let ⟨n, hn⟩ := exists_nat_ge (t : ℝ); h n t (by exact_mod_cast hn)⟩

private lemma measurableSet_brownianForeverSurvival_joint (a : ℝ) :
    MeasurableSet {z : ℝ × BrownianPath | z.2 ∈ brownianForeverSurvival a z.1} := by
  rw [show {z : ℝ × BrownianPath | z.2 ∈ brownianForeverSurvival a z.1} =
    ⋂ n : ℕ, {z : ℝ × BrownianPath | z.2 ∈ brownianLowerSurvival a z.1 (n : ℝ≥0)} from by
      ext z; simp [brownianForeverSurvival_eq_iInter]]
  exact MeasurableSet.iInter fun n => measurableSet_brownianLowerSurvival_joint a n

private lemma measurableSet_brownianForeverSurvival (a x : ℝ) : MeasurableSet (brownianForeverSurvival a x) :=
  (measurableSet_brownianForeverSurvival_joint a).preimage (measurable_const.prodMk measurable_id)

private lemma brownianPath_foreverSurvival_measure (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν x : ℝ) (hν : 0 < ν) (hx : 0 ≤ x) :
    P (brownianForeverSurvival ν x) = ENNReal.ofReal (conditionedH ν x) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let E : Set BrownianPath := {p | ∃ t : ℝ≥0, x < -p t - ν * (t : ℝ)}
  have he : brownianForeverSurvival ν x = Eᶜ := by
    ext p; simp only [brownianForeverSurvival, E, mem_compl_iff, mem_ofPred_eq, not_exists, not_lt]
    exact forall_congr' fun t => ⟨fun h => by linarith, fun h => by linarith⟩
  have hE : MeasurableSet E := by have hh := (measurableSet_brownianForeverSurvival ν x).compl; rwa [he, compl_compl] at hh
  rw [he, prob_compl_eq_one_sub hE,
    negativeDriftBrownian_maximum_tail P (fun t p => -p t) hB.neg ν x hν hx,
    conditionedH, ite_eq_right hν.ne', ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]

private noncomputable def brownianPositiveSamples (a : ℝ) (n : ℕ) (ds : Fin n → ℝ≥0)
    (x : ℝ) (p : BrownianPath) : Fin n → ℝ :=
  fun i => x + p (brownianFirstHitTimes n ds i) + a * (brownianFirstHitTimes n ds i : ℝ)

private lemma measurable_brownianPositiveSamples (a : ℝ) (n : ℕ) (ds : Fin n → ℝ≥0) :
    Measurable (fun z : ℝ × BrownianPath => brownianPositiveSamples a n ds z.1 z.2) :=
  measurable_pi_iff.mpr fun _ => (measurable_fst.add ((ContinuousMap.measurable_eval _).comp measurable_snd)).add measurable_const

private noncomputable def brownianForeverFinitePDF (a : ℝ) :
    (n : ℕ) → (Fin n → ℝ≥0) → ℝ → (Fin n → ℝ) → ℝ≥0∞
  | 0, _, x, _ => ENNReal.ofReal (conditionedH a x)
  | n + 1, ds, x, ys => ENNReal.ofReal (brownianKilledTransitionPDF a (ds 0) x (ys 0)) *
      brownianForeverFinitePDF a n (Fin.tail ds) (ys 0) (Fin.tail ys)

private lemma measurable_brownianForeverFinitePDF (a : ℝ) (n : ℕ) (ds : Fin n → ℝ≥0) :
    Measurable (fun z : ℝ × (Fin n → ℝ) => brownianForeverFinitePDF a n ds z.1 z.2) := by
  induction n with
  | zero => exact (show Measurable (conditionedH a) by unfold conditionedH; split_ifs <;> fun_prop).ennreal_ofReal.comp measurable_fst
  | succ n ih =>
    have hy : Measurable (fun z : ℝ × (Fin (n + 1) → ℝ) => z.2 0) := (measurable_pi_apply 0).comp measurable_snd
    exact (((measurable_brownianKilledTransitionPDF a (ds 0)).comp (measurable_fst.prodMk hy)).ennreal_ofReal).mul
      ((ih (Fin.tail ds)).comp (hy.prodMk ((measurable_fin_tail_real n).comp measurable_snd)))

private lemma brownianPath_foreverSurvival_finite_density (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν)
    (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i)
    (x : ℝ) (hx : 0 < x) (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in brownianForeverSurvival ν x, F (brownianPositiveSamples ν n ds x p) ∂P) =
      ∫⁻ ys, brownianForeverFinitePDF ν n ds x ys * F ys := by
  classical
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  induction n generalizing x with
  | zero =>
    conv_rhs => rw [lintegral_unique]
    have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
    rw [hv, mul_one,
      show (fun p : BrownianPath => F (brownianPositiveSamples ν 0 ds x p)) = fun _ => F default from
        funext fun _ => congrArg F (Subsingleton.elim _ _),
      setLIntegral_const, brownianPath_foreverSurvival_measure P hB ν x hν hx.le, mul_comm]
    exact congrArg (fun ys => ENNReal.ofReal (conditionedH ν x) * F ys) (Subsingleton.elim _ _)
  | succ n ih =>
    let J : ℝ × BrownianPath → ℝ≥0∞ :=
      fun z => F (Fin.cons z.1 (brownianPositiveSamples ν n (Fin.tail ds) z.1 z.2))
    have hJ : Measurable J := hF.comp ((measurable_fin_cons_real n).comp
      (measurable_fst.prodMk (measurable_brownianPositiveSamples ν n (Fin.tail ds))))
    let J' : ℝ × BrownianPath → ℝ≥0∞ := {z : ℝ × BrownianPath | z.2 ∈ brownianForeverSurvival ν z.1}.indicator J
    have hJ' : Measurable J' := hJ.indicator (measurableSet_brownianForeverSurvival_joint ν)
    have hrest (p : BrownianPath) : p ∈ brownianForeverSurvival ν x ↔
        p ∈ brownianLowerSurvival ν x (ds 0) ∧
        brownianShiftPath (ds 0) p ∈ brownianForeverSurvival ν (x + p (ds 0) + ν * (ds 0 : ℝ)) := by
      refine ⟨fun h => ⟨fun t _ => h t, fun t => ?_⟩, fun ⟨hp, hq⟩ t => ?_⟩
      · have ht := h (ds 0 + t); rw [NNReal.coe_add] at ht
        change 0 ≤ (x + p (ds 0) + ν * (ds 0 : ℝ)) + (p (ds 0 + t) - p (ds 0)) + ν * (t : ℝ); linarith
      · by_cases ht : t ≤ ds 0
        · exact hp t ht
        · have hst : ds 0 ≤ t := (lt_of_not_ge ht).le
          have hh := hq (t - ds 0)
          change 0 ≤ (x + p (ds 0) + ν * (ds 0 : ℝ)) + (p (ds 0 + (t - ds 0)) - p (ds 0)) + ν * ((t - ds 0 : ℝ≥0) : ℝ) at hh
          rw [add_tsub_cancel_of_le hst, NNReal.coe_sub hst] at hh; linarith
    have he := brownianPath_surviving_restart_lintegral P hB ν x (ds 0) J' hJ'
    rw [← lintegral_indicator (measurableSet_brownianLowerSurvival ν x (ds 0)),
      show (brownianLowerSurvival ν x (ds 0)).indicator
        (fun p => J' (x + p (ds 0) + ν * (ds 0 : ℝ), brownianShiftPath (ds 0) p)) =
        (brownianForeverSurvival ν x).indicator
          (fun p => J (x + p (ds 0) + ν * (ds 0 : ℝ), brownianShiftPath (ds 0) p)) from funext fun p => by
        simp only [J', Set.indicator_apply, mem_ofPred_eq]
        by_cases hp : p ∈ brownianLowerSurvival ν x (ds 0)
        · by_cases hq : brownianShiftPath (ds 0) p ∈ brownianForeverSurvival ν (x + p (ds 0) + ν * (ds 0 : ℝ))
          · simp [hp, hq, (hrest p)]
          · simp [hp, hq, (hrest p)]
        · simp [hp, (hrest p)],
      lintegral_indicator (measurableSet_brownianForeverSurvival ν x)] at he
    have hcons (p : BrownianPath) : brownianPositiveSamples ν (n + 1) ds x p =
        Fin.cons (x + p (ds 0) + ν * (ds 0 : ℝ))
          (brownianPositiveSamples ν n (Fin.tail ds) (x + p (ds 0) + ν * (ds 0 : ℝ)) (brownianShiftPath (ds 0) p)) := by
      funext i; refine Fin.cases (by simp [brownianPositiveSamples, brownianFirstHitTimes]) (fun j => ?_) i
      simp only [brownianPositiveSamples, brownianFirstHitTimes, Fin.cons_succ]
      change x + p (ds 0 + brownianFirstHitTimes n (Fin.tail ds) j) +
          ν * ((ds 0 + brownianFirstHitTimes n (Fin.tail ds) j : ℝ≥0) : ℝ) =
        (x + p (ds 0) + ν * (ds 0 : ℝ)) +
          (p (ds 0 + brownianFirstHitTimes n (Fin.tail ds) j) - p (ds 0)) +
            ν * (brownianFirstHitTimes n (Fin.tail ds) j : ℝ)
      rw [NNReal.coe_add]; ring
    have hstep : (∫⁻ p in brownianForeverSurvival ν x, F (brownianPositiveSamples ν (n + 1) ds x p) ∂P) =
        ∫⁻ y : ℝ, ENNReal.ofReal (brownianKilledTransitionPDF ν (ds 0) x y) *
          ∫⁻ q in brownianForeverSurvival ν y, F (Fin.cons y (brownianPositiveSamples ν n (Fin.tail ds) y q)) ∂P := by
      rw [show (fun p => F (brownianPositiveSamples ν (n + 1) ds x p)) =
        fun p => J (x + p (ds 0) + ν * (ds 0 : ℝ), brownianShiftPath (ds 0) p) from funext fun p => by rw [hcons]]
      refine he.trans ((brownianPath_lowerKilled_endpoint_lintegral P hB ν x hx (ds 0) (hds 0).ne' _
        (Measurable.lintegral_prod_right (f := fun y q => J' (y, q)) hJ')).trans (lintegral_congr fun y => ?_))
      congr 1
      rw [show (fun q => J' (y, q)) = (brownianForeverSurvival ν y).indicator (fun q => J (y, q)) from
        funext fun _ => by simp [J', Set.indicator_apply],
        lintegral_indicator (measurableSet_brownianForeverSurvival ν y)]
    rw [hstep, brownian_lintegral_fin_cons n (fun ys => brownianForeverFinitePDF ν (n + 1) ds x ys * F ys)
      (((measurable_brownianForeverFinitePDF ν (n + 1) ds).comp (measurable_const.prodMk measurable_id)).mul hF)]
    refine lintegral_congr fun y => ?_
    by_cases hy : 0 < y
    · have hFy : Measurable (fun ys : Fin n → ℝ => F (Fin.cons y ys)) :=
        hF.comp ((measurable_fin_cons_real n).comp (measurable_const.prodMk measurable_id))
      have hm : Measurable (fun ys : Fin n → ℝ => brownianForeverFinitePDF ν n (Fin.tail ds) y ys * F (Fin.cons y ys)) :=
        ((measurable_brownianForeverFinitePDF ν n (Fin.tail ds)).comp (measurable_const.prodMk measurable_id)).mul hFy
      rw [ih (Fin.tail ds) (fun i => hds i.succ) y hy _ hFy, ← lintegral_const_mul _ hm]
      exact lintegral_congr fun ys => by simp only [brownianForeverFinitePDF, Fin.cons_zero, Fin.tail_cons, mul_assoc]
    · simp only [brownianForeverFinitePDF, brownianKilledTransitionPDF, Fin.cons_zero, hx, hy,
        and_false, ite_false, ENNReal.ofReal_zero, zero_mul, lintegral_zero]

private lemma harmonic_positive (ν x : ℝ) (hν : 0 < ν) (hx : 0 < x) : 0 < conditionedH ν x := by
  rw [conditionedH, ite_eq_right hν.ne']
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith only [hν, hx]))

/-- The Doob kernel is exactly the positive-drift killed kernel times its harmonic ratio. -/
theorem conditionedPositiveTransitionDensity_eq_killed (ν : ℝ) (hν : 0 < ν)
    (T : ℝ≥0) (hT : 0 < T) (x y : ℝ) (hx : 0 < x) :
    conditionedPositiveTransitionDensity ν T x y =
      brownianKilledTransitionPDF ν T x y * conditionedH ν y / conditionedH ν x := by
  by_cases hy : 0 < y
  · have hTR : 0 < (T : ℝ) := hT
    simp only [conditionedPositiveTransitionDensity, hν.le, hTR, hx, hy, and_self, ite_true,
      brownianKilledTransitionPDF, brownianHeatDensity, gaussianPDFReal, sub_zero]
    ring
  · simp [conditionedPositiveTransitionDensity, brownianKilledTransitionPDF, hy]

/-- The finite positive-start Doob transition density on the explicit elapsed schedule. -/
noncomputable def brownianDoobFinitePDF (ν : ℝ) :
    (n : ℕ) → (Fin n → ℝ≥0) → ℝ → (Fin n → ℝ) → ℝ≥0∞
  | 0, _, _, _ => 1
  | n + 1, ds, x, ys => ENNReal.ofReal (conditionedPositiveTransitionDensity ν (ds 0) x (ys 0)) *
      brownianDoobFinitePDF ν n (Fin.tail ds) (ys 0) (Fin.tail ys)

private lemma brownianForeverFinitePDF_eq_harmonic_mul_doob (ν : ℝ) (hν : 0 < ν)
    (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i) (x : ℝ) (hx : 0 < x) (ys : Fin n → ℝ) :
    brownianForeverFinitePDF ν n ds x ys = ENNReal.ofReal (conditionedH ν x) * brownianDoobFinitePDF ν n ds x ys := by
  induction n generalizing x with
  | zero => exact (mul_one _).symm
  | succ n ih =>
    change ENNReal.ofReal (brownianKilledTransitionPDF ν (ds 0) x (ys 0)) *
        brownianForeverFinitePDF ν n (Fin.tail ds) (ys 0) (Fin.tail ys) = _
    by_cases hy : 0 < ys 0
    · have hHx := harmonic_positive ν x hν hx
      have hcancel : ENNReal.ofReal (brownianKilledTransitionPDF ν (ds 0) x (ys 0)) * ENNReal.ofReal (conditionedH ν (ys 0)) =
          ENNReal.ofReal (conditionedH ν x) * ENNReal.ofReal (conditionedPositiveTransitionDensity ν (ds 0) x (ys 0)) := by
        rw [conditionedPositiveTransitionDensity_eq_killed ν hν (ds 0) (hds 0) x (ys 0) hx,
          ENNReal.ofReal_div_of_pos hHx, ENNReal.ofReal_mul (brownianKilledTransitionPDF_nonneg ν (ds 0) (hds 0).ne' x (ys 0)),
          div_eq_mul_inv]
        calc _ = (ENNReal.ofReal (conditionedH ν x) * (ENNReal.ofReal (conditionedH ν x))⁻¹) *
              (ENNReal.ofReal (brownianKilledTransitionPDF ν (ds 0) x (ys 0)) * ENNReal.ofReal (conditionedH ν (ys 0))) := by
              rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hHx).ne' ENNReal.ofReal_ne_top, one_mul]
          _ = _ := by ring
      rw [ih (Fin.tail ds) (fun i => hds i.succ) (ys 0) hy (Fin.tail ys), ← mul_assoc, hcancel, mul_assoc]; rfl
    · simp [brownianDoobFinitePDF, brownianKilledTransitionPDF, conditionedPositiveTransitionDensity, hy]

/-- The normalized actual finite Doob density has mass one. -/
theorem lintegral_brownianDoobFinitePDF_one (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν)
    (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i) (x : ℝ) (hx : 0 < x) :
    (∫⁻ ys, brownianDoobFinitePDF ν n ds x ys) = 1 := by
  have hn : ENNReal.ofReal (conditionedH ν x) ≠ 0 := (ENNReal.ofReal_pos.mpr (harmonic_positive ν x hν hx)).ne'
  have hh := brownianPath_foreverSurvival_finite_density P hB ν hν n ds hds x hx (fun _ => 1) measurable_const
  simp only [mul_one, lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hh
  have hm : Measurable (brownianForeverFinitePDF ν n ds x) :=
    (measurable_brownianForeverFinitePDF ν n ds).comp (measurable_const.prodMk measurable_id)
  rw [show brownianDoobFinitePDF ν n ds x = fun ys => (ENNReal.ofReal (conditionedH ν x))⁻¹ * brownianForeverFinitePDF ν n ds x ys from
    funext fun ys => by rw [brownianForeverFinitePDF_eq_harmonic_mul_doob ν hν n ds hds x hx ys, ← mul_assoc,
      ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top, one_mul],
    lintegral_const_mul _ hm, ← hh, brownianPath_foreverSurvival_measure P hB ν x hν hx.le,
    ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top]

/-- Every normalized finite Doob density is measurable, directly from its actual killed density. -/
theorem measurable_brownianDoobFinitePDF (ν : ℝ) (hν : 0 < ν)
    (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i) (x : ℝ) (hx : 0 < x) :
    Measurable (brownianDoobFinitePDF ν n ds x) := by
  have hm : Measurable (brownianForeverFinitePDF ν n ds x) :=
    (measurable_brownianForeverFinitePDF ν n ds).comp (measurable_const.prodMk measurable_id)
  convert (measurable_const (a := (ENNReal.ofReal (conditionedH ν x))⁻¹)).mul hm using 1
  funext ys
  change brownianDoobFinitePDF ν n ds x ys = (ENNReal.ofReal (conditionedH ν x))⁻¹ * brownianForeverFinitePDF ν n ds x ys
  rw [brownianForeverFinitePDF_eq_harmonic_mul_doob ν hν n ds hds x hx ys, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (harmonic_positive ν x hν hx)).ne' ENNReal.ofReal_ne_top, one_mul]

/-- The normalized actual upper-conditioned finite law is exactly the positive-start Doob product. -/
theorem brownianBelowConditionedLaw_finite_positive_density_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν x : ℝ) (hν : 0 < ν) (hx : 0 < x)
    (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i) :
    (brownianBelowConditionedLaw P ν x).map
      (fun q i => x - q (brownianFirstHitTimes n ds i)) =
      volume.withDensity (brownianDoobFinitePDF ν n ds x) := by
  classical
  let _ := noAtoms_brownianMaximumReferenceLaw ν
  have hm : Measurable (fun q : BrownianPath => fun i => x - q (brownianFirstHitTimes n ds i)) :=
    measurable_pi_iff.mpr fun _ => measurable_const.sub (ContinuousMap.measurable_eval _)
  have hD := measurable_brownianDoobFinitePDF ν hν n ds hds x hx
  apply Measure.ext_of_lintegral
  intro F hF
  have hrefl : (∫⁻ p in {p | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < x},
      F (fun i => x - driftedBrownianPath (-ν) p (brownianFirstHitTimes n ds i)) ∂P) =
      ∫⁻ p in brownianForeverSurvival ν x, F (brownianPositiveSamples ν n ds x p) ∂P := by
    have hne : ∀ᵐ p ∂P, driftedBrownianMaximum ν p ≠ x :=
      ae_of_ae_map (aemeasurable_driftedBrownianMaximum P hB ν hν)
        (by rw [brownianPath_globalMaximum_map P hB ν hν]; exact Measure.ae_ne _ x)
    have ha : ∀ᵐ p ∂P, (-p ∈ brownianForeverSurvival ν x) ↔ ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < x := by
      filter_upwards [brownianPath_negativeDrift_maximum_attained_ae P hB ν hν, hne] with p hp hn
      have hw : (-p ∈ brownianForeverSurvival ν x) ↔ driftedBrownianMaximum ν p ≤ x :=
        ⟨fun h => csSup_le (range_nonempty _) (by rintro y ⟨t, rfl⟩; have ht := h t; change 0 ≤ x + (-p t) + ν * (t : ℝ) at ht; linarith),
         fun h t => by have ht : p t - ν * (t : ℝ) ≤ driftedBrownianMaximum ν p := le_csSup hp.1 (mem_range_self t); change 0 ≤ x + (-p t) + ν * (t : ℝ); linarith⟩
      have hs : (∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < x) ↔ driftedBrownianMaximum ν p < x :=
        ⟨fun h => let ⟨t, ht⟩ := hp.2; by have hh := h t; change p t + (-ν) * (t : ℝ) < x at hh; rw [← ht]; linarith,
         fun h t => by have ht : p t - ν * (t : ℝ) ≤ driftedBrownianMaximum ν p := le_csSup hp.1 (mem_range_self t); change p t + (-ν) * (t : ℝ) < x; linarith⟩
      rw [hw, hs]; exact le_iff_lt_or_eq.trans (or_iff_left hn)
    let J : BrownianPath → ℝ≥0∞ := (brownianForeverSurvival ν x).indicator (fun p => F (brownianPositiveSamples ν n ds x p))
    have hmJ : Measurable J := (hF.comp ((measurable_brownianPositiveSamples ν n ds).comp
      ((measurable_const (a := x)).prodMk measurable_id))).indicator (measurableSet_brownianForeverSurvival ν x)
    have ht := lintegral_map hmJ (measurable_neg : Measurable (fun p : BrownianPath => -p)) (μ := P)
    rw [brownianPath_neg_map P hB] at ht
    let E : Set BrownianPath := {p : BrownianPath | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < x}
    have hE : MeasurableSet E :=
      (measurableSet_brownianPath_below x).preimage (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
    have he : (fun p => J (-p)) =ᵐ[P] E.indicator (fun p => F (fun i => x - driftedBrownianPath (-ν) p (brownianFirstHitTimes n ds i))) :=
      ha.mono fun p hp => by
        have hc : brownianPositiveSamples ν n ds x (-p) = fun i => x - driftedBrownianPath (-ν) p (brownianFirstHitTimes n ds i) := by
          funext i; change x + (-p (brownianFirstHitTimes n ds i)) + ν * (brownianFirstHitTimes n ds i : ℝ) =
            x - (p (brownianFirstHitTimes n ds i) + (-ν) * (brownianFirstHitTimes n ds i : ℝ)); ring
        simp only [J, E, Set.indicator_apply, mem_ofPred_eq, hc, hp]
    rw [lintegral_congr_ae he, lintegral_indicator hE] at ht
    exact ht.symm.trans (lintegral_indicator (measurableSet_brownianForeverSurvival ν x) _)
  have hprod : Measurable (fun ys : Fin n → ℝ => brownianForeverFinitePDF ν n ds x ys * F ys) :=
    ((measurable_brownianForeverFinitePDF ν n ds).comp ((measurable_const (a := x)).prodMk measurable_id)).mul hF
  rw [lintegral_map hF hm,
    lintegral_brownianBelowConditionedLaw P ν x (fun q => F (fun i => x - q (brownianFirstHitTimes n ds i))) (hF.comp hm),
    hrefl, brownianPath_foreverSurvival_finite_density P hB ν hν n ds hds x hx F hF,
    ← lintegral_const_mul _ hprod, lintegral_withDensity_eq_lintegral_mul _ hD hF]
  exact lintegral_congr fun ys => by
    rw [brownianForeverFinitePDF_eq_harmonic_mul_doob ν hν n ds hds x hx ys, ← mul_assoc, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (harmonic_positive ν x hν hx)).ne' ENNReal.ofReal_ne_top, one_mul]
    rfl

end DOZZ.Proofs
