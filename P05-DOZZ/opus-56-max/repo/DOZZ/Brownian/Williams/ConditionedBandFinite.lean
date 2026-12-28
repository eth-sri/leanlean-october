module

public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.ConditionedFutureKernelMarkov
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.Barrier.KilledEndpoint
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Brownian.Williams.MaximumGeometry
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace DOZZ.Proofs

/-- Actual infinite positive-half-line survival for Brownian motion started at a real state. -/
def brownianForeverSurvival (a x : ℝ) : Set BrownianPath :=
  {p | ∀ t : ℝ≥0, 0 ≤ x+p t+a*(t : ℝ)}

variable {P : Measure BrownianPath} (a : ℝ) {ν : ℝ} (hν : 0 < ν) (n : ℕ) (x : ℝ)
  (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i) (hx : 0 < x) {F : (Fin n → ℝ) → ℝ≥0∞}
  (hF : Measurable F)

/-- Infinite survival is exactly countable finite-horizon exhaustion. -/
theorem brownianForeverSurvival_eq_iInter :
    brownianForeverSurvival a x = ⋂ n : ℕ, brownianLowerSurvival a x n := by
  ext p
  simp only [brownianForeverSurvival,brownianLowerSurvival,mem_ofPred_eq,mem_iInter]
  constructor
  · grind
  · intro h t
    obtain ⟨n,hn⟩ := exists_nat_ge (t : ℝ)
    apply h <;> assumption

/-- Infinite survival is jointly measurable in its starting state and original Brownian path. -/
theorem measurableSet_brownianForeverSurvival_joint :
    MeasurableSet {z : ℝ × BrownianPath | z.2 ∈ brownianForeverSurvival a z.1} := by
  rw [show {z : ℝ × BrownianPath | z.2 ∈ brownianForeverSurvival a z.1} =
      ⋂ n : ℕ, {z : ℝ × BrownianPath | z.2 ∈ brownianLowerSurvival a z.1 n} by
      ext z
      simp [brownianForeverSurvival_eq_iInter]]
  exact MeasurableSet.iInter fun n => measurableSet_brownianLowerSurvival_joint ..

/-- A fixed starting-state infinite survival event is measurable. -/
theorem measurableSet_brownianForeverSurvival : MeasurableSet (brownianForeverSurvival a x) :=
  (measurableSet_brownianForeverSurvival_joint a).preimage (measurable_const.prodMk measurable_id)

include hν in
/-- The actual infinite survival mass equals the harmonic function at every nonnegative state. -/
theorem brownianPath_foreverSurvival_measure (hB : IsBrownianReal (fun t p => p t) P) (hx : 0 ≤ x) :
    P (brownianForeverSurvival ν x) = ENNReal.ofReal (conditionedH ν x) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let E : Set BrownianPath := {p | ∃ t , x < -p t-ν*t}
  have he : brownianForeverSurvival ν x = Eᶜ := by
    ext p
    simp only [brownianForeverSurvival,E,mem_compl_iff,mem_ofPred_eq,not_exists]
    grind
  have hE : MeasurableSet E := by
    have hh := (measurableSet_brownianForeverSurvival ν x).compl
    measurability
  rw [he,prob_compl_eq_one_sub hE,
    negativeDriftBrownian_maximum_tail (P := P) (B := fun t p => -p t) (ν := ν) x hν hB.neg hx,
    conditionedH,ite_eq_right hν.ne',ENNReal.ofReal_sub 1 (by positivity),ENNReal.ofReal_one]

include hx in
/-- Infinite-survival state and full-future tests have the actual killed-state restart law. -/
theorem brownianPath_foreverSurvival_state_future_lintegral (hB : IsBrownianReal (fun t p => p t) P) {s : ℝ≥0} (hs : s ≠ 0) {F : ℝ × BrownianPath → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p in brownianForeverSurvival a x, F (x+p s+a*s,brownianShiftPath s p) ∂P) =
      ∫⁻ y, ENNReal.ofReal (brownianKilledTransitionPDF a s x y)*
        ∫⁻ q in brownianForeverSurvival a y, F (y,q) ∂P := by
  classical
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let J  :=
    {z  | z.2 ∈ brownianForeverSurvival a z.1}.indicator F
  have hJ  := hF.indicator (measurableSet_brownianForeverSurvival_joint a)
  have he := brownianPath_surviving_restart_lintegral (x := x) a s hB hJ
  rw [← lintegral_indicator (measurableSet_brownianLowerSurvival (x := x) ..),show (brownianLowerSurvival a x s).indicator
      _ =
      (brownianForeverSurvival a x).indicator  fun p => F (x+p s+a*s,brownianShiftPath s p) by
      funext p
      have hh : p ∈ brownianForeverSurvival a x ↔ p ∈ brownianLowerSurvival a x s ∧ brownianShiftPath s p ∈ brownianForeverSurvival a (x+p s+a*s) := by
          constructor
          · intro h
            refine ⟨fun t ht => h t,fun t => ?_⟩
            have ht := h (s+t)
            rw [NNReal.coe_add] at ht
            change 0 ≤  x+p s+a*(s : ℝ) +(p (s+t)-p s)+a*(t : ℝ)
            linarith
          · rintro ⟨hp,hq⟩ t
            by_cases ht : t ≤ s
            · exact hp t ht
            · have hst  := (lt_of_not_ge ht).le
              have hh := hq (t-s)
              change 0 ≤  x+p s+a*(s : ℝ) +(p (s+(t-s))-p s)+a*((t-s : ℝ≥0) : ℝ) at hh
              rw [add_tsub_cancel_of_le hst,NNReal.coe_sub hst] at hh
              linarith
      grind [Set.indicator_apply],
    lintegral_indicator (measurableSet_brownianForeverSurvival ..)] at he
  refine he.trans ((brownianPath_lowerKilled_endpoint_lintegral a s x hs hx hB (Measurable.lintegral_prod_right  hJ : Measurable fun y  => ∫⁻ q, J (y,q) ∂P)).trans ?_)
  apply lintegral_congr
  intro y
  congr 1
  rw [show (fun q => J _) = (brownianForeverSurvival a y).indicator  _  by rfl,lintegral_indicator (measurableSet_brownianForeverSurvival ..)]

/-- Positive coordinates sampled at the already constructed elapsed-time schedule. -/
def brownianPositiveSamples (a : ℝ) (n : ℕ) (ds : Fin n → ℝ≥0)
    (x : ℝ) (p : BrownianPath) : Fin n → ℝ :=
  fun i => x+p (brownianFirstHitTimes n ds i)+a*(brownianFirstHitTimes n ds i : ℝ)

/-- Positive sampled coordinates are jointly measurable in their start and actual path. -/
theorem measurable_brownianPositiveSamples :
    Measurable  fun z : ℝ × BrownianPath => brownianPositiveSamples a n ds z.1 z.2  := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_fst.add (by fun_prop)).add measurable_const

/-- Positive finite coordinates split into their first state and the actual shifted future coordinates. -/
theorem brownianPositiveSamples_cons (ds : Fin (n+1) → ℝ≥0) (p : BrownianPath) :
    brownianPositiveSamples a (n+1) ds x p = Fin.cons (x+p (ds 0)+a* ds 0 )
      (brownianPositiveSamples a n (Fin.tail ds) (x+p (ds 0)+a* ds 0 ) (brownianShiftPath (ds 0) p)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [brownianPositiveSamples,brownianFirstHitTimes,Fin.cons_succ]
    change x+p (ds 0+brownianFirstHitTimes ..)+
        a*((ds 0+brownianFirstHitTimes .. : ℝ≥0) : ℝ) =
       x+p _+a*(ds 0 : ℝ) +
        (p _-p _)+
          a*(brownianFirstHitTimes .. : ℝ)
    rw [NNReal.coe_add]
    ring

/-- The actual finite survival law is its successive killed integrals and final harmonic mass. -/
def brownianForeverFiniteIntegral (a : ℝ) :
    (n : ℕ) → (Fin n → ℝ≥0) → ℝ → ((Fin n → ℝ) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, x, F => ENNReal.ofReal (conditionedH a x)*F (fun i : Fin 0 => Fin.elim0 i)
  | n+1, ds, x, F => ∫⁻ y : ℝ,
      ENNReal.ofReal (brownianKilledTransitionPDF a (ds 0) x y)*
        brownianForeverFiniteIntegral a n (Fin.tail ds) y (fun ys => F (Fin.cons y ys))

include hν hx hds hF in
/-- All actual finite positive coordinates under infinite survival have the successive killed/harmonic law. -/
theorem brownianPath_foreverSurvival_finite_lintegral (hB : IsBrownianReal (fun t p => p t) P) :
    (∫⁻ p in brownianForeverSurvival ν x, F (brownianPositiveSamples ν n ds x p) ∂P) =
      brownianForeverFiniteIntegral ν n ds x F := by
  induction n generalizing x with
  | zero =>
      rw [show (fun p : BrownianPath => F (brownianPositiveSamples ν 0 ds x p)) =
          fun _ => F (fun i : Fin 0 => Fin.elim0 i) by
          funext p
          congr 1
          exact Subsingleton.elim _ _,setLIntegral_const,brownianPath_foreverSurvival_measure hν x hB hx.le]
      exact mul_comm _ _
  | succ n ih =>
      let J : ℝ × BrownianPath → ℝ≥0∞ :=
        fun z => F (Fin.cons z.1 (brownianPositiveSamples ν n (Fin.tail ds) z.1 z.2))
      rw [show (fun p => F (brownianPositiveSamples ν (n+1) ds x p)) =
          fun p => J (x+p (ds 0)+ν*(ds 0 : ℝ),brownianShiftPath (ds 0) p) by
          funext p
          rw [brownianPositiveSamples_cons]]
      refine (brownianPath_foreverSurvival_state_future_lintegral ν x hx hB (hds 0).ne' (hF.comp ((measurable_fin_cons_real n).comp
                                                                            (measurable_fst.prodMk (measurable_brownianPositiveSamples ν n (Fin.tail ds)))))).trans ?_
      apply lintegral_congr
      intro y
      by_cases hy : 0 < y
      · have hFy : Measurable (fun ys : Fin n → ℝ => F (Fin.cons y ys)) :=
          hF.comp ((measurable_fin_cons_real n).comp (measurable_const.prodMk measurable_id))
        exact congrArg (_ * ·) (ih y (Fin.tail ds) (fun i => hds i.succ) hy hFy)
      · simp only [brownianKilledTransitionPDF, hy, and_false, ite_false, ENNReal.ofReal_zero, zero_mul]

/-- The explicit finite killed density, with its final infinite-survival harmonic factor. -/
def brownianForeverFinitePDF (a : ℝ) :
    (n : ℕ) → (Fin n → ℝ≥0) → ℝ → (Fin n → ℝ) → ℝ≥0∞
  | 0, _, x, _ => ENNReal.ofReal (conditionedH a x)
  | n+1, ds, x, ys => ENNReal.ofReal (brownianKilledTransitionPDF a (ds 0) x (ys 0))*
      brownianForeverFinitePDF a n (Fin.tail ds) (ys 0) (Fin.tail ys)

/-- The explicit finite survival density is jointly measurable in its start and all states. -/
theorem measurable_brownianForeverFinitePDF :
    Measurable  fun z : ℝ × (Fin n → ℝ) => brownianForeverFinitePDF a n ds z.1 z.2  := by
  induction n with
  | zero =>
      exact (show Measurable (conditionedH a) by unfold conditionedH; split_ifs <;> fun_prop).ennreal_ofReal.comp measurable_fst
  | succ n ih =>
      exact (((measurable_brownianKilledTransitionPDF a (ds 0)).comp
        (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).ennreal_ofReal).mul
          (by fun_prop)

include hF in
/-- The finite iterated killed/harmonic integral is exactly its product-volume density integral. -/
theorem brownianForeverFiniteIntegral_eq_density :
    brownianForeverFiniteIntegral a n ds x F = ∫⁻ ys, brownianForeverFinitePDF a n ds x ys*F ys := by
  induction n generalizing x with
  | zero =>
      rw [lintegral_unique]
      have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := Measure.pi_empty_univ fun _ : Fin 0 => (volume : Measure ℝ)
      rw [hv,mul_one]
      rfl
  | succ n ih =>
      have hm y : Measurable  fun ys : Fin n → ℝ => brownianForeverFinitePDF a n (Fin.tail ds) y ys  :=
        (measurable_brownianForeverFinitePDF a n (Fin.tail ds)).comp (measurable_const.prodMk measurable_id)
      have hFy y : Measurable  fun ys : Fin n → ℝ => F (Fin.cons y ys)  :=
        hF.comp ((measurable_fin_cons_real n).comp (measurable_const.prodMk measurable_id))
      have hD : Measurable  fun ys : Fin (n+1) → ℝ => brownianForeverFinitePDF a (n+1) ds x ys*F ys  :=
        ((measurable_brownianForeverFinitePDF a (n+1) ds).comp
          (measurable_const.prodMk measurable_id)).mul hF
      rw [brownian_lintegral_fin_cons n hD]
      change (∫⁻ y , ENNReal.ofReal (brownianKilledTransitionPDF a (ds 0) x y)*
          brownianForeverFiniteIntegral a n (Fin.tail ds) y fun ys => F (Fin.cons y ys)) = _
      apply lintegral_congr
      intro y
      rw [ih y (Fin.tail ds) (hFy y)]
      have hp : Measurable  fun ys : Fin n → ℝ =>
          brownianForeverFinitePDF a n (Fin.tail ds) y ys*F (Fin.cons y ys)  := (hm y).mul (hFy y)
      rw [← lintegral_const_mul _ hp]
      apply lintegral_congr
      intro ys
      simp only [brownianForeverFinitePDF,Fin.cons_zero,Fin.tail_cons]
      ring

include hν hx

theorem harmonic_positive :
    0 < conditionedH ν x := by
  rw [conditionedH,ite_eq_right hν.ne']
  simp_all

/-- The Doob kernel is exactly the positive-drift killed kernel times its harmonic ratio. -/
theorem conditionedPositiveTransitionDensity_eq_killed {T : ℝ≥0} (hT : 0 < T) (y : ℝ) :
    conditionedPositiveTransitionDensity ν T x y =
      brownianKilledTransitionPDF ν T x y*conditionedH ν y/conditionedH ν x := by
  by_cases hy : 0 < y
  · have hTR : 0 < (T : ℝ) := hT
    simp only [conditionedPositiveTransitionDensity,hν.le,hTR,hx,hy,and_self,ite_true,
      brownianKilledTransitionPDF,brownianHeatDensity,gaussianPDFReal,sub_zero]
    ring
  simp [conditionedPositiveTransitionDensity, hy, brownianKilledTransitionPDF]

omit hν hx in
/-- The finite positive-start Doob transition density on the explicit elapsed schedule. -/
def brownianDoobFinitePDF (ν : ℝ) :
    (n : ℕ) → (Fin n → ℝ≥0) → ℝ → (Fin n → ℝ) → ℝ≥0∞
  | 0, _, _, _ => 1
  | n+1, ds, x, ys => ENNReal.ofReal (conditionedPositiveTransitionDensity ν (ds 0) x (ys 0))*
      brownianDoobFinitePDF ν n (Fin.tail ds) (ys 0) (Fin.tail ys)

include hds

/-- The normalized actual finite survival density is exactly the Doob transition product. -/
theorem brownianForeverFinitePDF_eq_harmonic_mul_doob (ys : Fin n → ℝ) :
    brownianForeverFinitePDF ν n ds x ys = ENNReal.ofReal (conditionedH ν x)*brownianDoobFinitePDF ν n ds x ys := by
  induction n generalizing x with
  | zero => exact (mul_one _).symm
  | succ n ih =>
      change ENNReal.ofReal (brownianKilledTransitionPDF ν (ds 0) x (ys 0))*
          brownianForeverFinitePDF ν n (Fin.tail ds) (ys 0) (Fin.tail ys) =
        ENNReal.ofReal (conditionedH ν x)*
          (ENNReal.ofReal (conditionedPositiveTransitionDensity ν (ds 0) x (ys 0))*
            brownianDoobFinitePDF ν n (Fin.tail ds) (ys 0) (Fin.tail ys))
      by_cases hy : 0 < ys 0
      · rw [ih (ys 0) (Fin.tail ds) (fun i => hds i.succ) hy (Fin.tail ys),← mul_assoc,
          show ENNReal.ofReal (brownianKilledTransitionPDF ν (ds 0) x (ys 0))*ENNReal.ofReal (conditionedH ν (ys 0)) = ENNReal.ofReal (conditionedH ν x)*ENNReal.ofReal (conditionedPositiveTransitionDensity ν (ds 0) x (ys 0)) by
            have hT := (hds 0)
            have hHx := harmonic_positive hν x hx
            rw [conditionedPositiveTransitionDensity_eq_killed hν x hx hT (ys 0),
              ENNReal.ofReal_div_of_pos hHx,
              ENNReal.ofReal_mul (brownianKilledTransitionPDF_nonneg ν (ds 0) x hT.ne' (ys 0)),div_eq_mul_inv]
            calc
              _ =  ENNReal.ofReal (conditionedH ν x)*(ENNReal.ofReal (conditionedH ν x))⁻¹ *
                  (ENNReal.ofReal (brownianKilledTransitionPDF ν (ds 0) x (ys 0))*ENNReal.ofReal (conditionedH ν (ys 0))) := by
                rw [ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hHx)) ENNReal.ofReal_ne_top,one_mul]
              _ = _ := by ring,mul_assoc]
      · simp only [brownianKilledTransitionPDF, conditionedPositiveTransitionDensity, hy, and_false, ite_false, ENNReal.ofReal_zero, mul_zero, zero_mul]

/-- The normalized actual finite Doob density has mass one. -/
theorem lintegral_brownianDoobFinitePDF_one (hB : IsBrownianReal (fun t p => p t) P) :
    (∫⁻ ys, brownianDoobFinitePDF ν n ds x ys) = 1 := by
  have hn  := ne_of_gt (ENNReal.ofReal_pos.mpr (harmonic_positive (ν := ν) hν x hx))
  have he ys : brownianDoobFinitePDF ν n ds x ys =
      (ENNReal.ofReal (conditionedH ν x))⁻¹*brownianForeverFinitePDF ν n ds x ys := by
    rw [brownianForeverFinitePDF_eq_harmonic_mul_doob (ν := ν) hν n x ds hds hx ys,← mul_assoc,
      ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top,one_mul]
  simp_rw [he]
  have hm : Measurable (brownianForeverFinitePDF ν n ds x) :=
    (measurable_brownianForeverFinitePDF ..).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ hm,show  ∫⁻ ys, brownianForeverFinitePDF ν n ds x ys  = ENNReal.ofReal (conditionedH ν x) by
      have he := brownianPath_foreverSurvival_finite_lintegral (P := P) (ν := ν) (F := fun _ => 1) hν n x ds hds hx measurable_const hB
      rw [brownianForeverFiniteIntegral_eq_density (F := fun _ => 1) ν n x ds measurable_const] at he
      simp at he
      grind [brownianPath_foreverSurvival_measure],ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top]

/-- Every normalized finite Doob density is measurable, directly from its actual killed density. -/
theorem measurable_brownianDoobFinitePDF :
    Measurable (brownianDoobFinitePDF ν n ds x) := by
  convert (measurable_const ).mul ((measurable_brownianForeverFinitePDF ν n ds).comp (measurable_const.prodMk measurable_id)) using 1
  funext ys
  change _ =
    (ENNReal.ofReal (conditionedH ν x))⁻¹*brownianForeverFinitePDF ν n ds x ys
  rw [brownianForeverFinitePDF_eq_harmonic_mul_doob hν n x ds hds hx ys,← mul_assoc,
    ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (harmonic_positive hν x hx))) ENNReal.ofReal_ne_top,one_mul]

/-- The normalized actual upper-conditioned finite law is exactly the positive-start Doob product. -/
theorem brownianBelowConditionedLaw_finite_positive_density_map (hB : IsBrownianReal (fun t p => p t) P) :
    (brownianBelowConditionedLaw P ν x).map
      (fun q i => x-q (brownianFirstHitTimes n ds i)) =
      volume.withDensity (brownianDoobFinitePDF ν n ds x) := by
  have hm : Measurable  fun q : BrownianPath => fun i => x-q (brownianFirstHitTimes n ds i)  := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_const.sub (ContinuousMap.measurable_eval _)
  apply Measure.ext_of_lintegral
  intro F hF
  have hFm : Measurable  fun q : BrownianPath => F _  := hF.comp hm
  rw [lintegral_map hF hm,lintegral_brownianBelowConditionedLaw P ν x hFm,
    show  ∫⁻ p in {p | ∀ t : ℝ≥0, driftedBrownianPath _ p t < x}, F _ ∂P  = ∫⁻ p in brownianForeverSurvival ν x, F (brownianPositiveSamples ν n ds x p) ∂P by
      classical
      let _ := noAtoms_brownianMaximumReferenceLaw (ν := ν)
      have hM := aemeasurable_driftedBrownianMaximum hν hB
      have hne : ∀ᵐ p ∂P, driftedBrownianMaximum ν p ≠ x := by
        apply ae_of_ae_map (p := fun z : ℝ => z ≠ x) hM
        rw [brownianPath_globalMaximum_map hν hB]
        exact Measure.ae_ne ..
      have ha : ∀ᵐ p ∂P,  -p ∈ brownianForeverSurvival ν x  ↔
          ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < x := by
        filter_upwards [brownianPath_negativeDrift_maximum_attained_ae hν hB,hne] with p hp hn
        have hw :  -p ∈ brownianForeverSurvival ν x  ↔ driftedBrownianMaximum ν p ≤ x := by
          constructor
          · intro h
            apply csSup_le (range_nonempty _)
            rintro y ⟨t,rfl⟩
            have ht := h t
            change 0 ≤ x+ -p t +ν*(t : ℝ) at ht
            linarith
          · intro h t
            have ht := le_csSup hp.1 (mem_range_self t)
            change p t-ν*(t : ℝ) ≤ driftedBrownianMaximum .. at ht
            change 0 ≤ x+ -p t +ν*(t : ℝ)
            linarith
        have hs : (∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < x) ↔ driftedBrownianMaximum ν p < x := by
          constructor
          · intro h
            obtain ⟨t,ht⟩ := hp.2
            have hh := h t
            change p t+ -ν *(t : ℝ) < x at hh
            linarith
          · intro h t
            have ht := le_csSup hp.1 (mem_range_self t)
            change p t-ν*(t : ℝ) ≤ driftedBrownianMaximum .. at ht
            change p t+ -ν *(t : ℝ) < x
            linarith
        grind
      let J  := (brownianForeverSurvival ν x).indicator
        fun p => F (brownianPositiveSamples ν n ds x p)
      have hmJ : Measurable J :=
        (hF.comp ((measurable_brownianPositiveSamples ..).comp
          (measurable_const.prodMk measurable_id))).indicator (measurableSet_brownianForeverSurvival ..)
      have ht := lintegral_map hmJ (measurable_neg : Measurable _) (μ := P)
      rw [brownianPath_neg_map hB] at ht
      let E  := {p | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < x}
      have hE : MeasurableSet E := (measurableSet_brownianPath_below x).preimage
        (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
      have he : (fun p => J (-p)) =ᵐ[P] E.indicator
           fun p => F fun i => x-driftedBrownianPath (-ν) p (brownianFirstHitTimes n ds i)  := by
        filter_upwards [ha] with p hp
        have hcoords : brownianPositiveSamples ν n ds x (-p) =
            fun i => x-driftedBrownianPath (-ν) p (brownianFirstHitTimes n ds i) := by
          funext i
          change x+ -p (brownianFirstHitTimes ..) +ν*(brownianFirstHitTimes .. : ℝ) =
            x-(p (brownianFirstHitTimes ..)+ -ν *(brownianFirstHitTimes .. : ℝ))
          ring
        simp [J, E, Set.indicator_apply, hcoords, hp]
      rw [lintegral_congr_ae he,lintegral_indicator hE] at ht
      grind [lintegral_indicator, measurableSet_brownianForeverSurvival],
    brownianPath_foreverSurvival_finite_lintegral hν n x ds hds hx hF hB,
    brownianForeverFiniteIntegral_eq_density ν n x ds hF]
  have hprod : Measurable  fun ys : _ => brownianForeverFinitePDF ν n ds x ys*_  :=
    ((measurable_brownianForeverFinitePDF ..).comp (measurable_const.prodMk measurable_id)).mul hF
  rw [← lintegral_const_mul _ hprod,lintegral_withDensity_eq_lintegral_mul _ (measurable_brownianDoobFinitePDF hν n x ds hds hx) hF]
  apply lintegral_congr
  intro ys
  rw [brownianForeverFinitePDF_eq_harmonic_mul_doob hν n x ds hds hx ys, ← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel
    (ne_of_gt (ENNReal.ofReal_pos.mpr (harmonic_positive hν x hx))) ENNReal.ofReal_ne_top,one_mul]
  rfl

end DOZZ.Proofs
