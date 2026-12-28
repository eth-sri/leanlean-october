module

public import DOZZ.Brownian.Williams.ConditionedBandFinite
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import Mathlib.Analysis.Calculus.Deriv.Slope
import DOZZ.Brownian.ConditionedKernelShiftedRatio
public import DOZZ.Brownian.Barrier.KilledEndpoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DOZZ.Brownian.ConditionedFutureKernelMarkov
public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import DOZZ.Brownian.Williams.MaximumGeometry
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.FourPoint.FourPointT
import DOZZ.Brownian.ReflectionRLimit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace DOZZ.Proofs

variable (M : ℝ) {E : Type*} {P : Measure BrownianPath} (ν ε : ℝ) (hν : 0 < ν) {t : ℝ} (n : ℕ)
  (y : ℝ) {F : ℝ × StoppedBrownianPath → ℝ≥0∞} {ds : Fin n → ℝ≥0} (hε : 0 < ε) (x : ℝ)
  {G : BrownianPath → ℝ≥0∞} {KF : ℝ≥0∞} (hds : ∀ i, 0 < ds i) (hKF : KF ≠ ∞) (hF : Measurable F)
  {K : ℝ≥0∞} (hFb : ∀ z, F z ≤ KF) (hG : Measurable G) (ys : Fin n → ℝ) (hK : K ≠ ∞)

include hν in
/-- The positive-start Doob transition density tends to the entrance density. -/
theorem conditionedPositiveTransitionDensity_tendsto_entrance (ht : 0 < t) :
    Tendsto (fun x => conditionedPositiveTransitionDensity ν t x y)
      (𝓝[>] 0) (𝓝 (conditionedPositiveEntranceDensity ν t y)) := by
  by_cases hy : 0 < y
  · have hnum := (show HasDerivAt (fun x : ℝ => brownianHeatDensity t (y-x)-brownianHeatDensity t (y+x)) (2*y/t*brownianHeatDensity t y) 0 by
        convert (((show HasDerivAt (fun x : ℝ => Real.exp (-((y-x)^2)/(2*t)))
            (Real.exp (-y^2/(2*t))*(y/t)) 0 by
            convert (((show HasDerivAt (fun x : ℝ => y-x) (-1) 0 by convert (hasDerivAt_const _ y).sub (hasDerivAt_id 0) using 1 <;> first | rfl | norm_num).pow 2).neg.div_const _).exp using 1
            simp only [Pi.neg_apply,Pi.pow_apply,sub_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_neg_one,neg_neg]
            field_simp).div_const (Real.sqrt (2*Real.pi*t))).sub ((show HasDerivAt (fun x : ℝ => Real.exp (-((y+x)^2)/(2*t)))
            (Real.exp (-y^2/(2*t))*(-y/t)) 0 by
            convert (((show HasDerivAt (fun x : ℝ => y+x) 1 0 by convert (hasDerivAt_const _ y).add (hasDerivAt_id 0) using 1 <;> first | rfl | norm_num).pow 2).neg.div_const _).exp using 1
            simp only [Pi.neg_apply,Pi.pow_apply,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
            field_simp).div_const (Real.sqrt (2*Real.pi*t)))) using 1
        · funext x
          simp [brownianHeatDensity, ht]
        · simp only [brownianHeatDensity,ht,ite_eq_left]
          ring).tendsto_slope_zero_right
    have hden := (show HasDerivAt (conditionedH ν) (2*ν) 0 by
        have harg : HasDerivAt (fun x  => Real.exp (-2*ν*x)) (-2*ν) 0 := by
          simpa only [id_eq,mul_zero,Real.exp_zero,mul_one,one_mul] using
            ((hasDerivAt_id (0 : ℝ)).const_mul _).exp
        have hh := (hasDerivAt_const _ 1).sub harg
        convert hh using 1
        · funext x
          simp [conditionedH, ite_eq_right hν.ne']
        simp).tendsto_slope_zero_right
    simp only [zero_add,brownianHeatDensity,ht,ite_eq_left,sub_zero,add_zero,sub_self] at hnum
    simp only [zero_add,conditionedH,ite_eq_right hν.ne',mul_zero,Real.exp_zero,sub_self,sub_zero] at hden
    have hprod := ((show Tendsto (fun x : ℝ => Real.exp (ν*(y-x)-ν^2*t/2)) (𝓝[>] 0)
        (𝓝 (Real.exp (ν*y-ν^2*t/2))) by simpa using ((show Continuous (fun x : ℝ => Real.exp (ν*(y-x)-ν^2*t/2)) by fun_prop).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul (hnum.div hden (by positivity))).mul_const (conditionedH ν y)
    have he : (fun x : ℝ => conditionedPositiveTransitionDensity ν t x y) =ᶠ[𝓝[>] 0]
        (fun x => Real.exp (ν*(y-x)-ν^2*t/2)*
          (((brownianHeatDensity t (y-x)-brownianHeatDensity t (y+x))/x)/(conditionedH ν x/x))*conditionedH ν y) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 0 < x := hx
      simp only [conditionedPositiveTransitionDensity,hν.le,ht,hx',hy,and_self,ite_eq_left]
      field_simp
    apply (tendsto_congr' he).mpr
    convert hprod using 1
    · funext x
      simp only [brownianHeatDensity,ht,ite_eq_left,Pi.div_apply,smul_eq_mul,div_eq_mul_inv,
        conditionedH,ite_eq_right hν.ne']
      ring
    · apply congrArg nhds
      rw [conditionedPositiveEntranceDensity_eq_firstHit y hν hy ht,
        show brownianFirstHitDensity .. = y/t*brownianHeatDensity t y*Real.exp (ν*y-ν^2*t/2) by
          simp only [brownianFirstHitDensity,brownianHeatDensity,ite_eq_left ht]
          rw [show -y^2/(2*t)+ν*y-ν^2*t/2 = -y^2/(2*t)+(ν*y-ν^2*t/2) by ring_nf,Real.exp_add]
          ring_nf,brownianHeatDensity,ite_eq_left ht]
      field_simp
  · rw [show (fun x : ℝ => conditionedPositiveTransitionDensity ..) = fun _ => 0 by
        simp [conditionedPositiveTransitionDensity, hy]]
    simp [conditionedPositiveEntranceDensity, hy]

include hK in
/-- Probability densities converging pointwise transport uniformly bounded moving tests. -/
theorem density_test_limit [MeasurableSpace E] {μ : Measure E} (f : ℕ → E → ℝ≥0∞) {g : E → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (hfm : ∀ n, (∫⁻ x, f n x ∂μ) = 1) (hgm : (∫⁻ x, g x ∂μ) = 1) (hfg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {φ : ℕ → E → ℝ≥0∞} {ψ : E → ℝ≥0∞} (hφ : ∀ n, Measurable (φ n)) (hbound : ∀ n x, φ n x ≤ K) (hlim : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (ψ x))) :
    Tendsto (fun n => ∫⁻ x, f n x*φ n x ∂μ) atTop (𝓝 (∫⁻ x, g x*ψ x ∂μ)) := by
  let A : ℕ → E → ℝ≥0∞ := fun n x => min (f n x) (g x)
  have hA n : Measurable (A n) := (hf n).min hg
  have hAm n : (∫⁻ x, A n x ∂μ) ≠ ∞ := ne_top_of_le_ne_top
    (hgm ▸ ENNReal.one_ne_top) (lintegral_mono fun x => min_le_right _ _)
  have hAlim x : Tendsto (fun n => A n x) atTop (𝓝 (g x)) := by
    simpa using (hfg x).min (tendsto_const_nhds (x := g x))
  have hJ : Tendsto (fun n => ∫⁻ x, A n x ∂μ) atTop (𝓝 1) := by
    rw [← hgm]
    exact tendsto_lintegral_of_dominated_convergence g hA
      (fun n => ae_of_all _ fun x => min_le_right _ _) (hgm ▸ ENNReal.one_ne_top)
        (ae_of_all _ hAlim)
  have hψbound x  := le_of_tendsto (hlim x)
    (Filter.Eventually.of_forall fun n => hbound n x)
  have hAP n : Measurable (fun x => _*φ n x) := (hA n).mul (hφ n)
  have hT : Tendsto (fun n => ∫⁻ x, A n x*φ n x ∂μ) atTop (𝓝 (∫⁻ x, g x*ψ x ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x => K*g x) hAP ?_ (by simp_all) ?_
    · intro n
      exact ae_of_all _ fun x => (mul_le_mul' (min_le_right _ _) (hbound n x)).trans_eq (mul_comm _ _)
    · filter_upwards [ae_lt_top hg (hgm ▸ ENNReal.one_ne_top)] with x hx
      apply ENNReal.Tendsto.mul <;> grind
  have hres : Tendsto (fun n => K*(1-∫⁻ x, A n x ∂μ)) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.sub (tendsto_const_nhds ) hJ (Or.inl ENNReal.one_ne_top))
      (Or.inr hK)
    simp_all
  have hupper n : (∫⁻ x, f n x*φ n x ∂μ) ≤
      (∫⁻ x, A n x*φ n x ∂μ)+K*(1-∫⁻ x, A n x ∂μ) := by
    rw [show (fun x => f ..*φ ..) =
        (fun x => A ..*φ ..+(f ..-A ..)*φ ..) by
        funext x
        rw [← add_mul,add_tsub_cancel_of_le (min_le_left ..)],lintegral_add_left (hAP n)]
    apply add_le_add le_rfl
    exact (lintegral_mono fun x =>
(mul_le_mul' le_rfl (hbound ..)).trans_eq (mul_comm ..)).trans_eq (by
            have hm : Measurable (fun x => _-A n x) := (hf n).sub (hA n)
            rw [lintegral_const_mul K hm,lintegral_sub (hA n) (hAm n)
              (ae_of_all _ fun x => min_le_left _ _),hfm n])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hT (by simpa using hT.add hres)
    (fun n => lintegral_mono fun x => mul_le_mul' (min_le_left ..) le_rfl) hupper

include hν in
theorem transition_nonneg {t : ℝ≥0} (ht : 0 < t) :
    0 ≤ conditionedPositiveTransitionDensity ν t x y := by
  by_cases hx : 0 < x
  · rw [conditionedPositiveTransitionDensity_eq_killed hν x hx ht y]
    by_cases hy : 0 < y
    · exact div_nonneg (mul_nonneg (brownianKilledTransitionPDF_nonneg ν t x ht.ne' y) (show 0 < conditionedH ν y by
          simp_all [conditionedH, ite_eq_right hν.ne']).le) (show 0 < conditionedH ν x by
          simp_all [conditionedH, ite_eq_right hν.ne']).le
    simp [brownianKilledTransitionPDF, hy]
  simp [conditionedPositiveTransitionDensity, hx]

/-- The entrance factor followed by the elapsed-schedule Doob transition product. -/
def brownianEntranceFinitePDF (ν : ℝ) :
    (n : ℕ) → (Fin n → ℝ≥0) → (Fin n → ℝ) → ℝ≥0∞
  | 0, _, _ => 1
  | n+1, ds, ys => ENNReal.ofReal (conditionedPositiveEntranceDensity ν (ds 0) (ys 0))*
      brownianDoobFinitePDF ν n (Fin.tail ds) (ys 0) (Fin.tail ys)

include hν hds

theorem doob_chain_eq :
    ENNReal.ofReal (conditionedPositiveTimeChainDensity ν t x
      (List.ofFn fun i => t+(brownianFirstHitTimes n ds i : ℝ)) (List.ofFn ys)) =
        brownianDoobFinitePDF ν n ds x ys := by
  induction n generalizing t x with
  | zero => simp [conditionedPositiveTimeChainDensity,brownianDoobFinitePDF]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    simp only [brownianFirstHitTimes,Fin.cons_zero,Fin.cons_succ,NNReal.coe_add,
      conditionedPositiveTimeChainDensity,add_sub_cancel_left]
    rw [ENNReal.ofReal_mul (transition_nonneg ν hν _ x (hds 0))]
    change _ * ENNReal.ofReal (conditionedPositiveTimeChainDensity ν (t+(ds 0 : ℝ)) _
      (List.ofFn fun i => t+((ds 0 : ℝ)+_))
      (List.ofFn (Fin.tail ys))) = _
    simp_rw [← add_assoc]
    rw [ih (ds := Fin.tail ds) _ (fun i => hds i.succ) _]
    rfl

/-- The entrance factor followed by the elapsed-schedule Doob transition product. -/
theorem brownianEntranceFinitePDF_eq_conditionedPositiveFDDDensity :
    brownianEntranceFinitePDF ν n ds ys = ENNReal.ofReal (conditionedPositiveFDDDensity ν
      (List.ofFn fun i =>  brownianFirstHitTimes n ds i ) (List.ofFn ys)) := by
  cases n with
  | zero => simp [brownianEntranceFinitePDF,conditionedPositiveFDDDensity]
  | succ n =>
    rw [List.ofFn_succ,List.ofFn_succ]
    simp only [brownianFirstHitTimes,Fin.cons_zero,Fin.cons_succ,NNReal.coe_add,
      conditionedPositiveFDDDensity]
    change ENNReal.ofReal (conditionedPositiveEntranceDensity ν (ds 0) (ys 0)) *
      brownianDoobFinitePDF ν n _ (ys 0) _ =
      ENNReal.ofReal (conditionedPositiveEntranceDensity ν (ds 0) _*
        conditionedPositiveTimeChainDensity ν (ds 0) _
          (List.ofFn fun i => (ds 0 : ℝ)+_)
          (List.ofFn (Fin.tail ys)))
    rw [ENNReal.ofReal_mul (by
        by_cases hy : 0 < ((ys 0) : ℝ)
        · rw [conditionedPositiveEntranceDensity_eq_firstHit (a := ν) (t := ds 0) _ hν hy (hds 0)]
          exact div_nonneg (mul_nonneg (show 0 < conditionedH ν _ by
              simp_all [conditionedH, ite_eq_right hν.ne']).le (brownianFirstHitDensity_nonneg (a := ν) (t := ds 0) _ hy.le)) hν.le
        simp [conditionedPositiveEntranceDensity, hy]),
      doob_chain_eq (ds := Fin.tail ds) ν hν n _ (fun i => hds i.succ) _]

omit hν hds in
/-- Every finite Doob product is finite, including states outside its support. -/
theorem brownianDoobFinitePDF_ne_top : brownianDoobFinitePDF ν n ds x ys ≠ ∞ := by
  induction n generalizing x with
  | zero => exact ENNReal.one_ne_top
  | succ n ih =>
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ih (ys 0) (Fin.tail ys))

/-- Only the first transition changes when the initial state tends to zero. -/
theorem brownianDoobFinitePDF_tendsto_entrance :
    Tendsto (fun x => brownianDoobFinitePDF ν n ds x ys) (𝓝[>] 0)
      (𝓝 (brownianEntranceFinitePDF ν n ds ys)) := by
  cases n with
  | zero => exact tendsto_const_nhds
  | succ n =>
      exact ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_ofReal (conditionedPositiveTransitionDensity_tendsto_entrance ν hν (ys 0) (hds 0)))
        (Or.inr (brownianDoobFinitePDF_ne_top  ν n (ys 0) (Fin.tail ys)))

/-- Entrance products are measurable limits of the actual positive-start densities. -/
theorem measurable_brownianEntranceFinitePDF :
    Measurable (brownianEntranceFinitePDF ν n ds) := by
  let xs : ℕ → ℝ := fun k => 1/(k+1)
  have hxs k : 0 < xs k := one_div_pos.mpr (by positivity)
  exact measurable_of_tendsto_metrizable
    (fun k => measurable_brownianDoobFinitePDF hν n _ ds hds (hxs k))
    (tendsto_pi_nhds.mpr fun ys => (brownianDoobFinitePDF_tendsto_entrance ν hν n hds ys).comp (tendsto_nhdsWithin_iff.mpr
                                                                                      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Filter.Eventually.of_forall hxs⟩))

theorem negative_pdf_eq :
    ENNReal.ofReal (max 0 (negativeConditionedFDDDensity ν
      (List.ofFn fun i =>  brownianFirstHitTimes n ds i ) (List.ofFn ys))) =
        brownianEntranceFinitePDF ν n ds (-ys) := by
  rw [brownianEntranceFinitePDF_eq_conditionedPositiveFDDDensity ν hν n hds, show List.ofFn ys = (List.ofFn (-ys)).map  fun y => -y  by
      rw [List.map_ofFn]
      congr 1
      funext i
      simp,negativeConditionedFDDDensity_reflect,ENNReal.ofReal_max,ENNReal.ofReal_zero,
    max_eq_right (by positivity)]

/-- The given entrance law has precisely the reflected positive-coordinate density. -/
theorem negativeConditionedLaw_finite_positive_lintegral {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
     ∫⁻ q, F  fun i => -q (brownianFirstHitTimes n ds i)  ∂Q  =
      ∫⁻ ys, brownianEntranceFinitePDF ν n ds ys*F ys := by
  let _ := hQ.2.1
  by_cases hn : 0 < n
  · have hmap := hQ.2.2.2 n hn _
      (brownianFirstHitTimes_pos n ds hds) (strictMono_brownianFirstHitTimes n ds hds)
    have hEval : Measurable (fun q : BrownianPath => fun i => q (brownianFirstHitTimes n ds i)) :=
      Measurable.of_eval (fun i => ContinuousMap.measurable_eval _)
    have hneg : Measurable (fun ys : _ => F _) := hF.comp measurable_neg
    have hm : Measurable (fun ys : Fin n → ℝ => ENNReal.ofReal (max 0
      (negativeConditionedFDDDensity ν (List.ofFn fun i => (brownianFirstHitTimes n ds i : ℝ)) (List.ofFn ys)))) := by
      simp_rw [negative_pdf_eq ν hν n hds]
      exact (measurable_brownianEntranceFinitePDF ν hν n hds).comp measurable_neg
    exact ((lintegral_map hneg hEval).symm.trans (by
rw [hmap,lintegral_withDensity_eq_lintegral_mul _ hm hneg]
exact lintegral_congr fun ys => congrArg (fun a => a*F (-ys)) (negative_pdf_eq ν hν n hds ys))).trans (lintegral_neg_eq_self _)
  · have hz  := Nat.eq_zero_of_not_pos hn
    subst n
    have he (ys : Fin 0 → ℝ) : ys = Fin.elim0 := Subsingleton.elim ..
    have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := Measure.pi_empty_univ _
    simp [he, brownianEntranceFinitePDF, hv]

/-- The finite entrance density has mass one, as a consequence of the given path law. -/
theorem lintegral_brownianEntranceFinitePDF_one {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) :
     ∫⁻ ys, brownianEntranceFinitePDF ν n ds ys  = 1 := by
  let _ := hQ.2.1
  simpa using (negativeConditionedLaw_finite_positive_lintegral (Q := Q) (ds := ds) (F := fun _ => 1) ν hν n hds hQ measurable_const).symm

include hK

/-- Actual upper conditioning tends to the given entrance law on bounded continuous cylinders. -/
theorem brownianBelowConditionedLaw_tendsto_entrance_cylinder (hB : IsBrownianReal (fun t p => p t) P) {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) {xs : ℕ → ℝ} (hxs : ∀ k, 0 < xs k) (hxlim : Tendsto xs atTop (𝓝 0)) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Continuous F) (hbound : ∀ ys, F ys ≤ K) :
    Tendsto (fun k => ∫⁻ q, F (fun i => q (brownianFirstHitTimes n ds i))
        ∂brownianBelowConditionedLaw P ν (xs k)) atTop
      (𝓝 (∫⁻ q, F (fun i => q (brownianFirstHitTimes n ds i)) ∂Q)) := by
  let fn : ℕ → (Fin n → ℝ) → ℝ≥0∞ := fun k => brownianDoobFinitePDF ν n ds (xs k)
  let φ : ℕ → (Fin n → ℝ) → ℝ≥0∞ := fun k ys => F fun i => xs k-ys i
  let ψ : (Fin n → ℝ) → ℝ≥0∞ := fun ys => F (-ys)
  have hφ k : Measurable (φ k) := hF.measurable.comp
    (by fun_prop)
  have hφlim ys : Tendsto (fun k => φ k ys) atTop (𝓝 (ψ ys)) := by
    apply hF.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    simpa using hxlim.sub (tendsto_const_nhds )
  have hlim := density_test_limit      hK fn (fun k => measurable_brownianDoobFinitePDF  hν n _ ds hds (hxs k)) (measurable_brownianEntranceFinitePDF  ν hν n hds) (fun k => lintegral_brownianDoobFinitePDF_one   hν n _ ds hds (hxs k) hB) (lintegral_brownianEntranceFinitePDF_one   ν hν n hds hQ) (fun ys => (brownianDoobFinitePDF_tendsto_entrance  ν hν n hds ys).comp (tendsto_nhdsWithin_iff.mpr
                                                                ⟨hxlim,Filter.Eventually.of_forall hxs⟩)) hφ (fun k ys => hbound _) hφlim
  have hactual k : (∫⁻ ys, fn k ys*φ k ys) =
      ∫⁻ q, F (fun i => q (brownianFirstHitTimes n ds i)) ∂brownianBelowConditionedLaw P ν (xs k) := by
    have he := brownianBelowConditionedLaw_finite_positive_density_map   hν n _ ds hds (hxs k) hB
    calc
      _ = ∫⁻ ys, φ k ys ∂(brownianBelowConditionedLaw P ν (xs k)).map
          (fun q i => xs k-q (brownianFirstHitTimes n ds i)) := (lintegral_withDensity_eq_lintegral_mul _
          (measurable_brownianDoobFinitePDF  hν n (xs k) ds hds (hxs k)) (hφ k)).symm.trans (by grind)
      _ = _ := by
        rw [lintegral_map (hφ k) (Measurable.of_eval (fun i => measurable_const.sub (ContinuousMap.measurable_eval _)) : Measurable fun q : BrownianPath => fun i => xs k-q (brownianFirstHitTimes n ds i))]
        grind
  have hgiven : (∫⁻ ys, brownianEntranceFinitePDF ν n ds ys*ψ ys) = ∫⁻ q, F (fun i => q (brownianFirstHitTimes n ds i)) ∂Q := by
    rw [← negativeConditionedLaw_finite_positive_lintegral (Q := Q) (ds := ds) (F := ψ) ν hν n hds hQ (hF.measurable.comp measurable_neg)]
    apply lintegral_congr
    intro q
    apply congrArg F
    funext i
    simp
  grind

omit hν hK hds

include hε

theorem affine_lintegral {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
     ∫⁻ m, H m  = ENNReal.ofReal ε* ∫⁻ u, H (M-ε*u)  := by
  have hS : Measurable  fun m : ℝ => H (M+m)  := hH.comp (measurable_const.add measurable_id)
  calc
    _ = ENNReal.ofReal |(-ε)| * ∫⁻ u, H (M+ -ε *u)  := (lintegral_add_left_eq_self H M).symm.trans (by
          conv_lhs => rw [← Real.smul_map_volume_mul_left  (neg_ne_zero.mpr hε.ne')]
          have hm : Measurable  fun x : ℝ => -ε*x  := measurable_const.mul measurable_id
          rw [lintegral_smul_measure,lintegral_map hS hm]
          rfl)
    _ = _ := by simp [abs_of_pos hε, ← sub_eq_add_neg]

theorem affine_band_iff {u : ℝ} :
     0 < M-ε*u ∧ M-ε*u ≤ M ∧ M <  M-ε*u +ε  ↔
       u ∈ Ico 0 1 ∧ 0 < M-ε*u  := by
  constructor
  · rintro ⟨hp,hlo,hhi⟩
    refine ⟨⟨?_,?_⟩,hp⟩ <;> nlinarith only [hε,hlo,hhi]
  · rintro ⟨⟨hu0,hu1⟩,hp⟩
    refine ⟨hp,?_,?_⟩ <;> nlinarith only [hε,hu0,hu1]

omit hε

def brownianFirstHitFuture (ν m : ℝ) (p : BrownianPath) : BrownianPath :=
  driftedBrownianPath (-ν) (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p)

def brownianWilliamsLevelTest (ν : ℝ)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (G : BrownianPath → ℝ≥0∞)
    (z : ℝ × BrownianPath) : ℝ≥0∞ :=
  F (z.1,positiveDriftFirstHitSegment (-ν) z.1 z.2)*G (brownianFirstHitFuture ν z.1 z.2)

include hF hG in
theorem measurable_levelTest :
    Measurable (brownianWilliamsLevelTest ν F G) :=
  (hF.comp (measurable_fst.prodMk (measurable_positiveDriftFirstHitSegment_joint _))).mul
    (hG.comp (by
      have hd : Measurable  fun z : ℝ × BrownianPath => driftedBrownianPath (-ν) z.2  :=
        continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_snd)
      have ht := measurable_firstPassageTime_joint.comp (measurable_fst.prodMk hd)
      exact continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk
        (continuous_brownianShiftPath.measurable.comp (ht.prodMk measurable_snd)))))

def brownianWilliamsBandTest (ν ε : ℝ)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (G : BrownianPath → ℝ≥0∞) :
    ℝ × BrownianPath → ℝ≥0∞ :=
  {z | 0 < z.1 ∧ z.1 ≤ driftedBrownianMaximum ν z.2 ∧
    driftedBrownianMaximum ν z.2 < z.1+ε}.indicator (brownianWilliamsLevelTest ν F G)

/-- The positive lower-edge test averaged immediately below the actual maximum. -/
def brownianWilliamsAverageTest (ν ε : ℝ)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (G : BrownianPath → ℝ≥0∞) :
    ℝ × BrownianPath → ℝ≥0∞ :=
  {z | 0 < driftedBrownianMaximum ν z.2-ε*z.1}.indicator
    (fun z => brownianWilliamsLevelTest ν F G (driftedBrownianMaximum ν z.2-ε*z.1,z.2))

include hν hF hG

theorem aemeasurable_averageTest (hB : IsBrownianReal (fun t p => p t) P) (μ : Measure ℝ) :
    AEMeasurable (brownianWilliamsAverageTest ν ε F G) (μ.prod P) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hl : AEMeasurable (fun z : _ => _-ε*z.1) (μ.prod P) :=
    ((aemeasurable_driftedBrownianMaximum hν hB).comp_snd ).sub (by fun_prop)
  exact ((measurable_levelTest ν hF hG).comp_aemeasurable
    (hl.prodMk measurable_snd.aemeasurable)).indicator₀
      (nullMeasurableSet_lt aemeasurable_const hl)

include hε

theorem average_integral (hB : IsBrownianReal (fun t p => p t) P) :
    (∫⁻ u in Ico 0 1, ∫⁻ p, brownianWilliamsAverageTest ν ε F G (u,p) ∂P) =
      (ENNReal.ofReal ε)⁻¹*ENNReal.ofReal (conditionedH ν ε)*
        (∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε)*
          (∫⁻ m in Ioi 0, ENNReal.ofReal (Real.exp (-2*ν*m))*
            ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have he :  ∫⁻ m, ∫⁻ p, brownianWilliamsBandTest ν ε F G (m,p) ∂P  =
      ENNReal.ofReal ε* ∫⁻ u in Ico (0 : ℝ) 1, ∫⁻ p, brownianWilliamsAverageTest ν ε F G (u,p) ∂P  := by
    rw [lintegral_lintegral_swap (f := fun m p => brownianWilliamsBandTest ν ε F G (m,p)) (by
        let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
        have hm := (aemeasurable_driftedBrownianMaximum (P := P) (ν := ν) hν hB).comp_snd (μ := (volume : Measure ℝ))
        exact (measurable_levelTest (F := F) (G := G) ν hF hG).aemeasurable.indicator₀
          ((nullMeasurableSet_lt aemeasurable_const measurable_fst.aemeasurable).inter
            ((nullMeasurableSet_le measurable_fst.aemeasurable hm).inter
              (nullMeasurableSet_lt hm (by fun_prop)))))]
    simp_rw [show ∀ (p : BrownianPath),  ∫⁻ m, brownianWilliamsBandTest ν ε F G (m,p)  = ENNReal.ofReal ε* ∫⁻ u in Ico (0 : ℝ) 1, brownianWilliamsAverageTest ν ε F G (u,p)  by
        intro p
        have hplus : Measurable  fun m : ℝ => m+ε  := measurable_id.add measurable_const
        have hs : MeasurableSet {m  | 0 < m ∧ m ≤ driftedBrownianMaximum ν p ∧
            driftedBrownianMaximum ν p < m+ε} :=
          (measurableSet_lt measurable_const measurable_id).inter
            ((measurableSet_le measurable_id measurable_const).inter
              (measurableSet_lt measurable_const hplus))
        have hh : Measurable  fun m => brownianWilliamsBandTest ν ε F G (m,p)  := ((measurable_levelTest (F := F) (G := G) ν hF hG).comp (measurable_id.prodMk measurable_const)).indicator hs
        rw [affine_lintegral (driftedBrownianMaximum ν p) ε hε hh]
        congr 1
        rw [← lintegral_indicator measurableSet_Ico]
        apply lintegral_congr
        intro u
        simp only [brownianWilliamsBandTest,brownianWilliamsAverageTest,Set.indicator_apply,
          Set.mem_ofPred_eq,affine_band_iff _ _ hε]
        grind]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_lintegral_swap (f := fun u p => brownianWilliamsAverageTest ν ε F G (u,p)) (aemeasurable_averageTest (P := P) (F := F) (G := G) ν ε hν hF hG hB (volume.restrict (Ico (0 : ℝ) 1)))]
  rw [show  ∫⁻ m, ∫⁻ p, brownianWilliamsBandTest ν ε F G (m,p) ∂P  = ENNReal.ofReal (conditionedH ν ε)*(∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε)*  ∫⁻ m in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2*ν*m))* ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P  by
      classical
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      let K : ℝ → ℝ≥0∞ := fun m => ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P
      have hv : Measurable  fun m : ℝ => ENNReal.ofReal (Real.exp (-2*ν*m))*K m  := (show Measurable  fun m : ℝ => ENNReal.ofReal (Real.exp (-2*ν*m))  by fun_prop).mul (hF.comp (measurable_fst.prodMk (measurable_positiveDriftFirstHitSegment_joint ν))).lintegral_prod_right'
      have he m :  ∫⁻ p, brownianWilliamsBandTest ν ε F G (m,p) ∂P  =
          (Ioi (0 : ℝ)).indicator (fun m => ENNReal.ofReal (conditionedH ν ε)*
            (∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε)*
              (ENNReal.ofReal (Real.exp (-2*ν*m))*K m)) m := by
        by_cases hm : 0 < m
        · have hM := aemeasurable_driftedBrownianMaximum (P := P) (ν := ν) hν hB
          have hs : NullMeasurableSet {p | m ≤ driftedBrownianMaximum ν p ∧
              driftedBrownianMaximum ν p < m+ε} P :=
            (nullMeasurableSet_le aemeasurable_const hM).inter (nullMeasurableSet_lt hM aemeasurable_const)
          rw [show (fun p => brownianWilliamsBandTest ν ε F G (m,p)) =
              {p | m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m+ε}.indicator
                 fun p => F (m,positiveDriftFirstHitSegment (-ν) m p)*G (brownianFirstHitFuture ν m p)  by
              funext p
              simp [brownianWilliamsBandTest, brownianWilliamsLevelTest, Set.indicator_apply, hm],lintegral_indicator₀ hs]
          dsimp only [brownianFirstHitFuture]
          rw [show  ∫⁻ p in {p | m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m+ε}, ( fun z => F (m,z)  : StoppedBrownianPath → ℝ≥0∞) (positiveDriftFirstHitSegment (-ν) m p)* G (driftedBrownianPath (-ν) (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p)) ∂P  = ENNReal.ofReal (Real.exp (-2*ν*m))*ENNReal.ofReal (conditionedH ν ε)* (∫⁻ p, ( fun z => F (m,z)  : StoppedBrownianPath → ℝ≥0∞) (positiveDriftFirstHitSegment ν m p) ∂P)* ∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε by
              rw [show  ∫⁻ p in {p | m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m+ε}, ( fun z => F (m,z)  : StoppedBrownianPath → ℝ≥0∞) (positiveDriftFirstHitSegment (-ν) m p)* G (driftedBrownianPath (-ν) (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p)) ∂P  = ENNReal.ofReal (Real.exp (-2*ν*m))*(∫⁻ p, ( fun z => F (m,z)  : StoppedBrownianPath → ℝ≥0∞) (positiveDriftFirstHitSegment ν m p) ∂P)* ∫⁻ q in {q | ∀ t : ℝ≥0, driftedBrownianPath (-ν) q t < ε}, G (driftedBrownianPath (-ν) q) ∂P by
                  classical
                  let E : Set BrownianPath := {q | ∀ t : ℝ≥0, q t < ε}
                  have hE : MeasurableSet E := measurableSet_brownianPath_below ε
                  let G'  := E.indicator G
                  have he := brownianPath_oppositeDrift_firstHit_full_lintegral (F := ( fun z => F (m,z)  : StoppedBrownianPath → ℝ≥0∞)) (G := G') P ν m hm hν (by fun_prop) (hG.indicator hE) hB
                  let H  := {p | ∃ u , m ≤ driftedBrownianPath (-ν) p u}
                  have hmD : Measurable (driftedBrownianPath (-ν)) :=
                    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
                  have hH : MeasurableSet H := measurableSet_brownianPath_joint_hit.preimage (measurable_const.prodMk hmD)
                  let B  := {p | m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m+ε}
                  have hM := aemeasurable_driftedBrownianMaximum (P := P) (ν := ν) hν hB
                  have hBset : NullMeasurableSet B P := hM.nullMeasurableSet_preimage measurableSet_Ico
                  let V : BrownianPath → BrownianPath := fun p => driftedBrownianPath (-ν)
                    (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p)
                  have hl : H.indicator (fun p => ( fun z => F (m,z)  : StoppedBrownianPath → ℝ≥0∞) (positiveDriftFirstHitSegment (-ν) m p)*G' (V p)) =ᵐ[P]
                      B.indicator  fun p => ( fun z => F (m,z)  : StoppedBrownianPath → ℝ≥0∞) (positiveDriftFirstHitSegment (-ν) m p)*G (V p)  := by
                    filter_upwards [brownianPath_negativeDrift_maximum_attained_ae (P := P) (ν := ν) hν hB,hB.eval_zero_ae_eq_zero]
                      with p hp hp0
                    have hb :  m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m+ε  ↔ (∃ u , m ≤ driftedBrownianPath (-ν) p u) ∧ ∀ t : ℝ≥0, driftedBrownianPath (-ν) (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p) t < ε := by
                        let X := driftedBrownianPath (-ν) p
                        let τ := firstPassageTime X m
                        have hX0 : X 0 < m := by
                          change p 0+ -ν *(0 : ℝ) < m
                          linarith
                        have hmax t : p t-ν*(t : ℝ) ≤ driftedBrownianMaximum ν p := le_csSup hp.1 (mem_range_self t)
                        constructor
                        · rintro ⟨hlo,hhi⟩
                          have hh : ∃ u , m ≤ X u := by
                            obtain ⟨σ,hσ⟩ := hp.2
                            refine ⟨σ,?_⟩
                            change m ≤ p σ+ -ν *(σ : ℝ)
                            linarith
                          refine ⟨hh,fun t => ?_⟩
                          have hv := firstPassageTime_value_of_hit (p := X) m hX0 hh
                          change p τ+ -ν *(τ : ℝ) = m at hv
                          have ht := (hmax (τ+t)).trans_lt hhi
                          rw [NNReal.coe_add] at ht
                          change  p (τ+t)-p τ + -ν *(t : ℝ) < ε
                          linarith
                        · rintro ⟨hh,hfuture⟩
                          have hv := firstPassageTime_value_of_hit (p := X) m hX0 hh
                          refine ⟨by
                              have hl := hmax τ
                              change p τ+ -ν *(τ : ℝ) = m at hv
                              linarith,?_⟩
                          obtain ⟨σ,hσ⟩ := hp.2
                          by_cases hστ : σ ≤ τ
                          · have hl : X σ ≤ m := by
                                rcases hστ.eq_or_lt with hστ | hστ
                                · grind
                                · have hn : ¬m ≤ X σ := by
                                    intro h
                                    exact (not_le.mpr hστ) (csInf_le  (OrderBot.bddBelow _) h)
                                  linarith
                            change p σ+ -ν *(σ : ℝ) ≤ m at hl
                            linarith
                          · have hτσ  := (lt_of_not_ge hστ).le
                            have ht := hfuture (σ-τ)
                            change  p (τ+(σ-τ))-p τ + -ν *((σ-τ : ℝ≥0) : ℝ) < ε at ht
                            rw [add_tsub_cancel_of_le hτσ,NNReal.coe_sub hτσ] at ht
                            change p τ+ -ν *(τ : ℝ) = m at hv
                            linarith
                    change  p ∈ B ↔ p ∈ H ∧ V p ∈ E  at hb
                    by_cases hhit : p ∈ H
                    · by_cases hav : V p ∈ E
                      · aesop
                      aesop
                    simp_all
                  have hbelow : MeasurableSet {q  | ∀ t : ℝ≥0, driftedBrownianPath (-ν) q t < ε} := hE.preimage hmD
                  rw [show (fun q => G' (driftedBrownianPath (-ν) q)) =
                      {q  | ∀ t : ℝ≥0, driftedBrownianPath (-ν) q t < ε}.indicator
                         fun q => G (driftedBrownianPath (-ν) q)  by rfl,lintegral_indicator hbelow, ← lintegral_indicator hH, lintegral_congr_ae hl,lintegral_indicator₀ hBset] at he
                  assumption,
                brownianPath_below_lintegral_eq_conditioned (G := G) P ν ε hν hε hG]
              ring,
              Set.indicator_of_mem (show m ∈ Ioi (0 : ℝ) from hm)]
          ring
        simp [brownianWilliamsBandTest, hm]
      simp_rw [he]
      grind [lintegral_indicator, measurableSet_Ioi, lintegral_const_mul]] at he
  calc
    _ = (ENNReal.ofReal ε)⁻¹*(ENNReal.ofReal ε*
         ∫⁻ u in Ico (0 : ℝ) 1, ∫⁻ p, brownianWilliamsAverageTest ν ε F G (u,p) ∂P ) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]
    _ = _ := by rw [← he]; ring

omit hν hε hF hG

def williamsMark (ν : ℝ) (p : BrownianPath) : ℝ × StoppedBrownianPath :=
  (driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p)

include hν in
theorem aemeasurable_mark (hB : IsBrownianReal (fun t p => p t) P) :
    AEMeasurable (williamsMark ν) P :=
  (aemeasurable_driftedBrownianMaximum hν hB).prodMk
    (aemeasurable_brownianPreMaximumSegment hν hB)

/-- The literal positive-drift first-hit mixture against the maximum reference law
`DOZZ.brownianMaximumReferenceLaw`. -/
def brownianWilliamsPrefixLaw (P : Measure BrownianPath) (ν : ℝ) :
    Measure (ℝ × StoppedBrownianPath) :=
  ((brownianMaximumReferenceLaw ν).prod P).map (fun z =>
    (z.1,positiveDriftFirstHitSegment ν z.1 z.2))

theorem measurable_prefixMap :
    Measurable  fun z : ℝ × BrownianPath => (z.1,positiveDriftFirstHitSegment ν z.1 z.2)  :=
  measurable_fst.prodMk (measurable_positiveDriftFirstHitSegment_joint ν)

include hF in
/-- Nonnegative tests of the full prefix mixture are the exact level-dependent first-hit integrals. -/
theorem lintegral_brownianWilliamsPrefixLaw (hB : IsBrownianReal (fun t p => p t) P) :
    (∫⁻ z, F z ∂brownianWilliamsPrefixLaw P ν) =
      ∫⁻ m, ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P ∂brownianMaximumReferenceLaw ν := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [brownianWilliamsPrefixLaw,lintegral_map hF (measurable_prefixMap ν)]
  exact lintegral_prod _ (hF.comp (measurable_prefixMap ν)).aemeasurable

/-- A bounded continuous nonnegative test has a finite common ENNReal bound. -/
theorem bcf_bound [TopologicalSpace E] (f : BoundedContinuousFunction E ℝ≥0) :
    ∃ K , K ≠ ∞ ∧ ∀ x,  f x  ≤ K := by
  obtain ⟨K,hK⟩ := f.isBounded_range.bddAbove
  exact ⟨K,ENNReal.coe_ne_top,fun x => ENNReal.coe_le_coe.mpr (hK (mem_range_self x))⟩

def weightedFutureLaw (P : Measure BrownianPath) (ν : ℝ)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) : Measure BrownianPath :=
  (P.withDensity (fun p => F (williamsMark ν p))).map (brownianPostMaximumPath ν)

include hKF hFb

theorem weightedFuture_finite (hB : IsBrownianReal (fun t p => p t) P) : IsFiniteMeasure (weightedFutureLaw P ν F) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hh :  ∫⁻ p, F (williamsMark ν p) ∂P  ≠ ∞ :=
    ne_top_of_le_ne_top hKF ((lintegral_mono fun p => hFb _).trans_eq
      (by simp))
  let _ := isFiniteMeasure_withDensity hh
  unfold weightedFutureLaw
  infer_instance

include hν

theorem weightedFuture_ordered_map (hB : IsBrownianReal (fun t p => p t) P) {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) (hF : Continuous F) (ts : Fin (n+1) → ℝ≥0) (ht0 : ∀ i, 0 < ts i) (hts : StrictMono ts) :
    (weightedFutureLaw P ν F).map (fun q i => q (ts i)) =
      (∫⁻ z, F z ∂brownianWilliamsPrefixLaw P ν) • Q.map (fun q i => q (ts i)) := by
  let _ := weightedFuture_finite ν hKF hFb hB
  have hEval : Measurable  fun q : BrownianPath => fun i => q (ts i)  :=
    Measurable.of_eval  fun i => ContinuousMap.measurable_eval _ 
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  obtain ⟨KG,hKG,hGb⟩ := bcf_bound f
  have hφ : Continuous  fun ys => (f ys : ℝ≥0∞)  := ENNReal.continuous_coe.comp f.continuous
  have hG : Measurable  fun q : BrownianPath => (f _ : ℝ≥0∞)  := hφ.measurable.comp hEval
  rw [lintegral_map hφ.measurable hEval,lintegral_smul_measure,
    lintegral_map hφ.measurable hEval,show (∫⁻ q, (fun q => ↑(f fun i => q (ts i))) q ∂weightedFutureLaw P ν F) = ∫⁻ p, F _*(fun q => ↑(f fun i => q (ts i))) (brownianPostMaximumPath ν p) ∂P by
      have hW : AEMeasurable (fun p => F _) P :=
        hF.measurable.comp_aemeasurable (aemeasurable_mark ν hν hB)
      have hpost := aemeasurable_brownianPostMaximumPath hν hB
      have hGP : AEMeasurable (fun p => ((fun q => ↑(f fun i => q (ts i))) : BrownianPath → ℝ≥0∞) _) P := hG.comp_aemeasurable hpost
      rw [weightedFutureLaw,lintegral_map' hG.aemeasurable (hpost.mono_ac (withDensity_absolutelyContinuous P _)),
        lintegral_withDensity_eq_lintegral_mul₀ hW hGP]
      rfl,
    lintegral_brownianWilliamsPrefixLaw ν hF.measurable hB]
  show (∫⁻ p, F (driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p)* (fun ys => ↑(f ys)) (fun i => brownianPostMaximumPath ν p (ts i)) ∂P) = (∫⁻ m, ∫⁻ p, F _ ∂P ∂brownianMaximumReferenceLaw ν)* (∫⁻ q, (fun ys => ↑(f ys)) (fun i => q (ts i)) ∂Q)
  simpa only [brownianFirstHitTimes_elapsed n hts.monotone] using  (show (∫⁻ p, F (driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p)* ((fun ys => ↑(f ys)) : (Fin (n+1) → ℝ) → ℝ≥0∞) (fun i => brownianPostMaximumPath ν p (brownianFirstHitTimes (n+1) (brownianFirstHitElapsed (n+1) ts) i)) ∂P) = (∫⁻ m, ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P ∂brownianMaximumReferenceLaw ν)* (∫⁻ q, ((fun ys => ↑(f ys)) : (Fin (n+1) → ℝ) → ℝ≥0∞) (fun i => q (brownianFirstHitTimes (n+1) (brownianFirstHitElapsed (n+1) ts) i)) ∂Q) by
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      let _ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
      let K : ℝ → ℝ≥0∞ := fun m => ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P
      have hKbound m : K m ≤ KF := (lintegral_mono fun p => hFb _).trans_eq (by simp)
      let L : ℝ≥0∞ := ∫⁻ m in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2*ν*m))*K m
      have href : (∫⁻ m, K m ∂brownianMaximumReferenceLaw ν) = ENNReal.ofReal (2*ν)*(∫⁻ m in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2*ν*m))*K m) := by
          have hH : Measurable K := (hF.measurable.comp (measurable_fst.prodMk (measurable_positiveDriftFirstHitSegment_joint ν))).lintegral_prod_right'
          rw [brownianMaximumReferenceLaw,lintegral_withDensity_eq_lintegral_mul _ (by
              exact ((show Measurable  fun m  => 2*ν*Real.exp (-2*ν*m)  by fun_prop).ite (by measurability) measurable_const).ennreal_ofReal) hH]
          change  ∫⁻ m, ENNReal.ofReal (if 0 < m then 2*ν*Real.exp (-2*ν*m) else 0)*_  = _
          rw [show (fun m  => ENNReal.ofReal _*K m) =
              (Ioi _).indicator  fun m => ENNReal.ofReal (2*ν)*(ENNReal.ofReal (Real.exp (-2*ν*m))*K m)  by
              funext m
              by_cases hm : 0 < m
              · rw [ite_eq_left hm,ENNReal.ofReal_mul (by positivity),
                  Set.indicator_of_mem (show m ∈ Ioi _ from hm)]
                ring
              simp [hm],lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ (by fun_prop)]
      have htwo : ENNReal.ofReal (2*ν) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
      have hL : L ≠ ∞ := by
        rw [show L = (ENNReal.ofReal _)⁻¹*(∫⁻ m, K m ∂brownianMaximumReferenceLaw ν) by rw [href,← mul_assoc,ENNReal.inv_mul_cancel htwo ENNReal.ofReal_ne_top,one_mul]]
        exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr htwo) (ne_top_of_le_ne_top hKF ((lintegral_mono hKbound).trans_eq (by simp)))
      let G : BrownianPath → ℝ≥0∞ := fun q => ((fun ys => ↑(f ys)) : (Fin (n+1) → ℝ) → ℝ≥0∞) fun i => q (brownianFirstHitTimes (n+1) (brownianFirstHitElapsed (n+1) ts) i)
      have hG : Continuous G := hφ.comp (continuous_pi fun i => continuous_eval_const _)
      let xs : ℕ → ℝ := fun k => 1/(k+1)
      have hxs k : 0 < xs k := one_div_pos.mpr (by positivity)
      have hxlim : Tendsto xs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hleft : Tendsto (fun k => ∫⁻ u in Ico (0 : ℝ) 1, ∫⁻ p, brownianWilliamsAverageTest ν (xs k) F G (u,p) ∂P) atTop (𝓝 (∫⁻ p, F (driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p)* G (brownianPostMaximumPath ν p) ∂P)) := by
          have hGb : ∀ q, G q ≤ KG := fun q => hGb _
          let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
          let μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
          have hμ : μ univ = 1 := by
            rw [Measure.restrict_apply_univ,Real.volume_Ico]
            norm_num
          have hprod : (μ.prod P) univ = 1 := by
            simp [← Set.univ_prod_univ, hμ]
          let T : BrownianPath → ℝ≥0∞ := fun p =>
            F (driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p)*G (brownianPostMaximumPath ν p)
          have hT : AEMeasurable T P :=
            (hF.measurable.comp_aemeasurable ((aemeasurable_driftedBrownianMaximum hν hB).prodMk
              (aemeasurable_brownianPreMaximumSegment hν hB))).mul
                (hG.measurable.comp_aemeasurable (aemeasurable_brownianPostMaximumPath hν hB))
          have hbound k : ∀ z : ℝ × BrownianPath, brownianWilliamsAverageTest ν (xs k) F G z ≤ KF*KG := by
            intro z
            by_cases hz : 0 < driftedBrownianMaximum ν z.2-xs k*z.1
            · simpa only [brownianWilliamsAverageTest,Set.indicator_apply,Set.mem_ofPred_eq,hz,ite_true,
                brownianWilliamsLevelTest] using mul_le_mul' (hFb _) (hGb _)
            simp_all [brownianWilliamsAverageTest]
          have hfin : (∫⁻ z , KF*KG ∂μ.prod P) ≠ ∞ := by
            rw [lintegral_const,hprod,mul_one]
            exact ENNReal.mul_ne_top hKF hKG
          have hconv : ∀ᵐ z ∂μ.prod P, Tendsto
              (fun k => brownianWilliamsAverageTest ν (xs k) F G z) atTop (𝓝 (T z.2)) := by
            filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico),
              Measure.quasiMeasurePreserving_snd.ae (by
                let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
                have hm := aemeasurable_driftedBrownianMaximum hν hB
                apply (ae_iff_measure_eq (nullMeasurableSet_lt aemeasurable_const hm)).mpr
                rw [measure_univ]
                change P ( driftedBrownianMaximum ν  ⁻¹' Ioi (0 : ℝ)) = 1
                simp [← Measure.map_apply_of_aemeasurable hm measurableSet_Ioi, brownianPath_globalMaximum_Ioi hν hB le_rfl]),
              Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ p ∂P, ∀ cs : ℕ → ℝ, (∀ n, cs n ≤ driftedBrownianMaximum ν p) → Tendsto cs atTop _ → Tendsto _ atTop (𝓝 (brownianPreMaximumSegment ν p)) by
                filter_upwards [brownianPath_firstPassageTime_tendsto_globalMaximumTime_ae hν hB] with p hp
                intro cs hcs hlim
                have hτ := hp cs hcs hlim
                have hh := hτ.prodMk_nhds (continuous_stopBrownianPath.continuousAt.tendsto.comp
                               (hτ.prodMk_nhds (tendsto_const_nhds (x := driftedBrownianPath (-ν) p))))
                change Tendsto (fun n => positiveDriftFirstHitSegment (-ν) (cs n) p) atTop
                  _ at hh
                convert hh using 1
                apply congrArg nhds
                apply Prod.ext
                · rfl
                apply ContinuousMap.ext
                intro t
                change p _-ν*((min t _ : ℝ≥0) : ℝ) =
                  p _+(-ν)*((min t _ : ℝ≥0) : ℝ)
                ring),
              Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ p ∂P, ∀ cs : ℕ → ℝ, (∀ n, cs n ≤ driftedBrownianMaximum ν p) → Tendsto cs atTop _ → Tendsto _ atTop (𝓝 (brownianPostMaximumPath ν p)) by
                filter_upwards [brownianPath_firstPassageTime_tendsto_globalMaximumTime_ae hν hB,
                  brownianPath_globalMaximumTime_attains_ae hν hB] with p hp hσ
                intro cs hcs hlim
                convert  by simpa only [Function.comp_def,brownianShiftPath_drift] using  continuous_brownianShiftPath.continuousAt.tendsto.comp
                                                                                 ((hp cs hcs hlim).prodMk_nhds (tendsto_const_nhds (x := driftedBrownianPath (-ν) p)))   using 1
                apply congrArg nhds
                apply ContinuousMap.ext
                intro t
                change p _-
                    ν*((driftedBrownianMaximumTime ν p+t : ℝ≥0) : ℝ)-driftedBrownianMaximum ν p =
                   p _-p _ + -ν *(t : ℝ)
                rw [NNReal.coe_add]
                grind)]
                with z hu hM hpre hpost
            let cs : ℕ → ℝ := fun k => driftedBrownianMaximum ν z.2-xs k*z.1
            have hcs k : cs k ≤ _ :=
              sub_le_self _ (mul_nonneg (by positivity) hu.1)
            have hclim : Tendsto cs atTop (𝓝 (driftedBrownianMaximum ν z.2)) := by
              simpa using tendsto_const_nhds.sub (hxlim.mul_const z.1)
            have hA := hF.continuousAt.tendsto.comp (hclim.prodMk_nhds (hpre cs hcs hclim))
            have hB' := hG.continuousAt.tendsto.comp (hpost cs hcs hclim)
            have hh := ENNReal.Tendsto.mul hA (Or.inr (ne_top_of_le_ne_top hKG (hGb _)))
              hB' (Or.inr (ne_top_of_le_ne_top hKF (hFb _)))
            apply hh.congr'
            filter_upwards [hclim.eventually (Ioi_mem_nhds hM)] with k hk
            simp only [brownianWilliamsAverageTest,Set.indicator_apply,Set.mem_ofPred_eq,cs] at hk ⊢
            rw [ite_eq_left hk]
            rfl
          have hd := tendsto_lintegral_of_dominated_convergence' _
            (fun k => aemeasurable_averageTest ν _ hν hF.measurable hG.measurable hB μ)
            (fun k => ae_of_all _ (hbound k)) hfin hconv
          have hout k  :=
            lintegral_prod _ (aemeasurable_averageTest ν (xs k) hν hF.measurable hG.measurable hB μ)
          have htout : (∫⁻ z, T z.2 ∂μ.prod P) = ∫⁻ p, T p ∂P := by
            simp_all [lintegral_prod_symm _ hT.comp_snd]
          grind
      have hwithin  := tendsto_nhdsWithin_iff.mpr
        ⟨hxlim,Filter.Eventually.of_forall hxs⟩
      have hr : Tendsto (fun k => (ENNReal.ofReal (xs k))⁻¹*ENNReal.ofReal (conditionedH ν (xs k)))
          atTop (𝓝 (ENNReal.ofReal (2*ν))) := by
        convert (ENNReal.tendsto_ofReal ((show Tendsto (fun ε => conditionedH ν ε/ε) (𝓝[>] (0 : ℝ)) _ by
            have hd : HasDerivAt (conditionedH ν) (2*ν) 0 := by
              have harg : HasDerivAt (fun x : ℝ => Real.exp (-2*ν*x)) (-2*ν) 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2*ν)).exp
              convert (hasDerivAt_const (0 : ℝ) 1).sub harg using 1
              · funext x
                simp [conditionedH, ite_eq_right hν.ne']
              simp
            have hh := hd.tendsto_slope_zero_right
            simp at hh
            simp only [conditionedH,ite_eq_right hν.ne',mul_zero,Real.exp_zero,sub_self,sub_zero] at hh
            convert hh using 1
            funext t
            simp only [conditionedH,ite_eq_right hν.ne',div_eq_mul_inv]
            ring).comp hwithin)) using 1
        funext k
        dsimp
        rw [ENNReal.ofReal_div_of_pos (hxs k),div_eq_mul_inv,mul_comm]
      have hright := ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.mul hr (by grind) (brownianBelowConditionedLaw_tendsto_entrance_cylinder ν hν _ (brownianFirstHitElapsed_pos _ ts ht0 hts) hKG hB hQ hxs hxlim hφ hGb) (Or.inr ENNReal.ofReal_ne_top)) (Or.inr hL)
      have he k := average_integral ν _ hν (hxs k) hF.measurable hG.measurable hB
      have hright' : Tendsto (fun k => ∫⁻ u in Ico (0 : ℝ) 1, ∫⁻ p,
          brownianWilliamsAverageTest ν (xs k) F G (u,p) ∂P) atTop
            (𝓝 (ENNReal.ofReal (2*ν)*(∫⁻ q, G q ∂Q)*L)) := by
        grind
      exact (tendsto_nhds_unique hleft hright').trans (by rw [href]; ring))

omit hν hKF hFb in
/-- Sorting finite positive observation sets and restoring the known zero coordinate
identifies the entire path law. The carrier sigma algebra is generated by evaluations. -/
theorem positive_ordered_path_law_unique {μ η : Measure BrownianPath} [IsFiniteMeasure μ] [IsFiniteMeasure η] (hμ0 : ∀ᵐ q ∂μ, q 0 = 0) (hη0 : ∀ᵐ q ∂η, q 0 = 0) (hmass : μ univ = η univ) (hordered : ∀ n (ts : Fin (n+1) → ℝ≥0), (∀ i, 0 < ts i) → StrictMono ts →
      μ.map (fun q i => q (ts i)) = η.map  fun q i => q (ts i) ) : μ = η := by
  classical
  have heval : Measurable (fun q : BrownianPath => fun t : _ => q t) :=
    Measurable.of_eval (fun t => ContinuousMap.measurable_eval t)
  have hfinite (I : Finset ℝ≥0) : μ.map (fun q (i : I) => q i) = η.map (fun q (i : I) => q i) := by
    let J := I.erase 0
    let ts : Fin J.card → ℝ≥0 := J.orderEmbOfFin rfl
    have ht0 (i : Fin J.card)  := pos_iff_ne_zero.mpr (Finset.mem_erase.mp (J.orderEmbOfFin_mem rfl i)).1
    have hmaps : μ.map (fun q i => q (ts i)) = η.map (fun q i => q (ts i)) := by
      by_cases hc : J.card = 0
      ·
        have : IsEmpty (Fin J.card) := by rw [hc]; infer_instance
        apply Measure.ext_of_lintegral
        intro f hf
        have he (ys : Fin J.card → ℝ) : ys = (fun i => isEmptyElim i) := Subsingleton.elim ..
        have hm : Measurable (fun q : BrownianPath => fun i => q (ts i)) :=
          Measurable.of_eval (fun i => ContinuousMap.measurable_eval _)
        simp_all
      · obtain ⟨n,hc⟩ := Nat.exists_eq_succ_of_ne_zero hc
        have he := hordered n (fun i => ts (Fin.cast hc.symm i))
          (fun i => ht0 _) ((J.orderEmbOfFin rfl).strictMono.comp (Fin.castOrderIso hc.symm).strictMono)
        have hm : Measurable (fun q : BrownianPath => fun i => q (ts i)) :=
          Measurable.of_eval (fun i => ContinuousMap.measurable_eval _)
        apply (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ) (finCongr hc)).map_measurableEquiv_injective
        rw [Measure.map_map (by fun_prop) hm,
          Measure.map_map (by fun_prop) hm]
        assumption
    let R : (Fin J.card → ℝ) → (I → ℝ) := fun ys i =>
      if hi : 0 < i.1 then ys ((J.orderIsoOfFin rfl).symm ⟨i.1,Finset.mem_erase.mpr ⟨hi.ne',i.2⟩⟩) else 0
    have hR : Measurable R := by
      apply Measurable.of_eval
      measurability
    have hEvalJ : Measurable (fun q : BrownianPath => fun i => q (ts i)) :=
      Measurable.of_eval (fun i => ContinuousMap.measurable_eval _)
    have hr (q : BrownianPath) (hq : q 0 = 0) :
        (fun i : I => q i) = R (fun i => q (ts i)) := by
      funext i
      by_cases hi : 0 < i.1
      · simp only [R,hi,dite_true]
        exact congrArg q (congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply
            ⟨i.1,Finset.mem_erase.mpr ⟨hi.ne',i.2⟩⟩)).symm
      · have hz  := le_antisymm (le_of_not_gt hi) bot_le
        grind
    calc
      _ = (μ.map fun q i => q (ts i)).map R := by
        rw [Measure.map_map hR hEvalJ]
        exact Measure.map_congr (hμ0.mono fun q hq => hr q hq)
      _ = (η.map fun q i => q (ts i)).map R := by grind
      _ = _ := by
        rw [Measure.map_map hR hEvalJ]
        exact (Measure.map_congr (hη0.mono fun q hq => hr q hq)).symm
  apply brownianPath_measure_eq_of_process_map_eq
  let K (I : Finset ℝ≥0) := η.map fun q (i : I) => q i
  have hK (I : Finset _) : IsFiniteMeasure (K I) := by infer_instance
  let _ := hK
  apply IsProjectiveLimit.unique (P := K)
  · intro I
    rw [Measure.map_map (Finset.measurable_restrict I) heval]
    exact hfinite I
  · intro I
    rw [Measure.map_map (Finset.measurable_restrict I) heval]
    rfl

/-- Ordered finite-cylinder factorization identifies the full prefix-weighted future law.
The mass and time-zero boundary are transported from the actual maximum split. -/
theorem weightedFuture_law (hB : IsBrownianReal (fun t p => p t) P) {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) (hF : Continuous F) :
    weightedFutureLaw P ν F = (∫⁻ z, F z ∂brownianWilliamsPrefixLaw P ν) • Q := by
  let _ := hQ.2.1
  let _ : IsFiniteMeasure (brownianWilliamsPrefixLaw P ν) := by
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      let _ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
      unfold brownianWilliamsPrefixLaw
      infer_instance
  let _ := weightedFuture_finite ν hKF hFb hB
  let _ := Measure.smul_finite Q (ne_top_of_le_ne_top
                        (ENNReal.mul_ne_top hKF (measure_ne_top (brownianWilliamsPrefixLaw P ν) univ)) ((lintegral_mono hFb).trans_eq (lintegral_const KF)))
  have hac := withDensity_absolutelyContinuous P fun p => F (williamsMark ν p)
  apply positive_ordered_path_law_unique (by
      apply (ae_map_iff ((aemeasurable_brownianPostMaximumPath hν hB).mono_ac hac)
        (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr
      exact hac.ae_le (by
          filter_upwards [brownianPath_globalMaximumTime_attains_ae hν hB] with p hp
          change _-
              driftedBrownianMaximum .. = 0
          simp_all)) ((show (∫⁻ z, F z ∂brownianWilliamsPrefixLaw P ν) • Q ≪ Q by
      refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
      simp_all).ae_le hQ.2.2.1) (by
      simpa only [Measure.map_apply (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _) MeasurableSet.univ,preimage_univ,Measure.smul_apply] using (congrArg (fun μ  => μ univ) (weightedFuture_ordered_map ν hν 0 hKF hFb hB hQ hF (fun _ => 1) (fun _ => zero_lt_one) (by intro i j hij; omega))))
  intro n ts ht0 hts
  rw [Measure.map_smul _ (Measurable.of_eval fun i => ContinuousMap.measurable_eval _).aemeasurable]
  apply weightedFuture_ordered_map <;> assumption

omit hKF hFb

/-- The actual maximum split has the complete product law, including its lifetime-marked prefix. -/
theorem brownianPath_williams_joint_map (hB : IsBrownianReal (fun t p => p t) P) {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) :
    P.map (fun p => ((driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p),
      brownianPostMaximumPath ν p)) = (brownianWilliamsPrefixLaw P ν).prod Q := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := hQ.2.1
  have hm := aemeasurable_mark ν hν hB
  have hp := aemeasurable_brownianPostMaximumPath hν hB
  apply Measure.ext_prod
  intro A B hA hBset
  let S  := (brownianPostMaximumPath ν) ⁻¹' B
  have hS  := hp.nullMeasurableSet_preimage hBset
  let μB := (P.restrict S).map (williamsMark ν)
  have hμB : μB = (Q B) • brownianWilliamsPrefixLaw P ν := by
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro f
    obtain ⟨KF,hKF,hFb⟩ := bcf_bound f
    have hf : Continuous (fun z => (f z : ℝ≥0∞)) := ENNReal.continuous_coe.comp f.continuous
    have he := weightedFuture_law ν hν hKF hFb hB hQ hf
    have hpf := hp.mono_ac (withDensity_absolutelyContinuous P fun p => (f (williamsMark ν p)))
    have heB := congrArg (fun μ  => μ B) he
    rw [weightedFutureLaw,Measure.map_apply_of_aemeasurable hpf hBset,
      withDensity_apply₀ _ hS,Measure.smul_apply,smul_eq_mul] at heB
    rw [lintegral_map' hf.measurable.aemeasurable hm.restrict,lintegral_smul_measure]
    exact heB.trans (by ring)
  change (P.map fun p => (williamsMark ..,_)) _ = _
  rw [Measure.map_apply_of_aemeasurable (hm.prodMk hp) (hA.prod hBset),Measure.prod_prod]
  have heA := congrArg (fun μ  => μ A) hμB
  rw [Measure.map_apply_of_aemeasurable hm.restrict hA,Measure.restrict_apply₀ (hm.restrict.nullMeasurableSet_preimage hA),
    Measure.smul_apply,smul_eq_mul] at heA
  change P (((williamsMark ν) ⁻¹' A) ∩ S) = _
  grind

/-- The positive-drift first-hit prefix kernel is a probability law on the exact carrier
`ℝ × StoppedBrownianPath`. -/
theorem isProbabilityMeasure_brownianWilliamsPrefixLaw (hB : IsBrownianReal (fun t p => p t) P) :
    IsProbabilityMeasure (brownianWilliamsPrefixLaw P ν) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  constructor
  simp [brownianWilliamsPrefixLaw]

end DOZZ.Proofs
